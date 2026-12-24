import Sylvanite.Proof.Impl.Tokens.ForgeLedger
import Sylvanite.Proof.Math.Tokens.Wrap
/-!
Lemmas for the unforgeability of tokens: the invariant `Inv` of the forging game's ledger, kept by the servers, and
the cost of the reductions.
-/
open Aeneas Aeneas.Std sylvanite_tokens ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
open Sylvanite.Comp hiding pure
open Final hiding Bytes
open Final.Model
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} (K : Memory M)

abbrev St (M : Model Q R) := Book × S.Servers × M.σ

/-- Every outcome satisfies `P`. -/
def Post {α} (c : M.Adv Srv (Srv.Ans Leak) α) (t : St S M) (P : α → St S M → Prop) : Prop :=
  ∀ o ∈ (c.run (bookH S M) t).support, P o.1 o.2

variable {S}
theorem Post.pure {α} {a : α} {t : St S M} {P : α → St S M → Prop} (h : P a t) : Post S (pure a) t P := by
  intro o ho; simp at ho; subst ho; exact h

theorem Post.bind {α β} {c : M.Adv Srv (Srv.Ans Leak) α} {f : α → M.Adv Srv (Srv.Ans Leak) β} {t P P'}
    (h : Post S c t P) (hf : ∀ a t', P a t' → Post S (f a) t' P') : Post S (c >>= f) t P' := by
  intro o ho
  rw [run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨p, hp, ho⟩ := ho
  exact hf _ _ (h p hp) o ho

theorem Post.map {α β} {c : M.Adv Srv (Srv.Ans Leak) α} {f : α → β} {t} {P : β → _ → Prop}
    (h : Post S c t fun a => P (f a)) : Post S (f <$> c) t P := h.bind fun _ _ h => .pure h

theorem Post.mono {α} {c : M.Adv Srv (Srv.Ans Leak) α} {t} {P P' : α → _ → Prop}
    (h : Post S c t P) (hf : ∀ a t', P a t' → P' a t') : Post S c t P' := fun o ho => hf _ _ (h o ho)

variable (S)
/-- The ledger's book is the game's, and the accepted tokens pass the check. -/
def Synced (s : Ledger) (t : St S M) : Prop :=
  s.book = t.1 ∧ ∀ r ∈ s.redeemed, K.Good S t.2 r.key r.ext r.input r.auth

theorem post_ask (q : Srv) {s t} (h : Synced S K s t) : Post S (ask S q s) t fun o t' =>
    o.2 = { s with book := S.note s.book q o.1 } ∧ Synced S K o.2 t' ∧ (o.1, t'.2) ∈ (srvH S M (.inr q) t.2).support := by
  obtain ⟨b, t⟩ := t
  intro o ho
  simp only [Sylvanite.Tok.ask, Scheme.noted, call, run_map, run_ask, bookH_inr, PMF.mem_support_map_iff] at ho
  obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ := ho
  exact ⟨rfl, ⟨by simp [h.1], fun r hr => Memory.Good.step K S (h.2 r hr) _ p hp⟩, hp⟩

theorem note_cnt (b : Book) (q : Srv) (r) (h : ∀ i t x, q ≠ .eval i t x) : (S.note b q r).cnt = b.cnt := by
  cases q <;> first | exact absurd rfl (h _ _ _) | (simp only [Scheme.note]; done) | (simp only [Scheme.note]; split <;> rfl)

theorem Counted.eval {k s rest} (h : Counted k s (k.outputs + rest)) (i t x r) (ha : k.tagged → t ∈ s.allowed) :
    Counted k { s with book := S.note s.book (.eval i t x) r } rest := by
  obtain ⟨m, h1, h2, h3⟩ := h
  simp only [Scheme.note, Book.answer]
  split_ifs
  · exact ⟨m, h1, by dsimp only; omega, h3⟩
  · refine ⟨(i, t) :: m, fun j u => ?_, by simp [add_mul]; omega, List.forall_mem_cons.2 ⟨ha, h3⟩⟩
    rw [List.count_cons, ← h1]; simp [@eq_comm _ i, @eq_comm _ t]
  · exact ⟨m, h1, by dsimp only; omega, h3⟩

theorem Counted.mono {k s a b} (h : Counted k s a) (hb : b ≤ a) : Counted k s b :=
  let ⟨m, h1, h2, h3⟩ := h; ⟨m, h1, by omega, h3⟩

def itemV (x : message.Request × Option Usize) : Request × Option ℕ := (requestV x.1, x.2.map (·.val))

theorem post_answers {k : Kind} (hk : k ∈ kinds) (keys : Slice directory.Entry) (other broken) (al : List Bytes) (now)
    (l : List (message.Request × Option Usize))
    (hl : ∀ x ∈ l, (requestV x.1).WF ∧ Keyed (entriesV keys.val) al now (itemV x).1 (itemV x).2) {s t}
    (ha : ∀ x ∈ al, x ∈ s.allowed) (h : Synced S K s t) (hc : Counted k s (charge (l.map itemV))) :
    Post S (answers S k keys other broken l s) t fun o t' => o.2.1.length = l.length ∧ Synced S K o.2.2 t' ∧
      Counted k o.2.2 0 ∧ o.2.2 = { s with book := o.2.2.book } := by
  induction l generalizing s t with
  | nil => exact .pure ⟨rfl, h, hc, rfl⟩
  | cons x l ih =>
    obtain ⟨r, i⟩ := x
    obtain ⟨⟨wf, kd⟩, hl⟩ := List.forall_mem_cons.1 hl
    have next {s' t'} (a : List Leak × Option Bytes) (e : s' = { s with book := s'.book }) (h : Synced S K s' t')
        (hc : Counted k s' (charge (l.map itemV))) : Post S (do
          let (l', an, s) ← answers S k keys other broken l s'
          pure (a.1 ++ l', toAnswer (broken l.length) a.2 :: an, s)) t' fun o t' => o.2.1.length = l.length + 1 ∧
          Synced S K o.2.2 t' ∧ Counted k o.2.2 0 ∧ o.2.2 = { s with book := o.2.2.book } :=
      (ih hl (by rw [e]; exact ha) h hc).bind fun o t'' ⟨a, b, c, d⟩ =>
        .pure ⟨by simp [a], b, c, by dsimp only; rw [d, e]⟩
    unfold answers
    split
    · rename_i j hj
      refine (post_ask S K _ h).bind fun o t' ⟨a, b, _⟩ => next o.1 (by rw [a]) b ?_
      simp only [Option.bind_eq_some_iff] at hj
      obtain ⟨e, ⟨i, rfl, he⟩, ho⟩ := hj
      obtain ⟨al', ⟨e', he', sv, -⟩, -⟩ := kd
      have : e' = entryV e := by simpa [entriesV, itemV, he, eq_comm] using he'
      have ek : e.kind.val = k.value := by
        by_contra c; simp [Ledger.owner, c] at ho
      have : (requestV r).kind = k := Option.some.inj <|
        ((kind_iff _ _).2 ⟨wf.1, rfl⟩).symm.trans ((kind_iff _ _).2 ⟨hk, ek.symm.trans (by rw [this] at sv; exact sv)⟩)
      rw [a]
      refine Counted.eval S (by simpa [charge, itemV, this] using hc) _ _ _ _ fun tg => ha _ ?_
      have : (requestV r).ext ∈ al := by simpa [Allowed, itemV, this, tg] using al'
      exact this
    · exact (Post.pure (P := fun o t' => o = (([], other l.length), s) ∧ t' = t) ⟨rfl, rfl⟩).bind
        fun o t' ⟨a, b⟩ => by
          subst a b; exact next _ rfl h (hc.mono (by simp [charge]))

/-- The invariant of the game. -/
structure Inv (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (s : Ledger) (t : St S M) : Prop where
  synced : Synced S K s t
  calm : s.panicked = false
  counted : Counted k s 0
  spends : Spends home s

theorem Planned.items {keys al form body now p} (h : Planned keys al form body now p) :
    p.requests.val.length ≤ 16 ∧ p.requests.val.length = p.keys.val.length ∧
    (p.requests.val.zip p.keys.val).map itemV = (p.requests.val.map requestV).zip (keysV p.keys.val) ∧
    ∀ x ∈ p.requests.val.zip p.keys.val, (requestV x.1).WF ∧ Keyed keys al now (itemV x).1 (itemV x).2 := by
  have e : (p.requests.val.zip p.keys.val).map itemV = (p.requests.val.map requestV).zip (keysV p.keys.val) := by
    rw [keysV, List.zip_map]; rfl
  have wf : p.requests.val.length ≤ 16 ∧ ∀ r ∈ p.requests.val, (requestV r).WF := by
    have := h.parsed
    split at this
    · exact ⟨by simpa using this.1, by simpa using this.2.1⟩
    · obtain ⟨r, i, a, -, b, -⟩ := this; simp [a, b]
  refine ⟨wf.1, by simpa [keysV] using h.keyed.length_eq, e, fun x hx => ⟨wf.2 _ (List.of_mem_zip hx).1, ?_⟩⟩
  exact List.forall₂_zip h.keyed (e ▸ List.mem_map_of_mem hx)

variable {S K} in
theorem Inv.ask {k home s t} (h : Inv S K k home s t) (q : Srv) (hq : ∀ i t x, q ≠ .eval i t x) :
    Post S (ask S q s) t fun o t' => Inv S K k home o.2 t' ∧ o.2 = { s with book := o.2.book } ∧
      (o.1, t'.2) ∈ (srvH S M (.inr q) t.2).support :=
  (post_ask S K q h.synced).mono fun o t' ⟨a, b, c⟩ => by
    refine ⟨⟨b, by rw [a]; exact h.calm, ?_, by rw [a]; exact h.spends.same⟩, by rw [a], c⟩
    obtain ⟨m, h1, h2⟩ := h.counted
    rw [a]; exact ⟨m, by simpa [note_cnt S _ q _ hq] using h1, h2⟩

variable {𝒪 : Bytes → Block} [Hashing 𝒪]

theorem post_servers (hd : ∀ sk t x y, (S.verify sk t x y).Det) {k : Kind} (hk : k ∈ kinds) (home) (q : FQ) {s t}
    (h : Inv S K k home s t) : Post S (tokenServers S k home q s) t fun o t' => Inv S K k home o.2 t' := by
  rcases q with q | ⟨keys, al, form, body, now, other, broken, grant⟩ | ⟨o, field, now, fs, other⟩ | ⟨i, how⟩
  · cases q
    case eval => exact .pure h
    case key src =>
      exact .map ((h.ask _ (by simp)).mono fun o t' ⟨a, _⟩ => ⟨a.synced, a.calm, a.counted, a.spends.same⟩)
    all_goals exact .map ((h.ask _ (by simp)).mono fun o t' a => a.1)
  · simp only [tokenServers]
    obtain ⟨b, b1, b2⟩ := val_of_spec (keys_ok_spec keys)
    split
    · exact .pure (by simpa [b1] using h)
    · have sh := short_of_ok (b2.1 (by simp_all)).1
      obtain ⟨p | x, p1, p2⟩ := val_of_spec (plan_spec keys al form body now sh) <;> simp only [p1]
      · obtain ⟨i1, i2, i3, i4⟩ := Planned.items p2
        split
        · exact .pure h
        refine (post_answers S K hk keys other broken _ _ _ i4 (fun x hx => List.mem_append_left _ hx)
          (s := { s with charged := _, allowed := _ }) h.synced ?_).bind fun o t' ⟨a, b, c, d⟩ => ?_
        · obtain ⟨m, h1, h2, h3⟩ := h.counted
          exact ⟨m, h1, by rw [i3, ← p2.charged]; dsimp only; omega, fun x hx tg => List.mem_append_right _ (h3 x hx tg)⟩
        · obtain ⟨l, an, s'⟩ := o
          have hl : an.length = p.requests.val.length := by simpa [← i2] using a
          have hb : an.length ≤ Usize.max := hl ▸ p.requests.property
          obtain ⟨y, y1, -⟩ := val_of_spec (reply_spec p (.from an hb) p2 (by rw [Slice.from_val]; exact hl))
          simp only [toSlice, dif_pos hb, Option.bind_some, y1]
          dsimp only at b c d
          exact .pure ⟨b, by rw [d]; exact h.calm, c, by rw [d]; exact h.spends.same⟩
      · exact .pure h
  · simp only [tokenServers]
    obtain ⟨b, b1, b2⟩ := val_of_spec (origin_ok_spec o)
    split
    · exact .pure (by simpa [b1] using h)
    · have wf := b2.1 (by simp_all)
      obtain ⟨c | x, c1, c2⟩ := claim_spec o field now wf <;> simp only [c1]
      · obtain ⟨tk, t1, t2, t3, t4, -, e', he', nm, back, hb, dg, ex⟩ := c2 c rfl
        obtain ⟨e, he, rfl⟩ : ∃ e, o.keys.val[c.key.val]? = some e ∧ entryV e = e' := by
          simpa [originV, entriesV] using he'
        refine Post.bind (P := fun (r : (List Leak × Bool) × Ledger) t' => Inv S K k home r.2 t' ∧ ∀ i ∈ r.2.owner k e, r.1.2 = true →
          K.Good S t'.2 i (bytesV c.info.val) (bytesV c.input.val) (bytesV c.auth.val)) ?_ ?_
        · simp only [he, Option.bind_some, verdict]
          split
          · rename_i i hi
            refine (h.ask _ (by simp)).mono fun r t' ⟨a, b, d⟩ => ⟨a, fun j hj g => ?_⟩
            obtain rfl : i = j := by rw [b] at hj; exact Option.some.inj (hi.symm.trans hj)
            exact K.good_of_check S hd _ _ _ _ _ _ d g
          · exact .pure ⟨h, by simp [*]⟩
        · rintro ⟨⟨l, good⟩, s'⟩ t' ⟨a, g⟩
          dsimp only at a g ⊢
          split
          · exact .pure a
          · obtain ⟨r, st, r1, r2, r3, r4⟩ := store_insert (a.spends.1
              (home (o.kind.value.val, bytesV o.issuer.val, bytesV o.origin_info.val))) c.nonce c.expires now fs
            have up := a.spends.update _ r2 r3
            rcases r with ⟨⟨⟩⟩ | x <;> simp only [r1]
            · refine .pure ?_
              have lg := up.log (inForce o now)
              simp only [he, Option.bind_some]
              cases hi : s'.owner k e
              · exact ⟨a.synced, a.calm, a.counted, lg⟩
              · rename_i i
                refine ⟨⟨a.synced.1, List.forall_mem_cons.2 ⟨g i hi (by simp_all), a.synced.2⟩⟩, a.calm, a.counted, ?_⟩
                refine a.spends.add lg rfl ⟨⟨_, i, _, _, _, _, _⟩, c.nonce, c.expires,
                    (originV o).challengeAt now.val back, tk⟩
                  ⟨t1, t2, t3, wf.challengeAt now.val back, dg, List.mem_append_left _ (mem_inForce o now hb),
                    by rw [Origin.end_challengeAt]; exact ex, rfl, rfl, by simpa using (r4 rfl).1⟩ (r4 rfl).2 fun x hx => ?_
                refine { hx with logged := List.mem_append_right _ hx.logged, covered := ?_ }
                dsimp only
                by_cases w : x.r.home = home (o.kind.value.val, bytesV o.issuer.val, bytesV o.origin_info.val)
                · rw [w, Function.update_self]; exact r3 _ _ (w ▸ hx.covered)
                · rw [Function.update_of_ne w]; exact hx.covered
            · exact .pure ⟨a.synced, a.calm, a.counted, up⟩
      · exact .pure h
  · obtain ⟨st, a, b, c⟩ := store_restart (s.stores i) how
    simp only [tokenServers, a]
    exact .pure ⟨h.synced, h.calm, h.counted, h.spends.update i b c⟩

omit [Hashing 𝒪] in
theorem inv_end_of {k : Kind} {home} {G : Type} {RG : G → Type}
    (g : ∀ q, Ledger → M.Adv Srv (Srv.Ans Leak) (RG q × Ledger))
    (hg : ∀ q s t, Inv S K k home s t → Post S (g q s) t fun o t' => Inv S K k home o.2 t')
    (A : M.Adv G RG Unit) (m) :
    ∀ o ∈ ((wrap g A {}).run (bookH S M) ({}, {}, m)).support, Inv S K k home o.1.2 o.2 := by
  intro o ho
  rw [run_wrap, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  refine run_inv (h := wrapH g (bookH S M)) (fun x => Inv S K k home x.1 x.2) ?_ A
    ({}, {}, {}, m) ⟨⟨rfl, by simp⟩, rfl, ⟨[], by simp, by simp, by simp⟩,
      fun _ => storeOk_empty, [], rfl, by simp, .nil⟩ o ho
  rintro (q | q) ⟨s, t⟩ h _ ho <;> obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · obtain ⟨p', hp', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    exact ⟨⟨h.synced.1, fun r hr => Memory.Good.step K S (h.synced.2 r hr) _ p' hp'⟩, h.calm, h.counted, h.spends⟩
  · exact hg q _ _ h p hp

/-! ### The cost of the reductions -/

theorem cost_ask (u : M.E ⊕ Q → ℕ) (w : Srv → ℕ) (q s) : (ask (M := M) S q s).Cost (Sum.elim u w) (w q) :=
  .map (.map (Cost.ask (w := Sum.elim u w) (.inr q)) _) _

theorem cost_answers (u : M.E ⊕ Q → ℕ) {w : Srv → ℕ} {a} (ha : ∀ i t x, w (.eval i t x) ≤ a) (k keys other broken l s) :
    (answers (M := M) S k keys other broken l s).Cost (Sum.elim u w) (l.length * a) := by
  induction l generalizing s with
  | nil => exact .pure _ _
  | cons x l ih =>
    unfold answers
    split
    · exact Cost.bind' ((cost_ask S u w _ _).mono (ha _ _ _)) (fun o => (ih _).bind fun _ => .pure _ 0)
        (by simp [add_mul, add_comm])
    · exact Cost.bind' (.pure _ 0) (fun o => (ih _).bind fun _ => .pure _ 0) (by simp [add_mul])

theorem cost_servers (u : M.E ⊕ Q → ℕ) {w : Srv → ℕ} {a b} (ha : ∀ i t x, w (.eval i t x) ≤ a)
    (hb : ∀ i t x y, w (.check i t x y) ≤ b) (k home q s) :
    (tokenServers (M := M) S k home q s).Cost (Sum.elim u w) (FQ.weight w a b q) := by
  rcases q with q | ⟨keys, al, form, body, now, other, broken, grant⟩ | ⟨o, field, now, fs, other⟩ | ⟨i, how⟩
  · cases q
    case eval => exact .pure _ _
    all_goals exact .map (cost_ask S u w _ _) _
  · simp only [tokenServers]
    split
    · exact .pure _ _
    · obtain ⟨b, b1, b2⟩ := val_of_spec (keys_ok_spec keys)
      obtain ⟨p | x, p1, p2⟩ := val_of_spec (plan_spec keys al form body now (short_of_ok (b2.1 (by simp_all)).1)) <;>
        simp only [p1]
      · split
        · exact .pure _ _
        refine Cost.bind' (m := 0) (cost_answers S u ha _ _ _ _ _ _) (fun o => ?_)
          (Nat.mul_le_mul_right _ (by have := (Planned.items p2).1; simp; omega))
        split <;> exact .pure _ _
      · exact .pure _ _
  · simp only [tokenServers]
    split
    · exact .pure _ _
    · split
      · exact .pure _ _
      · exact .pure _ _
      · refine Cost.bind' (n := b) (m := 0) ?_ (fun o => ?_) le_rfl
        · unfold verdict; split
          · exact (cost_ask S u w _ _).mono (hb _ _ _ _)
          · exact .pure _ _
        · split
          · exact .pure _ _
          · split <;> exact .pure _ _
  · exact .pure _ _

end Sylvanite.Impl.Tok
