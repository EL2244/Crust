import Graupel.Moves.Proof.MirrorLowBase
/-! # Across resharing: each request keeps the invariant of the state below front -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows Step at'_inj at'_kind at'_data books_all books_eq)
variable {E : Evaluator} {L : Line} {kem : Kem}
namespace World
variable {G : World E L kem} {l : List (Hashed E L)} {A : Set (Digest × Attempt)} {C : PrfInput → Prop} {m m' : Memory E L} {b b' : Base L}
/-- The invariant after the request x. -/
abbrev Kept (G : World E L kem) (l : List (Hashed E L)) (A : Set (Digest × Attempt)) (C : PrfInput → Prop) (m : Memory E L) (b : Base L)
    (x : Wide.Call E L) : Prop := G.Low l A C (G.ask m b x).2.1 (G.ask m b x).2.2
theorem put_asked {j B a y} (e : y.asked = (m.tries j B a).asked) (k B' a') : ((m.put j B a y).tries k B' a').asked = (m.tries k B' a').asked := by
  rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact e, rfl]
theorem upd_opener {k o} (n : G.Item m k o) (k') : ∀ o' ∈ update m.opener k (some o) k', o' ∈ m.opener k' ∨ G.Item m k' o' := fun o' u => by
  by_cases c : k' = k
  · subst c; obtain rfl : o = o' := by simpa using u
    exact .inr n
  · exact .inl (by rwa [update_of_ne c] at u)
theorem upd_opened {f : Handle → Bool} {k k'} (n : k' ≠ k) (o : update f k true k') : f k' := by rwa [update_of_ne n] at o
variable (h : G.Low l A C m b) (ap : G.Apart l)
include h
theorem Low.idle {x} (e : (G.ask m b x).2 = (m, b)) : G.Kept l A C m b x := by unfold Kept; rw [e]; exact h
set_option linter.unusedSectionVars false in
/-- A step that changes no view that was taken and opens nothing. -/
theorem Low.plain (_ : Step G.P m m') (same : ∀ j B a, (m'.tries j B a).asked = (m.tries j B a).asked) (o : m'.opened = m.opened) :
    (∀ j B a, ∀ w ∈ (m'.tries j B a).asked, w ∈ (m.tries j B a).asked ∨
      G.HasView l w.1 ∧ w.1.μ = G.D.mu G.P.T.pk w.2 ∧ (B.rid G.P, a) ∈ A) ∧
    ∀ j B a W, took m' j B a = some W → ∀ u ∈ m'.at' j B a, m'.opened u.2.1 →
      (took m j B a = some W ∧ m.opened u.2.1) ∨ (b'.gate.freed (W.view G.P) j a).isSome :=
  ⟨fun j B a _ u => .inl (same j B a ▸ u), fun j B a W t u _ q => .inl ⟨by rw [took, ← same]; exact t, o ▸ q⟩⟩
/-- The records after that of committee c has become k. -/
theorem Low.books {c k} (e : m'.book = update m.book c k) (bad : k.bad = false) (seen : ∀ x ∈ k.seen, x ∈ (m.book c).seen ∨ G.HasInput l x)
    (marked : k.marked = (m.book c).marked) : (∀ r, (m'.book r).bad = false) ∧
    (∀ r, ∀ x ∈ (m'.book r).seen, x ∈ (m.book r).seen ∨ G.HasInput l x) ∧ ∀ r, (m'.book r).marked = (m.book r).marked := by
  have all := fun r => show (m'.book r).bad = false ∧ (∀ x ∈ (m'.book r).seen, x ∈ (m.book r).seen ∨ G.HasInput l x) ∧
      (m'.book r).marked = (m.book r).marked by
    rw [e]; by_cases q : r = c
    · subst q; rw [update_self]; exact ⟨bad, seen, marked⟩
    · rw [update_of_ne q]; exact ⟨h.flags.2.1 r, fun _ => .inl, rfl⟩
  exact ⟨fun r => (all r).1, fun r => (all r).2.1, fun r => (all r).2.2⟩
theorem keeps_reveal (j s K) : G.Kept l A C m b (.reveal j s K) := by
  have st := G.ask_step m b (.reveal j s K)
  unfold Kept at *; rw [ans_reveal] at st ⊢
  split at st
  · rename_i y e; split at st
    · rename_i k q
      split_ifs at st ⊢
      · exact h.of st h.flags (opener := upd_opener (.inl ⟨j, s, y, e, q, rfl⟩))
          (frees := fun _ _ _ _ t _ u o => .inl ⟨t, upd_opened (at'_kind u q) o⟩)
      · exact h
    · exact h
  · exact h
theorem keeps_bare (j s) : G.Kept l A C m b (.bare j s) := by
  have st := G.ask_step m b (.bare j s)
  unfold Kept at *; rw [ans_bare] at st ⊢
  split at st
  · rename_i y k e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e, k, q, rfl, rfl⟩ := e
    split_ifs at st ⊢
    · exact h.of st h.flags (opener := upd_opener (.inl ⟨j, s, y, e, q, rfl⟩))
        (frees := fun _ _ _ _ t _ u o => .inl ⟨t, upd_opened (at'_kind u q) o⟩)
    · exact h
  · exact h
theorem keeps_toss (j s o) : G.Kept l A C m b (.toss j s o) := by
  by_cases c : ∃ t no own K, m.slot j s = some ⟨t, no, own, some K, none⟩ ∧ m.Free t.c j
  · obtain ⟨t, no, own, K, e, f⟩ := c
    have st := G.ask_step m b (.toss j s o)
    unfold Kept at *; rw [ans_toss _ _ _ _ _ _ e f] at st ⊢
    cases q : G.D.tossed G.P t K o <;> rw [q] at st
    exacts [h, h.of st h.flags]
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, _, _, _, ‹_›, f⟩]; rfl
    · rfl
theorem keeps_fix (j B) (a : Attempt) : G.Kept l A C m b (.fix j B a) := by
  by_cases c : ∃ s y d, ∃ k : Handle, m.bound j B = some s ∧ m.slot j s = some y ∧ B.blocks[a.val / 7]? = some d ∧
      handle (some a.position) (y.no + a / 7) = some k ∧ m.Free B.t.c j ∧ (m.tries j B a).fixed = none
  · obtain ⟨s, y, d, k, e1, e2, e3, e4, f, n⟩ := c
    have st := G.ask_step m b (.fix j B a)
    unfold Kept at *; rw [ans_fix _ _ _ _ _ _ e1 e2 e3 e4 f n (h.good.slots.signer e1).1 (G.D.pads_self b _ _ _ _ _)] at st ⊢
    have := h.plain (b' := b) st (put_asked rfl) rfl
    exact h.of st h.flags (asked := this.1) (frees := this.2)
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; split
    · rename_i u e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨s, e1, y, e2, d, e3, k, e4, rfl⟩ := e
      rw [if_neg fun f => c ⟨s, y, d, k, e1, e2, e3, e4, f⟩]; rfl
    · rfl
theorem keeps_ask (j B x I msg) (p : G.Pre l A C m b (.ask j B x I msg)) : G.Kept l A C m b (.ask j B x I msg) := by
  by_cases c : m.Free B.t.c j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧ On (· ∈ B.t.signers) (x a).2 ∧
      ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2
  · have st := G.ask_step m b (.ask j B x I msg)
    unfold Kept at *; rw [ans_ask _ _ _ _ _ _ _ _ c] at st ⊢
    generalize hμ : G.D.mu G.P.T.pk msg = μ at st ⊢
    change Step G.P m (m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) at st
    show G.Low l A C (m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) b
    refine h.of st h.flags (asked := fun k B' a w u => ?_) (frees := fun k B' a W q u e o => .inl ⟨?_, o⟩)
    · rw [Memory.many_tries] at u; split_ifs at u with d
      · obtain ⟨rfl, rfl, d⟩ := d; obtain rfl := Option.some.inj u; exact .inr ⟨hμ ▸ p.1, hμ.symm, p.2 a d⟩
      · exact .inl u
    · unfold took at q ⊢; rw [Memory.many_tries] at q; split_ifs at q with d
      · obtain ⟨rfl, rfl, d⟩ := d
        have e : m.at' k B' a = some u := (Wide.at'_many (by exact fun _ => rfl)).symm.trans e
        rcases h.good.seals.w e o with v | v
        · cases z : m.settled B' a with
          | none => simp [z] at v
          | some H =>
            obtain ⟨-, -, -, -, W', -, -, all⟩ := h.good.pads.settled z
            simpa [(c.2.2 a d).1] using all k (by simpa [z] using v)
        · exact absurd v c.1.2
      · exact q
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; rw [if_neg c]; rfl
theorem keeps_steer (j B a o) : G.Kept l A C m b (.steer j B a o) := by
  by_cases c : ∃ u k own W msg, m.at' j B a = some (u, k, own) ∧ (m.tries j B a).asked = some (W, msg) ∧
      m.Free B.t.c j ∧ (m.tries j B a).sent ∧ (m.tries j B a).steered = none
  · obtain ⟨u, k, own, W, msg, e1, e2, g⟩ := c
    obtain ⟨rfl, -, -, ⟨u', e3, e4⟩, -⟩ := h.good.chain.asked e2
    obtain rfl : (u, k, own) = u' := Option.some.inj (e1.symm.trans e3)
    obtain ⟨d1, d2, d3, -⟩ := at'_data e1
    have r : (m.opener k).getD (G.D.opW u.B.t.c u.j u.s (u.B.rid G.P) u.a) = G.D.opW W.t.c j u.s (W.rid G.P) a := by
      cases q : m.opener k
      · exact congrArg₂ (fun (p : Party × Attempt) (B : Fixed E L) => G.D.opW B.t.c p.1 u.s (Fixed.rid G.P B) p.2)
          (Prod.ext d1 d3 : (_, _) = (j, a)) d2
      · exact h.opener _ _ _ _ e1 _ q
    have st := G.ask_step m b (.steer j W.toFixed a o)
    obtain ⟨m₁, z, e⟩ := G.ans_steer m b j a o e1 e2 g e4 r
    have it := upd_opener (G := G) (.inr ⟨j, _, a, _, e1, rfl, rfl⟩)
    have pk {m₂ : Memory E L} (c : m₂.tries = m.tries) {p r'} (q : G.D.steered G.P j W a o r' = some p) (k B' a') :
        ∀ v ∈ ((m₂.put j W.toFixed a { m.tries j W.toFixed a with steered := some (o, p) }).tries k B' a').steered,
          v ∈ (m.tries k B' a').steered ∨ ∃ w ∈ (m.tries k B' a').asked, ∃ r, G.D.steered G.P k w.1 a' v.1 r = some v.2 := fun v u => by
      rw [Memory.put_tries, c] at u; split_ifs at u with d
      · obtain ⟨rfl, rfl, rfl⟩ := d; cases u; exact .inr ⟨_, e2, _, q⟩
      · exact .inl u
    unfold Kept at *; rw [e] at st ⊢
    cases q : G.D.steered G.P j W a o (G.D.opW W.t.c j u.s (W.rid G.P) a) <;> rw [q] at st <;> rcases z with rfl | rfl
    · exact h
    · exact h.of st h.flags (opener := it)
    · have := h.plain (b' := b) st (put_asked rfl) rfl
      exact h.of st h.flags (asked := this.1) (frees := this.2) (picked := pk rfl q)
    · have := h.plain (b' := b) st (put_asked (m := { m with opener := update m.opener k (some (G.D.opW W.t.c j u.s (W.rid G.P) a)) }) rfl) rfl
      exact h.of st h.flags (asked := this.1) (frees := this.2) (opener := it) (picked := pk rfl q)
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, _, _, _, _, ‹_›, ‹_›, f⟩]; rfl
    · rfl
theorem keeps_mark (i : Seat L) : G.Kept l A C m b (.mark i) := by
  by_cases c : m.Free i.1 i.2 ∧ #(m.book i.1).marked + 1 < L.t i.1
  · have st := G.ask_step m b (.mark i)
    unfold Kept at *; rw [ans_mark _ _ _ _ c] at st ⊢
    refine h.of st ⟨h.flags.1, m.booked_all (p := fun _ k => k.bad = false) (h.flags.2.1 _) fun r _ => h.flags.2.1 r, h.flags.2.2⟩
      (seen := fun r x u => .inl (m.booked_all (p := fun r k => x ∈ k.seen → x ∈ (m.book r).seen) id (fun _ _ => id) r u))
      (shown := fun k u e => c.1.2 (Option.some.inj e ▸ u.1)) (fallen := .inr fun r => ?_)
    show update b.r.fallen i.1 (insert i.2 (b.r.fallen i.1)) r = (m.booked i.1 (·.mark i.2) r).marked
    by_cases q : r = i.1
    · subst q; rw [update_self, Memory.booked_self, h.fallen]; rfl
    · rw [update_of_ne q, Memory.booked_of_ne _ q, h.fallen]
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; rw [if_neg c]; rfl
theorem keeps_finish : G.Kept l A C m b .finish := by
  have st := G.ask_step m b .finish
  unfold Kept at *; rw [ans_finish] at st ⊢
  dsimp only at st ⊢
  split_ifs at st ⊢
  exacts [h.of st h.flags (shown := fun _ _ => nofun), h]
omit h in
theorem note_cases (m : Memory E L) (B a H μ l') : G.note m B a H μ l' = m ∨
    (∀ k ∈ H, ∃ y ∈ m.live k B a, G.frees y l') ∧ G.note m B a H μ l' = { m with freed := μ :: m.freed } := by
  unfold note Wide.Code.note; split_ifs with c
  exacts [.inr ⟨c, rfl⟩, .inl rfl]
theorem keeps_sync (j B a k) : G.Kept l A C m b (.sync j B a k) := by
  have st := G.ask_step m b (.sync j B a k)
  unfold Kept at *; rw [ans_sync] at st ⊢
  split at st
  · rename_i r i x e e'
    dsimp only at st ⊢
    split at st
    · rename_i g
      rw [if_pos g]
      obtain ⟨rfl, g⟩ := g
      have mk : i ∈ (m.book B.t.c).marked := h.good.pads.falling _ e
      obtain ⟨k1, k2, k3⟩ := h.books (m' := { m with book := m.booked B.t.c (·.drop Wide.Input.set x i) }) rfl
        (by simp [Book.drop, h.flags.2.1, g.1, mk, g.2.1, g.2.2.1]) (fun _ => .inl) rfl
      have fl := And.intro h.flags.1 (And.intro k1 h.flags.2.2)
      split at st
      · rename_i W o v' a' ct hv
        dsimp only at st ⊢
        split_ifs at st ⊢ with c
        · rcases note_cases (G := G) { m with book := m.booked B.t.c (·.drop Wide.Input.set (.lock W o v' a' ct hv) i) } B a _ W.μ _ with
            q | ⟨all, q⟩ <;> rw [q] at st ⊢
          · exact h.of st fl (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
          refine h.of st fl (seen := k2) (fallen := .inl ⟨rfl, k3⟩) (freed := fun μ u => (List.mem_cons.1 u).symm.imp id fun z => ?_)
          obtain ⟨rfl, rfl, rfl⟩ := h.good.chain.input e'
          have v : ∃ l', v' a' = some l' := by
            simp only [Memory.input, Wide.Input.masked, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e'
            obtain ⟨y, -, v, d, d'⟩ := e'
            exact ⟨v.2, (Wide.Input.lock.inj d').2.2.1 ▸ (h.good.chain.closed d).2⟩
          obtain ⟨l', v⟩ := v
          have self := m.booked_self W.t.c (·.drop Wide.Input.set (.lock W o v' a' ct hv) i)
          refine ⟨W, o, v', a', ct, hv, l', z, (congrArg (_ ∈ Book.seen ·) self).mpr g.1, v, fun k u => ?_⟩
          obtain ⟨u1, u2⟩ := mem_sdiff.1 u
          rw [k3] at u2
          have : k ∈ ((m.book W.t.c).honest Wide.Input.set (.lock W o v' a' ct hv)).erase i := mem_erase.2 ⟨fun d => u2 (d ▸ mk),
            mem_sdiff.2 ⟨u1, fun d => u2 (mem_inter.1 (h.good.pads.out _ _ d)).1⟩⟩
          obtain ⟨y, y1, y2⟩ := all k this
          exact ⟨(congrArg (k ∈ Book.sent · _) self).mpr (c.2 this), y, y1, (congrArg (·.getD 0) v : (v' a').getD 0 = l') ▸ y2⟩
        · exact h.of st fl (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
      · exact h.of st fl (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
    · rw [if_neg ‹_›]; exact h
  · exact h
include ap
theorem keeps_bind (j s) (p : G.Pre l A C m b (.bind j s)) : G.Kept l A C m b (.bind j s) := by
  have st := G.ask_step m b (.bind j s)
  unfold Kept at *; rw [ans_bind] at st ⊢
  cases e : (m.slot j s).bind (·.B) with
  | none => exact h
  | some B =>
    simp only [e, Option.elim] at st ⊢
    split_ifs at st ⊢
    · obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      refine h.of st ⟨?_, h.flags.2⟩ (bound := fun k B' u => ?_)
      · simp only [h.flags.1, Bool.false_or, decide_eq_false_iff_not]
        exact fun ⟨k, B', u, n, q⟩ => n (batch_inj ap (h.bound k B' u) (p y e1 B e2) q)
      by_cases c : k = j ∧ B' = B
      · exact .inr (c.2 ▸ p y e1 B e2)
      · by_cases c' : k = j
        · subst c'; exact .inl (by simpa [update_of_ne fun e => c ⟨rfl, e⟩] using u)
        · exact .inl (by simpa [update_of_ne c'] using u)
    · exact h
theorem keeps_coin (j s t) (p : G.Pre l A C m b (.coin j s t)) : G.Kept l A C m b (.coin j s t) := by
  have st := G.ask_step m b (.coin j s t)
  unfold Kept at *; rw [ans_coin] at st ⊢
  cases e : (handle none m.next : Option Handle) <;> simp only [e] at st ⊢
  · exact h
  split_ifs at st ⊢
  · refine h.of st ⟨?_, h.flags.2⟩ (tasks := fun t' u => (List.mem_cons.1 u).symm.imp id fun e => by rw [e]; exact p)
    simp only [h.flags.1, Bool.false_or, decide_eq_false_iff_not]
    exact fun ⟨t', u, n, q⟩ => n (task_inj ap (h.tasks t' u).1 p.1 q)
  · exact h
theorem keeps_settle (W a) : G.Kept l A C m b (.settle W a) := by
  have st := G.ask_step m b (.settle W a)
  unfold Kept at *; rw [ans_settle] at st ⊢
  split_ifs at st ⊢ with c
  swap; · exact h
  obtain ⟨c1, c2, ⟨k, c3⟩, c4, -⟩ := c
  have hx : G.HasInput l (.w W.toFixed a) := (h.view (c4 k c3)).1
  have out : Wide.Input.w W.toFixed a ∉ (m.book W.t.c).seen := fun q => by simpa [c2] using h.good.pads.fresh _ _ _ q
  have o : ((m.book W.t.c).touch (Wide.Input.name G.P) Wide.Input.set (.w W.toFixed a)).out (.w W.toFixed a) =
      (m.book W.t.c).marked ∩ W.t.signers := by
    rw [Book.touch_out, if_pos ⟨rfl, out⟩]; rfl
  obtain ⟨k1, k2, k3⟩ := h.books (m' := { m with book := m.booked W.t.c (·.all (Wide.Input.name G.P) Wide.Input.set (.w W.toFixed a)) }) rfl
    (by
      simp only [Book.all, touch_ok ap (h.flags.2.1 _) (h.seen _) hx, Bool.false_or, decide_eq_false_iff_not, Book.honest, o]
      rintro (q | q)
      · exact out q
      · have : k ∈ W.t.signers \ ((m.book W.t.c).marked ∩ W.t.signers) := by simpa using c3
        exact absurd (q ▸ this : k ∈ (∅ : Finset Party)) (notMem_empty k))
    (fun x u => ((Book.all_seen ..).1 u).symm.imp id fun e => by rw [e]; exact hx) (Book.all_marked ..)
  refine h.of st ⟨h.flags.1, k1, h.flags.2.2⟩ (count := .inr ⟨_, a, c2, rfl, ?_, rfl⟩) (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
    (mus := fun μ u => (List.mem_cons.1 u).symm.imp id fun e => ⟨W, a, _, by simp, e, c4⟩)
  dsimp only
  rw [Memory.booked_self]
  exact (inter_comm ..).trans_subset o.ge
theorem keeps_unseal (j B a) : G.Kept l A C m b (.unseal j B a) := by
  have st := G.ask_step m b (.unseal j B a)
  unfold Kept at *; rw [ans_unseal] at st ⊢
  split at st
  swap; · exact h
  rename_i u k c e
  dsimp only at st ⊢
  by_cases g : ¬ m.opened k ∧ (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some (B.t.c, j))
  swap; · rw [if_neg g]; exact h
  rw [if_pos g] at st ⊢
  obtain ⟨d1, d2, d3, d4, -⟩ := at'_data e
  have r : (m.opener k).getD (G.D.opW u.B.t.c u.j u.s (u.B.rid G.P) u.a) = G.D.opW B.t.c j u.s (B.rid G.P) a := by
    cases q : m.opener k
    · exact congrArg₂ (fun (p : Party × Attempt) (B : Fixed E L) => G.D.opW B.t.c p.1 u.s (Fixed.rid G.P B) p.2)
        (Prod.ext d1 d3 : (_, _) = (j, a)) d2
    · exact h.opener _ _ _ _ e _ q
  have bk : (if j ∈ (m.settled B a).getD ∅ then m.book else m.reads G.P j B a) = m.book := by
    split_ifs with q
    · rfl
    have mk : j ∈ (m.book B.t.c).marked := h.good.pads.falling _ (g.2.resolve_left q)
    have no (x) (u : x ∈ (m.book B.t.c).seen) (n : x.name G.P = (.w, ⟨B.rid G.P, a, 0⟩)) : j ∉ (m.book B.t.c).honest Wide.Input.set x := fun v => by
      obtain rfl := name_inj (y := .w B a) ap (h.seen _ x u) (h.bound j B (Option.isSome_of_mem d4)) n
      obtain ⟨H, z⟩ := Option.isSome_iff_exists.1 (h.good.pads.fresh _ _ _ u)
      exact (mem_sdiff.1 v).2 (h.gone B a H z (mem_sdiff.2 ⟨(mem_sdiff.1 v).1, by simpa [z] using q⟩))
    refine (congrArg (update m.book B.t.c) ?_).trans (update_eq_self ..)
    dsimp only
    generalize (B.t.signers.erase j).sort = K
    induction K with
    | nil => rfl
    | cons k K ih =>
      rw [List.foldl_cons, edge_ok (h.flags.2.1 _), ih]
      · rcases le_total j k with v | v; exacts [.inl (by rwa [min_eq_left v]), .inr (by rwa [max_eq_left v])]
      · intro x u n v v'
        rcases le_total j k with z | z
        exacts [absurd (by rwa [min_eq_left z] at v) (no x u n), absurd (by rwa [max_eq_left z] at v') (no x u n)]
  simp only [r, bk] at st ⊢
  have it := upd_opener (G := G) (.inr ⟨j, _, a, _, e, rfl, rfl⟩)
  have other {j' B' a' u'} (e' : m.at' j' B' a' = some u') (n : ¬ (j' = j ∧ B' = B ∧ a' = a)) : u'.2.1 ≠ k :=
    fun q => n (at'_inj h.good.slots h.good.chain e' e q)
  cases w : (m.tries j B a).asked with
  | none =>
    refine h.of st h.flags (opener := it) (frees := fun j' B' a' W t u' e' o => .inl ⟨t, upd_opened (other e' ?_) o⟩)
    rintro ⟨rfl, rfl, rfl⟩; simp [took, w] at t
  | some y =>
    have t : took m j B a = some y.1 := by rw [took, w]; rfl
    obtain rfl := (h.good.chain.asked w).1
    have at1 (d j' a') : ((b.gate.free (y.1.view G.P) j a (G.D.opW y.1.t.c j u.s (y.1.rid G.P) a)).freed d j' a') =
        if d = y.1.view G.P ∧ j' = j ∧ a' = a then some (G.D.opW y.1.t.c j u.s (y.1.rid G.P) a) else b.gate.freed d j' a' := by
      simp only [Gate.Record.free]
      by_cases h1 : d = y.1.view G.P <;> by_cases h2 : j' = j <;> by_cases h3 : a' = a <;> simp [h1, h2, h3]
    refine h.of (b' := { b with gate := b.gate.free (y.1.view G.P) j a (G.D.opW y.1.t.c j u.s (y.1.rid G.P) a) }) st
      ⟨h.flags.1, h.flags.2.1, ?_⟩ (opener := it) (free := ⟨fun d j' a' q => ?_, fun d j' a' o q => ?_⟩)
      (frees := fun j' B' a' W t' u' e' o => ?_)
    · simp only [Gate.Record.free, h.flags.2.2, Bool.false_or, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      refine Option.eq_none_iff_forall_ne_some.2 fun o q => ?_
      obtain ⟨W, q1, q2, u', q3, q4, -⟩ := h.free _ j a o q
      obtain rfl := view_inj ap (h.view q2) (h.view t) q1
      obtain rfl : u' = (u, k, c) := Option.some.inj (q3.symm.trans e)
      exact g.1 q4
    · rw [at1]; split_ifs; exacts [rfl, q]
    · rw [at1] at q; split_ifs at q with z
      · obtain ⟨rfl, rfl, rfl⟩ := z; cases q
        exact .inr ⟨y.1, rfl, t, _, e, update_self .., rfl⟩
      · exact .inl q
    · by_cases z : j' = j ∧ B' = y.1.toFixed ∧ a' = a
      · obtain ⟨rfl, rfl, rfl⟩ := z
        obtain rfl : y.1 = W := Option.some.inj (t.symm.trans t')
        exact .inr (by rw [at1, if_pos ⟨rfl, rfl, rfl⟩]; rfl)
      · exact .inl ⟨t', upd_opened (other e' z) o⟩
theorem keeps_emit (j W) (pre : G.Pre l A C m b (.emit j W)) : G.Kept l A C m b (.emit j W) := by
  obtain ⟨p, tks⟩ := pre
  by_cases c : ∃ s, m.bound j W.toFixed = some s ∧ m.Free W.t.c j ∧ W.I.Nonempty ∧
      ∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent
  swap
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, ‹_›, f⟩]; rfl
    · rfl
  obtain ⟨s, e, g⟩ := c
  have st := G.ask_step m b (.emit j W)
  unfold Kept at *; rw [ans_emit _ _ _ _ _ e g] at st ⊢
  change Step G.P m (m.many j W.toFixed W.I fun y => { y with sent := true }) at st
  have same (k B a) : ((m.many j W.toFixed W.I fun y => { y with sent := true }).tries k B a).asked = (m.tries k B a).asked := by
    rw [Memory.many_tries]; split_ifs <;> rfl
  have tk (k B a) : took (m.many j W.toFixed W.I fun y => { y with sent := true }) k B a = took m k B a := congrArg _ (same k B a)
  have tidy : Tidy (m.many j W.toFixed W.I fun y => { y with sent := true }) :=
    ⟨fun V n ⟨k, a, q⟩ c => p.1 V n ⟨k, a, tk .. ▸ q⟩ fun k q a u => tk .. ▸ c k q a u,
      fun B a H q k v n u z => p.2 B a H q k v n u ((Wide.at'_many (by exact fun _ => rfl)).symm.trans z)⟩
  have now : Sent (m.many j W.toFixed W.I fun y => { y with sent := true }) j W :=
    ⟨g.2.1, fun a u => ⟨(tk ..).trans (g.2.2 a u).1, by rw [Memory.many_tries, if_pos ⟨rfl, rfl, u⟩]⟩⟩
  have new : (W.view G.P, j) ∉ b.gate.sent := fun q => by
    obtain ⟨W', q, ⟨a, q1⟩, q2⟩ := h.sent _ q
    obtain ⟨a', u⟩ := g.2.1
    obtain rfl := view_inj ap (h.view (q2 a q1).1) (h.view (g.2.2 a' u).1) q
    exact (g.2.2 a q1).2 (q2 a q1).2
  have pl {b'} := h.plain (b' := b') st same rfl
  have sent : b.gate.sent ⊆ (W.view G.P, j) :: b.gate.sent ∧ ∀ z ∈ (W.view G.P, j) :: b.gate.sent, z ∈ b.gate.sent ∨
      ∃ V : Content E L, V.view G.P = z.1 ∧ Sent (m.many j W.toFixed W.I fun y => { y with sent := true }) z.2 V :=
    ⟨List.subset_cons_self .., fun z u => (List.mem_cons.1 u).symm.imp id fun q => by rw [q]; exact ⟨W, rfl, now⟩⟩
  show G.Low l A C (m.many j W.toFixed W.I fun y => { y with sent := true }) { b with gate := Gate.Record.send .. }
  unfold Gate.Record.send; dsimp only
  split_ifs with q <;> refine Low.shows ap (by exact g.1.1) tidy _ ?_ List.mem_cons_self fun k u => (tks k ((mem_sort _).1 u)).2
  · refine h.of st ⟨h.flags.1, h.flags.2.1, by simp [h.flags.2.2, new]⟩ (asked := (pl (b' := b)).1) (frees := pl.2) (sent := sent)
      (star := fun d i y u => ?_)
    by_cases z : d = W.view G.P ∧ i = j
    · obtain ⟨rfl, rfl⟩ := z
      simp only [update_self, Option.mem_def, Option.some.injEq] at u
      subst u
      exact .inr ⟨⟨W, s, e, rfl, now, Prod.ext rfl (funext fun a => by by_cases z : a ∈ W.I <;> simp only [z, if_true, if_false])⟩,
        fun k v => (tks k v).1⟩
    · by_cases z' : d = W.view G.P
      · subst z'; exact .inl (by simpa [update_of_ne fun e => z ⟨rfl, e⟩] using u)
      · exact .inl (by simpa [update_of_ne z'] using u)
  · refine h.of st ⟨h.flags.1, h.flags.2.1, ?_⟩ (asked := (pl (b' := b)).1) (frees := pl.2) (sent := sent)
    simp only [h.flags.2.2, new, decide_false, Bool.false_or, decide_eq_false_iff_not]
    rintro ⟨a, u, n⟩
    refine n ((h.all_freed ap g.1.1 p e (fun a u => (g.2.2 a u).1) (fun k v => h.read _ ?_) a u).trans (by rw [if_pos u]))
    exact by_contra fun n => q ⟨k, v, n⟩
omit ap in
theorem Low.signer {j B a y} (e : m.live j B a = some y) : j ∈ y.W.t.signers := by
  obtain ⟨-, -, -, d, q, -⟩ := h.good.chain.live e
  exact (congrArg (·.t.signers) d).symm ▸ (h.good.slots.signer q).1
theorem keeps_tell (j B a) (p : G.Pre l A C m b (.tell j B a)) : G.Kept l A C m b (.tell j B a) := by
  by_cases c : ∃ y, m.live j B a = some y ∧ m.Free B.t.c j ∧ ¬ (m.tries j B a).told
  · obtain ⟨y, e, g⟩ := c
    have st := G.ask_step m b (.tell j B a)
    obtain ⟨d0, -, d1, d2, -⟩ := h.good.chain.live e
    unfold Kept at *; rw [ans_tell _ _ _ _ _ _ e g (d0 ▸ h.signer e) (G.D.pads_self b _ _ _ _ _)] at st ⊢
    have := (h.calm g.1.1 B.t.c).send ap (p y e) (h.signer e) g.1.2 fun q => g.2 (by
      have := h.good.pads.sent _ _ _ q
      rw [Memory.Sent, if_neg nofun] at this
      exact d1 ▸ d2 ▸ this.2 rfl)
    obtain ⟨k1, k2, k3⟩ := h.books (m' := { m with book := m.booked B.t.c (·.send (Wide.Input.name G.P) Wide.Input.set (y.onValue G.P) j) })
      rfl this.bad (fun x u => .inr (this.seen x u)) (Book.send_marked ..)
    have pl := h.plain (b' := b) st (put_asked rfl) rfl
    exact h.of st ⟨h.flags.1, k1, h.flags.2.2⟩ (asked := pl.1) (frees := pl.2) (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, ‹_›, f⟩]; rfl
    · rfl
theorem keeps_close (j B a v') (p : G.Pre l A C m b (.close j B a v')) : G.Kept l A C m b (.close j B a v') := by
  by_cases c : ∃ y l', m.live j B a = some y ∧ v' a = some l' ∧ m.Free B.t.c j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
  swap
  · refine h.idle ?_
    simp only [ask, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, _, ‹_›, ‹_›, f⟩]; rfl
    · rfl
  obtain ⟨y, l', e, v, g⟩ := c
  have st := G.ask_step m b (.close j B a v')
  obtain ⟨d0, -, d1, d2, -⟩ := h.good.chain.live e
  unfold Kept at *; rw [ans_close _ _ _ _ _ _ _ e v g (d0 ▸ h.signer e) (G.D.pads_self b _ _ _ _ _) (G.D.pads_self b _ _ _ _ _)] at st ⊢
  have new {x : Wide.Input E L} (bt : x.batch = y.W.toFixed) (a' : x.attempt = y.a) (k : x.masked = .lock ∨ x.masked = .response) :
      j ∉ (m.book B.t.c).sent x := fun q => by
    have := h.good.pads.sent _ _ _ q
    rw [Memory.Sent, if_neg (by rcases k with k | k <;> rw [k] <;> nofun), bt, a', d1, d2] at this
    rcases k with k | k <;> simp [k, Memory.input, g.2.2] at this
  have c1 := (h.calm g.1.1 B.t.c).send ap (p y e l' v).2 (h.signer e) g.1.2 (new rfl rfl (.inr rfl))
  have c2 := c1.send ap (p y e l' v).1 (h.signer e) (by simpa using g.1.2) (by
    rw [Book.send_sent, if_neg nofun]; exact new rfl rfl (.inl rfl))
  obtain ⟨k1, k2, k3⟩ := h.books (m' := { m with book := update m.book B.t.c (((m.book B.t.c).send (Wide.Input.name G.P) Wide.Input.set
      (y.onResponse G.P v') j).send (Wide.Input.name G.P) Wide.Input.set (y.onLock G.P v' l') j) }) rfl c2.bad
    (fun x u => .inr (c2.seen x u)) ((Book.send_marked ..).trans (Book.send_marked ..))
  have fl := And.intro h.flags.1 (And.intro k1 h.flags.2.2)
  have same := put_asked (m := m) (j := j) (B := B) (a := a) (y := { m.tries j B a with closed := some (v', l') }) rfl
  dsimp only at st ⊢
  split_ifs at st ⊢ with q
  · rcases note_cases (G := G) _ B a _ y.W.μ l' with z | ⟨all, z⟩ <;> rw [z] at st ⊢
    · have pl := h.plain (b' := b) st same rfl
      exact h.of st fl (asked := pl.1) (frees := pl.2) (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
    have pl := h.plain (b' := b) st same rfl
    have out := (h.good.step st).pads.out B.t.c (y.onLock G.P v' l')
    subst d2
    refine h.of st fl (asked := pl.1) (frees := pl.2) (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
      (freed := fun μ u => (List.mem_cons.1 u).symm.imp id fun z => ⟨y.W, y.o, v', y.a, E.valueAt y.j G.P.T y.b y.a.position y.pick.2,
        fun k => (y.products G.P l' k).2, l', z, ?_, d1 ▸ v, fun k u => ?_⟩)
    · simp only [update_self]; exact (Book.send_seen ..).2 (.inl rfl)
    simp only [update_self] at u out ⊢
    obtain ⟨u1, u2⟩ := mem_sdiff.1 u
    have hon := mem_sdiff.2 ⟨u1, fun d => u2 (mem_inter.1 (out d)).1⟩
    refine ⟨?_, by rw [d1]; exact all k hon⟩
    by_cases z : k = j
    · exact z ▸ (Book.send_sent ..).symm ▸ (if_pos rfl).symm ▸ mem_insert_self ..
    · exact q (mem_erase.2 ⟨z, hon⟩)
  · have pl := h.plain (b' := b) st same rfl
    exact h.of st fl (asked := pl.1) (frees := pl.2) (seen := k2) (fallen := .inl ⟨rfl, k3⟩)
omit ap in
/-- The coins of a corrupted party are those of the table. -/
theorem Low.coins {c i} (f : m.falling = none) (mk : i ∈ (m.book c).marked) (z u x) :
    G.ask m b (.read c (.coins i z u x)) = (G.D.rd ⟨c, i, z, u, x⟩, m, b) := by
  have bare : m.Bare (c, i) := h.good.seals.bare (c, i) mk (f ▸ nofun)
  have flag : { m with bad := m.bad || decide ¬ (m.falling = none ∧ i ∈ (m.book c).marked) } = m := by
    rw [decide_eq_false (not_not.2 ⟨f, mk⟩), Bool.or_false]
  simp only [ask, Wide.Code.serve, Wide.Code.shown, eval_map, flag]
  refine Prod.ext ?_ rfl
  cases u <;> try rfl
  all_goals
    dsimp only
    cases e : m.owner G.P ⟨c, i, z, _, x⟩ with
    | none => rfl
    | some q =>
      simp only [Memory.owner, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.filter_eq_some_iff,
        decide_eq_true_eq] at e
      first
        | obtain ⟨y, ⟨e1, rfl⟩, rfl, e2⟩ := e
          obtain ⟨o, v⟩ := Option.isSome_iff_exists.1 (h.good.seals.opened q (bare.1 z y e1 rfl q e2))
          show (m.opener q).getD 0 = _
          rw [v]; exact h.coin i z y e1 q e2 o v
        | obtain ⟨y, ⟨e0, rfl⟩, B, e3, u, e1, ⟨rfl, e2⟩, rfl⟩ := e
          have home : B.t.c = y.t.c := congrArg (·.c) (h.good.slots.toss e0 e3).1
          obtain ⟨o, v⟩ := Option.isSome_iff_exists.1 (h.good.seals.opened _ (bare.2 B _ u e1 home))
          show (m.opener u.2.1).getD 0 = _
          rw [v, e2, ← home]; exact h.opener i B _ u e1 o v
omit ap in
theorem Low.reads {c x} (p : G.Pre l A C m b (.read c x)) : G.ask m b (.read c x) = (G.D.below b c x, m,
    match x with | .gate i j d t => { b with gate := b.gate.show ((i, j), d, t) } | _ => b) := by
  rcases x with ⟨i, j, k, x⟩ | ⟨i, j, d, t⟩ | ⟨i, z, u, x⟩
  · simp only [ask, Wide.Code.serve, Wide.Code.shown, eval_map, h.edge p.1 p.2, flat, Data.below, Data.edge, Wide.Given.read]
    cases b.pads (c, (k, x), i, j) <;> rfl
  · simp only [ask, Wide.Code.serve, Wide.Code.shown, eval_map, flat, gate, Gate.realHost, Data.below, Data.value]
    cases b.values ((i, j), d, t) <;> rfl
  · exact h.coins p.1 p.2 z u x
theorem keeps_read (c x) (p : G.Pre l A C m b (.read c x)) : G.Kept l A C m b (.read c x) := by
  unfold Kept; rw [h.reads p]
  cases x with
  | gate i j d t =>
    obtain ⟨f, td, cl, W, a1, a2, a3⟩ := p
    exact h.show ap f td (.inl ⟨W, a1, a2, a3.imp (⟨·, f ▸ nofun⟩) (⟨·, f ▸ nofun⟩)⟩) (.inl cl)
  | _ => exact h
omit ap in
theorem Low.give_pad {c i j k x v} (p : G.Pre l A C m b (.give c (.pad i j k x) v)) : G.ask m b (.give c (.pad i j k x) v) =
    ((), m, { b with pads := update b.pads (c, (k, x), i, j) (some (After.whole k v)) }) := by
  simp only [ask, Wide.Code.serve, Wide.Code.given, eval_map, h.edge p.1 p.2.1, decide_eq_false (not_or.2 p.2.2), Bool.or_false]
  rfl
omit h ap in
theorem ans_enter (c i j d t v) : G.ask m b (.give c (.gate i j d t) v) = ((), m, { b with
    values := update b.values ((i, j), d, t) (some v), gate := { b.gate with
      read := update b.gate.read ((i, j), d, t) true, bad := b.gate.bad || b.gate.read ((i, j), d, t) || (b.gate.star d t).isSome } }) := rfl
theorem keeps_give (c x v) (p : G.Pre l A C m b (.give c x v)) : G.Kept l A C m b (.give c x v) := by
  unfold Kept
  rcases x with ⟨i, j, k, x⟩ | ⟨i, j, d, t⟩ | ⟨i, z, u, x⟩
  · rw [h.give_pad p]; exact { h with }
  swap; · exact h
  obtain ⟨f, n, W, j', k, a, rfl, e, q, ne, u, own, unsent⟩ := p
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 own
  obtain ⟨-, inI, -, ⟨z, at1, -⟩, -⟩ := h.good.chain.asked e'
  have signer := (h.good.slots.signer (at'_data at1).2.2.2.1).1
  have known : G.Known l m b ((i, j), y.1.view G.P, t) := .inl ⟨y.1, h.view own, rfl, by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rcases le_total j' k with r | r
    exacts [.inr ⟨by rw [max_eq_right r]; exact (mem_inter.1 u).2, f ▸ nofun⟩, .inl ⟨by rw [min_eq_right r]; exact (mem_inter.1 u).2, f ▸ nofun⟩]⟩
  rw [ans_enter]
  refine h.of .same ⟨h.flags.1, h.flags.2.1, ?_⟩ (read := fun g w => ?_) (values := ⟨fun g w => ?_, fun g w => ?_⟩)
  · have r : b.gate.read ((i, j), y.1.view G.P, t) = false := Bool.eq_false_iff.2 fun r => n (h.taken _ r)
    simp only [h.flags.2.2, r, Bool.false_or, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    refine Option.eq_none_iff_forall_ne_some.2 fun s w => ?_
    obtain ⟨W', _, -, a1, ⟨⟨a', a2⟩, a3⟩, rfl⟩ := h.star _ _ s w
    obtain rfl := view_inj ap (h.view (a3 a' a2).1) (h.view own) a1
    rcases List.mem_pair.1 q with (rfl : t = j') | (rfl : t = k)
    · exact unsent (a3 a inI).2
    · refine n ?_
      have := h.ahead _ _ _ w j' (mem_erase.2 ⟨ne, signer⟩)
      rwa [Gate.edgeOf, min_comm, max_comm, ← (show (i, j) = _ from e)] at this
  · by_cases r : g = ((i, j), y.1.view G.P, t)
    · subst r; exact .inr ⟨known, .inr (by simp)⟩
    · exact .inl (by simpa [update_of_ne r] using w)
  · by_cases r : g = ((i, j), y.1.view G.P, t)
    · subst r; simp
    · simpa [update_of_ne r] using w
  · by_cases r : g = ((i, j), y.1.view G.P, t)
    · subst r; exact .inr ⟨y.1, j', k, a, rfl, e, (mem_inter.1 u).2, own⟩
    · exact .inl (by simpa [update_of_ne r] using w)
end World
theorem keeps : Keeps := fun _ _ _ G _ _ _ m b x ap h p => by
  cases x
  exacts [h.idle (congrArg Prod.snd (G.ans_ora m b _)), World.keeps_read h ap _ _ p, World.keeps_give h ap _ _ _ p,
    World.keeps_coin h ap _ _ _ p, World.keeps_reveal h .., World.keeps_toss h .., World.keeps_bind h ap _ _ p,
    World.keeps_fix h .., World.keeps_ask h _ _ _ _ _ p, World.keeps_settle h ap .., World.keeps_bare h .., World.keeps_unseal h ap ..,
    World.keeps_emit h ap _ _ p, World.keeps_steer h .., World.keeps_tell h ap _ _ _ p, World.keeps_close h ap _ _ _ _ p,
    World.keeps_mark h _, World.keeps_sync h .., World.keeps_finish h]
theorem reads : Reads := fun _ _ _ _ _ _ _ _ b _ x _ h => ⟨fun p => by rw [h.reads p]; cases x <;> exact ⟨_, rfl⟩, fun v p => by
  cases x
  exacts [congrArg (·.2.1) (h.give_pad p), rfl, rfl]⟩
theorem stays : Stays := fun E L _ G m b x give mark => by
  have fetch (o : Option Opener) (k u) : (eval G.D.ground (o.elim ((flat G.P G.κ).unseal k u b) fun r => pure (r, b))).2 = b := by
    cases o <;> rfl
  have sends (y) : ∃ γ, (eval G.D.ground (gate y b)).2 = { b with gate := γ } := ⟨_, congrArg Prod.snd (eval_map ..)⟩
  cases x with
  | ora z => exact ⟨_, congrArg (·.2.2) (G.ans_ora m b z)⟩
  | give c y v => exact (give c y v rfl).elim
  | mark i => exact (mark i rfl).elim
  | read c y =>
    cases y <;> simp only [World.ask, Wide.Code.serve, Wide.Code.shown, eval_map]
    exacts [⟨_, congrArg Prod.snd (eval_map ..)⟩, sends _, ⟨_, rfl⟩]
  | «unseal» j B a =>
    rw [World.ans_unseal]; split
    · dsimp only; split_ifs <;> first | exact ⟨_, rfl⟩ | (cases (m.tries j B a).asked <;> exact ⟨_, rfl⟩)
    · exact ⟨_, rfl⟩
  | emit j W =>
    simp only [World.ask, Wide.Code.serve]; split
    · split_ifs with g
      · simp only [eval_map, flat, eval_bind]; exact sends _
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | coin => rw [World.ans_coin]; split <;> (try split_ifs) <;> exact ⟨_, rfl⟩
  | reveal => rw [World.ans_reveal]; repeat' first | exact ⟨_, rfl⟩ | split
  | bare => rw [World.ans_bare]; split <;> (try split_ifs) <;> exact ⟨_, rfl⟩
  | settle => rw [World.ans_settle]; exact ⟨_, rfl⟩
  | sync => rw [World.ans_sync]; split <;> (try dsimp only) <;> (try split) <;> exact ⟨_, rfl⟩
  | bind | finish => exact ⟨_, rfl⟩
  | fix | tell | close | toss | ask | steer =>
    simp only [World.ask, Wide.Code.serve]
    try split
    all_goals
      simp only [eval_ite, eval_bind, eval_map, eval_pure, eval_tests, apply_ite Prod.snd, fetch, ite_self]
      try simp only [flat, eval_bind, eval_map, eval_pure, ite_self]
      exact ⟨_, rfl⟩
end Graupel.Reshare.Moves.Mirror
