import Rime.Mldsa87.Proof.Stamped.InvEval
import Rime.Mldsa87.Proof.Stamped.InvMove
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {α β : Type} (g : Table ρ W) (act named : Bool)
attribute [local irreducible] accept narrow low bare outer shareOf
def Told (T : Low ρ W → Prop) (K K' : Kept ρ W) : Prop := ∃ l t, K' = { K with log := l ++ K.log, sent := t } ∧
  ∀ x ∈ l, x.2 = valueAt g act named K.book x.1 ∧ T x.1
def Mild : Low ρ W → Prop | .f _ | .s (.session ..) => False | _ => True
def Heard (k : PK) (e : Content ρ) (z : Low ρ W) : Prop := Mild z ∨ z = .s (.session e.D e.mu) ∨
  ∃ y, z = .f y ∧ (y = k.encode ∨ y.length = 64 ∨ (∃ tr : Dig, y = tr.bytes ++ e.msg) ∨ ∃ w, y = e.mu.bytes ++ w)
variable {g act named} {T T' : Low ρ W → Prop} {K K' K'' : Kept ρ W}
theorem Told.refl (K : Kept ρ W) : Told g act named T K K := ⟨[], K.sent, rfl, by simp⟩
theorem Told.trans (h : Told g act named T K K') (h' : Told g act named T K' K'') : Told g act named T K K'' := by
  obtain ⟨l, t, rfl, a⟩ := h; obtain ⟨l', t', rfl, a'⟩ := h'
  exact ⟨l' ++ l, t', by simp, fun e he => (List.mem_append.1 he).elim (a' e) (a e)⟩
theorem Told.mono (h : Told g act named T K K') (i : ∀ z, T z → T' z) : Told g act named T' K K' :=
  let ⟨l, t, e, a⟩ := h; ⟨l, t, e, fun x hx => ⟨(a x hx).1, i _ (a x hx).2⟩⟩
theorem Told.lasts (h : Told g act named T K K') : Lasts K K' := let ⟨l, t, e, _⟩ := h; ⟨l, t, e⟩
theorem Told.new (h : Told g act named T K K') {x} (m : x ∈ K'.log) : x ∈ K.log ∨ x.2 = valueAt g act named K.book x.1 ∧ T x.1 := by
  obtain ⟨l, t, rfl, a⟩ := h; exact (List.mem_append.1 m).symm.imp_right (a x)
theorem told_looked {x : Pt ρ W} (h : T (.s x)) (K : Kept ρ W) : Told g act named T K (looked g act named x K) := by
  unfold looked; split_ifs
  exacts [⟨[_], _, rfl, by simpa using h⟩, .refl K]
theorem told_heard {p : P α} (K : Kept ρ W) (h : ∀ y ∈ asked (hashAt g act named K.book) p, T (.f y)) :
    Told g act named T K (heard g act named p K) :=
  ⟨_, _, rfl, fun e he => by obtain ⟨y, m, rfl⟩ := List.mem_map.1 he; exact ⟨rfl, h y m⟩⟩
theorem asked_each {Z : Type} {V : Z → Type} {t : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {y}
    (h : y ∈ asked t (each n f)) : ∃ j, y ∈ asked t (f j) := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [each, asked_bind, asked_pure, List.nil_append, List.mem_append] at h
    exact h.elim (fun h => let ⟨j, m⟩ := ih h; ⟨j.succ, m⟩) fun h => ⟨0, h⟩
theorem asked_picks {f : Bytes → Out} {A total mu d y z} (h : z ∈ asked f (picks (ρ := ρ) call A total mu d y)) :
    z.length = 64 ∨ ∃ w, z = mu.bytes ++ w := by
  obtain ⟨j, m⟩ := asked_each h
  simp only [pick, asked_bind, asked_map, asked_call, asked_pure, eval_map, eval_call, List.nil_append, List.mem_append,
    List.mem_singleton] at m
  rcases m with rfl | rfl
  exacts [.inl (length_take _), .inr ⟨_, rfl⟩]
theorem mem_bind {p : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α} {f : α → KS ρ W (Low.Ans (ρ := ρ) (W := W)) β} {r}
    (h : r ∈ (fixed g ((p >>= f) K)).support) : ∃ y ∈ (fixed g (p K)).support, r ∈ (fixed g (f y.1 y.2)).support := by
  rwa [fixed_kbind, PMF.mem_support_bind_iff] at h
theorem mem_one {γ : Type} {p : PMF γ} {a r : γ} (e : p = .pure a) (h : r ∈ p.support) : r = a := (PMF.mem_support_pure_iff _ _).1 (e ▸ h)
theorem mem_pure {a : α} {r} (h : r ∈ (fixed g ((pure a : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α) K)).support) : r = (a, K) :=
  mem_one rfl h
theorem mem_up {p : L ρ W α} {r} (h : r ∈ (fixed g (up p K)).support) : r.2 = K ∧ r.1 ∈ (fixed g p).support := by
  rw [up, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨a, ha, rfl⟩ := h; exact ⟨rfl, ha⟩
theorem mem_ite {c : Prop} [Decidable c] {p q : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α} {r}
    (h : r ∈ (fixed g ((if c then p else q) K)).support) : c ∧ r ∈ (fixed g (p K)).support ∨ ¬ c ∧ r ∈ (fixed g (q K)).support := by
  split_ifs at h with e; exacts [.inl ⟨e, h⟩, .inr ⟨e, h⟩]
variable {μ : Masking ρ W}
theorem told_offer {r} (h : r ∈ (fixed g (offer (phase μ act named) K)).support) : Told g act named Mild K r.2 := by
  replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
  rw [mem_one (fixed_look ..) h, (mem_up hy).1]; exact told_looked (x := .handle y.1) trivial K
theorem told_each {n : ℕ} {f : Fin n → KS ρ W (Low.Ans (ρ := ρ) (W := W)) α}
    (h : ∀ j K, ∀ r ∈ (fixed g (f j K)).support, Told g act named T K r.2) :
    ∀ K, ∀ r ∈ (fixed g (each n f K)).support, Told g act named T K r.2 := by
  induction n with
  | zero => intro K r hr; rw [mem_pure hr]; exact .refl K
  | succ n ih =>
    intro K r hr
    replace hr := mem_bind hr; obtain ⟨y, hy, hr⟩ := hr
    replace hr := mem_bind hr; obtain ⟨z, hz, hr⟩ := hr
    rw [mem_pure hr]; exact (h 0 K y hy).trans (ih (fun j => h j.succ) _ z hz)
theorem told_share (hμ : Keeps μ) {i E k a ct X u j d c r}
    (h : r ∈ (fixed g (share (phase μ act named) i E k a ct X u j d c K)).support) : Told g act named Mild K r.2 := by
  replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
    rw [map_eq_pure_bind] at h
    replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
    have e := Lv.fixed (hμ _ _ _ _ _ _) z hz
    rw [mem_pure h]
    refine (show Told g act named Mild K y.2 by rw [mem_one (fixed_look ..) hy]; exact told_looked (x := .mask X j) trivial K).trans ?_
    exact ⟨[], z.2.sent, e, by simp⟩
  · rw [mem_pure h]; exact .refl K
def picked (g : Table ρ W) (act named : Bool) (A : Mat) (b : Book ρ W) (total : Wh ρ) (D mu : Dig) (d : Fin ρ.K → Digits ρ) :
    Fin ρ.K → Option Pick := picksAt (hashAt g act named b) A total mu d fun j => readAt g act b (.offset D mu j)
theorem told_answers (hμ : Keeps μ) {G : Group (Gs ρ W)} {i E k a total d r} {e : Content ρ}
    (h : r ∈ (fixed g (answers (phase μ act named) G i E k a total e.D e.mu e.ct d K)).support) :
    r.1.1 = picked g act named G.A K.book total e.D e.mu d ∧ Told g act named (Heard G.pk e) K r.2 := by
  replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
  obtain rfl := mem_one (fixed_offsets ..) hy
  replace h := mem_bind h; obtain ⟨p, hp, h⟩ := h
  replace hp := mem_one (fixed_onF g act named μ (noDraw_picks noDraw_call ..) K) hp
  have t : Told g act named (Heard G.pk e) K p.2 := by
    rw [hp]; refine told_heard K fun y m => .inr (.inr ⟨y, rfl, ?_⟩)
    exact (asked_picks m).elim (fun q => .inr (.inl q)) fun q => .inr (.inr (.inr q))
  replace h := mem_bind h; obtain ⟨X, hX, h⟩ := h
  replace h := mem_bind h; obtain ⟨c, hc, h⟩ := h
  replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
  rw [mem_pure h]
  refine ⟨(congrArg Prod.fst hp).trans (eval_picks ..), t.trans (Told.mono (T := Mild) ?_ fun _ => .inl)⟩
  refine Told.trans (K' := c.2) ?_ (told_each (fun j K r hr => ?_) _ z hz)
  · rw [(mem_up hc).1, mem_one (fixed_look ..) hX]; exact told_looked (x := .challenges e.ct (cts p.1)) trivial _
  · revert hr
    cases p.1 j with
    | none => intro hr; rw [mem_pure hr]; exact .refl K
    | some x => exact told_share hμ
variable (g act named) in
inductive Deed (G : Group (Gs ρ W)) (i : Fin ρ.n) (l : Link ρ W) (K : Kept ρ W) : List (Note (Gs ρ W)) → Kept ρ W → Prop
  | mild notes K' : Told g act named Mild K K' → (∀ ct pts, .answer ct pts ∉ notes) → Deed G i l K notes K'
  | commit n K' : Told g act named Mild (K.made i n (g (.tok n))) K' → Deed G i l K [.offer, .commit] K'
  | bind a c (b : Tok ρ W) : l.other = some (a, none) → c.cms i = a.cm → b.n = a.n → b.S = a.S → b.cm = a.cm →
      Deed G i l K [] ((if K.book.Opens i a then K.planned G (planAt g act named G i a c K.book) else K).shows G.gid i b c)
  | sign a c sd (e : Content ρ) K₁ K' notes : l.other = some (a, some c) → Told g act named (Heard G.pk e) K K₁ →
      (∀ j, padsAt g act G.gid a.S c sd K.book j = (c.cms j, e.pads j)) →
      (∀ j ∈ a.S.1, K.book.cells ((G.gid, j), sd j) = none → (Low.s (.commit G.gid j (sd j)), c.cms j) ∈ K₁.log) →
      (K.book.stamps (stampOf G a c e) = some e.D ∨ K.book.stamps (stampOf G a c e) = none ∧ (Low.s (stampOf G a c e), e.D) ∈ K₁.log) →
      (∃ tr : Dig, (Low.f G.pk.encode, tr) ∈ K₁.log ∧ (Low.f (tr.bytes ++ e.msg), e.mu) ∈ K₁.log) →
      Told g act named (Heard G.pk e) { K₁ with signed := (i, a, c, e) :: K₁.signed } K' →
      (notes = [] ∨ ∃ z, notes = [.bind a.S e.ct e.msg,
        .answer e.ct (given (picked g act named G.A K.book c.total e.D e.mu (digitsOf g act K.book e)) z)]) → Deed G i l K notes K'
variable {G : Group (Gs ρ W)} {i : Fin ρ.n} {l : Link ρ W}
theorem step_deed (hμ : Keeps μ) (E k room n) (x : Req ρ W) :
    ∀ r ∈ (fixed g (step (phase μ act named) G i E k room n x l K)).support, Deed g act named G i l K r.1.2.2 r.2 := by
  intro r h
  have idle {a b} (h : r ∈ (fixed g ((pure (a, b, []) : KS ρ W (Low.Ans (ρ := ρ) (W := W)) _) K)).support) :
      Deed g act named G i l K r.1.2.2 r.2 := by rw [mem_pure h]; exact .mild _ _ (.refl K) (by simp)
  cases x with
  | offer =>
    replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h; rw [mem_pure h]; exact .mild _ _ (told_offer hy) (by simp)
    · exact idle h
  | commit u salt S =>
    simp only [step] at h; split_ifs at h with c
    · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
      rcases y with ⟨_ | b, K₀⟩ <;> obtain rfl : K₀ = K := (mem_up hy).1
      · rw [mem_pure h]; exact .mild _ _ (.refl _) (by simp)
      · replace h := mem_bind h; obtain ⟨v, hv, h⟩ := h
        obtain rfl := mem_one (a := ((0, g (.tok ⟨n, c.1⟩), 0), K₀)) rfl hv
        replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
        obtain rfl := mem_one (a := (PUnit.unit, K₀.made i ⟨n, c.1⟩ (g (.tok ⟨n, c.1⟩)))) rfl hz
        replace h := mem_bind h; obtain ⟨w, hw, h⟩ := h
        rw [mem_pure h]; exact .commit _ _ (told_offer hw)
    · exact idle h
  | bind u cms total =>
    rcases e : l.other with _ | ⟨a, _ | c⟩ <;> simp only [step, e] at h
    · exact idle h
    · replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · replace h := mem_ite h; rcases h with ⟨c₂, h⟩ | ⟨-, h⟩
        · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
          obtain rfl := mem_one (fixed_plan ..) hy
          replace h := mem_bind h; obtain ⟨_, hk, h⟩ := h
          obtain rfl := mem_one rfl hk
          replace h := mem_bind h; obtain ⟨⟨v, K₁⟩, hv, h⟩ := h
          obtain rfl := (mem_up hv).1
          replace h := mem_bind h; obtain ⟨_, hk, h⟩ := h
          obtain rfl := mem_one rfl hk
          rw [mem_pure h]; exact .bind a ⟨cms, total⟩ { a with sd := v.1, pad := v.2 } e c₂ rfl rfl rfl
        · exact idle h
      · exact idle h
    · exact idle h
  | sign u sd ctr ctx M =>
    rcases e : l.other with _ | ⟨a, _ | c⟩ <;> simp only [step, e] at h
    · exact idle h
    · exact idle h
    replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
    swap; · exact idle h
    replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
    obtain ⟨l₁, m₁, ev⟩ := fixed_pads g act named μ G.gid a.S c sd K
    obtain rfl := mem_one ev hy
    have t₁ : Told g act named Mild K { K with log := l₁ ++ K.log } := ⟨l₁, _, rfl, fun x hx => by
      obtain ⟨j, -, -, rfl⟩ := (m₁ x).1 hx
      exact ⟨by simp [valueAt, readAt_cm, mark, Book.empty], trivial⟩⟩
    replace h := mem_ite h; rcases h with ⟨c₂, h⟩ | ⟨-, h⟩
    swap; · rw [mem_pure h]; exact .mild _ _ t₁ (by simp)
    replace h := mem_bind h; obtain ⟨D, hD, h⟩ := h
    replace h := mem_bind h; obtain ⟨mu, hm, h⟩ := h
    replace h := mem_bind h; obtain ⟨ct, hc, h⟩ := h
    let e' : Content ρ := ⟨fun j => (padsAt g act G.gid a.S c sd K.book j).2, D.1, format (D.1.bytes ++ ctr.bytes ++ ctx) M, mu.1, ct.1⟩
    replace hD := mem_one (fixed_look g act named μ (stampOf G a c e') _) hD
    replace hm := mem_one (fixed_onF g act named μ (noDraw_muOf noDraw_call _ _) _) hm
    replace hc := mem_one (fixed_look g act named μ (.session D.1 mu.1) _) hc
    have t₂ : Told g act named Mild { K with log := l₁ ++ K.log } D.2 := by rw [hD]; exact told_looked trivial _
    have b₂ : D.2.book = K.book := t₂.lasts.fields.1
    have as : asked (hashAt g act named D.2.book) (muOf call G.pk e'.msg) =
        [(B.take 64 (hashAt g act named D.2.book G.pk.encode)).bytes ++ e'.msg, G.pk.encode] := by simp [muOf, take_bytes]
    have t₃ : Told g act named (Heard G.pk e') D.2 mu.2 := by
      rw [hm]; refine told_heard _ fun y m => .inr (.inr ⟨y, rfl, ?_⟩)
      rcases List.mem_pair.1 (as ▸ m) with rfl | rfl
      exacts [.inr (.inr (.inl ⟨_, rfl⟩)), .inl rfl]
    have t₄ : Told g act named (Heard G.pk e') mu.2 ct.2 := by rw [hc]; exact told_looked (.inr (.inl rfl)) _
    have t := ((t₁.trans t₂).mono fun _ => .inl).trans (t₃.trans t₄)
    have fin {K' notes} := Deed.sign (i := i) a c sd e' ct.2 K' notes e t (fun j => Prod.ext (c₂ j) rfl)
      (fun j hj q => t₄.lasts.mem (t₃.lasts.mem (t₂.lasts.mem (List.mem_append_left _ ((m₁ _).2 ⟨j, hj, q, by
        rw [← c₂ j]; simp only [padsAt, if_pos hj, readAt_cm, q]; rfl⟩)))))
      (by
        have v : D.1 = readAt g act K.book (stampOf G a c e') := congrArg Prod.fst hD
        cases q : K.book.stamps (stampOf G a c e') with
        | some d => exact .inl (congrArg some ((v.trans (readAt_stamp ..)).trans (congrArg (Option.getD · _) q)).symm)
        | none =>
          refine .inr ⟨rfl, t₄.lasts.mem (t₃.lasts.mem ?_)⟩
          rw [show D.2 = _ from congrArg Prod.snd hD, show e'.D = _ from v]
          exact mem_looked g act named (x := stampOf G a c e') rfl (by simp [Book.written, stampOf] at q ⊢; exact q))
      ⟨B.take 64 (hashAt g act named D.2.book G.pk.encode), t₄.lasts.mem (by
        rw [show mu.2 = _ from congrArg Prod.snd hm]; exact mem_heard g act named _ (as ▸ List.mem_pair.2 (.inr rfl))), t₄.lasts.mem (by
        rw [show mu.2 = _ from congrArg Prod.snd hm, show e'.mu = _ from (congrArg Prod.fst hm).trans (eval_muOf ..), muIn, take_bytes]
        exact mem_heard g act named _ (as ▸ List.mem_pair.2 (.inl rfl)))⟩
    replace h := mem_bind h; obtain ⟨_, hk, h⟩ := h
    obtain rfl := mem_one rfl hk
    replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
    swap; · rw [mem_pure h]; exact fin (.refl _) (.inl rfl)
    replace h := mem_bind h; obtain ⟨d, hd, h⟩ := h
    obtain rfl := mem_one (fixed_digits ..) hd
    replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
    swap; · rw [mem_pure h]; exact fin (.refl _) (.inl rfl)
    replace h := mem_bind h; obtain ⟨⟨b, K₂⟩, hb, h⟩ := h
    obtain rfl := (mem_up hb).1
    replace h := mem_ite h; rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [mem_pure h]; exact fin (.refl _) (.inl rfl)
    replace h := mem_bind h; obtain ⟨w, hw, h⟩ := h
    obtain ⟨p, t₅⟩ := told_answers (e := e') hμ hw
    rw [mem_pure h]
    exact fin t₅ (.inr ⟨w.1.2, by rw [p]; simp only [show ct.2.book = K.book from t.lasts.fields.1]; rfl⟩)
end Rime.Mldsa87.Share
