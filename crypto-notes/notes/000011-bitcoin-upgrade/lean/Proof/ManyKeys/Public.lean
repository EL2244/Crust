import Proof.ManyKeys.Tape
/-! Public values, bad queries, and the answers while no query is bad. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} [Nonempty K.Draw] (ω : K.Cells) (s : K.Past)

/-- What a one-time key signs. -/
def msg : K.KL ⊕ K.KF → V ⊕ K.DF
  | .inl k => .inl (ω.val (K.signs k))
  | .inr p => .inr (ω.tf p)
def found (k : K.KL ⊕ K.KF) := ω.gr k (ω.msg k)
def Pub : K.Pos → Prop := Follows fun p => (K.Node p ∨ ∃ j, p ∈ K.opens (ω.draw j)) ∨
  ∃ k y c, ω.found k = some y ∧ p = K.link k c (K.digit k y.2 c)

def BadAt : K.In → Prop
  | .hash t x => ω.Honest t x ∧ (∃ i, ¬ ω.Pub (K.ins t i)) ∨
      ¬ ω.Honest t x ∧ ω.Pub (K.out t) ∧ ω.bg (.hash t x) = ω.val (K.out t)
  | .prf z a => z = ω.seed (K.seedV a)
  | .prfL z _ _ => z = ω.seed K.seedL
  | .prfF z _ _ => z = ω.seed K.seedF
  | .ctr k x c => ∃ c₀ y, ω.found k = some (some c₀, y) ∧ (x, c) ≠ (ω.msg k, c₀) ∧ ω.bg (.ctr k x c) = y
  | .hashL r b => ∃ m, b = K.bind .hashL ω.roots m ∧
      (slotL s m = none ∧ r = ω.rl m ∨ r ≠ ω.rl m ∧ Covered ω.draw (ω.row m r))
  | .hashF r p b => ∃ m, b = K.bind .hashF ω.roots m ∧
      (¬ SlotF s p m ∧ r = ω.rf p m ∨ r ≠ ω.rf p m ∧ ω.bg (.hashF r p b) = ω.tf p)
def Bad₂ (c : K.Call) : Prop := ¬ Demanded s ∧ ∃ i, c = .query i ∧ ω.BadAt s i

/-- The background answer. -/
def look : ∀ i : K.In, K.toScheme.Out i
  | .hashL r b => if h : ∃ m, b = K.bind .hashL ω.roots m then ω.row h.choose r else ω.bg (.hashL r b)
  | i => ω.bg i

def ansI : ∀ c, K.Answer c
  | .query (.hash t x) => if ω.Honest t x then ω.val (K.out t) else ω.bg (.hash t x)
  | .query (.hashL r b) =>
      if h : ∃ j m, b = K.bind .hashL ω.roots m ∧ r = ω.rl m ∧ slotL s m = some j then ω.tl h.choose else ω.look (.hashL r b)
  | .query (.hashF r p b) =>
      if ∃ m, b = K.bind .hashF ω.roots m ∧ r = ω.rf p m then ω.tf p else ω.bg (.hashF r p b)
  | .query i => ω.bg i
  | .pub => ω.roots
  | .signL m => if h : count s < K.limit then (ω.sigL (ω.rl m) (ω.tl ((slotL s m).getD ⟨_, h⟩)), false) else (none, false)
  | .signF p m => if K.Live (.inr p) ∧ ¬ Used s p then ω.sigF p (ω.rf p m) (ω.tf p) else none
  | .demand => ω.seed

variable {ω s}
omit [Nonempty K.Draw] in
theorem look_hashL (r m) : ω.look (.hashL r (K.bind .hashL ω.roots m)) = ω.row m r := by
  have h : ∃ m', K.bind .hashL ω.roots m = K.bind .hashL ω.roots m' := ⟨m, rfl⟩
  simp only [look]; rw [dite_eq_left h, ← (K.bind ..).injective h.choose_spec]
omit [Nonempty K.Draw] in
theorem val_own {t} (h : K.Own t) : ω.val (K.out t) = ω.v (K.out t) := by simp only [val, show K.dfn _ = _ from h]

theorem not_bad (ok : Ok ω.Bad₂ s) (d : ¬ Demanded s) {i} (q : Queried s i) : ∃ s', s' <:+ s ∧ ¬ ω.BadAt s' i := by
  obtain ⟨e, he, k⟩ := q
  obtain ⟨s', a, b⟩ := ok.mem he
  exact ⟨s', a, fun h => b ⟨fun h => d (h.suffix a), i, k, h⟩⟩
theorem untouchedL (ok : Ok ω.Bad₂ s) (d : ¬ Demanded s) {m} (h : slotL s m = none) : ¬ ω.TouchL s m := by
  rintro (k | k | k | ⟨b, j, k⟩)
  · exact d k
  · exact k h
  · obtain ⟨s', a, b⟩ := not_bad ok d k
    exact b ⟨m, rfl, .inl ⟨slotL_suffix a h, rfl⟩⟩
  · obtain ⟨s', a, b⟩ := not_bad ok d k
    exact b rfl
theorem untouchedF (ok : Ok ω.Bad₂ s) (d : ¬ Demanded s) {p m} (h : ¬ SlotF s p m) : ¬ ω.TouchF s p m := by
  rintro (k | k | k)
  · exact d k
  · exact h k
  · obtain ⟨s', a, b⟩ := not_bad ok d k
    exact b ⟨m, rfl, .inl ⟨fun k => h (k.suffix a), rfl⟩⟩

theorem dl_eff (ok : Ok ω.Bad₂ s) (d : ¬ Demanded s) {m j} (h : slotL s m = some j) : (eff s ω).dl m = ω.tl j := by
  induction s with
  | nil => cases h
  | cons e s ih =>
    have d' : ¬ Demanded s := fun k => d (dem_cons.2 (.inr k))
    cases k : slotL s m with
    | some j' =>
      obtain rfl : j' = j := by simpa [slotL_mono k] using h
      exact ((fresh e.1 (eff s ω)).2.1 m (.inr (.inl (by simp [k])))).symm.trans (ih ok.1 d' k)
    | none =>
      obtain ⟨c, a⟩ := e
      simp only [slotL, k, Option.none_or] at h
      split_ifs at h with h'
      obtain ⟨rfl, h'⟩ := h'
      obtain rfl := Option.some.inj h
      have t : ¬ (eff s ω).TouchL s m := by
        obtain ⟨_, _, _, _, e⟩ := base_eff ω s
        rw [e]; exact untouchedL ok.1 d' k
      simp only [eff, swap, dite_eq_left (And.intro h' t), redo, update_self]
      exact tl_eff _ le_rfl
theorem df_eff (ok : Ok ω.Bad₂ s) (d : ¬ Demanded s) {p m} (h : SlotF s p m) : (eff s ω).df p m = ω.tf p := by
  induction s with
  | nil => cases h
  | cons e s ih =>
    have d' : ¬ Demanded s := fun k => d (dem_cons.2 (.inr k))
    by_cases k : SlotF s p m
    · exact ((fresh e.1 (eff s ω)).2.2 p m (.inr (.inl k))).symm.trans (ih ok.1 d' k)
    obtain ⟨c, a⟩ := e
    obtain ⟨rfl, h'⟩ := h.resolve_left k
    have t : ¬ (eff s ω).TouchF s p m := by
      obtain ⟨_, _, _, _, e⟩ := base_eff ω s
      rw [e]; exact untouchedF ok.1 d' k
    simp only [eff, swap, ite_eq_left (And.intro h' t), redo, update_self]
    exact tf_eff _ h'.2

theorem ansT_eq {c a} (ok : Ok ω.Bad₂ (⟨c, a⟩ :: s)) (d : ¬ Demanded (⟨c, a⟩ :: s)) : ω.ansT s c = ω.ansI s c := by
  have d' : ¬ Demanded s := fun k => d (dem_cons.2 (.inr k))
  have hl := @dl_eff _ _ _ _ _ ok d
  have hf := @df_eff _ _ _ _ _ ok d
  obtain ⟨dl, df, tl, tf, e⟩ := base_eff ω (⟨c, a⟩ :: s)
  have nb : ∀ i, c = .query i → ¬ ω.BadAt s i := fun i e b => ok.2 ⟨d', i, e, b⟩
  rw [e] at hl hf
  change (eff (⟨c, a⟩ :: s) ω).ansN s c = _
  rw [e, ansN, ite_eq_right d']
  cases c with
  | pub => rw [hidden_pub]; rfl
  | demand => rfl
  | signL m =>
    rw [hidden_signL, ansI]; split_ifs with k
    swap; · rfl
    rw [hl (j := (slotL s m).getD ⟨_, k⟩) (by cases h : slotL s m <;> simp [slotL, h, k])]; rfl
  | signF p m =>
    rw [hidden_signF, ansI]; split_ifs with k
    swap; · rfl
    rw [hf (.inr ⟨rfl, k⟩)]; rfl
  | query i =>
    have nb := nb i rfl
    cases i with
    | hash t x =>
      change (if ω.Honest t x then _ else _) = if ω.Honest t x then _ else _
      split_ifs with k
      exacts [(val_own k.1).symm, rfl]
    | prf z b => exact table_prf_ne nb
    | ctr => rfl
    | prfL => exact table_prfL_ne nb
    | prfF => exact table_prfF_ne nb
    | hashL r b =>
      rw [ansI]; split_ifs with k
      · obtain ⟨m, rfl, rfl, h⟩ := k.choose_spec
        exact (hashL_eq _ _ m).trans ((ite_eq_left rfl).trans (congrArg _ (hl (slotL_mono h))))
      by_cases k' : ∃ m, b = K.bind .hashL ω.roots m
      · obtain ⟨m, rfl⟩ := k'
        refine (hashL_eq (ω.redo dl df tl tf) r m).trans (Eq.trans (b := ω.row m r) (ite_eq_right fun h => ?_) (look_hashL r m).symm)
        cases h' : slotL s m with
        | none => exact nb ⟨m, rfl, .inl ⟨h', h⟩⟩
        | some j => exact k ⟨j, m, rfl, h, h'⟩
      · exact (dite_eq_right k').trans (Eq.symm (a := ω.look (.hashL r b)) (dite_eq_right k'))
    | hashF r p b =>
      rw [ansI]; split_ifs with k
      · obtain ⟨m, rfl, rfl⟩ := k
        exact (table_hashF _ p m).trans (hf (.inl (by_contra fun h => nb ⟨m, rfl, .inl ⟨h, rfl⟩⟩)))
      · exact dite_eq_right k
end Upgrade.ManyKeys.Key.Cells
