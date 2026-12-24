import RimeCapped.Levers.Proof.Copy.Agree
import RimeCapped.Levers.Proof.Copy.Measures
import RimeCapped.Levers.Proof.Copy.Joint
import RimeCapped.Levers.Proof.Copy.JointRelease
import RimeCapped.Levers.Proof.Copy.Lift
import RimeCapped.Proof.Copy.Mixed
/-! # The mean chance over pool, slots and tape, under the steps of the late box -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Common Levers.Row
open Flurry.Bridged (lintegral_mean measurable_mean)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {x φ : Centre} {p p' : Box.Player ρ Prop} {T : Bytes → Option Out} {b : Books ρ} {e : Entries ρ}
  {ℓ : ℕ}

/-- The vectors of all slots. The cell of an open slot holds the standard normal vector behind it. -/
def slotsOf (x : Centre) (ω : Tape ρ) (ℓ : ℕ) : Centre := slotOf ρ x (ω.at false ℓ)
/-- The mean chance when pool and slots are independent normal vectors with the precisions that the books give. -/
def mixed (A : Mat) (x φ : Centre) (p : Box.Player ρ Prop) (T : Bytes → Option Out) (b : Books ρ) (e : Entries ρ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ ξ, onTape false A φ 0 ω p T b e (poolOf x b ξ, slotsOf x ω) ∂standard ∂tapes ρ

section Measurable
variable {Y : Type} [MeasurableSpace Y]
theorem measurable_slotsOf {ω : Y → Tape ρ} (hω : Measurable ω) : Measurable fun y => slotsOf x (ω y) :=
  Measurable.of_eval fun ℓ => (measurable_slotOf x).comp ((measurable_at false ℓ).comp hω)
theorem measurable_late {ω : Y → Tape ρ} {V : Y → Centre} {W : Y → ℕ → Centre} (hω : Measurable ω) (hV : Measurable V)
    (hW : Measurable W) : Measurable fun y => onTape false A φ 0 (ω y) p T b e (V y, W y) :=
  (measurable_onTape false A φ p T b e).comp (f := fun y => (((0 : Centre), ω y), ((V y, W y) : Vectors)))
    ((measurable_const.prodMk hω).prodMk (hV.prodMk hW))
theorem measurable_renewed (i : Bool × Fin ρ.Qa) {H : Tape ρ × Centre → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun v : (Tape ρ × Centre) × Centre => H (update v.1.1 i v.2, v.1.2) :=
  hH.comp ((measurable_update'.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
end Measurable
theorem lintegral_renewed (i : Bool × Fin ρ.Qa) {H : Tape ρ × Centre → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ∫⁻ ξ, H (ω, ξ) ∂standard ∂tapes ρ = ∫⁻ ω, ∫⁻ ξ, ∫⁻ a, H (update ω i a, ξ) ∂standard ∂standard ∂tapes ρ := by
  rw [lintegral_cell i hH.lintegral_prod_right']
  exact lintegral_congr fun ω => lintegral_lintegral_swap
    (hH.comp (((measurable_update ω).comp measurable_fst).prodMk measurable_snd)).aemeasurable
theorem at_update_self (ω : Tape ρ) (c : Bool) {i : ℕ} (h : i < ρ.Qa) (a : Centre) : Tape.at (update ω (c, ⟨i, h⟩) a) c i = a := by
  rw [Tape.at, dif_pos h, update_self]
theorem at_update_ne (ω : Tape ρ) {c c' : Bool} {i i' : ℕ} (h : i < ρ.Qa) (a : Centre) (ne : c' ≠ c ∨ i' ≠ i) :
    Tape.at (update ω (c, ⟨i, h⟩) a) c' i' = ω.at c' i' := by
  unfold Tape.at
  split_ifs with h'
  · exact update_of_ne (fun q => ne.elim (· (congrArg Prod.fst q)) (· (congrArg (fun y => y.2.val) q))) _ _
  · rfl
theorem poolOf_congr {b' : Books ρ} {e' : Entries ρ} (c : Calm b e b' e') : poolOf x b' = poolOf x b := by
  funext ξ
  rw [poolOf, poolOf, Part.left_congr _ c.slots c.charged, Part.left_congr _ c.slots c.charged]

theorem mixed_ret (a : Prop) : mixed A x φ (.ret a) T b e = ind a := by
  simp only [mixed, onTape, worth_ret, lintegral_const, measure_univ, mul_one]
theorem mixed_mix {β : Type} {l : PMF β} {p' : β → Box.Player ρ Prop} {T' : β → Bytes → Option Out} {b' : β → Books ρ}
    {e' : β → Entries ρ}
    (eq : ∀ V ω s, onTape false A φ V ω p T b e s = mean l fun a => onTape false A φ V ω (p' a) (T' a) (b' a) (e' a) s)
    (c : ∀ a ∈ l.support, Calm b e (b' a) (e' a)) :
    mixed A x φ p T b e = mean l fun a => mixed A x φ (p' a) (T' a) (b' a) (e' a) := by
  have m (a : β) : Measurable fun v : Tape ρ × Centre =>
      onTape false A φ 0 v.1 (p' a) (T' a) (b' a) (e' a) (poolOf x b v.2, slotsOf x v.1) :=
    measurable_late measurable_fst ((measurable_poolOf x b).comp measurable_snd) (measurable_slotsOf measurable_fst)
  simp only [mixed, eq]
  refine (lintegral_congr fun ω => lintegral_mean standard l fun a => (m a).comp measurable_prodMk_left).trans ?_
  refine (lintegral_mean _ l fun a => (m a).lintegral_prod_right').trans ?_
  exact mean_congr _ fun a ha => by rw [poolOf_congr (c a ha)]
theorem mixed_slot (F : Fit ρ κ) (t : Tidy b e) (o : b.MayOpen)
    (eq : ∀ V ω s, onTape false A φ V ω p T b e s = onTape false A φ V ω p' T (b.opened 1) e
      (s.1 - splitOf b s.1 (ω.at false b.next), update s.2 b.next (splitOf b s.1 (ω.at false b.next)))) :
    mixed A x φ p T b e = mixed A x φ p' T (b.opened 1) e := by
  have m {p b} : Measurable fun v : Tape ρ × Centre => onTape false A φ 0 v.1 p T b e (poolOf x b v.2, slotsOf x v.1) :=
    measurable_late measurable_fst ((measurable_poolOf x b).comp measurable_snd) (measurable_slotsOf measurable_fst)
  have fresh (ω : Tape ρ) (a : Centre) (ℓ : ℕ) (h : (b.opened 1).next ≤ ℓ) :
      Tape.at (update ω (false, ⟨b.next, o.1⟩) a) false ℓ = ω.at false ℓ := at_update_ne ω o.1 a (.inr (Nat.ne_of_gt h))
  have other (ω : Tape ρ) (a : Centre) {ℓ : ℕ} (h : ℓ ≠ b.next) :
      slotsOf x (update ω (false, ⟨b.next, o.1⟩) a) ℓ = slotsOf x ω ℓ := by rw [slotsOf, at_update_ne ω o.1 a (.inr h), slotsOf]
  rw [mixed, mixed, lintegral_renewed (false, ⟨b.next, o.1⟩) m, lintegral_renewed (false, ⟨b.next, o.1⟩) m]
  refine lintegral_congr fun ω => ?_
  have law := open_joint F t.sound.below o.2 x (G := fun v =>
    onTape false A φ 0 ω p' T (b.opened 1) e (v.1, update (slotsOf x ω) b.next v.2))
    (measurable_late measurable_const measurable_fst ((measurable_update _).comp measurable_snd))
  refine Eq.trans (lintegral_congr fun ξ => lintegral_congr fun a => ?_)
    (law.trans (lintegral_congr fun ξ => lintegral_congr fun a => ?_))
  · rw [eq, at_update_self]
    refine onTape_congr F A φ p' T (t.opened o) 0 0 ⟨rfl, fun ℓ _ => ?_, fresh ω a, fun j _ => at_update_ne ω o.1 a (.inl (by simp))⟩
    by_cases c : ℓ = b.next
    · simp only [c, update_self]
    · simp only [update_of_ne c, other ω a c]
  · symm
    refine onTape_congr F A φ p' T (t.opened o) 0 0 ⟨rfl, fun ℓ _ => ?_, fresh ω a, fun j _ => at_update_ne ω o.1 a (.inl (by simp))⟩
    by_cases c : ℓ = b.next
    · simp only [c, update_self, slotsOf, at_update_self]
    · simp only [update_of_ne c, other ω a c]
theorem mixed_close (F : Fit ρ κ) (t : Tidy b e) (o : ℓ ∈ b.slots)
    (eq : ∀ V ω s, onTape false A φ V ω p T b e s = onTape false A φ V ω p' T (b.closed {ℓ}) e (s.1 + s.2 ℓ, s.2)) :
    mixed A x φ p T b e = mixed A x φ p' T (b.closed {ℓ}) e := by
  have m : Measurable fun v : Tape ρ × Centre => onTape false A φ 0 v.1 p T b e (poolOf x b v.2, slotsOf x v.1) :=
    measurable_late measurable_fst ((measurable_poolOf x b).comp measurable_snd) (measurable_slotsOf measurable_fst)
  have h := t.sound.lt o
  rw [mixed, mixed, lintegral_renewed (false, ⟨ℓ, h⟩) m]
  refine lintegral_congr fun ω => ?_
  refine Eq.trans (lintegral_congr fun ξ => lintegral_congr fun a => ?_) (close_joint F t.holds o x (G := fun V =>
    onTape false A φ 0 ω p' T (b.closed {ℓ}) e (V, slotsOf x ω)) (measurable_late measurable_const measurable_id measurable_const))
  rw [eq]
  refine onTape_congr F A φ p' T (t.closed F o) 0 0 ⟨?_, fun i hi => ?_, fun i hi => at_update_ne ω h a
    (.inr ((t.sound.below ℓ o).trans_le hi).ne'), fun j _ => at_update_ne ω h a (.inl (by simp))⟩
  · simp only [slotsOf, at_update_self]
  · simp only [slotsOf, at_update_ne ω h a (.inr (ne_of_mem_erase (b.slots_closed_one ℓ ▸ hi)))]
theorem measurable_weighted (I : ρ.Places) (c : Challenge) (z : Pair) (ℓ j : ℕ) (b' : Books ρ) : Measurable fun v : Tape ρ × Centre =>
    .ofReal (bell (lowered ρ.η I) (cast z - centreOf ρ c φ (slotsOf x v.1 ℓ) (v.1.at true j))) *
      onTape false A φ 0 v.1 p T b' e (poolOf x b v.2 + slotsOf x v.1 ℓ - usedOf I c φ z, slotsOf x v.1) := by
  have s : Measurable fun v : Tape ρ × Centre => slotsOf x v.1 ℓ := (measurable_pi_apply ℓ).comp (measurable_slotsOf measurable_fst)
  exact ((measurable_bell _).comp (measurable_const.sub
    (measurable_centreOf c φ s ((measurable_at true j).comp measurable_fst)))).ennreal_ofReal.mul
    (measurable_late measurable_fst ((((measurable_poolOf x b).comp measurable_snd).add s).sub_const _)
      (measurable_slotsOf measurable_fst))
/-- The weight of one response z, joined with the rest of the run. -/
theorem mixed_release (F : Fit ρ κ) (t : Tidy b e) {j : ℕ} {u : Box.Entry ρ} (hu : e j = some u) (o : b.MayAnswer u.slot)
    {c : Challenge} (hc : Peak ρ.P c) (I : ρ.Places) (z : Pair) :
    ∫⁻ ω, ∫⁻ ξ, .ofReal (bell (lowered ρ.η I) (cast z - centreOf ρ c φ (slotsOf x ω u.slot) (ω.at true j))) *
      onTape false A φ 0 ω p T (b.answered u.slot I c) e (poolOf x b ξ + slotsOf x ω u.slot - usedOf I c φ z, slotsOf x ω)
      ∂standard ∂tapes ρ =
    .ofReal (bell (lowered 0 I) (cast z - (turn ρ.υ1 ρ.υ2 c x - turn 1 1 c φ))) * mixed A x φ p T (b.answered u.slot I c) e := by
  have h := t.sound.lt o.2
  have hj := (t.entry j u hu).1.trans_le t.sound.att
  have m := measurable_weighted (A := A) (x := x) (φ := φ) (p := p) (T := T) (b := b) (e := e) I c z u.slot j (b.answered u.slot I c)
  rw [lintegral_renewed (true, ⟨j, hj⟩) m, lintegral_renewed (false, ⟨u.slot, h⟩) (measurable_renewed _ m).lintegral_prod_right', mixed,
    ← lintegral_const_mul _ (measurable_late (V := fun v : Tape ρ × Centre => poolOf x _ v.2) measurable_fst
      ((measurable_poolOf x _).comp measurable_snd) (measurable_slotsOf measurable_fst)).lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  refine Eq.trans (lintegral_congr fun ξ => lintegral_congr fun a => lintegral_congr fun a' => ?_)
    (release_joint F t.holds o.2 hc I x φ z (G := fun V => onTape false A φ 0 ω p T (b.answered u.slot I c) e (V, slotsOf x ω))
      (measurable_late measurable_const measurable_id measurable_const))
  have near (i : ℕ) : Tape.at (update (update ω (false, ⟨u.slot, h⟩) a) (true, ⟨j, hj⟩) a') false i =
      Tape.at (update ω (false, ⟨u.slot, h⟩) a) false i := at_update_ne _ hj a' (.inl (by simp))
  have own : slotsOf x (update (update ω (false, ⟨u.slot, h⟩) a) (true, ⟨j, hj⟩) a') u.slot = slotOf ρ x a := by
    rw [slotsOf, near, at_update_self]
  simp only [own, at_update_self]
  refine congrArg _ (onTape_congr F A φ p T (t.answered F o I hc) 0 0 ⟨rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩)
  · simp only [slotsOf, near, at_update_ne ω h a (.inr (ne_of_mem_erase hi))]
  · rw [near, at_update_ne ω h a (.inr ((t.sound.below _ o.2).trans_le hi).ne')]
  · rw [at_update_ne _ hj a' (.inr fun q : i = j => notMem_erase _ _ (hi u (q ▸ hu))), at_update_ne ω h a (.inl (by simp))]
end RimeCapped.Levers
