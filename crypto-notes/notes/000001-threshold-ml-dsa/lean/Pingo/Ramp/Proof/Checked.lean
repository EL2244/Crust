import Pingo.Ramp.Proof.Rests
import Pingo.Ramp.Proof.Embeds
import Pingo.Game.Sized
import Pingo.Game.Honest.All
import Pingo.Squares.Main
/-! The key check as a program, honest runs, and the bounds on forgery under a key on a ramp. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical Finset Common Common.Threshold JointTest Coin Game.Ramp
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U C : Finset (Fin ρ.N)}

/-- A part with an integer rest over `D` and the `κ` of Shape passes the key check if the test of Shape passes. -/
theorem passes_of (row : ρ ∈ rows) {D : ℤ} (hD : 0 < D) {x : Part} {r : Fin 11 → Fin 256 → ℤ} (e : ∀ p k, x.rest p k = r p k / D)
    (k : x.kappa = program ρ D x.rest) (h : Squares.Spread ρ x.kappa) : x.Passes ρ := by
  have : x.kappa = Squares.shaped ρ r D := by
    simp only [k, program, e, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hD.ne' : (D : ℝ) ≠ 0), Int.floor_intCast]
  have t := (Squares.shaped' ρ r D x.share (Relation.allTuned ρ row).deviation (Squares.rowsWide ρ row).1 hD).1.1 (this ▸ h)
  rwa [← this, ← funext₂ e] at t
theorem proper_of {h tw shape pass} (row : ρ ∈ rows) (keep : K.Keeps ρ a) (hC : C ⊆ U) (hU : #U = ρ.f) (fit : Twists.Fit tw)
    (all : ∀ d ∈ (K.deal ρ shape).support, pass d → AllPass ρ d) (some : ∃ d ∈ (K.deal ρ shape).support, pass d) :
    (design ρ h tw Pair ((given (K.deal ρ shape) pass).map Prod.swap)).Proper C (K.handed shape U C) (given (K.deal ρ shape) pass) := by
  refine ⟨row, (card_le_card hC).trans hU.le, rfl, fit, rfl, fun d hd => ?_⟩
  obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have ok := all d (support_given_subset hd') (given_passes (event_ne_zero_iff.2 (some.imp fun _ h => h.symm)) hd')
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset hd')
  exact fits shape s row keep hC ok
theorem spreads (row : ρ ∈ rows) (keep : K.Keeps ρ a) :
    ∀ d ∈ (K.deal ρ (program ρ (1024 * scale ρ))).support, Spreads ρ d → AllPass ρ d := fun d hd h A hA i hi => by
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have e : s.store (program ρ (1024 * scale ρ)) i A = s.part _ i A := if_pos hi
  have r := (rests ρ K (program ρ (1024 * scale ρ)) s i A row keep.size.1 hA hi).2.1
  exact (congrArg (Part.Passes ρ) e).mpr (passes_of row (D := 1024 * scale ρ) (by have := scale_pos row; positivity)
    (fun p k => (r p k).1.trans (by push_cast; rfl)) rfl ((congrArg (fun x : Part => Squares.Spread ρ x.kappa) e).mp (h A hA i hi)))
theorem shares {shape} (row : ρ ∈ rows) : ∀ d ∈ (K.deal ρ shape).support, ∀ A, #A = ρ.active →
    ∑ i ∈ A, (d.1.2 i A).share = modq d.2.1 + (1024 : Fq)⁻¹ • modq d.1.1.1 := fun d hd A hA => by
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have := share_sum shape (U := ∅) s (C := ∅) Subset.rfl hA (sizes row).1 (sizes row).2.2
  have z (V) : (opened ∅ s).piece V = 0 := by simp [opened]
  have z' (i) : ((opened ∅ s).part shape i A).share = 0 := funext fun c => by simp [Draw.part, z]
  rw [sum_eq_zero fun i _ => z' i, zero_add, show (opened ∅ s).total = 0 from sum_eq_zero fun V _ => z V, sub_zero, sdiff_empty] at this
  exact (sum_congr rfl fun i hi => congrArg Part.share (if_pos hi)).trans this
theorem checked : Checked := fun _ _ _ _ _ _ _ _ row keep hC hU =>
  ⟨spreads row keep, fun fit all => proper_of row keep hC hU fit fun d hd h => spreads row keep d hd (all d h), shares row⟩

theorem signs {X h tw} {deal : PMF ((X × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair)} {pass} (row : ρ ∈ rows) (fit : Twists.Fit tw)
    (all : ∀ d ∈ deal.support, pass d → AllPass ρ d) (some : ∃ d ∈ deal.support, pass d)
    (J : Honest.Job (design ρ h tw X ((given deal pass).map Prod.swap)))
    (sum : ∀ d ∈ deal.support, ∀ A, #A = ρ.active → ∑ i ∈ A, (d.1.2 i A).share = modq d.2.1 + J.off d.1.1 A) :
    J.Deals ∧ ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f → 0 < J.L.blocks.val * J.L.size → J.L.blocks.val * J.L.size ≤ 2 ^ 16 →
      J.msg.1.length < 256 → (Model.static fun _ => ρ.f : Model (scheme _)).adv (rom _) C J.broken J.network = 0 := by
  have ro := Honest.roomy_of row
  have deals : J.Deals := fun d hd n => by
    obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
    have ok := all d (support_given_subset hd') (given_passes (event_ne_zero_iff.2 (some.imp fun _ h => h.symm)) hd')
    have card := Honest.card_team ro.2.1 J n
    exact ⟨(Honest.sum_team J.L n fun i => (d.1.2 i (J.L.team n)).share).trans (sum d (support_given_subset hd') _ card),
      fun M j hj => Honest.exactDraws _ M _ row rfl fit (ok _ card _ (mem_map_of_mem _ hj))⟩
  have : 2 * ρ.f + 1 ≤ ρ.T := ro.1
  exact ⟨deals, fun C few a b m => Honest.unbroken _ J C ⟨ro, rfl, show #C < ρ.T by omega, a, b, m⟩ deals⟩
theorem rampSigns : RampSigns := fun _ _ _ _ _ _ _ row _ fit all some J off =>
  signs row fit all some J fun d hd A hA => by rw [off]; exact shares row d hd A hA

theorem wholeRamp_of (u : WholeToKeyOnly) : WholeRamp := by
  intro ρ h tw shape C U pass a some R Z t α α' N L K row ramp hC hU fit a1 a2 a3 a4 all rate Γ κ A hκ hN h2 h12 h2' h28 hL hZ ht hl htl B
  have pos : (K.deal ρ shape).toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  have room := embeds.2 ρ row ramp a a1 a2 a3 a4
  exact u Γ κ C (K.handed shape U C) some (K.deal ρ shape) pass R Z t α α' A N L
    (proper_of row room.1 hC hU fit all ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)) hκ rate hN h2 h12 h2' h28 hL hZ ht hl htl _
    ((decides' ρ K shape U a row room hU).2.1 B)
theorem checkedSized_of (s : Sized) (p : Scores.Printed) : CheckedSized := by
  intro _ ρ h C U pass some R N K shape row ramp hC hU all rate Γ κ A fit hN B
  have pos : (K.deal ρ shape).toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  have room := embeds.2 ρ row ramp premise (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num))
    (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num))
  have hp := proper_of (h := h) row room.1 hC hU p.2.1 (fun d hd h => spreads row room.1 d hd (all d h))
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  exact Game.figures_whole (Γ := Γ) row hp.few fit hN (s Γ C (K.handed shape U C) some (K.deal ρ shape) pass R (relay C A) N.relayed hp
    p.2.2 rate (Game.Engine.relayCounts Γ κ C A N hN) _ ((decides' ρ K shape U premise row room hU).2.1 B))
end Pingo.Ramp.Proof
