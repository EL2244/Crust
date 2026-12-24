import Hiding.Worlds
import CompressedOracle.Models
import LowDegreePcd.HidingInstance
/-! The masked curve of the classical files meets the hypotheses of Theorem 16. -/
open Finset Classical LowDegreeOracle LowDegreeOracle.SimDistance LowDegreeOracle.SimDistance.Curve
open LowDegreeOracle.CurveInstance (Y Dig Co Pt V τ kap)
noncomputable section
namespace QueryPcd
variable {K : Type} [Field K] [Fintype K] {a b : ℕ} {N : Type} [Fintype N] (nd : N ⊕ Unit → K) (hn : Function.Injective nd)
  (al : Co K → (univ : Finset K)) (be : Co K → K) (eW : (N → Pt K × Y K) × Pt K → ℕ → Fin 4 → K) (eP : Polynomial K → ℕ → Fin 4 → K)
  (eZ : Pt K × Y K → ℕ → Fin 4 → K) (hβ : ∀ c r, nd (.inl r) ≠ be c) (bits : Wz K a b ↪ (Fin 1312 → Bool)) (Ts : Finset K)
  (hT : #Ts = 2048 * Fintype.card N + 1) {δ δ' n0 : ℕ} (hD : Fintype.card (Fin 1312) + 2 * δ + δ' ≤ 2048) (h0 : 2 * n0 < 2 ^ δ)
def stage (k : Fin (M a b)) : Fin 4 := if k.1 ≤ a + 1 then 0 else if k.1 ≤ a + b + 3 then 1 else 2
theorem stage_val (k : Fin (M a b)) : (stage k).1 = if k.1 ≤ a + 1 then 0 else if k.1 ≤ a + b + 3 then 1 else 2 := by
  unfold stage; split_ifs <;> rfl
def asked (θ : N → Pt K × Y K) (t : Fin 4) (ρ : Fin (M a b) → Co K) (z0 : Pt K) : Finset (Pt K) :=
  Ts.image (fun β i => ((rows nd hn θ z0).γ i).eval β) ∪ if 2 ≤ t.1 then {Zp nd hn be θ ρ z0} else ∅
include hT in
theorem curve_eq (θ z0) {f g : Module.Dual K (V K) →ₗ[K] Y K}
    (h : ∀ β ∈ Ts, f (pev (V K) fun i => ((rows nd hn θ z0).γ i).eval β) = g (pev (V K) fun i => ((rows nd hn θ z0).γ i).eval β)) :
    (rows nd hn θ z0).P1 (pol (V K) 0 f) = (rows nd hn θ z0).P1 (pol (V K) 0 g) := by
  have d : ∀ (f : Module.Dual K (V K) →ₗ[K] Y K) j, (MvPolynomial.aeval (rows nd hn θ z0).γ (pol (V K) 0 f j)).natDegree ≤ 2048 * Fintype.card N := fun f j => by
    simpa [Gate1.std] using curve_deg _ (pol_deg (V K) 0 (D := 2048) (fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h) (by simp) f j)
      _ (rows nd hn θ z0).γ_deg
  funext c
  refine sum_congr rfl fun j _ => congrArg _ (Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ Ts (fun β x => ?_)
    (by rw [hT]; exact Nat.lt_succ_of_le (max_le (d f j) (d g j))))
  have k := fun f : Module.Dual K (V K) →ₗ[K] Y K => pol_val (V K) 0 f (fun i => ((rows nd hn θ z0).γ i).eval β) j
  simp only [curve_eval]
  exact (k f).trans (by rw [h β x]; exact (k g).symm)
def curveZk : Zk K (Module.Dual K (V K)) (Y K) (Wz K a b) (Dat K) (Dig K) (Dig K) (Co K) (Pt K) (Pt K) (Dig K × Dig K) Unit (Fin 4 → K)
    (N → Pt K × Y K) (Fin 1312 → Bool) (Base (QueryPcdResults.locator_total K (Fin 1312) (Fin 8 → K) hD h0).choose_spec.choose_spec
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp))) (Pt K) (M a b) 0 0 (1 / Fintype.card (Dig K)) where
  L := lay bits
  π := picTot K (Fin 1312) (Fin 8) hD h0
  bits := bits
  ev := pev (V K)
  r_eq _ _ := rfl
  van_iff _ _ := Iff.rfl
  types _ := rfl
  prover r := prov nd hn al be eW eP eZ r.1 r.2
  zp := id
  S0 x _ z y _ := shown eZ x (z, y)
  same _ := ⟨rfl, rfl⟩
  good _ _ := True
  h4 r f := by rw [if_pos trivial]; exact h4 nd hn al be eW eP eZ hβ bits r.1 r.2 f
  digest := CurveInstance.eta
  nonce := CurveInstance.nonce
  chain k h := by
    have n1 : (c1 : Fin (M a b)) ≠ c0 := by simp only [c0, c1, ne_eq, Fin.ext_iff]; omega
    have n2 : (c2 : Fin (M a b)) ≠ c0 := by simp only [c0, c2, ne_eq, Fin.ext_iff]; omega
    have n3 : (c2 : Fin (M a b)) ≠ c1 := by simp only [c1, c2, ne_eq, Fin.ext_iff]; omega
    rcases h with rfl | rfl | rfl
    · exact .inl fun _ _ _ => if_pos rfl
    · exact .inr ⟨fun _ => c0, fun _ => ⟨.inl rfl, .inr (.inl ⟨rfl, rfl⟩), fun _ _ => by simp [lay, n1]⟩⟩
    · exact .inr ⟨fun _ => c1, fun _ => ⟨.inr (.inl rfl), .inr (.inr ⟨rfl, rfl⟩), fun _ _ => by simp [lay, n2, n3]⟩⟩
  l := 3
  st := stage
  st_cell k _ := by unfold stage; split_ifs <;> decide
  st_ch k j h := by
    have := k.2
    simp only [lay, bot, prv, c0, c1, c2, Fin.ext_iff, M, stage, Fin.le_def, Fin.lt_def] at h this ⊢
    split_ifs <;> simp <;> omega
  height := a + b + 3
  ht k := k
  ht_ch k j _ h := (lay bits).ch_lt k j h
  ht_lt _ k h := by simp only [lay, hid] at h; omega
  q := 2048 * Fintype.card N + 2
  J r := asked nd hn be Ts r.2
  J_card r t ρ z := (card_union_le _ _).trans (add_le_add (d := 1) (card_image_le.trans hT.le) (by split_ifs <;> simp))
  J_mono r t t' ρ z l := union_subset_union subset_rfl (by
    have : t.1 ≤ t'.1 := l
    split_ifs <;> first | omega | simp)
  J_early r t ρ ρ' z h := by
    unfold asked; split_ifs with c
    · unfold Zp; rw [h c1 (.inr (.inl rfl)) (by simp only [Fin.lt_def, stage_val, c1]; split_ifs <;> omega)]
    · rfl
  dat_early r k ρ ρ' z s f g h e := by
    simp only [prov]
    split_ifs with c c'
    · rfl
    · rw [h c0 (.inl rfl) (by simp only [hid, Fin.lt_def, stage_val, c0] at c' ⊢; split_ifs <;> omega),
        curve_eq nd hn Ts hT _ _ fun β x => e _ (mem_union_left _ (mem_image_of_mem _ x))]
    · unfold shown; split_ifs with _ c3
      · rfl
      · have s2 : stage k = 2 := by unfold stage; rw [if_neg (by omega), if_neg (by omega)]
        have : Zp nd hn be r.2 ρ z = Zp nd hn be r.2 ρ' z := by
          unfold Zp; rw [h c1 (.inr (.inl rfl)) (by simp only [Fin.lt_def, stage_val, c1]; split_ifs <;> omega)]
        rw [e _ (mem_union_right _ (by rw [s2]; simp)), this]
      · rfl
  Z_mem r ρ z := mem_union_right _ (by simp [prov])
theorem curveZk_numbers : let S := curveZk nd hn al be eW eP eZ hβ bits Ts hT hD h0
    S.π.n0 = n0 ∧ S.π.iota = 2 ∧ S.l + S.height = a + b + 6 ∧ S.q = 2048 * Fintype.card N + 2 ∧ (∀ r f, S.good r f) ∧
      ∃ nd hn al be, ∀ r, S.prover r = prov nd hn al be eW eP eZ r.1 r.2 :=
  ⟨rfl, rfl, by show 3 + (a + b + 3) = _; omega, rfl, fun _ _ => trivial, nd, hn, al, be, fun _ => rfl⟩
end QueryPcd
