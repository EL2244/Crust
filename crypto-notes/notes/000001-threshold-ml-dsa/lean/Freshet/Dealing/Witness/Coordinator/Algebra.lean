import Freshet.Dealing.Witness.Coordinator
import Freshet.Dealing.Proof.Tests
import Freshet.Dealing.Proof.Agree
import Freshet.Proof.Basic
import Freshet.Witness.HonestRun
import Common.Tools.RingRot
/-! # What the coordinator interpolates

The `N - f` honest parties hold enough points for each polynomial that the coordinator reads: openings at degree `f`, rows of
the locks, and packed shares at degree `f + ν - 1`. -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function Polynomial
open Freshet.Witness.HonestRun (sharePoly shareOf_eq_eval shareOf_add shareOf_scale bpt bval bpt_injective)

variable {G : Setting}
theorem card_honest (hG : G.Valid) : #G.Cᶜ = G.N - G.f := by
  rw [card_compl, Fintype.card_fin, hG.2.2.1]

/-! ## Values through the honest parties -/
theorem through_congr {M : Type} [AddCommGroup M] [Module Fq M] {y y' : Party G → M} (h : ∀ l ∉ G.C, y l = y' l) (z : Fq) :
    through y z = through y' z :=
  sum_congr rfl fun l hl => by rw [h l (mem_compl.1 hl)]
theorem through_apply {ι : Type} (y : Party G → ι → Fq) (z : Fq) (c : ι) : through y z c = through (fun l => y l c) z := by
  simp only [through, Finset.sum_apply, Pi.smul_apply]
/-- A polynomial of degree below `N - f` comes back from its values at the honest parties. -/
theorem through_eval (hG : G.Valid) (P : Fq[X]) (hP : P.natDegree < G.N - G.f) (z : Fq) :
    through (fun l : Party G => P.eval ((l.val + 1 : ℕ) : Fq)) z = P.eval z := by
  simp only [through, smul_eq_mul]
  exact Locks.lag_reproduces (fun j : Party G => ((j.val + 1 : ℕ) : Fq)) (ptq_inj hG) G.Cᶜ P (by rwa [card_honest hG]) z
theorem natDegree_lt_of {P : Fq[X]} {m n : ℕ} (h : P.degree < m) (hm : m ≤ n) (hn : 0 < n) : P.natDegree < n := by
  by_cases e : P = 0
  · rw [e, natDegree_zero]; exact hn
  · exact ((natDegree_lt_iff_degree_lt e).2 h).trans_le hm
/-- The shares of an opening give the opening. -/
theorem through_poly (hG : G.Valid) (v : Op) (coef : Fin G.f → Op) : through (fun l : Party G => poly v coef l) 0 = v := by
  funext c
  have h3 := hG.three
  rw [through_apply]
  simp only [poly_apply, ← eval_polyFq]
  rw [through_eval hG _ (natDegree_lt_of (polyFq_degree _ _) (by omega) (by omega))]
  simp [polyFq, eval_finset_sum]

/-! ## The locks -/
theorem opened_spec (r : Party G → Row G) (row : Party G → G.F → G.F)
    (h : ∀ b ∉ G.C, ∀ y, row b y = Locks.evalRow (r b) y) (y : G.F) :
    Locks.evalRow (opened row) y = ∑ b ∈ G.Cᶜ, Locks.lag G.x G.Cᶜ b 0 * Locks.evalRow (r b) y := by
  have ex : ∃ φ : Row G, ∀ y, Locks.evalRow φ y = ∑ b ∈ G.Cᶜ, Locks.lag G.x G.Cᶜ b 0 * row b y := by
    refine ⟨fun τ => ∑ b ∈ G.Cᶜ, Locks.lag G.x G.Cᶜ b 0 * r b τ, fun y => ?_⟩
    rw [sum_congr rfl fun b hb => by rw [h b (mem_compl.1 hb) y]]
    simp only [Locks.evalRow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun τ _ => by ring
  rw [opened, epsilon_spec ex y]
  exact sum_congr rfl fun b hb => by rw [h b (mem_compl.1 hb) y]
/-- If the deal counts the honest parties, they are its base. -/
theorem base_eq (hG : G.Valid) {d : Deal G} (h : d.counted = G.Cᶜ) : d.base = G.Cᶜ := by
  unfold Deal.base
  rw [h]
  refine filter_true_of_mem fun i hi => ?_
  rw [← card_honest hG]
  exact card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)

/-! ## Packed shares -/
theorem shareOf_zero {St : Views.Setting} (l : Fin St.N) : Views.shareOf (St := St) 0 (fun _ => 0) l = 0 := by
  funext idx
  have : ∀ m u j, Views.slotVal (St := St) 0 m u j = 0 := fun m u j => by unfold Views.slotVal; split <;> rfl
  simp [Views.shareOf, this]
theorem shareOf_sum {St : Views.Setting} {ι : Type} (I : Finset ι) (v : ι → Vec 5 Fq) (coins : ι → St.C → Views.Share St)
    (l : Fin St.N) :
    Views.shareOf (∑ i ∈ I, v i) (fun x => ∑ i ∈ I, coins i x) l = ∑ i ∈ I, Views.shareOf (v i) (coins i) l := by
  induction I using Finset.induction_on with
  | empty => simpa using shareOf_zero l
  | insert a I ha ih => simp only [sum_insert ha]; rw [shareOf_add, ih]
theorem shareOf_rot {St : Views.Setting} (g : ZMod 512) (v : Vec 5 Fq) (coins : St.C → Views.Share St) (l : Fin St.N) :
    Views.shareOf (rot g v) (fun x => rot g (coins x)) l = rot g (Views.shareOf v coins l) := shareOf_scale _ v coins l
set_option maxRecDepth 8000 in
theorem shareOf_response {St : Views.Setting} {ι : Type} [Fintype ι] (y s : ι → Vec 5 ℤ) (cy cs : ι → St.C → Views.Share St)
    (r : ι → ZMod 512) (c : Fin 256 → ℤ) (l : Fin St.N) :
    Views.shareOf (modq (∑ i, rot (r i) (y i) + scale c (∑ i, s i)))
        (fun x => ∑ i, rot (r i) (cy i x) + scale c (∑ i, cs i x)) l =
      ∑ i, rot (r i) (Views.shareOf (modq (y i)) (cy i) l) + scale c (∑ i, Views.shareOf (modq (s i)) (cs i) l) := by
  rw [Common.modq_add, Common.modq_scale, modq_sum, modq_sum, shareOf_add, shareOf_scale, shareOf_sum, shareOf_sum]
  exact congrArg (· + _) (sum_congr rfl fun i _ => by rw [modq_rot, shareOf_rot])
/-- The shares of the honest parties give the vector at the slots. -/
theorem atSlots_shareOf (hG : G.Valid) (hV : G.views.Valid) (z : Party G → Share G) (v : Vec 5 Fq)
    (coins : G.views.C → Share G) (h : ∀ l ∉ G.C, z l = Views.shareOf (St := G.views) v coins l) : atSlots z = v := by
  obtain ⟨-, hC, -, -, h1, h5, hν, hq, -⟩ := hV
  have h1' : 1 ≤ G.ν := h1
  have hν' : G.ν ≤ G.N - 2 * G.f := hν
  have h3 := hG.three
  funext idx
  have hm : idx.divNat.val < 5 := idx.divNat.isLt
  have hg : idx.divNat.val / G.ν < G.views.Gp := by
    show _ < (5 + G.ν - 1) / G.ν
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le h1').2 ?_)
    have := Nat.div_mul_le_self idx.divNat.val G.ν
    rw [Nat.succ_mul]; omega
  unfold atSlots
  rw [dif_pos hg]
  set j : Fin (G.views.Gp * 256) := finProdFinEquiv ((⟨_, hg⟩ : Fin G.views.Gp), idx.modNat) with hj
  let u : Fin G.views.ν := ⟨idx.divNat.val % G.ν, Nat.mod_lt _ h1'⟩
  have hdeg : (sharePoly v coins j).degree < (G.ν + G.f : ℕ) := by
    have e := Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin G.views.ν ⊕ G.views.C))) (bval v coins j)
      (bpt_injective hq).injOn
    rwa [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hC] at e
  rw [through_congr (y' := fun l : Party G => (sharePoly v coins j).eval ((l.val + 1 : ℕ) : Fq)) fun l hl => by
      rw [h l hl]; exact shareOf_eq_eval hq v coins l j,
    through_eval hG _ (natDegree_lt_of hdeg (by omega) (by omega))]
  have e : (sharePoly v coins j).eval (bpt (St := G.views) (Sum.inl u)) = bval v coins j (Sum.inl u) :=
    Lagrange.eval_interpolate_at_node _ (bpt_injective hq).injOn (mem_univ _)
  refine e.trans ?_
  show Views.slotVal (St := G.views) v j.divNat u j.modNat = v idx
  rw [hj, Freshet.Witness.HonestRun.divNat_fpf, Freshet.Witness.HonestRun.modNat_fpf]
  have hs : idx.divNat.val / G.ν * G.ν + idx.divNat.val % G.ν = idx.divNat.val := Nat.div_add_mod' _ _
  unfold Views.slotVal
  rw [dif_pos (show idx.divNat.val / G.ν * G.views.ν + u.val < 5 from hs.symm ▸ hm)]
  congr 1
  exact (congrArg (fun a : Fin 5 => finProdFinEquiv (a, idx.modNat)) (Fin.ext hs)).trans
    (Freshet.Witness.HonestRun.fpf_eta idx)
/-- **The shares of a response give the response.** -/
theorem atSlots_shares (hG : G.Valid) (hV : G.views.Valid) (z : Party G → Share G) (y s : Fin G.D → Vec 5 ℤ)
    (ey es : Fin G.D → Fin G.f → Share G) (r : Fin G.D → ZMod 512) (c : Fin 256 → ℤ)
    (h : ∀ l ∉ G.C, z l = ∑ i, rot (r i) (Packed.share (modq (y i)) (ey i) l) +
      scale c (∑ i, Packed.share (modq (s i)) (es i) l)) :
    atSlots z = modq (∑ i, rot (r i) (y i) + scale c (∑ i, s i)) := by
  refine atSlots_shareOf hG hV z _ (fun x => ∑ i, rot (r i) (Packed.share (modq (y i)) (ey i) x.1) +
    scale c (∑ i, Packed.share (modq (s i)) (es i) x.1)) fun l hl => ?_
  refine (h l hl).trans (Eq.trans ?_ (shareOf_response (St := G.views) y s
    (fun i x => Packed.share (modq (y i)) (ey i) x.1) (fun i x => Packed.share (modq (s i)) (es i) x.1) r c l).symm)
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => congrArg _ (packed_eq_shareOf hG _ _ l))
    (congrArg _ (sum_congr rfl fun i _ => packed_eq_shareOf hG _ _ l))
end Freshet.Dealing.Witness.Coordinator
