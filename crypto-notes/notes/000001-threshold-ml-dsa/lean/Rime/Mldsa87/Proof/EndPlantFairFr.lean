import Common.Tools.Encoding
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndPlantDefs
import Rime.Mldsa87.Proof.EndPlantWorld
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ}

theorem w1Encode_one {w w' : Vec 8 (ZMod 16)} (h : w1Encode w = w1Encode w') : w = w' :=
  funext fun i => ZMod.val_injective _ (congrFun (bitPack_inj (by decide) (fun i => ZMod.val_lt (w i))
    (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))) i)
theorem ptB_one {x x' : Pt ρ} (e : x.1 = x'.1) (h : ptB x = ptB x') : x = x' := by
  unfold ptB at h; rw [e] at h; exact Prod.ext e (w1Encode_one (List.append_cancel_left h))
theorem point_w1 {d : Data ρ} {x : Pt ρ} {y : Fin ρ.K → Offsets} {u : Mixes ρ} {k : Fin ρ.K}
    (h : pointsOf d x.1 y u k = ptB x) : (cells d.A ρ.hidden (aim d.A d.a.total k (y k) (u k))).w1 = x.2 := by
  unfold pointsOf Stamped.pointAt ptB at h; exact w1Encode_one (List.append_cancel_left h)
theorem spot_some {d : Data ρ} {c : Coins ρ} {xs : Fin ρ.K → Bytes} {y : Bytes} {k : Fin ρ.K} (h : spot d c xs y = some k) :
    xs k = y := by
  unfold spot at h; split_ifs at h with e
  cases h; exact e.choose_spec.2.2
theorem spot_ne {d : Data ρ} {c : Coins ρ} {xs : Fin ρ.K → Bytes} {y : Bytes} (h : spot d c xs y ≠ none) : ∃ k, xs k = y := by
  cases e : spot d c xs y with
  | none => exact (h e).elim
  | some k => exact ⟨k, spot_some e⟩

section
open MeasureTheory
variable {n : ℕ} {β γ : Type}
theorem each_marginal [Fintype β] (P : Fin n → PMF β) (k : Fin n) : (each n P).map (· k) = P k := by
  ext a
  rw [PMF.map_apply, tsum_fintype]
  simp only [each_apply]
  have key : ∑ v : Fin n → β, (if a = v k then ∏ i, P i (v i) else 0) =
      ∏ i, ∑ b, (if i = k then (if b = a then P i b else 0) else P i b) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : a = v k
    · rw [if_pos h]; refine Finset.prod_congr rfl fun i _ => ?_
      by_cases e : i = k
      · subst e; rw [if_pos rfl, if_pos h.symm]
      · rw [if_neg e]
    · rw [if_neg h]; symm; exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_pos rfl, if_neg (Ne.symm h)])
  have rest : ∏ i ∈ univ.erase k, ∑ b, (if i = k then (if b = a then P i b else 0) else P i b) = 1 :=
    Finset.prod_eq_one fun i hi => by
      simp only [if_neg (Finset.ne_of_mem_erase hi)]; exact (tsum_fintype _).symm.trans (P i).tsum_coe
  rw [key, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), rest]
  simp
variable [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
theorem unif_each_any (n : ℕ) : unif (Fin n → β) = each n fun _ => unif β := by
  ext v
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]
theorem unif_marginal (k : Fin n) : (unif ((Fin n → β) × γ)).map (fun e => e.1 k) = unif β := by
  have e (s : Fin n → β) : ((unif γ).map (s, ·)).map (fun e => e.1 k) = PMF.pure (s k) :=
    (PMF.map_comp ..).trans (PMF.map_const ..)
  rw [unif_prod, PMF.map_bind]
  simp only [e]
  exact (show _ = (unif (Fin n → β)).map (· k) from rfl).trans (by rw [unif_each_any, each_marginal])
theorem some_place (P : Fin n → β → Prop) {ε : ℝ≥0∞} (h : ∀ k, (unif β).toOuterMeasure {b | P k b} ≤ ε)
    (I : Fintype ((Fin n → β) × γ)) (N : Nonempty ((Fin n → β) × γ)) (S : Set ((Fin n → β) × γ))
    (hS : ∀ e ∈ S, ∃ k, P k (e.1 k)) : (@unif _ I N).toOuterMeasure S ≤ n * ε := by
  rw [unif_inst I (instFintypeProd _ _) N N]
  have sub : S ⊆ ⋃ k, (fun e : (Fin n → β) × γ => e.1 k) ⁻¹' {b | P k b} := fun e he => Set.mem_iUnion.2 (hS e he)
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simp only [← PMF.toOuterMeasure_map_apply, unif_marginal]
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end

theorem ratio_le (a b : ℕ) {n : ℕ} (h : 2 ^ (a + b) ≤ n) : ((2 ^ a : ℕ) : ℝ≥0∞) / n ≤ 1 / 2 ^ b := by
  refine (ENNReal.div_le_div_left (Nat.cast_le.2 h) _).trans_eq ?_
  rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.mul_div_mul_left 1 (2 ^ b)
    (c := 2 ^ a) (by positivity) (by finiteness), mul_one]
def Hits (A : Mat) (P : Parts ρ) (w1 : Vec 8 (ZMod 16)) (k : Fin ρ.K) (u : Digits ρ) (y : Offsets) : Prop :=
  (cells A ρ.hidden (aim A P k y u)).w1 = w1
theorem offsets_rare (G : Given) {A : Mat} (hA : Lat.Good ρ.V A) (P : Parts ρ) (w1 : Vec 8 (ZMod 16)) (k : Fin ρ.K) :
    (unif (Digits ρ × Offsets)).toOuterMeasure {p | Hits A P w1 k p.1 p.2} ≤ 1 / 2 ^ 535 := by
  have hF (v : Vec 8 Fq) : #{y : Offsets | (cells A ρ.hidden (A.app (modq y.vec) + v)).w1 = w1} ≤ 2 ^ 12 :=
    G.fresh.2 A ρ.hidden v w1 hA.2
  have c : 2 ^ (12 + 535) ≤ Fintype.card Offsets := G.fresh.1.le.trans_eq (@Fintype.card_congr _ _ (_) (_) (Equiv.refl _))
  rw [unif_prod, PMF.toOuterMeasure_bind_apply]
  have one (u : Digits ρ) : ((unif Offsets).map (u, ·)).toOuterMeasure {p | Hits A P w1 k p.1 p.2} ≤ 1 / 2 ^ 535 := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
    refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.2 (le_trans (le_of_eq ?_) (hF (P.1 k + mix u P.2)))) _)
      (ratio_le 12 535 c)
    refine Fintype.card_of_subtype _ fun y => ?_
    simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, Set.mem_setOf_eq, Hits, aim, add_assoc]
  refine (ENNReal.tsum_le_tsum fun u => mul_le_mul' le_rfl (one u)).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem claim_place {ω : Whole} {tk : Fin T} {d : Data ρ} {x : Pt ρ} {e : Ent ρ} (h : claimOf ω tk d x e ≠ none) :
    ∃ k, Hits d.A d.a.total x.2 k (e.1 k).1 (e.1 k).2 := by
  unfold claimOf at h; split_ifs at h
  · exact (spot_ne h).imp fun k hk => point_w1 (d := d) (x := x) (y := fun k => (e.1 k).2) (u := fun k => (e.1 k).1) (k := k) hk
  · exact (h rfl).elim
theorem claimOf_fair (G : Given) (ω : Whole) (tk : Fin T) (d : Data ρ) :
    Plant.Fair (Prod.fst : Pt ρ → Dig) (ρ.K / 2 ^ 535 : ℝ) (claimOf ω tk d) := by
  refine ⟨fun x => ?_, fun x x' e k l h h' => ?_⟩
  · by_cases c : Lat.Good ρ.V d.A ∧ Named tk x.1 (ω.1 (head x.1))
    · refine (some_place (β := Digits ρ × Offsets) (γ := Coins ρ) (fun k p => Hits d.A d.a.total x.2 k p.1 p.2)
        (offsets_rare G c.1 d.a.total x.2) _ _ _ fun e he => claim_place he).trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos (pow_pos two_pos _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, mul_one_div]
    · have z : {e | claimOf ω tk d x e ≠ none} = ∅ := Set.eq_empty_of_forall_notMem fun e he => he (if_neg c)
      rw [z, MeasureTheory.measure_empty]; exact zero_le
  · unfold claimOf at h h'
    split_ifs at h h' with c c'
    have a := spot_some h
    have b := spot_some h'
    rw [← l] at b
    exact ptB_one l (a.symm.trans b)
end Rime.Mldsa87.Ideal
