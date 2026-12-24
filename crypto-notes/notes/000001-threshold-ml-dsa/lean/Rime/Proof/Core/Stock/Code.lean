import Rime.Proof.Core.Stock.Plan
import Standards.Fips204.Lemmas.Encoding
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function Common Common.Standard
open Shared.Games.Groups.Stock (padded padded_self)
open Standards.Fips204 (ParameterSet ML_DSA_87 Within ones sigDecode_sigEncode)

theorem flat_polys {S : Type} {n : ℕ} (v : Fin (n * 256) → S) : flat (polys v) = v := funext fun c => by
  simp only [flat, polys, Fin.getElem_fin, Vector.getElem_ofFn]
  exact congrArg v (finProdFinEquiv.apply_symm_apply c)
theorem count_ofFn : ∀ {n : ℕ} (f : Fin n → Bool), (List.ofFn f).count true = ∑ i, if f i then 1 else 0
  | 0, _ => rfl
  | n + 1, f => by rw [List.ofFn_succ, List.count_cons, count_ofFn, Fin.sum_univ_succ, add_comm]; simp
theorem ones_polys {n : ℕ} (h : Vec n Bool) : ones (polys h) = #{i | h i} := by
  rw [card_filter, ← count_ofFn, ofFn_polys, List.count_flatMap, ones, ← Vector.sum_toList, Vector.toList_map]
  generalize polys h = v
  rw [show v.toList = (List.finRange n).map (v[·]) from List.ext_getElem (by simp) (by simp), List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i _ => Vector.count_toList.symm)
theorem within_polys {n : ℕ} {z : Vec n ℤ} {a b : ℤ} (i : Fin n) : (∀ c, a ≤ z c ∧ z c ≤ b) → Within a b (polys z)[i] :=
  fun h j => by simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn]; exact h _
theorem decode_encode (P : ParameterSet) (c) (z : Vec P.ℓ ℤ) (h : Vec P.k Bool) (ok) :
    Standard.sigDecode P (toBytes (Standards.Fips204.sigEncode c (polys z) (polys h) ok).toList) =
      some (toBytes c.toList, fun i => (z i : Fq), h) := by
  have d := sigDecode_sigEncode c _ _ ok
  generalize Standards.Fips204.sigEncode c _ _ ok = σ at d ⊢
  have f (p) : Standards.first _ (ofBytes (toBytes σ.toList)) p = σ := Vector.toList_inj.1 (by
    rw [Standards.toList_first, List.take_of_length_le (by simp [ofBytes, toBytes])]; simp [ofBytes, toBytes, Function.comp_def])
  rw [Standard.sigDecode, Seal.wrap_eq, dif_pos (by rw [toBytes, List.length_map, Vector.length_toList])]
  simp only [f, d, Option.map_some, flat_polys]
theorem sigEncode_eq (ct z h ok) : sigEncode ct z h =
    toBytes (Standards.Fips204.sigEncode (P := ML_DSA_87) (padded _ ct) (polys z) (polys h) ok).toList :=
  (Seal.wrap_eq _).trans (dif_pos ok)
theorem in_range {z : Vec 7 ℤ} (hz : size z < 524288 - 120) (c) : -((2 ^ 19 - 1 : ℕ) : ℤ) ≤ z c ∧ z c ≤ (2 ^ 19 : ℕ) := by
  have := (le_sup (f := fun i => (z i).natAbs) (mem_univ c)).trans_lt hz
  omega
theorem decodes : Decodes := fun ct z h l hz hh => by
  have d := decode_encode ML_DSA_87 (padded _ ct) (centred z) h
    ⟨fun i => within_polys i (in_range hz), (ones_polys h).le.trans hh⟩
  have e : (fun i => (centred z i : Fq)) = z := funext fun i => ZMod.coe_valMinAbs _
  rewrite [← sigEncode_eq, padded_self (n := ML_DSA_87.lam / 4) l] at d
  exact d.trans (congrArg (fun z => some (ct, z, h)) e)
end Shared.Games.Roster.Core.Stock
