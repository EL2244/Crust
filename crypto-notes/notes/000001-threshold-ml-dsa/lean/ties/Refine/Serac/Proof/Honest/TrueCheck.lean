import Refine.Serac.Proof.Honest.Points
import Refine.NunatakCores.Proof.Honest.Check
/-! # Check holds on true replies -/
noncomputable section
namespace Refine.Serac.Proof.Honest.Tru
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE slotOf slotF byPlace scaledF)
open Refine.NunatakCores.Proof.Honest (mem_listed sum_listed two two_xor two_inj fold_bits pr_sum of_weight of_lane)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms (entry)
open Common (Bytes Vec scale)
open Fips204 (Rq ntt intt multiplyNTT)
variable {g : key.Group} {S O : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {h : ℕ → Holding} {v : Values}

theorem entry_add {n : ℕ} (ψ : Vec n Fq) (r : Fin n) (k : Fin 256) :
    (byPlace n (entry ψ))[r][k] = ψ (finProdFinEquiv (r, k)) := by
  have e : (finProdFinEquiv (r, k)).val = 256 * r.val + k.val := by simp [finProdFinEquiv]; ring
  simp only [byPlace, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [Terms.Proof.entry_of_lt _ (e ▸ (finProdFinEquiv (r, k)).2)]
  exact congrArg ψ (Fin.ext e.symm)

theorem scale_at {n : ℕ} (c : Rq) (s : Vec n Fq) (r : Fin n) (k : Fin 256) :
    scale (chal c) s (finProdFinEquiv (r, k)) = (intt (multiplyNTT (ntt c) ((byPlace n (entry s)).map ntt)[r]))[k] := by
  rw [show ((byPlace n (entry s)).map ntt)[r] = ntt (byPlace n (entry s))[r] by simp, Fips204.intt_multiply]
  have d : (finProdFinEquiv (r, k)).divNat = r := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, k))
  have m : (finProdFinEquiv (r, k)).modNat = k := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, k))
  simp only [scale, Common.ringMul, d, m, Fips204.ringProduct, Fin.getElem_fin, Vector.getElem_ofFn, Terms.Proof.cast_chal]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := entry_add s r e
  simp only [Fin.getElem_fin] at this
  rw [this]

theorem slot_low (c : Rq) (k : Fin 256) : slotF (byPlace 5 0) ((byPlace 6 (entry (v.low c))).map ntt) k =
    slotF (byPlace 5 0) ((byPlace 6 (entry v.ξ)).map ntt) k +
      inF (ntt c)[k] * (slotF (byPlace 5 0) ((byPlace 6 (entry v.s₂)).map ntt) k * inF (-16)) := by
  simp only [NunatakCores.Proof.Honest.slotF_eq]
  have z : ∑ i : Fin 5, inF (byPlace 5 (0 : ℕ → Fq))[i][k] * genF ^ i.val = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [byPlace, inF]
  rw [z, zero_add, zero_add, zero_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := NunatakCores.Proof.Honest.ntt_shift (w := (byPlace 6 (entry (v.low c)))[i]) (a := (byPlace 6 (entry v.ξ))[i]) (e := ntt c)
    (s := ((byPlace 6 (entry v.s₂)).map ntt)[i]) (r := -16) (fun e => by
      rw [entry_add, entry_add, ← scale_at]
      simp only [Values.low, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply]
      ring) k
  simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢
  rw [this, Terms.Proof.inF_add, Terms.Proof.inF_mul, Terms.Proof.inF_mul]
  ring

theorem low_read (c : Rq) : (byPlace 6 fun l => (((List.ofFn fun i => (v.low c i).val)[l]! : ℕ) : Fq)) = byPlace 6 (entry (v.low c)) := by
  refine Vector.ext fun r hr => Vector.ext fun k hk => ?_
  simp only [byPlace, Vector.getElem_ofFn]
  have lt : 256 * r + k < 6 * 256 := by omega
  rw [Terms.Proof.entry_of_lt _ lt, getElem!_pos _ _ (by rw [List.length_ofFn]; exact lt), List.getElem_ofFn, ZMod.natCast_zmod_val]

theorem els_at {l : List seed_engine.fq.F} {i : ℕ} (h : i < l.length) : (elsF l)[i]! = elF l[i]! := by
  rw [elsF, getElem!_pos (List.map _ _) _ (by rw [List.length_map]; exact h), List.getElem_map, getElem!_pos l _ h]

theorem regroup (K A B c r : F) : K * A + K * (B * r) * c = K * (A + c * (B * r)) := by ring

theorem check_true (t : Team g S sh layer) (first : g.profile.kind = .First) (tg : Tagged g S sh h v) {c : Rq} {k : Shown} (hc : k.c = c)
    (shows : v.Shows g.profile.scale.val k) {l : ℕ} (hl : l ∈ members S) {own sums : F × K}
    (e : own + sums = (sumOver S (fun j => (elF (h j).a.zeta.val[(listed S).idxOf l]!.1 +
        dot (elsF (((sh j).sigmas.val.drop (256 * l)).take 256)) ((ntt c).toList.map inF)) * inF (weight pointQ 0 S j)) + elF (h l).a.shown.1,
      sumOver S (fun j => elK (h j).a.zeta.val[(listed S).idxOf l]!.2 * weight (pointE (deg g.profile.cores)) 0 S j) + elK (h l).a.shown.2)) :
    Check (sh l) k own sums := by
  have row := t.row
  have sz := row.sizes
  have card : f g.profile < (members S).card := by rw [t.signers.1]; omega
  obtain ⟨a, b, σ⟩ := tg l hl
  have lN := t.signers.lt hl
  have tag : tagged g.profile = N g.profile := if_pos first
  have sl : ∀ j ∈ members S, (sh j).sigmas.val.length = N g.profile * 256 := fun j hj => by
    have := (t.own j hj).2.2.sigmas.1
    rwa [t.group hj, tag] at this
  have tl : (sh l).tag.1.val.length = 256 := by
    have := (t.own l hl).2.2.tag.1
    rw [t.group hl, tag] at this
    rw [this, Nat.min_eq_left (by omega)]
  subst hc
  constructor
  · have lies := a.add (Lies.sum Finset.univ fun (s : Fin 256) _ => (σ s s.2).mul_const (inF (ntt k.c)[s]))
    have val := rebuildF lies card
    rw [show own.1 + sums.1 = (own + sums).1 from rfl, e, shows.2.1, low_read, NunatakCores.Proof.Honest.dot_range tl]
    dsimp only
    rw [sumOver, Finset.sum_congr rfl (g := fun j => inF (weight pointQ 0 S j) * (elF (h j).a.zeta.val[(listed S).idxOf l]!.1 +
      ∑ s : Fin 256, (elsF (sh j).sigmas.val)[256 * l + s.val]! * inF (ntt k.c)[s])) fun j hj => ?_, val, tagQ,
      NunatakCores.Proof.Honest.dot_range tl, add_right_comm, sub_add_cancel, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [slot_low, els_at (by rw [tl]; exact s.2)]
      exact regroup ..
    · have len := sl j hj
      rw [NunatakCores.Proof.Honest.dot_sigmas _ _ _ (by rw [len]; nlinarith), mul_comm]
      refine congrArg (fun y => _ * (_ + y)) (Finset.sum_congr rfl fun s _ => ?_)
      have lt : 256 * l + s.val < (sh j).sigmas.val.length := by rw [len]; have := s.2; nlinarith
      rw [els_at lt]
  · have val := rebuildK row t.signers.2 b card
    rw [show slotE g.profile.cores 0 = 0 from if_pos rfl] at val
    rw [show own.2 + sums.2 = (own + sums).2 from rfl, e, shows.1]
    dsimp only
    rw [sumOver, Finset.sum_congr rfl fun j _ => mul_comm _ _, val, sub_add_cancel, tagK]

end Refine.Serac.Proof.Honest.Tru
