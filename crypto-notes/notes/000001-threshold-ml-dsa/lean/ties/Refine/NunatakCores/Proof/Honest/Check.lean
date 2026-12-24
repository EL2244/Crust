import Refine.NunatakCores.Statement.Honest
import Refine.NunatakCores.Proof.Sign
import Refine.SeedEngine.Proof.Relay.Codes
import Refine.SeedEngine.Proof.Plan.Codes
import Refine.SeedEngine.Proof.Terms.Pieces
import Fips204.Proof.Transform
/-! # Check passes on true tags -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)

theorem ntt_shift {w a e s : Rq} {r : Fq} (h : ∀ k : Fin 256, w[k] = a[k] + r * (intt (multiplyNTT e s))[k]) (k : Fin 256) :
    (ntt w)[k] = (ntt a)[k] + e[k] * (r * s[k]) := by
  have x : (ntt (intt (multiplyNTT e s)))[k] = e[k] * s[k] := by rw [Fips204.ntt_intt]; simp [multiplyNTT]
  rw [mul_left_comm, ← x, Fips204.ntt_eval, Fips204.ntt_eval, Fips204.ntt_eval, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; ring

theorem val_inF (x : Fq) : ((x.val : ℕ) : F) = inF x := by
  rw [inF, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val]
theorem inF_add (x y : Fq) : inF (x + y) = inF x + inF y := map_add (AdjoinRoot.of _) x y
theorem inF_mul (x y : Fq) : inF (x * y) = inF x * inF y := map_mul (AdjoinRoot.of _) x y

theorem slotF_eq (a : Vector Rq 5) (b : Vector Rq 6) (k : Fin 256) :
    slotF a b k = ∑ i : Fin 5, inF a[i][k] * genF ^ i.val + ∑ i : Fin 6, inF b[i][k] * genF ^ (5 + i.val) := by
  have ea : a.toList = List.ofFn fun i : Fin 5 => a[i] := List.ext_getElem (by simp) fun i _ _ => by
    rw [List.getElem_ofFn]; rfl
  have eb : b.toList = List.ofFn fun i : Fin 6 => b[i] := List.ext_getElem (by simp) fun i _ _ => by
    rw [List.getElem_ofFn]; rfl
  rw [slotF, ea, eb]
  simp [fOf, List.ofFn_succ, Fin.sum_univ_succ, ← val_inF, add_assoc]

theorem slotF_shift {ψ ξ s₁ : Vector Rq 5} {low ξ' s₂ : Vector Rq 6} {e : Rq}
    (h1 : ∀ i : Fin 5, ∀ k : Fin 256, ψ[i][k] = ξ[i][k] + 8 * (intt (multiplyNTT e s₁[i]))[k])
    (h2 : ∀ i : Fin 6, ∀ k : Fin 256, low[i][k] = ξ'[i][k] - 16 * (intt (multiplyNTT e s₂[i]))[k]) (k : Fin 256) :
    slotF (ψ.map ntt) (low.map ntt) k = slotF (ξ.map ntt) (ξ'.map ntt) k + inF e[k] * scaledF s₁ s₂ k := by
  rw [scaledF, slotF_eq, slotF_eq, slotF_eq, mul_add, Finset.mul_sum, Finset.mul_sum, add_add_add_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.getElem_fin, Vector.getElem_map]
    have := ntt_shift (h1 i) k
    simp only [Fin.getElem_fin] at this
    rw [this, inF_add, inF_mul]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.getElem_fin, Vector.getElem_map]
    have := ntt_shift (r := -16) (fun k => (h2 i k).trans (by ring)) k
    simp only [Fin.getElem_fin] at this
    rw [this, inF_add, inF_mul]; ring

theorem dot_range {l : List seed_engine.fq.F} (h : l.length = 256) (f : ℕ → F) :
    dot (elsF l) ((List.range 256).map f) = ∑ k : Fin 256, elF l[k.val]! * f k := by
  rw [dot, ← List.sum_ofFn]
  refine congrArg _ (List.ext_getElem (by simp only [elsF, List.length_zipWith, List.length_map, List.length_range, h, List.length_ofFn]; rfl)
    fun i h1 h2 => ?_)
  have hi : i < l.length := by rw [List.length_ofFn] at h2; omega
  simp only [elsF, List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_ofFn, getElem!_pos l i hi]

theorem bar_congr {places : List ℕ} {w w' : ℕ → K} (h : ∀ l ∈ places, w l = w' l) : bar places w = bar places w' := by
  refine List.map_congr_left fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rcases e : places[256 * i + a]? with _ | l
  · rfl
  · simp [h l (List.mem_of_getElem? e)]

theorem barred_congr {p : profile.Profile} (row : Row p) {w w' : ℕ → K} (h : ∀ i < 6144, w i = w' i) : barred p w = barred p w' := by
  refine List.flatMap_congr fun s _ => bar_congr fun l hl => h l ?_
  obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
  have hb := List.mem_range.1 hb
  have hx := (mem_inSlot.1 hx).1
  have := row.block_eq.1
  calc b * block p + x < (b + 1) * block p := by rw [Nat.succ_mul]; omega
    _ ≤ 4 * p.stages.val * block p := Nat.mul_le_mul_right _ hb
    _ = 4 * 1536 := by rw [mul_assoc, this]

theorem complete_holds : Complete := by
  intro sh s ξ s₁ ξ' s₂ W own sums ζ σ ht h1 h2 top add hσ z1 row z2 b
  obtain ⟨l1, l2, l3⟩ := Batch.fCoeffs_spec sums.1
  have lf : (fBytes sums.1).length = 32 := Batch.fBytes_length _
  have lk : (kBytes sums.2).length = 32 := le_length ..
  refine ⟨fCoeffs sums.1, ?_, ?_, ?_⟩
  · rw [List.take_left' lf, ← l1]
    exact Batch.Proof.Codes.unpackQ_pack l2
  · rw [l3, show own.1 + sums.1 = (own + sums).1 from rfl, add, z1, dot_range ht, dot_range ht]
    show _ + _ = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [slotF_shift h1 h2 k, hσ k k.isLt]; ring
  · rw [List.drop_left' lf, List.take_of_length_le lk.le, Batch.Proof.Terms.kOf_kBytes, show own.2 + sums.2 = (own + sums).2 from rfl, add, z2]
    show dot _ _ = dot _ _
    refine congrArg _ (barred_congr row fun i hi => ?_)
    rw [top, number_le, show 256 ^ 768 = 2 ^ 6144 by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul], Nat.mod_eq_of_lt (Nat.ofBits_lt_two_pow _),
      Nat.testBit_ofBits_lt _ _ hi]

end Refine.NunatakCores.Proof.Honest
