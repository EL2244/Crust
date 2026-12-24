import Complete.Defs
import Complete.Onto
/-! If s₁ is not zero in any slot, then t is uniform over the choice of A. -/
namespace MlDsa.Complete
open Skel Skel.Dist Classical Signer Signer.Spec
open Problems (Mat polysQ abar matLaw keyLaw flatT tOf unifNat tab)
open Sig.Polys (Rq coef matVec ofInts)
open Sig.Codec (ζ ζ_pow_256)

section
open Lean.Grind Sig.NP
attribute [local irreducible] Sig.sumTo polysQ
/-- The entries of s₁ generate the ring. -/
theorem bezout {s : Nat → Int} (h : Units s) : ∃ u : Nat → Rq, Sig.sumTo 4 (fun l => u l * polysQ s l) = 1 := by
  obtain ⟨c, hc⟩ := axiomOfChoice (r := fun k l => k < 256 → l < 4 ∧ slot ζ k (polysQ s l) ≠ 0) fun k => by
    by_cases hk : k < 256
    · exact (h k hk).imp fun _ a _ => a
    · exact ⟨0, fun a => absurd a hk⟩
  refine ⟨fun l => interp ζ fun k => if c k = l then (slot ζ k (polysQ s l))⁻¹ else 0,
    ext_slot ζ_pow_256 Pm.ζ_ord Pm.ne256 fun k hk => ?_⟩
  have H := isHom_slot ζ_pow_256 k
  rw [H.map_sumTo, H.map_one, Sig.sumTo_single 4 (c k) _ (hc k hk).1 fun l _ n => by
    rw [H.map_mul, slot_interp ζ_pow_256 Pm.ζ_ord Pm.ne256 _ hk, if_neg fun e => n e.symm, Lean.Grind.Semiring.zero_mul],
    H.map_mul, slot_interp ζ_pow_256 Pm.ζ_ord Pm.ne256 _ hk, if_pos rfl]
  exact Field.inv_mul_cancel (hc k hk).2
theorem matVec_onto {s : Nat → Int} (h : Units s) (v : Nat → Rq) : ∃ B : Mat, matVec B (polysQ s) = v := by
  obtain ⟨u, hu⟩ := bezout h
  refine ⟨fun r l => v r * u l, funext fun r => ?_⟩
  unfold matVec
  rw [Sig.sumTo_congr (g := fun l => v r * (u l * polysQ s l)) fun l _ => Sig.NP.mul_assoc .., Sig.sumTo_mul_left, hu]
  exact Lean.Grind.Semiring.mul_one _
end

section
open Finset Lat
open Rejected (Zq Idx app avg)
local instance : Inhabited Modular.Fq := ⟨0⟩
noncomputable def back (z : V 4) : List Modular.Fq := lst 4 fun i => FinSum.nat (z i).val
theorem nat_cast (x : Nat) : (FinSum.nat (((x : Int) : Zq).val) : Modular.Fq) = FinSum.nat x := Sig.ZP.ext (by
  have := val_cast x
  show ((x : Int) : Zq).val % 8380417 = x % 8380417
  omega)
theorem tOf_back (A : Mat) (s : Nat → Int) : tOf A s = back (toZ 4 (abar A (polysQ s))) := tab_lst 4 _ _ fun i => by
  have := i.2.2
  rw [show (256 * i.1.val + i.2.val) / 256 = i.1.val by omega, show (256 * i.1.val + i.2.val) % 256 = i.2.val by omega]
  exact ((nat_cast _).trans (Sig.ZP.ofNat_val ((abar A (polysQ s) i.1).coeff i.2))).symm
theorem flat_avg (G : List Modular.Fq → ℚ) : ((flatT.E G : ℚ) : ℝ) = avg univ fun z : V 4 => (G (back z) : ℝ) := by
  have card : (univ : Finset Zq).card = 8380417 := by rw [card_univ, ZMod.card]; rfl
  have h := draws_avg (ι := Idx 4) (n := 1024) (fun i => 256 * i.1 + i.2) (fun m => (⟨m / 256 % 4, by omega⟩, ⟨m % 256, by omega⟩))
    (fun i => by have := i.1.2; have := i.2.2; omega)
    (fun i => by have := i.1.2; have := i.2.2; exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    (fun m hm => by dsimp only; omega) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    (unifNat 8380417) 0 (fun x : Nat => ((x : Int) : Zq)) univ (fun _ _ => mem_univ _)
    (fun b _ => by
      have lt : b.val < 8380417 := ZMod.val_lt b
      rw [card, ← Rejected.Fips.cast_val b]
      exact point_nat (fun x : Nat => ((x : Int) : Zq))
        (fun y hy z => by have := Rejected.Fips.cast_inj z (by omega) (by omega); omega) lt)
    fun z => G (back z)
  rw [Fintype.piFinset_univ] at h
  rw [flatT, E_map, ← h]
  exact congrArg _ (E_congr _ fun v => congrArg G (tab_lst 4 _ _ fun i => (nat_cast _).symm))
theorem flat_add (M M' : Rejected.Mat 4 4) (y : V 4) :
    app (Rejected.flat (M + M')) y = app (Rejected.flat M) y + app (Rejected.flat M') y := funext fun j => by
  rw [Pi.add_apply]
  unfold app
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  refine congrArg (· * y i) ?_
  simp only [Rejected.flat, Rejected.nega, Pi.add_apply]
  split
  · rfl
  · exact neg_add _ _
theorem uniform : Uniform := fun s h G => by
  have e : ∀ A : Mat, tOf A s = back (app (Rejected.flat (rejA A)) (toZ 4 (polysQ s)) + toZ 4 fun i => polysQ s (4 + i)) := fun A => by
    rw [tOf_back, ← toZ_matVec, ← toZ_add]; rfl
  have a := mat_avg fun M => G (back (app (Rejected.flat M) (toZ 4 (polysQ s)) + toZ 4 fun i => polysQ s (4 + i)))
  rw [avg_onto (fun M : Rejected.Mat 4 4 => app (Rejected.flat M) (toZ 4 (polysQ s))) (fun a b => flat_add a b _) (fun v => ?_) _
    fun z => (G (back z) : ℝ), ← flat_avg] at a
  · simp only [e]
    exact Rat.cast_inj.1 a
  · obtain ⟨B, hB⟩ := matVec_onto h fun r => ofInts fun j => if c : r < 4 ∧ j < 256 then (v (⟨r, c.1⟩, ⟨j, c.2⟩)).val else 0
    refine ⟨rejA B, ?_⟩
    show app _ _ = v
    rw [← toZ_matVec, hB]
    refine funext fun i => ?_
    unfold Lat.toZ
    rw [Sig.Polys.coef_ofInts _ i.2.2, dif_pos ⟨i.1.2, i.2.2⟩]
    exact (cast_congr (Int.emod_emod _ _)).trans (Rejected.Fips.cast_val _)
end
end MlDsa.Complete
