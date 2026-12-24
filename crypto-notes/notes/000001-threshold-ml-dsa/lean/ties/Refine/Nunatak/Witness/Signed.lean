import Fips204.Proof.RoundTrips
import Fips204.Witness.Twin
import Fips204.Proof.Derived.Values
/-! # A signature under the key with ρ = 0 and all coefficients -4, by a run of Sign in the kernel -/
noncomputable section
namespace Refine.Nunatak.Witness.Fixed
open Fips204 Fips204.Twin
variable {p : Params}
/-- The key with ρ = 0 whose coefficients are η less the digits of E, and one run of Sign under it. -/
def fixedT (p : Params) (Z E : ℕ) (m : Bytes) : Bool :=
  matrix p (List.replicate 32 0) fun A => now E fun E =>
  tab p.l (fun _ => nttN Z (off p.eta 24 E)) fun h =>
  tab p.k (fun r => addN (inttN Z (dot (fun s => A (p.l * r + s)) h p.l)) (off p.eta 24 E)) fun t =>
  forceB (List.replicate 32 0 ++ enc p.k 10 fun r j => (val (t r) j + 4095) / 8192) fun pk => Twin.hash pk 64 fun tr =>
  now (bitlen (p.eta + p.eta)) fun c =>
  forceB (List.replicate 32 0 ++ List.replicate 32 0 ++ tr ++ enc p.l c (fun _ => dig 24 E) ++ enc p.k c (fun _ => dig 24 E) ++
    enc p.k 13 fun r j => now (val (t r) j) fun y => 4096 + (y + 4095) / 8192 * 8192 - y) fun sk =>
  Twin.hash (tr ++ m) 64 fun mu => signT p Z A sk mu (List.replicate 32 0) fun _ => true
theorem fixed_spec (hp : Stock p) {E m} (small : ∀ n, norm (U n p.eta fun _ => dig 24 E) ≤ p.eta) (h : fixedT p zetasN E m = true) :
    ∃ A s, expandA p real bnd (List.replicate 32 0) = some A ∧ verifyInternal p real bnd (pkEncode p (List.replicate 32 0)
      ((add ((matrixVectorNTT A ((modq (U p.l p.eta fun _ => dig 24 E)).map ntt)).map intt) (modq (U p.k p.eta fun _ => dig 24 E))).map
        (·.map fun r => (power2Round r).1))) m s = some true := by
  rw [fixedT] at h
  obtain ⟨A, hA, h⟩ := matrix_spec h
  simp only [tab_eq, forceB_eq, Twin.hash_eq, now_eq] at h
  have et : V p.k (cut p.k fun r => addN (inttN zetasN (dot (fun s => A (p.l * r + s)) (cut p.l fun _ => nttN zetasN (off p.eta 24 E)) p.l))
      (off p.eta 24 E)) = add ((matrixVectorNTT (M p.k p.l A) ((modq (U p.l p.eta fun _ => dig 24 E)).map ntt)).map intt)
        (modq (U p.k p.eta fun _ => dig 24 E)) := by
    rw [V_cut, V_add, V_intt, V_dot, V_cut, V_ntt (fun _ => off p.eta 24 E), V_off p.eta 24 fun _ => E, V_off p.eta 24 fun _ => E]
  generalize cut p.k _ = t at h et
  have eu (m : ℕ) : (U m p.eta fun _ => dig 24 E).toList.flatMap (bitPack · p.eta p.eta) =
      enc m (bitlen (p.eta + p.eta)) fun _ => dig 24 E :=
    (by rw [bitPack_fun]; rfl : _ = List.flatMap (packed _ fun x => ((p.eta : ℤ) - x).toNat) _).trans <|
    enc_eq _ (fun x => ((p.eta : ℤ) - x).toNat) _ _ fun r _ x _ => by simp [U]
  have e1 : ((V p.k t).map (·.map fun r => (power2Round r).1)).toList.flatMap (simpleBitPack · (2 ^ (bitlen (q - 1) - d) - 1)) = _ :=
    (by rw [simpleBitPack_fun]; rfl : _ = List.flatMap (packed _ Int.toNat) _).trans <| enc_eq _ Int.toNat _ (fun r j => (val (t r) j + 4095) / 8192) fun r hr x hx => by
      rw [val_V rfl r hr x hx, (power2_spec _).1]; simp
  have e0 : ((V p.k t).map (·.map fun r => (power2Round r).2)).toList.flatMap (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) = _ :=
    (by rw [bitPack_fun]; rfl : _ = List.flatMap (packed _ fun x => (((2 ^ (d - 1) : ℕ) : ℤ) - x).toNat) _).trans <|
    enc_eq _ (fun x => (((2 ^ (d - 1) : ℕ) : ℤ) - x).toNat) _
      (fun r j => 4096 + (val (t r) j + 4095) / 8192 * 8192 - val (t r) j) fun r hr x hx => by
      rw [val_V rfl r hr x hx, (power2_spec _).2]; simp
  rw [bitlens.2.1] at e1
  rw [bitlens.2.2.2.2.2.2.1] at e0
  rw [← e1, ← e0, ← eu, ← eu] at h
  let pk := pkEncode p (List.replicate 32 0) ((V p.k t).map (·.map fun r => (power2Round r).1))
  let S : Secret p := ⟨List.replicate 32 0, List.replicate 32 0, real.h pk 64, U p.l p.eta fun _ => dig 24 E,
    U p.k p.eta fun _ => dig 24 E, (V p.k t).map (·.map fun r => (power2Round r).2)⟩
  have range (i : Fin p.k) (j : Fin 256) : -4096 < S.t0[i][j] ∧ S.t0[i][j] ≤ 4096 := by
    simp only [S, Fin.getElem_fin, Vector.getElem_map]; exact (power2Round_spec _).2.2.2
  have back : skDecode p (skEncode p S) = S :=
    skDecode_skEncode hp _ ⟨List.length_replicate, List.length_replicate, h_length _ _⟩ (small _) (small _) range
  have rho : part (skEncode p S) 0 32 = List.replicate 32 0 :=
    (show ∀ b, part b 0 32 = (skDecode p b).rho from fun b => by rw [skDecode_form]) _ |>.trans (congrArg Secret.rho back)
  replace h : signT p zetasN A (skEncode p S) (real.h (real.h pk 64 ++ m) 64) (List.replicate 32 0) (fun _ => true) = true := by
    simp only [S, pk, skEncode_form, pkEncode_form]; exact h
  obtain ⟨s, es, -⟩ := sign_spec hp (rho ▸ hA) h
  refine ⟨_, s, hA, ?_⟩
  rw [← et, verifyInternal]
  refine accepts hp ?_ ?_ es
  · exact skEncode_length _ List.length_replicate List.length_replicate (h_length _ _)
  · unfold Paired
    rw [back]
    exact ⟨_, hA, small _, small _, by rw [← et], by rw [← et], rfl⟩
def eights : ℕ := mkq fun _ => 8
set_option maxRecDepth 100000 in
theorem fixed_check : fixedT ml65 zetasN eights [0, 0] = true := by decide +kernel
theorem eights_dig {x : ℕ} (h : x < 256) : dig 24 eights x = 8 :=
  (by decide +kernel : ∀ x < 256, dig 24 eights x = 8) x h
attribute [local irreducible] eights in
theorem eights_eq (n : ℕ) : (U n 4 fun _ => dig 24 eights) = Vector.replicate n (Vector.replicate 256 (-4)) :=
  Vector.ext fun i hi => Vector.ext fun j hj => by simp [U, eights_dig hj]
/-- Some signature verifies under that key. -/
theorem signed : ∃ k : Derived.Key, k.rho = 0 ∧ k.s = (fun _ => -4, fun _ => -4) ∧
    expandA ml65 real bnd (List.ofFn k.rho) = some k.A ∧ ∃ s, verifyInternal ml65 real bnd k.pk [0, 0] s = some true := by
  obtain ⟨A, s, hA, v⟩ := fixed_spec (p := ml65) Derived.stock65 (fun n => (norm_le _ _).2 fun i j => by
    rw [show ml65.eta = 4 from rfl, eights_eq]; simp) fixed_check
  have z : List.ofFn (0 : Common.Rho) = List.replicate 32 0 := List.ofFn_const 32 0
  refine ⟨⟨0, A, U 5 4 fun _ => dig 24 eights, U 6 4 fun _ => dig 24 eights⟩, rfl, ?_, z ▸ hA, s, ?_⟩
  · simp only [Derived.Key.s, eights_eq]
    exact Prod.ext (funext fun i => by simp [toVec]) (funext fun i => by simp [toVec])
  · rw [Derived.Key.pk, z]; exact v

end Refine.Nunatak.Witness.Fixed
