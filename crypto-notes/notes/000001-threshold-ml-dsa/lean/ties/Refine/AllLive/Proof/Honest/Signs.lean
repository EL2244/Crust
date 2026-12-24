import Refine.AllLive.Statement.Honest
import Refine.AllLive.Proof.Honest.Near
import Refine.AllLive.Proof.Combine
import Refine.AllLive.Proof.Base
/-! # Small noise gives a signature -/
noncomputable section
namespace AllLive.Tie
open Classical Finset Common
open AllLive (Row Record rows shift)
open Fips204 (ml65 toVec)
variable {r : Row}

theorem polys_ext {n : ℕ} {α : Type} {v w : Vector (Vector α 256) n} (h : toVec v = toVec w) : v = w := by
  ext l hl i hi
  have := congrFun h (finProdFinEquiv (⟨l, hl⟩, ⟨i, hi⟩))
  simpa [toVec, finProdFinEquiv, Fin.divNat, Fin.modNat, Nat.add_mul_div_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] using this
/-- The verifier's value in Combine. -/
theorem approximation_eq (O : Oracles) (rec : Record r) (c : Fin 256 → ℤ) (z : Vec 5 Fq) :
    toVec (Fips204.approximation ml65 (hat (O.mat rec.rho)) (Fips204.centre (polys z)) (.ofFn c)
      (Fips204.pkDecode ml65 (pkBytes rec)).2) = (O.mat rec.rho).app z - scale c (scaleUp rec.t1) := by
  refine (Fips204.toVec_sub _ _).trans ?_
  rw [← Fips204.app_toMat, ← Fips204.scale_toPK (hat (O.mat rec.rho)), toPK_pkBytes, toMat_hat, Fips204.toVec_eq,
    Fips204.flat_centre, ← Fips204.toVec_eq, toVec_polys, modq_centred,
    show (Vector.ofFn c).get = c from funext fun k => by simp [Vector.get_eq_getElem]]
  rfl
theorem high_of_near {x : Fq} {w : ZMod 16} {e : ℤ} (h : x = 523776 * (w.val : Fq) + e) (he : |e| < 261888) :
    useHint false x = w := by
  have z : ∀ w : ZMod 16, decompose (523776 * (w.val : Fq)) = ((w.val : ℤ), (0 : ℤ)) := by decide +kernel
  rw [h, high_stable _ _ (by rw [z]; have := abs_lt.1 he; omega), useHint_form, z]
  simp
theorem combine_some (O : Oracles) (rec : Record r) (p : Picked) (z : Vec 5 Fq) (e : Vec 6 ℤ)
    (hv : ∀ i, ((O.mat rec.rho).app (z + Rime.shiftOf p.C.shift) - scale p.c (scaleUp rec.t1)) i =
      523776 * ((p.C.w1 p.j i).val : Fq) + e i)
    (h1 : size (centred (z + Rime.shiftOf p.C.shift)) < 524288 - 196) (h2 : ∀ i, |e i| < 523776)
    (h3 : #{i | 261888 ≤ |e i|} ≤ 55) : (signatureOf O rec p z).isSome := by
  unfold signatureOf Refine.Mldsa.assembleOn
  rw [← approximation_eq] at hv
  generalize z + Rime.shiftOf p.C.shift = z at *
  generalize p.C.w1 p.j = w at *
  generalize Fips204.approximation ml65 _ _ _ _ = x at hv
  have h : toVec (Fips204.hintFor ml65 (polys fun i => ((w i).val : ℤ)) x) = fun i => decide (useHint false (toVec x i) ≠ w i) := by
    funext i
    have p := congrFun (toVec_polys fun i => ((w i).val : ℤ)) i
    have b (y : Fq) : Fips204.highBits ml65 y = (useHint false y).val := by
      rw [← Fips204.useHint_eq (p := ml65) rfl]; simp [Fips204.useHint, Fips204.highBits]
    simp only [toVec, Fin.getElem_fin] at p
    simp only [toVec, Fips204.hintFor, Fin.getElem_fin, Vector.getElem_zipWith, p, b, ne_eq, Nat.cast_inj,
      (ZMod.val_injective 16).eq_iff]
    exact decide_eq_decide.2 Iff.rfl
  dsimp only
  generalize Fips204.hintFor ml65 _ x = y at h
  refine Option.isSome_iff_exists.2 ⟨_, if_pos ⟨polys_ext ?_, ?_, ?_⟩⟩
  · funext i
    have f : toVec y i = true ↔ useHint false (toVec x i) ≠ w i := by rw [h]; exact decide_eq_true_iff
    have b := useHint_back (hv i) (abs_lt.1 (h2 i)).1 (abs_lt.1 (h2 i)).2 f
    rw [toVec_polys]
    simp only [toVec, Fin.getElem_fin] at b
    simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, Fips204.useHint_eq (p := ml65) rfl, b]
  · rw [Fips204.norm_eq_size, Fips204.flat_centre, ← Fips204.toVec_eq, toVec_polys]; exact h1
  · rw [← Fips204.weight_toVec, h]
    refine le_trans (card_le_card fun i hi => ?_) h3
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, not_lt.1 fun c => of_decide_eq_true hi.2 (high_of_near (hv i) c)⟩

/-- The verifier's value at the plain sums. -/
theorem equation (O : Oracles) (v : Drawn r) (h : v.Keyed O) (k) (p : Picked) (u : Vec 5 Fq) :
    (O.mat v.record.rho).app (modq (v.sum k p).1 + u) - scale p.c (scaleUp v.record.t1) = v.opened O k + (O.mat v.record.rho).app u +
      modq (v.rounding O k - (v.sum k p).2 + scale p.c v.record.t0) := by
  have e : image (O.mat v.record.rho) (v.sum k p) =
      ∑ i, image (O.mat v.record.rho) (v.y i k) + (scale p.c (scaleUp v.record.t1) + scale p.c (modq v.record.t0)) := by
    rw [← scale_add, ← tOf, h, Drawn.sum, image_add, image_sum, shift, image_scale]
  rw [modq_add, modq_sub, Drawn.rounding, modq_centred, modq_scale, app_add, eq_sub_of_add_eq e]
  abel
theorem small_some {O : Oracles} {v : Drawn r} (h : v.Keyed O) {k p} (hp : v.pick O k = some p) (s : v.Small O k p) :
    (signatureOf O v.record p (modq (v.sum k p).1)).isSome := by
  obtain ⟨j, -, ep⟩ := Option.map_eq_some_iff.1 hp
  have near := fun i => (Near.near (O.mat v.record.rho) r.hid (v.opened O k) p.j i).2
  rw [show Rime.cells (O.mat v.record.rho) r.hid (v.opened O k) = p.C by rw [← ep]; rfl] at near
  choose δ small e using near
  have lt (i) : |v.gap O k p i + δ i| ≤ |v.gap O k p i| + 200 := (abs_add_le _ _).trans (by linarith [small i])
  refine combine_some O v.record p _ (fun i => v.gap O k p i + δ i) (fun i => ?_) s.1 (fun i => (lt i).trans_lt (s.2.1 i))
    (le_trans (card_le_card fun i hi => ?_) s.2.2)
  · rw [equation O v h, Pi.add_apply, e, Drawn.gap]
    simp only [modq, Pi.add_apply, Pi.sub_apply]
    push_cast; ring
  · rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (lt i)⟩
theorem signs : Signs := fun O r v h k hk p hp s => by
  have hp : v.pick O k = some p := hp
  rw [Drawn.signature, List.findSome?_isSome_iff]
  exact ⟨k, hk, by rw [hp, Option.bind_some]; exact small_some h hp s⟩
theorem valid : Valid := by
  intro φ O r seeds coins fresh ctx msg v hv σ hs
  have mu : v.mu = muOf φ O v.record ctx msg := by
    unfold plainRun at hv
    simp only [Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨d, -, c, -, f, -, rfl⟩ := hv
    dsimp only
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some hs
  obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.1 hk
  rw [Drawn.pick, mu] at hp
  exact combines φ O r v.record ctx msg _ p _ σ hp hk
theorem rounds : Rounds := fun _ r hr _ _ => Near.rounds r (by have := (tame hr).bits; omega) _
end AllLive.Tie
