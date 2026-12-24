import Refine.RangeKeys.Proof.Drawn.Run
import Fips204.Proof.Claims
/-! # The attempt of the run on the real hashes is quiet -/
noncomputable section
namespace Refine.RangeKeys.Drawn
open Common Rust Fips204.Twin ShortLived
open Fips204 (ml65 toMat)

theorem times_spec {A x : ℕ → ℕ} {k} (h : times zetasN A x k = true) :
    ∃ g, vecN 6 g = (toMat (M 6 5 A)).app (vecN 5 x) ∧ k g = true := by
  rw [times, tab_eq, tab_eq] at h
  exact ⟨_, (vecN_cut _).trans (vecN_app A x), h⟩
theorem tab_spec {n : ℕ} {f : ℕ → ℕ} {k} {v : Vec n Fq} (e : vecN n f = v) (h : tab n f k = true) : ∃ g, vecN n g = v ∧ k g = true :=
  ⟨_, (vecN_cut f).trans e, (tab_eq f k).symm.trans h⟩
theorem pair_left (y c : ℕ) (L : List ℕ) : vecN 5 (fun r => off y c (L.getD r 0)) = modq (pairOf y c L).1 := vecN_off ..
theorem pair_right (y c : ℕ) (L : List ℕ) : vecN 6 (fun r => off y c (L.getD (5 + r) 0)) = modq (pairOf y c L).2 :=
  vecN_off y c fun r => L.getD (5 + r) 0

theorem rho_fix : List.ofFn (fix 32 rho) = rho := ofFn_fix 32 rho (by simp [rho, Fips204.Witness.hex, Fips204.integerToBytes])
theorem unit14 : vecN 5 (fun r => mkq fun x => cond (Nat.beq r 0 && Nat.beq x 14) 1 0) = modq (Nilas.unit 14) := vecN_unit 14

theorem bounds : Bounds := by
  have h := quiet_check
  rw [now_eq, quietT] at h
  obtain ⟨A, hA, h⟩ := matrix_spec h
  refine ⟨_, Fips204.expandA_keeps _ bnd _ (by unfold Fips204.Bound.Le; decide) _ hA, ?_⟩
  intro B s y₂ y₃ y W pk ct c z
  have eB : toMat (M 6 5 A) = B := rfl
  obtain ⟨s1, e1, h⟩ := tab_spec (v := modq s.1) (by rw [vecN_add, pair_left, pair_left, ← modq_add]; rfl) h
  obtain ⟨t', e2, h⟩ := times_spec h
  obtain ⟨t, et, h⟩ := tab_spec (v := image B s) (by
    rw [vecN_add, vecN_add, pair_right, pair_right, ← modq_add, e2, e1, eB]; rfl) h
  obtain ⟨a1, ea1, h⟩ := tab_spec (pair_left ..) h
  obtain ⟨a', e3, h⟩ := times_spec h
  obtain ⟨a, ea, h⟩ := tab_spec (v := image B y₂) (by rw [vecN_add, pair_right, e3, ea1, eB]; rfl) h
  obtain ⟨b1, eb1, h⟩ := tab_spec (pair_left ..) h
  obtain ⟨b', e4, h⟩ := times_spec h
  obtain ⟨b, eb, h⟩ := tab_spec (v := image B y₃) (by rw [vecN_add, pair_right, e4, eb1, eB]; rfl) h
  obtain ⟨w, ew, h⟩ := tab_spec (v := W) (by rw [vecN_dec, ea, eb]) h
  obtain ⟨col, ec, h⟩ := tab_spec (v := column B) (by rw [vecN_column, eB]) h
  have sh : ∀ κ : Fin 16, vecN 6 (fun r => mkq (shiftN κ.val (w r) (col r))) = W + rot (κ.val : ZMod 512) (column B) := fun κ => by
    rw [vecN_shift, ew, ec]
  obtain ⟨v, ev, h⟩ := tab_spec (sh 14) h
  rw [now_eq, Bool.and_eq_true, allN_iff, forceB_eq, hash_eq, hash_eq, hash_eq] at h
  obtain ⟨least, h⟩ := h
  have k14 : pick 46818 B W = 14 := pick_eq fun κ hκ => by
    have := least κ.val κ.isLt
    rw [Bool.or_eq_true, Nat.beq_eq] at this
    obtain ⟨v', ev', lt⟩ := tab_spec (sh κ) (this.resolve_left fun e => hκ (Fin.ext e))
    rw [← ev, ← ev', score_eq, score_eq]
    exact_mod_cast Nat.blt_eq.mp lt
  have st : steered 46818 B W = highBits (vecN 6 v) := by rw [steered, k14, ev]
  have epk : (rho ++ enc 6 10 fun r x => highN (val (t r) x)) = pk := by
    rw [← bitPack_enc 10 (fun i => (high (image B s) i).val) _ (fun i => (high (image B s) i).isLt) fun i => by
      rw [high_val, ← et, vecN_val]]
    simp only [pk, PK.encode_form, PK.of, rho_fix]
  have ew1 : (enc 6 4 fun r x => topN (val (v r) x)) = w1Encode (steered 46818 B W) := by
    rw [st, w1Encode_form, bitPack_enc 4 _ (fun r x => topN (val (v r) x)) (fun i => ZMod.val_lt _) (top_val v)]
  rw [epk, ew1] at h
  obtain ⟨c', C, hc, eC, h⟩ := ball_spec h
  have cc : c'.get = c := (Fips204.ball_out (by decide) hc).symm
  obtain ⟨z', ez, h⟩ := tab_spec (v := z) (by
    rw [vecN_add, vecN_add, vecN_add, vecN_scale eC, unit14, ea1, eb1, e1, cc, ← modq_add, ← modq_scale, ← modq_add, ← k14]; rfl) h
  obtain ⟨u', e5, h⟩ := times_spec h
  obtain ⟨u, eu, h⟩ := tab_spec (v := B.app z - scale c (scaleUp (high (image B s)))) (by
    rw [vecN_sub, vecN_scale eC, vecN_up, e5, ez, et, cc, eB]) h
  obtain ⟨e, ee, h⟩ := tab_spec (v := _root_.RangeKeys.Progress.noise B c s y W) (by
    rw [vecN_sub, ev, eu, noise_eq B c s y W 14, ← k14]) h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, ← hints_eq, eu, ← st] at h
  refine ⟨ee ▸ near_size e (by norm_num) h.1.1, ez ▸ near_size z' (by norm_num) h.1.2, h.2, ?_⟩
  exact Option.isSome_iff_exists.2 ⟨c', Fips204.sampleInBall_keeps _ bnd ⟨256, 408, 280, 8⟩ (by unfold Fips204.Bound.Le; decide) _ hc ▸
    Refine.Nilas.ball_congr _ _ rfl _⟩

end Refine.RangeKeys.Drawn
