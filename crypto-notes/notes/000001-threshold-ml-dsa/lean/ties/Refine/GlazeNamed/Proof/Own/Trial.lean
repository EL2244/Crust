import Refine.GlazeNamed.Proof.Own.Noise
import Refine.GlazeNamed.Proof.Own.Steer
import Refine.GlazeNamed.Proof.Own.Rows
import Refine.GlazeNamed.Proof.Carried.StartArg
/-! # One trial of Rate -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Finset
open Common (Bytes Fq q Out Pad Mat Rho Dig modq fixed call Two)
open Common.KeyOnly (Public)
open Fips204 (R ml65 real)
open Mldsa (read used intProduct)
open _root_.JointTest (Chal Rules seedOf trim)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables}

theorem steered_table (hg : ∀ x, hashed g x = real.out x) (Q : Rules) (k : Public) (mu : Bytes) (w : Pad 11) :
    let ct (j : Fin 64) := real.h (mu ++ Common.w1Encode (Q.high k w j)) 48
    let c (j : Fin 64) : Chal := Common.sampleInBall (real.out (ct j))
    fixed (publicly g) (steered Q (fun y => call (R := Two (fun _ => Out) Named.Ora₇.Ans) (.inl y)) k mu w) =
      .pure ((Q.pick k w c).map fun j => ⟨Q.offset k w, Q.high k w j, ct j, c j⟩) := by
  intro ct c
  have one (x : Bytes) : fixed (publicly g) (call (R := Two (fun _ => Out) Named.Ora₇.Ans) (.inl x)) = .pure (real.out x) := congrArg PMF.pure (hg x)
  have a := fixed_each₅ (publicly g) 64 _ _ fun j => one (mu ++ Common.w1Encode (Q.high k w j))
  have b := fixed_each₅ (publicly g) 64 (fun j => Common.sampleInBall <$> call (R := Two (fun _ => Out) Named.Ora₇.Ans)
    (.inl (List.ofFn (seedOf (real.out (mu ++ Common.w1Encode (Q.high k w j))))))) c fun j => by rw [fix_map, seed_out, one, PMF.pure_map]
  rw [steered, fix_bind, a, PMF.pure_bind, fix_bind, JointTest.challenges, b, PMF.pure_bind]
  simp only [Fips204.take_out _ (show 48 ≤ 256 by norm_num)]
  rfl
theorem low_shift (v : Fin 8192) : Common.modpm (((((v.val : ℤ) - 4095 + 8192 : ℤ) : Fq).val : ℕ) : ℤ) 8192 = v.val - 4095 := by
  have := v.isLt
  rw [cast_val, Common.modpm]
  simp only [q]
  split <;> omega
theorem high_get (v : Common.Vec 6 (ZMod 16)) (x : Fin (6 * 256)) : ((highList v)[x.val / 256]! : R)[x.val % 256]! = (v x).val := by
  have := x.isLt
  rw [highList, getElem!_pos (Vector.toList _) _ (by rw [Vector.length_toList]; omega), getElem!_pos (_ : R) _ (Nat.mod_lt _ (by norm_num))]
  simp only [Fips204.ofVec, Vector.getElem_toList, Vector.getElem_ofFn]
  exact congrArg (fun x => ((v x).val : ℤ)) (Fin.ext (by simp only [finProdFinEquiv_apply_val]; omega))
theorem product_scale (t0 : List R) (t : Common.Vec 6 ℤ) (ht : ∀ x : Fin (6 * 256), (t0[x.val / 256]! : R)[x.val % 256]! = t x) (c : Chal)
    (x : Fin (6 * 256)) : ((intProduct (t0[x.val / 256]! : R) (chal c))[x.val % 256]! : ℤ) = Common.scale c t x := by
  rw [Nonce.product_comm, getElem!_pos (intProduct _ _) _ (Nat.mod_lt _ (by norm_num)), intProduct, Vector.getElem_ofFn, Common.scale, Common.ringMul]
  refine sum_congr rfl fun e _ => ?_
  have := ht (finProdFinEquiv (x.divNat, e))
  rw [show (finProdFinEquiv (x.divNat, e)).val / 256 = x.val / 256 from congrArg Fin.val (Fips204.Ntt.divNat_pair _ _),
    show (finProdFinEquiv (x.divNat, e)).val % 256 = e.val from congrArg Fin.val (Fips204.Ntt.modNat_pair _ _),
    getElem!_pos (t0[x.val / 256]! : R) _ e.isLt] at this
  simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn, this, Int.cast_id]
  rfl
theorem forall_grid {P : ℕ → ℕ → Prop} : (∀ a < 6, ∀ j < 256, P a j) ↔ ∀ x : Fin (6 * 256), P (x.val / 256) (x.val % 256) :=
  ⟨fun h x => h _ (by have := x.isLt; omega) _ (Nat.mod_lt _ (by norm_num)), fun h a ha j hj => by
    have := h ⟨a * 256 + j, by omega⟩
    rwa [show (a * 256 + j) / 256 = a by omega, show (a * 256 + j) % 256 = j by omega] at this⟩
theorem count_grid (p : ℕ → ℕ → Bool) : ∑ a ∈ range 6, (List.range 256).countP (p a) = #{x : Fin (6 * 256) | p (x.val / 256) (x.val % 256)} := by
  have (a : ℕ) : (((List.range 256).countP (p a) : ℕ) : ℤ) = ∑ i ∈ range 256, if p a i then 1 else 0 := by
    rw [sum_boole, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]
  zify
  rw [sum_congr rfl fun a _ => this a, sum_grid 6 fun a i => if p a i then 1 else 0, sum_boole]
theorem verdict_iff {y : List ℤ} {z u : Fin 256 → ℤ} (hy : ∀ p : Fin 256, y[p.val]! = z p) {s : ℕ → ℕ → Fq} {v : Common.Vec 6 Fq}
    (hs : ∀ x : Fin (6 * 256), s (x.val / 256) (x.val % 256) = v x) (w : Common.Vec 6 (ZMod 16)) (o ct c) :
    let p : Glaze.Pick := ⟨o, highList w, ct, c, some (.ofFn u)⟩
    ((∀ j < 256, |y[j]! + p.shift 0 j| < ml65.gamma1 - ml65.beta) ∧
      (∀ a < 6, ∀ j < 256, Fips204.useHint ml65 (decide (Fips204.highBits ml65 (s a j) ≠ (p.w1[a]!)[j]!)) (s a j) = (p.w1[a]!)[j]!) ∧
      ∑ a ∈ range 6, (List.range 256).countP (fun j => decide (Fips204.highBits ml65 (s a j) ≠ (p.w1[a]!)[j]!)) ≤ ml65.omega) ↔
    (∀ j, |z j + u j| < 524288 - 196) ∧ (∀ i, Common.useHint (decide (Common.highBits v i ≠ w i)) (v i) = w i) ∧
      Common.weight (fun i => decide (Common.highBits v i ≠ w i)) ≤ 55 := by
  intro p
  have hb (v : Fq) : Fips204.highBits ml65 v = (Common.useHint false v).val := by
    rw [← Fips204.useHint_eq (p := ml65) rfl]; simp [Fips204.useHint, Fips204.highBits]
  have inj (a b : ZMod 16) : ((a.val : ℤ) = b.val) = (a = b) := propext ⟨fun h => ZMod.val_injective _ (by exact_mod_cast h), fun h => by rw [h]⟩
  have hint (x : Fin (6 * 256)) : decide (Fips204.highBits ml65 (s (x.val / 256) (x.val % 256)) ≠ (p.w1[x.val / 256]!)[x.val % 256]!) =
      decide (Common.highBits v x ≠ w x) := by rw [hs, high_get, hb, decide_eq_decide, ne_eq, inj]; rfl
  have shift (i : Fin 256) : y[i.val]! + p.shift 0 i = z i + u i := by
    rw [hy, show p.shift 0 i = (Vector.ofFn u)[i.val]! from rfl, getElem!_pos (Vector.ofFn u) _ i.2, Vector.getElem_ofFn]
  rw [forall_grid, count_grid, Common.weight]
  refine and_congr ⟨fun h i => shift i ▸ h i i.2, fun h i hi => (shift ⟨i, hi⟩).symm ▸ h ⟨i, hi⟩⟩ (and_congr (forall_congr' fun x => ?_) ?_)
  · rw [hint, hs, high_get, Fips204.useHint_eq (p := ml65) rfl, inj]
  · rw [filter_congr fun x _ => by rw [hint], show ml65.omega = 55 from rfl]

/-- **A trial of the game is the trial of the code.** -/
theorem trial_eq (hg : ∀ x, hashed g x = real.out x) {r n} (row : Y.Δ.row n ∈ rows) (cen : (Y.Δ.row n).Centred) (pr : Prints r (Y.Δ.row n))
    (file bd : Bytes) (t : ℕ) {A a} (hA : SameMatrix A (a, 0)) {x : Named.Trial}
    (hx : trialOf (stream cshake "glaze/rate" [bd, Centred.rowName r, two t]) = some x)
    (ends : ∀ j, (Fips204.sampleInBall ml65 real used (real.h (str x.1 ++ Common.w1Encode ((Y.Δ.steering n file).high
      (a, modq ((fun i => ((x.2.2.1 i).val : ℤ) - 4095 : Common.Vec 6 ℤ) + 8192)) x.2.1 j)) 48)).isSome) :
    ∃ y z, Centred.trial (Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ (Y.Δ.row n).cell (some (Centred.decode file))) r bd t = some y ∧
      fixed (publicly g) (Named.trial (Y.Δ.row n) (Y.Δ.steering n file) a x) = .pure z ∧ (y.1 ↔ z.1) ∧
      y.2.take 48 = z.2.getD (.replicate 48 0) := by
  obtain ⟨-, -, -, -, fs, fc, f1, -, f0, -⟩ := pr.fields
  have f2 := pr.fields.2.2.2.2.2.2.2.1
  have eleven : ∀ σ ∈ rows, σ.dev₀ ≠ 0 → σ.ten = false ∧ σ.bits = 11 ∧ σ.cell = 4092 := by decide +kernel
  obtain ⟨ten, bits, cell⟩ := eleven _ row cen
  unfold Centred.trial Named.trial
  generalize stream cshake "glaze/rate" _ = f at hx ⊢
  obtain ⟨⟨W, e⟩, hW, rfl⟩ := Option.map_eq_some_iff.1 hx
  dsimp only at ends ⊢
  generalize ht : ((fun i : Fin (6 * 256) => ((Fin.ofNat 8192 (number (read f (64 + 2 * (1536 + i)) 2))).val : ℤ) - 4095) : Common.Vec 6 ℤ) = t₀ at ends ⊢
  generalize hw : (fun i : Fin (6 * 256) => ((number (read f (64 + 2 * i) 2) : ℕ) : ZMod (2 ^ 11))) = w at ends ⊢
  generalize hk : ((a, modq (t₀ + 8192)) : Public) = k at ends ⊢
  have hA' : SameMatrix A k := hk ▸ hA
  have six : (Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ (Y.Δ.row n).cell (some (Centred.decode file))).P = ml65 := rfl
  rw [six, show ml65.k = 6 from rfl, fc, bits, fs]
  generalize h0 : ((List.range 6).map fun a => (Vector.ofFn fun j : Fin 256 => ((number (read f (64 + 2 * ((6 + a) * 256 + j)) 2) % 8192 : ℕ) : ℤ) - 4095 : R)) = t0
  have t0get (x : Fin (6 * 256)) : (t0[x.val / 256]! : R)[x.val % 256]! = t₀ x := by
    have := x.isLt
    rw [← h0, ← ht, getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, List.getElem_range,
      getElem!_pos (_ : R) _ (Nat.mod_lt _ (by norm_num)), Vector.getElem_ofFn]
    simp only [Fin.val_ofNat, show (6 + x.val / 256) * 256 + x.val % 256 = 1536 + x.val by omega]
  have low (x : Fin (6 * 256)) : Common.low k.2 x = t₀ x := by rw [← hk, ← ht, Common.low_form]; exact low_shift _
  have cells : ((List.range (6 * 256)).map fun x => number (read f (64 + 2 * x) 2) % 2 ^ 11) = padList (Y.Δ.row n).ten w := by
    rw [ten, ← hw, padList, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun i _ => (ZMod.val_natCast ..).symm
  have mu : read f 0 64 = str (string 64 f 0) := rfl
  have st := steer_rules Y.Δ real n file k A t0 (str (string 64 f 0)) w row hA' (by rw [ten, trim, if_neg nofun]) (fun x => (t0get x).trans (low x).symm) ends
  simp only [if_pos cen] at st
  rw [cells, mu]
  erw [st]
  rw [fix_bind, ← str, steered_table hg, PMF.pure_bind]
  have eQ : Y.Δ.steering n file = .centred (Y.Δ.row n).T' (Y.Δ.row n).dev₂ (.read file) := if_pos cen
  generalize Y.Δ.steering n file = Q at eQ ⊢
  generalize Q.pick k w _ = o
  cases o with
  | none => exact ⟨_, _, rfl, rfl, by simp, rfl⟩
  | some j =>
    rw [show 7 * 128 = 128 + 6 * 128 from rfl] at hW
    obtain ⟨m, h1, h2⟩ := draws_split hW
    obtain ⟨y, e1, y1⟩ := noise_words h1 (Y.Δ.row n).dev₁
    obtain ⟨es, e2, -, y2⟩ := noises_words (fun a => if a = 0 then (Y.Δ.row n).dev₀ else (Y.Δ.row n).dev₂) 6 h2
    obtain ⟨V, pl, pt⟩ : ∃ V, (Steering.placed (Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ (Y.Δ.row n).cell (some (Centred.decode file)))
        (Steering.image (Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ (Y.Δ.row n).cell (some (Centred.decode file))) (padList (Y.Δ.row n).ten w)
          (Y.Δ.row n).T')).2.1 = V ∧ ∀ x : Fin (6 * 256), (V (x.val / 256) (x.val % 256) : Fq) = Q.point k w x := by
      generalize hc : (fun s r i : ℕ => (((Fips204.intt (A[r]!)[s]!)[i]!).val : ℤ)) = col
      have h : Cols k col := fun r s x => by
        rw [← hc, ← hA' r s x]
        simp only [Fin.getElem_fin]
        rw [getElem!_pos A r.val r.isLt, getElem!_pos _ s.val s.isLt, getElem!_pos _ x.val x.isLt]
      obtain ⟨V, pl, pt⟩ := placed_centred (dev := (Y.Δ.row n).dev₂) (t0 := []) (sameFile file) h (image_eq (ten := false) (n := (Y.Δ.row n).T') (w := w)
        (dev := (Y.Δ.row n).dev₂) (col := col) (t0 := []) (F := some (Centred.decode file)))
      refine ⟨V, ?_, eQ ▸ pt⟩
      rw [ten, cell, show Steering.keyOf .MlDsa65 A [] (Y.Δ.row n).dev₂ ((4092 : ℕ) : ℤ) (some (Centred.decode file)) =
        key65 4092 (Y.Δ.row n).dev₂ col [] (some (Centred.decode file)) from hc ▸ rfl]
      exact congrArg (·.2.1) pl
    simp only [Option.map_some, pl, f1, f0, f2, ← apply_ite (Nat.cast : ℕ → ℤ), show 64 + 1024 * 6 = 6208 from rfl, e1, e2, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
    refine ⟨_, _, rfl, rfl, ?_, List.take_left' (by simp [Fips204.Xof.h])⟩
    have seen (c : Chal) (x : Fin (6 * 256)) : ((V (x.val / 256) (x.val % 256) - (es[x.val / 256]!)[x.val % 256]! +
        (intProduct t0[x.val / 256]! (chal c))[x.val % 256]! : ℤ) : Fq) = (Q.point k w + modq (Common.scale c t₀ - fun i : Fin (6 * 256) =>
          Named.noise (if i.val < 256 then (Y.Δ.row n).dev₀ else (Y.Δ.row n).dev₂) (fun t => W.getD (128 * i.divNat.succ.val + t) 0) i.modNat)) x := by
      have := x.isLt
      rw [product_scale t0 t₀ t0get, show (es[x.val / 256]!)[x.val % 256]! = _ from y2 _ (by omega) x.modNat, Pi.add_apply, ← pt, modq, Pi.sub_apply]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show x.val / 256 = 0 ↔ x.val < 256 by omega, Fin.val_succ, Fin.coe_divNat,
        show ∀ t, 128 + (128 * (x.val / 256) + t) = 128 * (x.val / 256 + 1) + t by omega]
      push_cast; ring
    have first (p : Fin 256) : y[p.val]! = Named.noise (Y.Δ.row n).dev₁ (fun t => W.getD (128 * (0 : Fin 7).val + t) 0) p := by
      simp only [y1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Fin.isLt _), Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    generalize Common.sampleInBall _ = c
    have := verdict_iff (u := fun i => Q.offset k w (i.castLE (by norm_num))) first
      (s := fun a j => ((V a j - (es[a]!)[j]! + (intProduct t0[a]! (chal c))[j]! : ℤ) : Fq)) (seen c) (Q.high k w j)
    rw [decide_eq_true_eq]
    with_reducible exact this ..

end Refine.Glaze.Play
