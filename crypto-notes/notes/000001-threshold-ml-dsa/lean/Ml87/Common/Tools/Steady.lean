import Ml87.Common.Tools.Verify
import Ml87.Common.Tools.Law
-- A copy of `Common.Tools.Steady` at the constants of ML-DSA-87, with lemmas that the copies of other modules leave out.
/-! # ML-DSA-87 with a signer that never gives up

Some controls ask that no run of an identity signer gives up. This is false for ML-DSA-87 with a bound on its passes (`givesUp`). `steady` has the
same keys and verifier, and its signer answers on the nonce 0 where the standard's would give up. That answer always passes (`signs`) and shows `c s₁`, so the
two schemes differ only on runs in which a signer gives up (`binds`). -/
set_option maxRecDepth 4000
noncomputable section
namespace Common.Steady
open Classical Function
open scoped ENNReal
variable (W : World)

/-- The signature on the nonce 0. -/
def onZero (a : Rho × Mat) (s : Pair) (m : Bytes) : W.Prog Sig := do
  let x ← challengeOf W.hash (← digest W.hash (.of a (image a.2 s)) m) 0
  pure ⟨x.1, scale x.2 (modq s.1), fun _ => false⟩
/-- The scheme whose signer answers by `f` where the given one gives up. -/
abbrev patched {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (f : Γ.SK → Bytes → Prog Q R Γ.Sig) : SigScheme Q R :=
  ⟨Γ.PK, Γ.SK, Γ.Sig, Γ.keygen, fun k m => do (← Γ.sign k m).elim (some <$> f k m) fun s => pure (some s), Γ.verify⟩
/-- ML-DSA-87 on ideal draws with at most `L` passes. -/
abbrev capped (L : ℕ) : SigScheme W.Q W.R := W.mldsa false Stock.key L 75
/-- The same, with a signer that answers on the nonce 0 after `L` refused passes. -/
abbrev steady (L : ℕ) : SigScheme W.Q W.R := patched (capped W L) fun k m => onZero W k.1 k.2 m
/-- A signature that no key passes, since its `z` is too long. -/
def tooLong : Sig := ⟨[], fun _ => 524288, fun _ => false⟩
/-- **These keys bind as ML-DSA-87 does**, but for the chance that the standard's signer gives up on some request of the forger. -/
def Binds : Prop := ∀ L (B : (steady W L).Forger (Bytes × Sig)), (steady W L).euf W.env B ≤ (capped W L).euf W.env B +
  W.env.Pr do let k ← (capped W L).keygen; let r ← (B k.1).serve ((capped W L).oracle k.2) []; pure (∃ m, (m, none) ∈ r.2)

/-! ## Lemmas of `Common.Tools` that the copies at this set leave out -/
section Tools
open Finset
variable {Q : Type} {R : Q → Type} {n : ℕ}
theorem size_le_iff_abs {v : Fin n → ℤ} {b : ℕ} : size v ≤ b ↔ ∀ i, |v i| ≤ b := by
  simp only [size, Finset.sup_le_iff, mem_univ, true_imp_iff, Int.abs_eq_natAbs, Nat.cast_le]
theorem abs_le_size (v : Fin n → ℤ) (i : Fin n) : |v i| ≤ size v := size_le_iff_abs.1 le_rfl i
theorem abs_scale_le (c : Fin 256 → ℤ) (v : Vec n ℤ) (y : ℤ) (h : ∀ i, |v i| ≤ y) (i) :
    |scale c v i| ≤ (∑ k, |c k|) * y := by
  unfold scale ringMul
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun e => |c (i.modNat - e)| * y) fun e _ => ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (by split_ifs <;> simp) (h _) (abs_nonneg _) (abs_nonneg _)
  · rw [← sum_mul, Fintype.sum_equiv (Equiv.subLeft i.modNat) (fun e => |c (i.modNat - e)|) (fun k => |c k|) fun _ => rfl]
theorem size_scale_le {c : Fin 256 → ℤ} {w : ℕ} (hc : ∑ k, |c k| ≤ w) (v : Vec n ℤ) : size (scale c v) ≤ w * size v :=
  size_le_iff_abs.2 fun i => (abs_scale_le c v _ (abs_le_size v) i).trans (by push_cast; gcongr)
theorem size_centred_scale {c : Fin 256 → ℤ} {w : ℕ} (hc : ∑ k, |c k| ≤ w) (v : Vec n Fq) :
    size (centred (scale c v)) ≤ w * size (centred v) := by
  conv_lhs => rw [← modq_centred v, ← modq_scale]
  exact (size_centred_modq _).trans (size_scale_le hc _)
theorem size_scale_challenge (o : Out) {s : Vec n Fq} {η : ℕ} (hs : size (centred s) ≤ η) :
    size (centred (scale (sampleInBall o) s)) ≤ 60 * η :=
  (size_centred_scale (w := 60) (sampleInBall_sum o) s).trans (Nat.mul_le_mul_left _ hs)
theorem val_add_int (r : Fq) (s : ℤ) : (((r + s : Fq).val : ℕ) : ℤ) = (r.val + s) % 8380417 := by
  have := ZMod.val_intCast (n := q) (r.val + s)
  simpa [q] using this
theorem decompose_cases (r : Fq) :
    ((r.val : ℤ) < 8118529 ∧ (r.val : ℤ) = (decompose r).1 * 523776 + (decompose r).2 ∧ -261888 < (decompose r).2 ∧
      (decompose r).2 ≤ 261888 ∧ 0 ≤ (decompose r).1) ∨
    (8118529 ≤ (r.val : ℤ) ∧ (decompose r).1 = 0 ∧ (decompose r).2 = r.val - 8380417) := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  simp only [decompose_form, modpm, q]
  split_ifs <;> dsimp only <;> omega
theorem high_stable (r : Fq) (s : ℤ) (hs : (decompose r).2.natAbs + s.natAbs < 261888) :
    useHint false (r + s) = useHint false r := by
  have a := val_add_int r s
  have v : r.val < 8380417 := ZMod.val_lt r
  have v' : (r + s).val < 8380417 := ZMod.val_lt _
  suffices h : (decompose (r + s)).1 = (decompose r).1 by simp only [useHint_form, Bool.false_eq_true, if_false, h]
  have c := decompose_cases r
  have c' := decompose_cases (r + s)
  have a' : ((r + s).val : ℤ) = r.val + s ∨ ((r + s).val : ℤ) = r.val + s + 8380417 ∨
    ((r + s).val : ℤ) = r.val + s - 8380417 := by omega
  clear a
  omega
theorem highBits_stable {w s : Vec 8 Fq} (h : size (lowBits w) + size (centred s) < 261888) :
    highBits (w + s) = highBits w := funext fun i => by
  have h1 := natAbs_le_size (lowBits w) i
  have h2 := natAbs_le_size (centred s) i
  have := high_stable (w i) (s i).valMinAbs (by simp only [lowBits_form, centred] at h1 h2; omega)
  rwa [ZMod.coe_valMinAbs] at this
/-! ## Power2Round -/
theorem size_low_le (t : Vec 8 Fq) : size (low t) ≤ 4096 :=
  size_le_iff.2 fun i => by simp only [low_form, modpm]; split_ifs <;> omega
theorem sub_scaleUp_high (t : Vec 8 Fq) : t - scaleUp (high t) = modq (low t) := by
  rw [sub_eq_iff_eq_add', scaleUp_high_add_low]
theorem verifier_point (A : Mat) (t : Vec 8 Fq) (c : Fin 256 → ℤ) (z : Vec 7 Fq) :
    A.app z - scale c (scaleUp (high t)) = A.app z - scale c t + scale c (modq (low t)) := by
  rw [← sub_scaleUp_high, scale_sub]; abel
theorem size_challenge_low (o : Out) (t : Vec 8 Fq) : size (centred (scale (sampleInBall o) (modq (low t)))) ≤ 245760 :=
  size_scale_challenge o (η := 4096) ((size_centred_modq _).trans (size_low_le t))
theorem high_scaleUp (t1 : Vec 8 (Fin 1024)) : high (scaleUp t1) = t1 := funext fun i => by
  have h := (t1 i).isLt
  have e : ((scaleUp t1 i).val : ℤ) = (t1 i).val * 8192 :=
    val_of_int (by simp only [scaleUp]; push_cast; norm_num) (by omega) (by omega)
  refine Fin.ext ?_
  simp only [high_form, modpm, Fin.val_ofNat, e]
  split_ifs <;> omega
/-- The tests of one pass of the stock signer make the verifier recompute `HighBits(A y)`. -/
theorem Stock.w1At_attempt (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 2) (y : Vec 7 Fq) (o : Out) (ct : Bytes) :
    let c := sampleInBall o
    let r := a.2.app y - scale c (modq s.2)
    let ct0 := scale c (modq (low (image a.2 s)))
    size (lowBits r) < 261888 - 120 →
    w1At (.of a (image a.2 s)) ⟨ct, y + scale c (modq s.1), makeHint (-ct0) (r + ct0)⟩ o = highBits (a.2.app y) := by
  intro c r ct0 hr
  have h0 : size (centred (-ct0)) < 261888 := by
    have := size_challenge_low o (image a.2 s)
    rw [size_neg]; simp only [ct0, c]; omega
  have e : a.2.app (y + scale c (modq s.1)) - scale c (scaleUp (high (image a.2 s))) = r + ct0 := by
    rw [verifier_point]
    simp only [r, ct0, image, app_add, app_scale, scale_add]
    abel
  have h1 := useHint_makeHint_vec (r := r + ct0) h0
  have h2 : size (centred (scale c (modq s.2))) ≤ 60 * 2 := size_scale_challenge o ((size_centred_modq _).trans hs)
  have h3 := highBits_stable (w := r) (s := scale c (modq s.2)) (by omega)
  rw [add_neg_cancel_right] at h1
  rw [show r + scale c (modq s.2) = a.2.app y by simp only [r]; abel] at h3
  rw [h3, ← h1, w1At_eq]
  simp only [PK.of]
  rw [e]
/-- Under a fixed hash function, each signature of a pass of the stock signer passes the verifier's tests. -/
theorem Stock.attempt_passes (H : Bytes → Out) (g : (x : Q) → R x) (ω : ℕ) (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 2)
    (mu : Bytes) {σ : Sig} (h : some σ ∈ (fixed g (Stock.attempt (fun x => pure (H x)) ω a.2 s mu)).support) :
    size (centred σ.z) < 524288 - 120 ∧ weight σ.h ≤ ω ∧
      σ.ct = take 64 (H (mu ++ w1Encode (w1At (.of a (image a.2 s)) σ (H σ.ct)))) := by
  obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  have h := (PMF.mem_support_pure_iff _ _).1 h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  have e := Stock.w1At_attempt a hs (modq y) (H (take 64 (H (mu ++ w1Encode (highBits (a.2.app (modq y)))))))
    (take 64 (H (mu ++ w1Encode (highBits (a.2.app (modq y)))))) c.2.1
  dsimp only at e ⊢
  rw [e]
  obtain ⟨c1, -, -, c4⟩ := c
  exact ⟨c1, c4, rfl⟩
theorem mean_lawWith_pure {β σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (φ : β × σ → ℝ≥0∞) (b : β) (s : σ) : mean (lawWith h (pure b) s) φ = φ (b, s) := mean_pure _ _
theorem Env.law_true (E : Env Q R) (p : Prog Q R Prop) : E.law p True = mean E.start fun s => mean (lawWith E.answer p s) fun r => ind r.1 := by
  rw [← mean_ind_true, Env.mean_law]
end Tools

/-! ## Under fixed answers -/
section Fixed
variable {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x)
theorem fixed_seq (p : Prog Q R α) (f : α → Prog Q R β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
variable {g}
theorem fixed_then {p : Prog Q R α} {x : α} (h : fixed g p = .pure x) (f : α → Prog Q R β) : fixed g (p >>= f) = fixed g (f x) := by
  rw [fixed_seq, h, PMF.pure_bind]
theorem loop_some (p : Prog Q R (Option α)) {a : α} (L : ℕ) (ha : some a ∈ (fixed g (firstSome p L)).support) : some a ∈ (fixed g p).support := by
  induction L with
  | zero => exact nomatch (PMF.mem_support_pure_iff ..).1 ha
  | succ L ih =>
    rw [firstSome, fixed_seq, PMF.mem_support_bind_iff] at ha
    obtain ⟨r, hr, ha⟩ := ha
    cases r with
    | none => exact ih ha
    | some b => exact (PMF.mem_support_pure_iff ..).1 ha ▸ hr
theorem loop_none (p : Prog Q R (Option α)) (h : none ∈ (fixed g p).support) (L : ℕ) : none ∈ (fixed g (firstSome p L)).support := by
  induction L with
  | zero => exact (PMF.mem_support_pure_iff ..).2 rfl
  | succ L ih =>
    rw [firstSome, fixed_seq, PMF.mem_support_bind_iff]
    exact ⟨none, h, ih⟩
theorem short_key {s : Pair} (h : s ∈ Stock.key.support) : size s.1 ≤ 2 ∧ size s.2 ≤ 2 := by
  have short {n : ℕ} {v : Vec n ℤ} (h : v ∈ (boxInt n (-2) 4).support) : size v ≤ 2 := size_le_iff.2 fun i => by have := boxInt_range h i; omega
  obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  exact ⟨short hx, short hy⟩
/-- On the nonce 0 the verifier recomputes the point 0 with no hint. -/
theorem w1At_onZero (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 2) (ct : Bytes) (o : Out) :
    w1At (.of a (image a.2 s)) ⟨ct, scale (sampleInBall o) (modq s.1), fun _ => false⟩ o = 0 := by
  have e : a.2.app (scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s))) =
      0 + (scale (sampleInBall o) (modq (low (image a.2 s))) - scale (sampleInBall o) (modq s.2)) := by
    rw [verifier_point]
    simp only [Common.image, app_scale, scale_add]
    abel
  have h0 := size_challenge_low o (image a.2 s)
  have h2 : size (centred (scale (sampleInBall o) (modq s.2))) ≤ 60 * 2 :=
    size_scale_challenge o ((size_centred_modq _).trans hs)
  have z1 : size (lowBits (0 : Vec 8 Fq)) ≤ 0 := size_le_iff.2 fun i => by simp only [lowBits_form, Pi.zero_apply]; decide
  have z2 : highBits (0 : Vec 8 Fq) = 0 := by funext i; simp only [highBits_form, Pi.zero_apply]; decide
  have h3 := highBits_stable (w := 0)
    (s := scale (sampleInBall o) (modq (low (image a.2 s))) - scale (sampleInBall o) (modq s.2))
    (by have := size_sub (scale (sampleInBall o) (modq (low (image a.2 s)))) (scale (sampleInBall o) (modq s.2)); omega)
  rw [w1At_eq, ← z2, ← h3, ← e]
  exact funext fun i => (highBits_form _ i).symm
/-- The verifier's tests under the function `H`. -/
def Passes (H : Bytes → Out) (k : PK) (m : Bytes) (σ : Sig) : Prop := (size (centred σ.z) < 524288 - 120 ∧
  σ.ct = take 64 (H (take 64 (H (take 64 (H k.encode) ++ m)) ++ w1Encode (w1At k σ (H σ.ct))))) ∧ weight σ.h ≤ 75
theorem tooLong_fails (H : Bytes → Out) (k : PK) (m : Bytes) : ¬ Passes H k m tooLong := fun h => by
  have := (size_lt_iff (by norm_num)).1 h.1.1 0
  exact absurd this (by simp only [tooLong, centred]; decide)
variable {hash : Bytes → Prog Q R Out} {H : Bytes → Out} (e : ∀ x, fixed g (hash x) = .pure (H x))
include e
theorem fixed_digest (k : PK) (m : Bytes) : fixed g (digest hash k m) = .pure (take 64 (H (take 64 (H k.encode) ++ m))) :=
  (fixed_then (e _) _).trans (fixed_then (e _) _)
theorem fixed_challenge (mu : Bytes) (w : Vec 8 (ZMod 16)) :
    fixed g (challengeOf hash mu w) = .pure (take 64 (H (mu ++ w1Encode w)), sampleInBall (H (take 64 (H (mu ++ w1Encode w))))) :=
  (fixed_then (e _) _).trans (fixed_then (e _) _)
theorem fixed_accepts (k : PK) (m : Bytes) (σ : Sig) : fixed g (accepts hash 75 k m σ) = .pure (Passes H k m σ) := by
  have r : fixed g (recompute hash k m σ) = .pure (take 64 (H (take 64 (H k.encode) ++ m)), w1At k σ (H σ.ct), sampleInBall (H σ.ct)) :=
    (fixed_then (fixed_digest e k m) _).trans (fixed_then (e _) _)
  exact fixed_then ((fixed_then r _).trans (fixed_then (e _) _)) _
theorem fixed_attempt (A : Mat) (s : Pair) (mu : Bytes) :
    fixed g (Stock.attempt hash 75 A s mu) = fixed g (Stock.attempt (fun x => pure (H x)) 75 A s mu) := by
  obtain ⟨f, hf⟩ : ∃ f : Vec 7 ℤ → Bytes × (Fin 256 → ℤ) → Prog Q R (Option Sig), ∀ h : Bytes → Prog Q R Out, Stock.attempt h 75 A s mu =
      sample (boxInt 7 (-524287) 1048575) >>= fun y => challengeOf h mu (highBits (A.app (modq y))) >>= f y := ⟨_, fun _ => rfl⟩
  rw [hf, hf, fixed_seq, fixed_seq]
  refine congrArg _ (funext fun y => ?_)
  rw [fixed_then (fixed_challenge e mu _), fixed_then (fixed_challenge (hash := fun x => pure (H x)) (H := H) (fun _ => rfl) mu _)]
theorem fixed_sign (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : fixed g (Stock.sign hash 75 L a s m) =
    fixed g (firstSome (Stock.attempt hash 75 a.2 s (take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ m)))) L) :=
  fixed_then (fixed_digest e ..) _
theorem attempt_none (A : Mat) {s : Pair} (hs : size s.1 ≤ 2) (mu : Bytes) : none ∈ (fixed g (Stock.attempt hash 75 A s mu)).support := by
  have long {e : Vec 7 Fq} (h : size (centred e) ≤ 120) : ¬ size (centred (modq (fun _ => 524288) + e)) < 524288 - 120 := by
    have h0 := size_le_iff.1 h 0
    have v : centred (modq (fun _ => 524288) + e) 0 = 524288 + centred e 0 := by
      refine (ZMod.valMinAbs_spec _ _).2 ⟨by simp [modq, centred], ?_⟩
      simp only [Set.mem_Ioc, q]
      omega
    intro l
    have := (size_lt_iff (by norm_num)).1 l 0
    omega
  have top : (fun _ => 524288) ∈ (boxInt 7 (-524287) 1048575).support :=
    (PMF.mem_support_map_iff ..).2 ⟨fun _ => Fin.last _, by simp [unif], funext fun _ => by simp⟩
  rw [fixed_attempt e]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, top, (PMF.mem_support_pure_iff _ _).2 (if_neg fun h => ?_).symm⟩
  exact long (size_scale_challenge _ ((size_centred_modq _).trans hs)) h.1
end Fixed

variable {W} {g : (x : W.Q) → W.R x} {H : Bytes → Out}
theorem key_of {L : ℕ} {k} (hk : k ∈ (fixed g (capped W L).keygen).support) :
    ∃ a s, s ∈ Stock.key.support ∧ k = ((a, shown false (image a.2 s)), a, s) := by
  have hk : k ∈ (fixed g (W.matrix >>= fun a => sample Stock.key >>= fun s => pure ((a, shown false (image a.2 s)), a, s))).support := hk
  rw [fixed_seq] at hk
  obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  exact ⟨a, s, hs, (PMF.mem_support_pure_iff _ _).1 hk⟩
/-- Some run of the standard's signer gives up, at each key and string. -/
theorem givesUp (e : ∀ x, fixed g (W.hash x) = .pure (H x)) (L : ℕ) : ∀ k ∈ (fixed g (capped W L).keygen).support, ∀ m,
    none ∈ (fixed g ((capped W L).sign k.2 m)).support := by
  intro k hk m
  obtain ⟨a, s, hs, rfl⟩ := key_of (L := L) hk
  exact (fixed_sign e L a s m).symm ▸ loop_none _ (attempt_none e a.2 (short_key hs).1 _) L
/-- Each key signs each string, and the signature passes. -/
theorem signs (e : ∀ x, fixed g (W.hash x) = .pure (H x)) (L : ℕ) : ∀ k ∈ (fixed g (steady W L).keygen).support, ∀ m,
    ∀ o ∈ (fixed g ((steady W L).sign k.2 m)).support, ∃ σ, o = some σ ∧ Passes H (.of k.1.1 k.1.2) m σ := by
  intro k hk m o ho
  obtain ⟨a, s, hs, rfl⟩ := key_of (L := L) hk
  have short := short_key hs
  have pk : PK.of a (shown false (image a.2 s)) = PK.of a (image a.2 s) := by
    simp only [PK.of, shown, Bool.false_eq_true, if_false, high_scaleUp]
  show ∃ σ, o = some σ ∧ Passes H (.of a (shown false (image a.2 s))) m σ
  rw [pk]
  have ho : o ∈ (fixed g (Stock.sign W.hash 75 L a s m >>= fun r =>
      r.elim (some <$> onZero W a s m) fun σ => pure (some σ))).support := ho
  rw [fixed_seq] at ho
  obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  cases r with
  | some σ =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    rw [fixed_sign e] at hr
    have h1 := loop_some _ L hr
    rw [fixed_attempt e] at h1
    have t := Stock.attempt_passes H g 75 a short.2 _ h1
    exact ⟨σ, rfl, ⟨t.1, t.2.2⟩, t.2.1⟩
  | none =>
    obtain ⟨mu, hmu⟩ : ∃ mu, mu = take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ m)) := ⟨_, rfl⟩
    obtain ⟨ct, hct⟩ : ∃ ct, ct = take 64 (H (mu ++ w1Encode 0)) := ⟨_, rfl⟩
    have z : fixed g (onZero W a s m) = .pure ⟨ct, scale (sampleInBall (H ct)) (modq s.1), fun _ => false⟩ := by
      refine (fixed_then ((fixed_digest e _ m).trans (congrArg PMF.pure hmu.symm)) _).trans ?_
      refine (fixed_then (x := (ct, sampleInBall (H ct))) (by rw [hct]; exact fixed_challenge e mu 0) _).trans ?_
      generalize sampleInBall (H ct) = c
      rfl
    have ho : o ∈ (fixed g (onZero W a s m >>= fun y => pure (some y))).support := ho
    rw [fixed_then z] at ho
    refine ⟨_, (PMF.mem_support_pure_iff _ _).1 ho, ?_⟩
    have h1 : size (centred (scale (sampleInBall (H ct)) (modq s.1))) ≤ 60 * 2 :=
      size_scale_challenge (H ct) ((size_centred_modq _).trans short.1)
    unfold Passes
    dsimp only
    rw [w1At_onZero a short.2 ct (H ct), ← hmu]
    exact ⟨⟨by omega, hct⟩, by simp [weight]⟩

/-! ## Forgeries -/
section Forged
variable {Q σ α β : Type} {R : Q → Type} {Γ : SigScheme Q R} {f : Γ.SK → Bytes → Prog Q R Γ.Sig}
theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask _ k ih => exact fun b => ih b (hp b)
theorem leaves_map {P' : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> p) := by
  induction p with
  | ret a => exact hf a
  | draw _ k ih => exact ih
  | ask _ k ih => exact ih
variable (h : (x : Q) → σ → PMF (R x × σ)) (sk : Γ.SK)
theorem gaveUp_stays (p : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) {log : List (Bytes × Option Γ.Sig)} (b : ∃ m, (m, none) ∈ log) :
    Leaves (fun r => ∃ m, (m, none) ∈ r.2) (p.serve (Γ.oracle sk) log) := by
  induction p generalizing log with
  | ret a => exact b
  | draw l k ih => exact fun x => ih x b
  | ask x k ih =>
    refine leaves_then (P := fun r => ∃ m, (m, none) ∈ r.2) ?_ fun r e => ih r.1 e
    cases x with
    | inl y => exact leaves_map _ fun _ => b
    | inr m => exact leaves_map _ fun _ => let ⟨m', e⟩ := b; ⟨m', List.mem_cons_of_mem _ e⟩
theorem serve_le (p : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (log : List (Bytes × Option Γ.Sig)) (s : σ)
    {F : (α × List (Bytes × Option Γ.Sig)) × σ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) : mean (lawWith h (p.serve ((patched Γ f).oracle sk) log) s) F ≤
      mean (lawWith h (p.serve (Γ.oracle sk) log) s) fun r => F r + ind (∃ m, (m, none) ∈ r.1.2) := by
  induction p generalizing log s with
  | ret a =>
    show mean (PMF.pure _) F ≤ mean (PMF.pure _) _
    rw [mean_pure, mean_pure]; exact le_self_add
  | draw l k ih =>
    show mean (l.bind _) F ≤ mean (l.bind _) _
    rw [mean_bind, mean_bind]; exact mean_mono l fun b _ => ih b log s
  | ask x k ih =>
    show mean (lawWith h ((patched Γ f).oracle sk x log >>= fun r => (k r.1).serve _ r.2) s) F ≤
      mean (lawWith h (Γ.oracle sk x log >>= fun r => (k r.1).serve _ r.2) s) _
    cases x with
    | inl y =>
      simp only [SigScheme.oracle, mean_lawWith_seq, mean_lawWith_map]
      exact mean_mono _ fun r _ => ih r.1 log r.2
    | inr m =>
      simp only [SigScheme.oracle, mean_lawWith_seq, mean_lawWith_map]
      refine mean_mono _ fun r _ => ?_
      obtain ⟨o, t⟩ := r
      cases o with
      | some sg => exact (mean_lawWith_pure ..).trans_le (ih _ _ _)
      | none =>
        refine (mean_le_one _ fun _ => mean_le_one _ h1).trans (le_mean _ fun r hr => ?_)
        exact (ind_pos (lawWith_leaves (gaveUp_stays sk (k none) ⟨m, List.mem_cons_self⟩) t r hr)).symm.le.trans le_add_self
theorem euf_le (E : Env Q R) (B : Γ.Forger (Bytes × Γ.Sig)) : (patched Γ f).euf E B ≤ Γ.euf E B + E.Pr (do
    let k ← Γ.keygen; let r ← (B k.1).serve (Γ.oracle k.2) []
    pure (∃ m, (m, none) ∈ r.2)) := by
  unfold SigScheme.euf Env.Pr
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  simp only [Env.law_true, mean_lawWith_seq, mean_lawWith_pure, ← mean_add]
  exact mean_mono _ fun s _ => mean_mono _ fun k _ =>
    serve_le E.answer k.1.2 (B k.1.1) [] k.2 fun r => mean_le_one _ fun _ => ind_le_one _
end Forged
theorem binds (W : World) : Binds W := fun L B => euf_le (Γ := capped W L) (f := fun k m => onZero W k.1 k.2 m) W.env B
end Common.Steady
