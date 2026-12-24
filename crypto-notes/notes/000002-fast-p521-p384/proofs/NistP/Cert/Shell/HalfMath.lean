import NistP.Cert.Shell.VtMath
import NistP.Cert.Shell.Run
import NistP.Protocol.VartimeApi
/-!
# Facts for the functions with half-size scalars, for both curves
-/
namespace NistP.Shell
open Isa NistP.Vartime Curve

open Lean Meta Elab Tactic in
/-- Evaluates `sub` and `word` of explicit lists in the goal. -/
elab "subs" : tactic => withMainContext do
  let g ← getMainGoal
  let r ← normSub (mkFVar (← getFVarId (mkIdent `σ))) #[] (← instantiateMVars (← g.getType))
  replaceMainGoal [← applySimpResultToTarget g (← g.getType) r]

theorem Mask.self {m : W} {p : Prop} (h : Mask m p) : Mask m (m.toNat ≠ 0) ∧ (m.toNat ≠ 0 ↔ p) := by
  have e : m.toNat ≠ 0 ↔ p := ⟨fun w => by_contra fun k => w (h.2 k), fun w => by rw [h.1 w]; decide⟩
  exact ⟨h.congr e.symm, e⟩

theorem Mask.sar {r a c : W} (e : r = Op.eval .sar a (BitVec.ofNat 64 63) c) : Mask r (r.toNat ≠ 0) := by
  have := n_sar63 e (by decide); have := W.lt a
  exact ⟨by omega, by omega⟩

theorem signOf_eq {s : W} {n : ℕ} (h : s.toNat = n) (t : ℕ) : signOf s t = if n.testBit t then -1 else 1 := by
  subst h; rfl

theorem or_one {r a c : W} (e : r = Op.eval .or a (BitVec.ofNat 64 1) c) : r.toNat + a.toNat % 2 = a.toNat + 1 := by
  subst e
  simp only [Op.eval, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have h1 : (a.toNat ||| 1) / 2 = a.toNat / 2 := by simp [Nat.or_div_two]
  have h2 : (a.toNat ||| 1) % 2 = 1 := by simp [Nat.or_mod_two_eq_one]
  omega

theorem wv_lt : ∀ l : List W, wv l < 2 ^ (64 * l.length)
  | [] => by decide
  | a :: l => by
    have := wv_lt l; have := W.lt a
    simp only [wv, val, List.length_cons, Nat.mul_add, Nat.pow_add] at *
    omega

theorem no_borrow {a b : ℕ} {r : List W} {c : W} {n : ℕ} (hn : r.length = n) (e : wv r + b = a + 2 ^ (64 * n) * c.toNat)
    (hc : c.toNat ≤ 1) (h : b ≤ a) : wv r + b = a := by
  have := wv_lt r
  rw [hn] at this
  obtain h0 | h0 : c.toNat = 0 ∨ c.toNat = 1 := by omega
  all_goals rw [h0] at e; omega

theorem Mask.of_pick {r a : W} {p q : Prop} (s : Sel p r a (BitVec.ofNat 64 0)) (h : Mask a q) : Mask r (p ∧ q) := by
  by_cases k : p
  · rw [s.1 k]; exact h.congr (by simp [k])
  · rw [s.2 k]; exact Mask.bot.congr (by simp [k])

theorem xor_low {r a b c : W} (e : r = Op.eval .xor a b c) (hb : b.toNat = 15) (ha : a.toNat ≤ 15) : r.toNat + a.toNat = 15 := by
  subst e
  simp only [Op.eval, BitVec.toNat_xor, hb]
  generalize a.toNat = n at ha
  revert n; decide

theorem Mask.odd {σ : ℕ → W} {o k : ℕ} {r t b c d : W} (e1 : t = Op.eval (.ext 0 1) (σ o) b c)
    (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) : Mask r (wv (seg σ o (k + 1)) % 2 = 1) :=
  (Mask.bit e1 e2).congr (by rw [wv_parity]; simp)

variable {C : Curve}

theorem four_sum {h r₂ r₃ t : ℕ} (e : r₂ + 2 ^ h * r₃ = t) (S : C.Point) :
    S + ((1 : ℤ) * r₂) • C.G + ((1 : ℤ) * r₃) • (2 ^ h : ℕ) • C.G = S + (t : C.S) • C.G := by
  rw [natCast_smul, ← e, one_mul, one_mul, natCast_zsmul, natCast_zsmul, smul_smul, add_assoc, ← add_smul, mul_comm]

theorem setup_sum {signs : W} {x : Setup C} {s e : C.S} {A R : C.Point} {minus : Prop} [Decidable minus] {h r₀ r₁ r₂ r₃ t : ℕ}
    (hx : x.Sound s e A R) (sg : Sel minus signs.toNat 2 3) (h0 : x.k₀ = -((if minus then -1 else 1) * r₀))
    (h1 : x.k₁ = -r₁) (h2 : r₂ + 2 ^ h * r₃ = t) (ht : (t : C.S) = x.t) :
    (signOf signs 0 * r₀) • A + (signOf signs 1 * r₁) • R + (signOf signs 2 * r₂) • C.G + (signOf signs 3 * r₃) • (2 ^ h : ℕ) • C.G =
      x.target ↔ s • C.G = R + e • A := by
  rw [← hx.2.2, h0, h1, ← ht, ← four_sum h2]
  by_cases m : minus
  · simp only [signOf_eq (sg.1 m), m]; simp [Nat.testBit]
  · simp only [signOf_eq (sg.2 m), m]; simp [Nat.testBit]

theorem good_of {u v w t : ℕ} {e : C.S} {minus : Prop} [Decidable minus] (v0 : v ≠ 0) (v1 : v < C.n) (u1 : u < C.n)
    (s : Sel (¬ minus) w 0 u) (ht : (t : C.S) = v * e + w) (h : Sel minus t 0 u) : Hint.Good ⟨u, v, minus⟩ e := by
  refine ⟨Nat.pos_of_ne_zero v0, v1, u1, ?_⟩
  by_cases k : minus
  · rw [s.2 (not_not.2 k), h.1 k] at ht
    simp only [Hint.sign, k, decide_true, ite_true]
    push_cast at ht ⊢; linear_combination -ht
  · rw [s.1 k, h.2 k] at ht
    simp only [Hint.sign, k, decide_false, Bool.false_eq_true, ite_false]
    push_cast at ht ⊢; linear_combination -ht

section
variable {signs : W} {s e : C.S} {A R T : C.Point} {minus : Prop} [Decidable minus] {h u v d r₀ r₁ r₂ r₃ t : ℕ}

theorem plain_sum (g : Hint.Good ⟨u, v, minus⟩ e) (ht : (t : C.S) = v * s + (0 : ℕ))
    (w : Sel minus signs.toNat 2 3 ∧ r₁ + 1 = v ∧ r₂ + 2 ^ h * r₃ = t) :
    (signOf signs 0 * u) • A + (signOf signs 1 * r₁) • R + (signOf signs 2 * r₂) • C.G + (signOf signs 3 * r₃) • (2 ^ h : ℕ) • C.G =
      R ↔ s • C.G = R + e • A :=
  setup_sum ((setup_sound _ s e A R).1 (decide_eq_true g)) w.1 (by simp [plainSetup, Hint.sign])
    (by simp only [plainSetup, ← w.2.1]; push_cast; ring) w.2.2 (by simpa [plainSetup] using ht)

theorem odd_sum (g : Hint.Good ⟨u, v, minus⟩ e) (no : u % 2 = 1 ∨ v % 2 = 1) (ht : (t : C.S) = v * s + d)
    (hT : T = if u % 2 = 1 ∧ v % 2 = 1 then C.G else if v % 2 = 1 then (if minus then A else -A) else R)
    (w : Sel minus signs.toNat 2 3 ∧ r₀ + u % 2 = u + 1 ∧ r₁ + 1 = v + v % 2 ∧ r₂ + 2 ^ h * r₃ = t ∧
      Sel (u % 2 = 1 ∧ v % 2 = 1) d 1 0) :
    (signOf signs 0 * r₀) • A + (signOf signs 1 * r₁) • R + (signOf signs 2 * r₂) • C.G + (signOf signs 3 * r₃) • (2 ^ h : ℕ) • C.G =
      T ↔ s • C.G = R + e • A := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  have k := (setup_sound ⟨u, v, minus⟩ s e A R).2
  unfold oddSetup at k
  by_cases hu : u % 2 = 1 <;> by_cases hv : v % 2 = 1
  · rw [ite_eq_right (by simp [hu]), ite_eq_right (by simp [hv])] at k
    rw [hT, ite_eq_left ⟨hu, hv⟩]
    exact setup_sum (k (decide_eq_true g)) w1 (by simp [Hint.sign, show r₀ = u by omega]) (by simp [show r₁ = v by omega]) w4
      (by simpa [w5.1 ⟨hu, hv⟩] using ht)
  · rw [hT, ite_eq_right (by simp [hv]), ite_eq_right hv, show r₀ = u by omega]
    exact plain_sum g (w5.2 (by simp [hv]) ▸ ht) ⟨w1, by omega, w4⟩
  · rw [ite_eq_left (by simp; omega)] at k
    rw [hT, ite_eq_right (by simp [hu]), ite_eq_left hv]
    have := setup_sum (r₀ := r₀) (r₁ := r₁) (k (decide_eq_true ⟨g, hv⟩)) w1 (by simp [Hint.sign, show r₀ = u + 1 by omega, -mul_ite, -ite_mul])
      (by simp [show r₁ = v by omega]) w4 (by simpa [w5.2 (by simp [hu])] using ht)
    simpa only [decide_eq_true_eq] using this
  · omega

end

theorem Mask.retry {w a m : W} {p : Prop} {v r r₀ r₁ : C.F} (s : Sel (¬ v - r₀ ^ 2 = 0) w a m) (sr : Sel (¬ v - r₀ ^ 2 = 0) r r₁ r₀)
    (hm : Mask m p) (ha : Mask a (p ∧ v - r₁ ^ 2 = 0)) : Mask w (p ∧ v - r ^ 2 = 0) := by
  by_cases k : v - r₀ ^ 2 = 0
  · rw [s.2 (not_not.2 k), sr.2 (not_not.2 k)]; exact hm.congr (by simp [k])
  · rw [s.1 k, sr.1 k]; exact ha

/-- Decompression with a proposed root `r₀`. -/
theorem lift_test {t : UInt8} {bs : Bytes} (hl : bs.length = C.bytes) {e v r₀ r : C.F} {x y y₀ y₁ : ℕ}
    (he : beNat bs < C.p → e = (beNat bs : ℕ)) (hv : v = rhs e) (hr : Sel (¬ v - r₀ ^ 2 = 0) r (v ^ ((C.p + 1) / 4)) r₀)
    (hx : x < C.p) (ex : (x : C.F) = e) (h0 : y₀ < C.p) (e0 : (y₀ : C.F) = r) (h1 : y₀ ≠ 0 → y₁ < C.p) (e1 : (y₁ : C.F) = -r)
    (hy : Sel (y₀ % 2 ≠ t.toNat % 2) y y₁ y₀) :
    ((C.decodeC (t :: bs)).isSome = true ↔ ((t.toNat = 2 ∨ t.toNat = 3) ∧ beNat bs < C.p) ∧ v - r ^ 2 = 0) ∧
    ∀ P, C.decodeC (t :: bs) = some P → x < C.p ∧ y < C.p ∧ IsAff P (x : C.F) (y : C.F) := by
  obtain ⟨k1, k2⟩ := decodeC_test (C := C) t hl r₀
  have ht : t ||| 1 = 3 ↔ t.toNat = 2 ∨ t.toNat = 3 := by
    have : ∀ u : Fin 256, (UInt8.ofFin u ||| 1 = 3 ↔ (UInt8.ofFin u).toNat = 2 ∨ (UInt8.ofFin u).toNat = 3) := by decide +kernel
    exact this t.toFin
  have same (hb : beNat bs < C.p) : (((beNat bs : ℕ) : C.F) ^ 2 - 3) * (beNat bs : ℕ) + C.b = v ∧
      (if v - r₀ ^ 2 = 0 then r₀ else v ^ ((C.p + 1) / 4)) = r := by
    refine ⟨by rw [hv, he hb, rhs]; ring, ?_⟩
    split
    · exact (hr.2 (not_not.2 ‹_›)).symm
    · exact (hr.1 ‹_›).symm
  refine ⟨?_, fun P h => ?_⟩
  · rw [k1, ht, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun hb => ?_
    rw [(same hb).1, (same hb).2]
  · have hb := (k1.1 (by rw [h]; rfl)).2.1
    have := k2 P h
    rw [(same hb).1, (same hb).2, ← he hb, ← ex, ← val_of_cast h0 e0] at this
    by_cases c : y₀ % 2 ≠ t.toNat % 2
    · rw [ite_eq_left (by omega)] at this
      rw [hy.1 c, e1]
      exact ⟨hx, h1 fun z => y_ne_zero this (by rw [← e0, z]; simp), this⟩
    · rw [ite_eq_right (by omega)] at this
      rw [hy.2 c, e0]
      exact ⟨hx, h0, this⟩

theorem neg_of_add {a b : ℕ} {r : C.F} (h : a + b = C.p) (e : (b : C.F) = r) : (b ≠ 0 → a < C.p) ∧ (a : C.F) = -r :=
  ⟨by omega, by rw [eq_neg_iff_add_eq_zero, ← e, ← Nat.cast_add, h]; exact ZMod.natCast_self _⟩

theorem parity_pos {r t a b c d : W} (e1 : t = Op.eval .xor a b c) (e2 : r = Op.eval .and t (BitVec.ofNat 64 1) d) :
    0 < r.toNat ↔ a.toNat % 2 ≠ b.toNat % 2 := by
  rw [← parity_iff e1, n_and_low 1 e2 rfl]; omega

theorem prepared_sum {signs : W} {h a b r₀ r₁ r₂ r₃ : ℕ} (P : C.Point)
    (w : (signs.toNat = 0 ∧ 2 ^ h * r₀ + r₁ = b ∨ signs.toNat = 2 ∧ 2 ^ h * r₀ = b + r₁ ∨
      signs.toNat = 3 ∧ 2 ^ h * r₀ + r₁ + b = C.n ∨ signs.toNat = 1 ∧ 2 ^ h * r₀ + b = C.n + r₁) ∧ r₂ + 2 ^ h * r₃ = a) :
    (signOf signs 0 * r₀) • (2 : ℤ) ^ h • P + (signOf signs 1 * r₁) • P + (signOf signs 2 * r₂) • C.G +
      (signOf signs 3 * r₃) • (2 ^ h : ℕ) • C.G = (a : C.S) • C.G + (b : C.S) • P := by
  have key : signOf signs 2 = 1 ∧ signOf signs 3 = 1 ∧ ((signOf signs 0 * r₀ * 2 ^ h + signOf signs 1 * r₁ : ℤ) : C.S) = b := by
    rcases w.1 with ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩
    all_goals
      have e := congrArg (Nat.cast : ℕ → C.S) e
      simp only [signOf_eq s]
      simp [Nat.testBit] at e ⊢
      first | linear_combination e | linear_combination -e
  rw [key.1, key.2.1, four_sum w.2, ← mul_zsmul, ← add_zsmul, ← intCast_smul, key.2.2, add_comm]

open Classical in
/-- The equation of a Schnorr signature in the group. -/
noncomputable def groupCheck (key : Option C.Point) (s e R : Bytes) : Api.Status :=
  match key, C.decodeC R with
  | some A, some R => if beNat s < C.n ∧ C.scalar s • C.G = R + C.scalar e • A then .ok else .invalid
  | _, _ => .invalid

theorem groupCheck_eq (sh : Shell C) (s e A R : Bytes) :
    groupCheck (C.decodeC A) s e R = Api.schnorrCheck C.toParams s e A R ∧
    groupCheck (C.decodeXY A) s e R = Api.schnorrCheckXY C.toParams s e A R := by
  have hg : IsSum4 (C := C) 0 fun _ _ _ _ _ _ _ => (0, 0, 0) := fun _ _ _ _ _ _ _ _ _ h => absurd rfl h
  have hu := (soundSetup (C := C) fun _ => ⟨0, 0, false⟩).1
  have key (k : Option C.Point) (hk : ∀ P, k = some P → P ≠ 0) := show groupCheck k s e R =
      schnorrCheck sh.jacMul2 0 (fun _ _ _ _ _ _ _ => (0, 0, 0)) (fun s e => plainSetup ⟨0, 0, false⟩ s e) k s e R by
    unfold groupCheck schnorrCheck
    cases k <;> cases h : C.decodeC R <;> try rfl
    simp only [halfCheck_iff hg hu sh.jacMul2_isMul2 _ _ (hk _ rfl) (decodeC_eq_some_iff.1 h).1]
  obtain ⟨h1, h2⟩ := schnorrCheck_eq hg hu sh.jacMul2_isMul2 s e A R
  exact ⟨(key _ fun _ h => (decodeC_eq_some_iff.1 h).1).trans h1, (key _ fun _ h => (decodeXY_eq_some_iff.1 h).1).trans h2⟩

theorem groupCheck_code {key : Option C.Point} {s e R : Bytes} {w : W}
    (bad : ¬ (beNat s < C.n ∧ key.isSome = true ∧ (C.decodeC R).isSome = true) → w = BitVec.ofNat 64 2)
    (good : ∀ A P, key = some A → C.decodeC R = some P → beNat s < C.n →
      Sel (C.scalar s • C.G = P + C.scalar e • A) w (BitVec.ofNat 64 0) (BitVec.ofNat 64 2)) :
    w.toNat = (groupCheck key s e R).code := by
  unfold groupCheck
  split
  · rename_i A P h
    by_cases k : beNat s < C.n
    · by_cases q : C.scalar s • C.G = P + C.scalar e • A
      · rw [(good _ _ rfl h k).1 q, ite_eq_left ⟨k, q⟩]; rfl
      · rw [(good _ _ rfl h k).2 q, ite_eq_right fun x => q x.2]; rfl
    · rw [bad fun x => k x.1, ite_eq_right fun x => k x.1]; rfl
  · rename_i h
    rw [bad fun x => ?_]; · rfl
    obtain ⟨A, rfl⟩ := Option.isSome_iff_exists.1 x.2.1
    obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 x.2.2
    exact h _ _ rfl e

theorem second_try {r₀ r₁ r₂ t c : W} {E no : Prop} (h : r₀ = BitVec.ofNat 64 1 ∨ Sel E r₀ (BitVec.ofNat 64 0) (BitVec.ofNat 64 2))
    (q : t = Op.eval .and r₀ (BitVec.ofNat 64 1) c) (s1 : Sel no r₁ (BitVec.ofNat 64 2) (BitVec.ofNat 64 0))
    (s2 : Sel (0 < t.toNat) r₂ r₁ r₀) (e : no ↔ ¬ E) : Sel E r₂ (BitVec.ofNat 64 0) (BitVec.ofNat 64 2) := by
  subst q
  rcases h with rfl | h
  · rw [s2.1 (by simp [Op.eval])]; exact ⟨fun k => s1.2 fun n => e.1 n k, fun k => s1.1 (e.2 k)⟩
  · exact ⟨fun k => by rw [h.1 k] at s2; exact s2.2 (by simp [Op.eval]), fun k => by rw [h.2 k] at s2; exact s2.2 (by simp [Op.eval])⟩

theorem neg_of_add_S {a b : ℕ} (h : a + b = C.n) : (b ≠ 0 → a < C.n) ∧ (a : C.S) = -(b : C.S) :=
  ⟨by omega, by rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, h]; exact ZMod.natCast_self _⟩

theorem byte_le {σ : Nat → W} {r : W} {a : Atom} (e : r = catEval σ [⟨a, 0, 8⟩]) : r.toNat ≤ 255 := by
  have := n_cat e
  simp only [catNat, Nat.shiftRight_zero] at this
  omega

section
variable (sh : Shell C) {PP : Bytes} (ht : Api.trusted C.toParams PP = true) {R : C.Point × Bool}
include ht

theorem prepared_finish {a b : Bytes}
    (hR : (loadPoint C (PP.drop (2 * C.bytes))).1 = (2 : ℤ) ^ Api.halfBits C.toParams • (loadPoint C (PP.take (2 * C.bytes))).1 →
      R = sh.jacMul2 (C.scalar a) (C.scalar b) (loadPoint C (PP.take (2 * C.bytes))).1) :
    finish ((loadPoint C (PP.take (2 * C.bytes))).2 && (loadPoint C (PP.drop (2 * C.bytes))).2) (!R.2) (2 * C.bytes) (C.encodeXY R.1) =
      Api.mul2Prepared C.toParams a b PP := by
  unfold Api.mul2Prepared Api.withPoint
  rw [← mul2With_eq sh.jacMul2_isMul2]
  cases hH : C.decodeXY (PP.drop (2 * C.bytes)) with
  | none => simp [loadPoint, hH, exec_decodeXY_of_none hH, finish_invalid]
  | some H =>
    obtain ⟨B, h3, -⟩ := exec_decodeXY_of_some hH
    cases hP : C.decodeXY (PP.take (2 * C.bytes)) with
    | none => simp [mul2With, loadPoint, hP, h3, finish_invalid]
    | some P =>
      simp only [mul2With, loadPoint, hP, hH, h3, Option.getD_some] at hR ⊢
      rw [hR (trusted_iff.1 ht _ _ hP hH)]; rfl

theorem prepared_verify {rs e : Bytes} (hl : rs.length = 2 * C.bytes)
    (hR : (loadPoint C (PP.drop (2 * C.bytes))).1 = (2 : ℤ) ^ Api.halfBits C.toParams • (loadPoint C (PP.take (2 * C.bytes))).1 →
      R = sh.jacMul2 (C.scalar e * (sh.loadStrict (rs.drop C.bytes)).1⁻¹)
        ((sh.loadStrict (rs.take C.bytes)).1 * (sh.loadStrict (rs.drop C.bytes)).1⁻¹) (loadPoint C (PP.take (2 * C.bytes))).1) :
    (if (loadPoint C (PP.take (2 * C.bytes))).2 && (loadPoint C (PP.drop (2 * C.bytes))).2 && (sh.loadStrict (rs.take C.bytes)).2 &&
        (sh.loadStrict (rs.drop C.bytes)).2 && (!R.2 && (C.xNat R.1 : C.S) = (sh.loadStrict (rs.take C.bytes)).1) then Api.Status.ok
      else .invalid) = Api.ecdsaVerifyPrepared C.toParams rs PP e := by
  unfold Api.ecdsaVerifyPrepared
  rw [← sh.ecdsaVerifyWith_eq sh.jacMul2_isMul2 hl]
  cases hH : C.decodeXY (PP.drop (2 * C.bytes)) with
  | none => simp [loadPoint, hH, exec_decodeXY_of_none hH]
  | some H =>
    obtain ⟨B, h3, -⟩ := exec_decodeXY_of_some hH
    cases hP : C.decodeXY (PP.take (2 * C.bytes)) with
    | none => simp [ecdsaVerifyWith, loadPoint, hP]
    | some P =>
      simp only [ecdsaVerifyWith, loadPoint, hP, hH, h3, Option.getD_some, sh.inv_eq _ (sh.loadStrict_ne _)] at hR ⊢
      rw [hR (trusted_iff.1 ht _ _ hP hH)]
      simp [and_assoc]

end

theorem jac_eq_iff {S T : C.Point} {X Y Z x y : C.F} (hS : Rep.jac S X Y Z) (hT : IsAff T x y) :
    X = x * Z ^ 2 ∧ Y = y * Z ^ 3 ↔ S = T := by
  obtain ⟨a, b, h, hz, rfl, rfl⟩ := hS
  rw [mul_left_inj' (pow_ne_zero _ hz), mul_left_inj' (pow_ne_zero _ hz)]
  exact ⟨fun ⟨e1, e2⟩ => h.point_eq (e1 ▸ e2 ▸ hT), fun e => h.unique (e ▸ hT)⟩

end NistP.Shell
