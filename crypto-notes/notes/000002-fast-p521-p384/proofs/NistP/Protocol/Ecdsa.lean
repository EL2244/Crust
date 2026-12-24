import NistP.Protocol.Encoding
import NistP.Protocol.Compare

/-!
# ECDSA (FIPS 186-5, section 6.4)

The scheme as relations in the group, completeness, and the proof that the executable functions of
`NistP.Protocol.EcdsaExec` decide these relations. The digest enters as the number `e`.
-/
namespace NistP.Curve
variable (C : Curve)

/-- `P` is finite and its x-coordinate, as a number below `p`, is `r` modulo `n`. -/
def XModN (P : C.Point) (r : C.S) : Prop := ∃ x y : C.F, IsAff P x y ∧ (x.val : C.S) = r

/-- `(r, s)` is the signature of `e` under the private key `d` with the nonce `k`. -/
def EcdsaSigns (d k e r s : C.S) : Prop :=
  C.XModN (k • C.G) r ∧ s = k⁻¹ * (e + r * d) ∧ r ≠ 0 ∧ s ≠ 0

/-- `(r, s)` passes verification for `e` under the public key `Q`. -/
def EcdsaValid (Q : C.Point) (e r s : C.S) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ C.XModN ((e * s⁻¹) • C.G + (r * s⁻¹) • Q) r

variable {C}

theorem XModN.ne_zero {P : C.Point} {r : C.S} (h : C.XModN P r) : P ≠ 0 :=
  let ⟨_, _, h, _⟩ := h; h.ne_zero

theorem XModN.neg {P : C.Point} {r : C.S} (h : C.XModN P r) : C.XModN (-P) r :=
  let ⟨x, y, h, e⟩ := h; ⟨x, -y, h.neg, e⟩

theorem xModN_iff_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) {r : ℕ} (hr : r < C.n) :
    C.XModN P r ↔ x.val % C.n = r := by
  have e : (x.val : C.S) = r ↔ x.val % C.n = r := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  constructor
  · rintro ⟨x', y', h', hx⟩
    rw [← (h.unique h').1] at hx
    exact e.1 hx
  · intro hx; exact ⟨x, y, h, e.2 hx⟩

/-- STATUS: Completeness of ECDSA: a signature made with the private key `d` passes verification
under the public key `d G`. -/
theorem EcdsaSigns.valid {d k e r s : C.S} (h : C.EcdsaSigns d k e r s) :
    C.EcdsaValid (d • C.G) e r s := by
  obtain ⟨hx, hs, hr0, hs0⟩ := h
  have hk : k ≠ 0 := fun h0 => hx.ne_zero ((smul_eq_zero_iff _ _).2 (.inl h0))
  refine ⟨hr0, hs0, ?_⟩
  have : e * s⁻¹ + r * s⁻¹ * d = k := by
    have : e + r * d = k * s := by rw [hs]; field_simp
    calc e * s⁻¹ + r * s⁻¹ * d = (e + r * d) * s⁻¹ := by ring
      _ = k := by rw [this]; field_simp
  rwa [smul_smul, ← add_smul, this]

/-- STATUS: Verification accepts exactly the pairs that the signer makes with some nonce. -/
theorem ecdsaValid_iff {d e r s : C.S} :
    C.EcdsaValid (d • C.G) e r s ↔ ∃ k, C.EcdsaSigns d k e r s := by
  refine ⟨fun ⟨hr0, hs0, hx⟩ => ?_, fun ⟨_, h⟩ => h.valid⟩
  rw [smul_smul, ← add_smul] at hx
  refine ⟨_, hx, ?_, hr0, hs0⟩
  have hk : e * s⁻¹ + r * s⁻¹ * d ≠ 0 := fun h0 => hx.ne_zero (by rw [h0]; exact zero_smul _ _)
  rw [eq_inv_mul_iff_mul_eq₀ hk]
  field_simp

/-- STATUS: The nonces `k` and `-k` give the signatures `(r, s)` and `(r, -s)`; so a signer can choose
the sign of the point `k G` at no cost. -/
theorem EcdsaSigns.neg {d k e r s : C.S} (h : C.EcdsaSigns d k e r s) :
    C.EcdsaSigns d (-k) e r (-s) := by
  obtain ⟨hx, hs, hr0, hs0⟩ := h
  refine ⟨by rw [neg_smul]; exact hx.neg, by rw [hs, inv_neg]; ring, hr0, neg_ne_zero.2 hs0⟩

theorem natCast_S_ne_zero_iff {r : ℕ} (hr : r < C.n) : (r : C.S) ≠ 0 ↔ 0 < r := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero _),
    fun h hd => absurd (Nat.le_of_dvd h hd) (by omega)⟩

theorem mod_n_smul (k : ℕ) (P : C.Point) : (k % C.n) • P = k • P := by
  rw [← natCast_smul, ZMod.natCast_mod, natCast_smul]

theorem exec_mul2 (a b : ℕ) (P : C.Point) :
    Exec.mul2 C.toParams a b (C.toExec P) = C.toExec (a • C.G + b • P) := by
  rw [Exec.mul2, ← toExec_G, toExec_mul, toExec_mul, toExec_add]

/-- STATUS: The executable signing function returns `(r, s)` exactly if these are the reduced numbers
of the signature in the group. -/
theorem exec_ecdsaSign_iff {d k e r s : ℕ} :
    Exec.ecdsaSign C.toParams d k e = some (r, s) ↔
      r < C.n ∧ s < C.n ∧ C.EcdsaSigns d k e r s := by
  have hn := C.n_prime.pos
  rw [Exec.ecdsaSign, ← toExec_G, toExec_mul, EcdsaSigns, natCast_smul]
  by_cases h0 : k • C.G = 0
  · simp only [h0, toExec_zero]
    exact ⟨nofun, fun h => absurd rfl h.2.2.1.ne_zero⟩
  obtain ⟨x, y, h⟩ := exists_isAff h0
  rw [toExec_of_isAff h]
  have hs (r : ℕ) : ((invMod k C.n * (e + r * d) % C.n : ℕ) : C.S) = (k : C.S)⁻¹ * (e + r * d) := by
    rw [ZMod.natCast_mod]; push_cast; rw [invMod_cast_n]
  simp only
  constructor
  · intro hh
    split at hh
    · cases hh
    · rename_i hc
      cases hh
      have h1 := Nat.mod_lt x.val hn
      have h2 := Nat.mod_lt (invMod k C.n * (e + x.val % C.n * d)) hn
      exact ⟨h1, h2, (xModN_iff_of_isAff h h1).2 rfl, hs _,
        (natCast_S_ne_zero_iff h1).2 (by omega), (natCast_S_ne_zero_iff h2).2 (by omega)⟩
  · rintro ⟨hr, hs', hx, he, hr0, hs0⟩
    rw [xModN_iff_of_isAff h hr] at hx
    rw [← hs, ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hs'] at he
    rw [natCast_S_ne_zero_iff hr] at hr0
    rw [natCast_S_ne_zero_iff hs'] at hs0
    rw [hx, ← he, ite_eq_right (by omega)]

/-- STATUS: For a key given by the coordinates of a finite point of the curve, the executable verification
accepts exactly if `r` and `s` are below `n` and the verification relation holds in the group. -/
theorem exec_ecdsaVerify_iff {Q : C.Point} {A : ℕ × ℕ} (hQ : C.toExec Q = some A) {e r s : ℕ} :
    Exec.ecdsaVerify C.toParams A e r s = true ↔ r < C.n ∧ s < C.n ∧ C.EcdsaValid Q e r s := by
  have hc (a : ℕ) (P : C.Point) : (a * invMod s C.n % C.n) • P = ((a : C.S) * (s : C.S)⁻¹) • P := by
    rw [mod_n_smul, ← natCast_smul, Nat.cast_mul, invMod_cast_n]
  simp only [Exec.ecdsaVerify, ← hQ, exec_mul2, hc, EcdsaValid, Bool.and_eq_true, decide_eq_true_eq]
  generalize ((e : C.S) * (s : C.S)⁻¹) • C.G + ((r : C.S) * (s : C.S)⁻¹) • Q = R
  by_cases hr : r < C.n; swap
  · simp [hr]
  by_cases hs : s < C.n; swap
  · simp [hs]
  rw [natCast_S_ne_zero_iff hr, natCast_S_ne_zero_iff hs]
  by_cases h0 : R = 0
  · simp only [h0, toExec_zero]
    exact ⟨fun h => by simp at h, fun h => absurd rfl h.2.2.2.2.ne_zero⟩
  · obtain ⟨x, y, h⟩ := exists_isAff h0
    simp only [toExec_of_isAff h, xModN_iff_of_isAff h hr, beq_iff_eq]
    tauto

/-- STATUS: Verification without inversion modulo `p`: if `(X, Y, Z)` are Jacobian coordinates of
`u₁ G + u₂ Q` (with `Z = 0` for infinity), the test on `r`, `X` and `Z` decides the relation. -/
theorem ecdsaValid_iff_xMatches {Q : C.Point} {e r s : ℕ} (hr0 : 0 < r) (hr : r < C.n)
    (hs0 : 0 < s) (hs : s < C.n) {X Y Z : ℕ} {R : C.Point}
    (hR : R = ((e : C.S) * (s : C.S)⁻¹) • C.G + ((r : C.S) * (s : C.S)⁻¹) • Q)
    (h0 : (Z : C.F) = 0 → R = 0)
    (h1 : (Z : C.F) ≠ 0 → IsAff R ((X : C.F) / (Z : C.F) ^ 2) ((Y : C.F) / (Z : C.F) ^ 3)) :
    Exec.xMatches C.toParams r X Z = true ↔ C.EcdsaValid Q e r s := by
  rw [EcdsaValid, ← hR, natCast_S_ne_zero_iff hr, natCast_S_ne_zero_iff hs]
  by_cases hZ : (Z : C.F) = 0
  · rw [xMatches_zero hZ]
    exact ⟨nofun, fun h => absurd (h0 hZ) h.2.2.ne_zero⟩
  · rw [xMatches_iff hZ (x := (X : C.F) / (Z : C.F) ^ 2) (by field_simp) hr,
      xModN_iff_of_isAff (h1 hZ) hr]
    tauto

/-! ## The digest as a number -/

/-- STATUS: `bits2int` keeps a digest of at most `bits` bits whole. -/
theorem _root_.NistP.Exec.bits2int_of_le (c : Params) {h : Bytes} (hl : 8 * h.length ≤ c.bits) :
    Exec.bits2int c h = beNat h := by
  rw [Exec.bits2int, Nat.sub_eq_zero_of_le hl, Nat.shiftRight_zero]

/-- STATUS: `bits2int` is below `2^bits`; it is the digest, as a number, divided by two to the number of
its bits in excess of `bits`. -/
theorem _root_.NistP.Exec.bits2int_spec (c : Params) (h : Bytes) :
    Exec.bits2int c h < 2 ^ c.bits ∧
      Exec.bits2int c h = beNat h / 2 ^ (8 * h.length - c.bits) := by
  have e : Exec.bits2int c h = beNat h / 2 ^ (8 * h.length - c.bits) := Nat.shiftRight_eq_div_pow _ _
  refine ⟨?_, e⟩
  rw [e, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  have := beNat_lt h
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
  exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end NistP.Curve
