import LowerBounds.Generic.Dispersed.Proof.Decode
import LowerBounds.Generic.Dispersed.Proof.WindowsFigures
/-! # Witness at the printed rows: 17 of 25, eight corrupt, nine values on each polynomial

An encryption that keeps the plaintext in the clear and adds the largest error allowed meets the premise on decryption at
each modulus. It has no secrecy, so the bound on forgery then says nothing: the security rests on the CPA term. -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Common LowerBounds.Exact

theorem prime_any : Nat.Prime (67 * 2 ^ 238 + 1) := by
  change Nat.Prime 29594688335037937520520233137443885140110355272666617548536903871651381249
  refine lucas_primality _ 3 (by reduce_mod_char) fun r hr hd => ?_
  have h : r ∣ 2 ^ 238 * 67 := hd
  simp only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by decide : 238 ≠ 0)] at h
  rcases h with h | h <;> rw [Nat.prime_dvd_prime_iff_eq hr (by norm_num)] at h <;> subst h <;> reduce_mod_char <;> decide
theorem prime_named : Nat.Prime (4621 * 2 ^ 236 + 1) := by
  change Nat.Prime 510287517896307124187776109433314153852425192966389700342496391010824749057
  refine lucas_primality _ 3 (by reduce_mod_char) fun r hr hd => ?_
  have h : r ∣ 2 ^ 236 * 4621 := hd
  simp only [hr.dvd_mul, hr.prime.dvd_pow_iff_dvd (by decide : 236 ≠ 0)] at h
  rcases h with h | h <;> rw [Nat.prime_dvd_prime_iff_eq hr (by norm_num)] at h <;> subst h <;> reduce_mod_char <;> decide

/-- The field of bytes. -/
abbrev Byte := GaloisField 2 8
instance : Fintype Byte := Fintype.ofFinite _
/-- A naming of the bytes that sends 0 to 0. -/
def naming : Byte ≃ Fin 256 :=
  let e : Byte ≃ Fin 256 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]; norm_num)
  e.trans (Equiv.swap (e 0) 0)
theorem naming_zero : naming 0 = 0 := Equiv.swap_apply_left _ _

variable {S : Signer} {F : Type} [Field F] [Fintype F]
/-- An encryption in the clear, with the error `B`, at any modulus. -/
def inClear (ρ : Params S F) (P B : ℕ) [NeZero P] : ρ.Enc where
  n := 1
  P := P
  Pub := Unit
  Ct := S.Γ.SK × Key F
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ x => PMF.pure x
  eval := fun y mu _ x u _ => (if ρ.bit (ρ.circuit x y.2.1 mu y.2.2.1) u then (y.2.2.2 : ZMod P) else 0) + (B : ℤ)
omit [Fintype F] in
theorem inClear_good (ρ : Params S F) (P B : ℕ) [NeZero P] (pk : S.Γ.PK) (x : S.Γ.SK × Key F) :
    ρ.Good (inClear ρ P B) B pk () (fun _ => 1) x x := fun eta msg A s u _ _ => ⟨B, by simp, by
  change ∑ _l : Fin 1, ((if ρ.bit (ρ.circuit x eta (S.rep pk msg) A) u then (s : ZMod P) else 0) + ((B : ℤ) : ZMod P)) * 1 = _
  rw [Fin.sum_univ_one, mul_one]; rfl⟩
omit [Fintype F] in
theorem inClear_correct (ρ : Params S F) (P B : ℕ) [NeZero P] : ρ.CorrectOn (inClear ρ P B) B := by
  intro pub dk hk k _ key ct hct
  simp only [inClear, PMF.support_pure] at hk hct
  obtain ⟨-, rfl⟩ := hk
  subst hct
  exact inClear_good ρ P B _ _

/-- The format of the first row of the table of costs, in the named form or in the form for any `T`. -/
def row (named : Bool) (B' : ℕ) : Format :=
  if named then ⟨9, 248, 4621 * 2 ^ 236 + 1, 12, 272, 2 ^ 192 * 12 * spread 25 8 9 * 248 * B'⟩
  else ⟨9, 244, 67 * 2 ^ 238 + 1, 13, 268, 2 ^ 192 * 13 * spread 25 8 9 * 244 * B'⟩
/-- The values of a key of ML-DSA-65 at 17 of 25, on any keyed functions and any hash. -/
def values (X : Fips204.Xof) (b : Fips204.Bound) (named : Bool) (B' : ℕ) (master : Key Byte → Use Byte 25 → Key Byte)
    (token : Key Byte → Bytes × Finset (Fin 25) → Key Byte) (stream : Key Byte → Bytes × Fin 25 → Fin 136 → Byte)
    (noise : Key Byte → (x : Slot 25) → x.Noise) (hash : List ℕ → Bytes) : Params (standard X b) Byte where
  N := 25
  T := 17
  named := named
  byte := naming
  coins := Equiv.piCongrRight fun _ => naming
  encode sg u := naming.symm ((Option.getD (α := Bytes) sg []).getD u 0)
  formed := Formatted
  master := master
  token := token
  stream := stream
  f := 8
  gmax := 9
  formats := {row named B'}
  noise := noise
  hash := hash
  blank := (([] : Bytes), 0)

theorem spread_eq : spread 25 8 9 = 171215581931240689180800 := by decide +kernel

omit [Fintype F] in
/-- Some prime modulus meets all refusals for decoding, under the stated size. -/
theorem decodes (ρ : Params S F) (named : Bool) (B' : ℕ) (hB : 1 ≤ B') (hN : ρ.N = 25) (hf : ρ.f = 8) (hg : ρ.gmax = 9)
    (hbits : ρ.bits = if named then 26728 else 28520) : ∃ (P : ℕ) (_ : NeZero P),
    P < 2 ^ (if named then 559 else 555) * B' ∧ ρ.Decodes (inClear ρ P B') (row named B') B' 10874292 := by
  have hW : Widest ρ.N ρ.f 9 10874292 := by rw [hN, hf]; exact widest_17
  obtain ⟨P, hP, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (36 * (row named B').p₀ * 10874292 * (row named B').Bsm) (by
      cases named <;> simp only [row, spread_eq, if_true, Bool.false_eq_true, if_false] <;> positivity)
  refine ⟨P, ⟨hP.ne_zero⟩, ?_⟩
  change _ ∧ _ ∧ P.Prime ∧ ρ.N ≤ P ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ≤ P ∧ _
  rw [hbits, hg]
  cases named <;> simp only [row, spread_eq, if_true, Bool.false_eq_true, if_false] at h1 h2 ⊢
  · refine ⟨by omega, by omega, hP, by omega, le_rfl, prime_any, by norm_num, by omega, by norm_num, hW, by decide +kernel, h1.le, ?_⟩
    rw [hN, hf]; omega
  · refine ⟨by omega, by omega, hP, by omega, le_rfl, prime_named, by norm_num, by omega, by norm_num, hW, by decide +kernel, h1.le, ?_⟩
    rw [hN, hf]; omega

/-- **Witness.** At both printed rows, for each `B' ≥ 1` and all keyed functions, the premises of `Standard`, and those of
`Signs`, `SignsValid` and `FailsRefused` on sizes, encoding, encryption and decoding, hold together with eight corrupt parties and `f + g ≤ N`, at a modulus under `2^555 B'` or `2^559 B'`. An answer and a token
take 468 bytes, or 440 in the named form. -/
theorem rows (X : Fips204.Xof) (b : Fips204.Bound) (named : Bool) (B' Qs Qm : ℕ) (hB : 1 ≤ B') master token stream noise hash :
    let ρ := values X b named B' master token stream noise hash
    let φ := row named B'
    ∃ (E : ρ.Enc) (B : ρ.Forger E), #B.corrupt = 8 ∧ E.P.Prime ∧
      (ρ.formed = Formatted ∧ ρ.Sized ∧ ρ.N ≤ E.P ∧ ρ.CorrectOn E B' ∧ #B.corrupt = ρ.f ∧
        (∀ ψ ∈ ρ.formats, ψ.g ≤ ρ.gmax ∧ 2 ^ 192 * ψ.np * spread ρ.N ρ.f ψ.g * ψ.κ * B' ≤ ψ.Bsm) ∧ ρ.Asks E B Qs Qm) ∧
      φ ∈ ρ.formats ∧ ρ.Decodes E φ B' 10874292 ∧ (∀ (σ : Bytes) u, ρ.encode (some σ) u = ρ.byte.symm (σ.getD u 0)) ∧
      E.P < 2 ^ (if named then 559 else 555) * B' ∧ ρ.f + φ.g ≤ ρ.N ∧ ρ.encode none = 0 ∧
      (φ.np * φ.b + 7) / 8 + 32 = if named then 440 else 468 := by
  intro ρ φ
  obtain ⟨P, _, hP, hd⟩ := decodes ρ named B' hB rfl rfl rfl (by cases named <;> rfl)
  have h8 : #(univ.filter fun i : Fin 25 => i.val < 8) = 8 := by decide
  refine ⟨inClear ρ P B', ⟨(univ.filter fun i : Fin 25 => i.val < 8 : Finset (Fin 25)), fun _ => pure ([], ([] : Bytes))⟩, h8,
    hd.2.1, ⟨rfl, ⟨by change 17 ≤ 25; omega, by change 25 ≤ 255; omega, naming_zero⟩, hd.2.2.1, inClear_correct ρ P B', h8,
      fun ψ hψ => ?_, fun _ => ⟨trivial, Nat.zero_le _⟩⟩, mem_singleton_self _, hd, fun _ _ => rfl, hP,
    by cases named <;> exact (by decide : 8 + 9 ≤ 25), funext fun _ => naming.symm_apply_eq.2 naming_zero.symm,
    by cases named <;> simp [φ, row]⟩
  obtain rfl := mem_singleton.1 hψ
  cases named <;> exact ⟨le_rfl, le_rfl⟩

end LowerBounds.Generic.Dispersed.Witness
