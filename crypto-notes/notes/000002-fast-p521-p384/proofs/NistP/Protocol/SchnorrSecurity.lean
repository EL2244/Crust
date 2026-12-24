import NistP.Protocol.Schnorr
import NistP.Protocol.SchnorrGame

/-!
# The security reduction for the Schnorr signature on a curve

`NistP.Protocol.SchnorrGame` applied to the byte strings of `NistP.Protocol.SchnorrExec`. The
challenge hash is a random oracle with values of `L + 32` bytes, where `L` is the length of a scalar.

What the theorem `reduction` idealises: secret keys and nonces are uniform scalars drawn afresh, where the
scheme derives them from the seed by the same hash function under other roles.

* Proved: the bound for keys and nonces that are reduced uniform hash values (`reduction_reduced`). The
  loss counts for each user and, since the game draws a scalar for every step, for each of the `q` steps.
* Proved: signing and verification on bytes are those of the game (`sign_eq_realSigner`, `forgery_wins`).
* `NistP.Protocol.SchnorrSeeds` removes the idealisation: one theorem on forgers of byte strings against
  the scheme as it is specified, with keys and nonces derived from seeds.

A signature counts as given out by the value of its key, not by the user's name. The game lets the
forger name any points, the point at infinity too. Its oracle gives `L + 32` bytes, while the real
function also has longer outputs. Running time is not modelled.
-/
namespace NistP.Curve.Schnorr
open Exec.Schnorr Finset
open scoped BigOperators
variable (C : Curve) (S : Suite)

/-- Contexts have at most 255 bytes. -/
abbrev Ctx := {ctx : Bytes // ctx.length < 256}

/-- Hash values of `L + 32` bytes, as numbers. -/
abbrev Wide := Fin (256 ^ wide C.toParams)

instance : Nonempty (Wide C) := ⟨⟨0, by positivity⟩⟩

/-- The scheme on the curve, with the strings that `challenge` hashes. -/
def scheme : SchnorrGame.Scheme (Ctx × Bytes) Bytes (Wide C) C.S C.Point where
  G := C.G
  enc A R m := hashInput S 2 m.1 (C.encodeC R ++ C.encodeC A ++ m.2)
  φ h := scalar C.toParams (beBytes (wide C.toParams) h)

/-- The same with any map `φ` from hash values to challenges. -/
def schemeOf (φ : Wide C → C.S) : SchnorrGame.Scheme (Ctx × Bytes) Bytes (Wide C) C.S C.Point :=
  { scheme C S with φ := φ }

variable {C S}

theorem scheme_φ (h : Wide C) : (scheme C S).φ h = ((h : ℕ) : C.S) := by
  simp only [scheme, scalar, beNat_beBytes h.2, ZMod.natCast_mod]

/-- No compressed encoding is a proper prefix of another. -/
theorem encodeC_append_inj {P Q : C.Point} {u v : Bytes} (h : C.encodeC P ++ u = C.encodeC Q ++ v) :
    P = Q ∧ u = v := by
  have key : ∀ {P : C.Point} {u v : Bytes}, P ≠ 0 → C.encodeC P ++ u ≠ C.encodeC 0 ++ v := by
    intro P u v hP h
    obtain ⟨x, y, hP⟩ := exists_isAff hP
    rw [encodeC_of_isAff hP, encodeC_zero] at h
    have := (List.cons.inj h).1
    split at this <;> cases this
  have hl : (C.encodeC P).length = (C.encodeC Q).length := by
    by_cases hP : P = 0 <;> by_cases hQ : Q = 0
    · rw [hP, hQ]
    · exact absurd (hP ▸ h).symm (key hQ)
    · exact absurd (hQ ▸ h) (key hP)
    · rw [length_encodeC hP, length_encodeC hQ]
  exact (List.append_inj h hl).imp_left fun e => encodeC_injective e

theorem scheme_prefixed : (scheme C S).Prefixed := by
  rintro A R ⟨ctx, m⟩ A' R' ⟨ctx', m'⟩ h
  obtain ⟨-, e1, e2⟩ := hashInput_inj ctx.2 ctx'.2 h
  rw [List.append_assoc, List.append_assoc] at e2
  obtain ⟨rfl, e3⟩ := encodeC_append_inj e2
  obtain ⟨rfl, e4⟩ := encodeC_append_inj e3
  exact ⟨rfl, rfl, Prod.ext (Subtype.ext e1) e4⟩

/-- STATUS: The equation by which the game judges a forgery is that of the executable verifier, if the
hash function has the oracle's value at the hashed string. -/
theorem verify_iff_game {A R : C.Point} (hA : A ≠ 0) (hR : R ≠ 0) (s : C.S) (m : Ctx × Bytes)
    {h : Wide C} (hh : S.xof ((scheme C S).enc A R m) (wide C.toParams) = beBytes (wide C.toParams) h) :
    verify C.toParams S (C.encodeC A) m.1 m.2 (encodeSig C R s) = true ↔
      s • (scheme C S).G = R + (scheme C S).φ h • A := by
  have hc : chal C S R A m.1 m.2 = (scheme C S).φ h := by
    simp only [scheme] at hh ⊢
    rw [chal, challenge, Exec.Schnorr.hash, hh]
  have hp : Parsed C (C.encodeC A) (encodeSig C R s) A R s := ⟨hA, hR, rfl, rfl⟩
  rw [verify_iff, ← hc]
  constructor
  · rintro ⟨A', R', s', hp', he⟩
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique hp'
    exact he
  · exact fun he => ⟨A, R, s, hp, he⟩

open Classical SchnorrGame in
/-- STATUS: If the signer of the game has the secret scalar of a seed and is given the nonce that the
scheme derives, and the hash function has the oracle's value at the hashed string, then the signer's
answer, encoded, is the signature that `sign` computes. -/
theorem sign_eq_realSigner {U : Type} {a : U → C.S} {j : U} {seed : Bytes} (ha : a j = secret C S seed)
    (c : Config U (Ctx × Bytes) Bytes (Wide C) C.S C.Point) (m : Ctx × Bytes) (h : Wide C) {r : C.S}
    (hr : r = nonce C.toParams S seed (publicKey C.toParams S seed) m.1 m.2)
    (hh : S.xof ((scheme C S).enc (a j • C.G) (r • C.G) m) (wide C.toParams) =
      beBytes (wide C.toParams) (ask c ((scheme C S).enc (a j • C.G) (r • C.G) m) h).1.h) :
    ∃ R s log, realSigner (scheme C S) a c j m (h, r) = some (R, s, log) ∧
      sign C.toParams S seed (publicKey C.toParams S seed) m.1 m.2 = encodeSig C R s := by
  refine ⟨_, _, _, rfl, ?_⟩
  obtain ⟨r', -, e, hs⟩ := sign_eq (C := C) (S := S) seed (publicKey C.toParams S seed) m.1 m.2
  obtain rfl : r = r' := hr.trans e.symm
  rw [hs, publicKey_eq, ← ha]
  simp only [scheme] at hh ⊢
  rw [challenge, Exec.Schnorr.hash, hh]

/-- The byte strings of a key, a message and a signature of the game. -/
def toBytes (y : C.Point × (Ctx × Bytes) × C.Point × C.S) : Bytes × (Ctx × Bytes) × Bytes :=
  (C.encodeC y.1, y.2.1, encodeSig C y.2.2.1 y.2.2.2)

open Classical SchnorrGame in
/-- STATUS: A forgery on bytes is a win of the game: if `verify` accepts byte strings under a user's key
that are not the encoding of anything that a signer gave out, they encode a point `R` and a scalar `s`
with which the forger wins, provided that the hash function has the oracle's value at the hashed
string. -/
theorem forgery_wins {U : Type} {A : U → C.Point} {j : U} {m : Ctx × Bytes} {sig : Bytes}
    (hv : verify C.toParams S (C.encodeC (A j)) m.1 m.2 sig = true)
    {signed : List (C.Point × (Ctx × Bytes) × C.Point × C.S)}
    (hnew : (C.encodeC (A j), m, sig) ∉ signed.map toBytes) :
    ∃ R s, sig = encodeSig C R s ∧ ∀ (log : List (Entry Bytes (Wide C))) (time qs : ℕ)
      (signer : Signer U (Ctx × Bytes) Bytes (Wide C) C.S C.Point) (t : Wide C × C.S),
      let c : Config U (Ctx × Bytes) Bytes (Wide C) C.S C.Point :=
        ⟨.running (.forge j m R s), log, signed, time⟩
      S.xof ((scheme C S).enc (A j) R m) (wide C.toParams) =
        beBytes (wide C.toParams) (ask c ((scheme C S).enc (A j) R m) t.1).1.h →
      Won (step (scheme C S) A qs signer c t) := by
  obtain ⟨A', R, s, hp, -⟩ := verify_iff.1 hv
  obtain e : A j = A' := encodeC_injective hp.pk_eq
  subst e
  refine ⟨R, s, hp.sig_eq, fun log time qs signer t => ?_⟩
  intro c hh
  rw [hp.sig_eq] at hv hnew
  have h1 := (verify_iff_game hp.A_ne hp.R_ne s m hh).1 hv
  have h2 : (A j, m, R, s) ∉ signed := fun hm => hnew (List.mem_map.2 ⟨_, hm, rfl⟩)
  exact ⟨j, m, R, s, _, ite_eq_left ⟨h2, h1⟩⟩

/-- STATUS: Two valid signatures under one key with the same `R` and different challenges, for any
two hash functions and messages, give the secret key.

Remark: so a nonce must depend on all that the challenge depends on. -/
theorem extract {S' : Suite} {pk sig sig' ctx ctx' m m' : Bytes} {A R : C.Point} {s s' : C.S}
    (hp : Parsed C pk sig A R s) (hp' : Parsed C pk sig' A R s')
    (h : verify C.toParams S pk ctx m sig = true) (h' : verify C.toParams S' pk ctx' m' sig' = true)
    (hc : chal C S R A ctx m ≠ chal C S' R A ctx' m') :
    A = ((s - s') / (chal C S R A ctx m - chal C S' R A ctx' m')) • C.G := by
  obtain ⟨_, _, _, h1, h2⟩ := verify_iff.1 h
  obtain ⟨_, _, _, h1', h2'⟩ := verify_iff.1 h'
  obtain ⟨rfl, rfl, rfl⟩ := hp.unique h1
  obtain ⟨rfl, rfl, rfl⟩ := hp'.unique h1'
  exact SchnorrGame.special_soundness h2 h2' hc

/-! ## Reduction of long strings -/

/-- A uniform number below `N` has a given residue with probability at most `1 / n + 1 / N`. -/
theorem pr_natCast_eq {N n : ℕ} (hN : 0 < N) [NeZero n] (k : ZMod n) :
    pr (fun h : Fin N => ((h : ℕ) : ZMod n) = k) ≤ 1 / n + 1 / N := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : #{h : Fin N | ((h : ℕ) : ZMod n) = k} ≤ #(range (N / n + 1)) := by
    refine card_le_card_of_injOn (fun h => h.val / n) (fun h _ => ?_) fun h hh h' hh' e => ?_
    · simpa [Nat.lt_succ_iff] using Nat.div_le_div_right h.2.le
    · have e' := (mem_filter.1 (mem_coe.1 hh)).2.trans (mem_filter.1 (mem_coe.1 hh')).2.symm
      rw [ZMod.natCast_eq_natCast_iff'] at e'
      apply Fin.ext
      rw [← Nat.div_add_mod h.val n, ← Nat.div_add_mod h'.val n, e']
      exact congrArg (fun x => n * x + _) e
  have h2 : (#{h : Fin N | ((h : ℕ) : ZMod n) = k} : ℝ) ≤ N / n + 1 := by
    rw [card_range] at h1
    exact (Nat.cast_le.2 h1).trans (by push_cast; gcongr; exact Nat.cast_div_le)
  rw [pr_eq_card, Fintype.card_fin, div_le_iff₀ hN']
  refine h2.trans (le_of_eq ?_)
  field_simp

theorem pr_φ_eq (k : C.S) :
    pr (fun h => (scheme C S).φ h = k) ≤ 1 / C.n + 1 / 256 ^ wide C.toParams := by
  simp only [scheme_φ]
  exact_mod_cast pr_natCast_eq (N := 256 ^ wide C.toParams) (by positivity) k

/-- STATUS: For one uniform hash value of `L + 32` bytes, reduced modulo `n` with zero taken as one, an
event is more likely than for a uniform scalar by at most `(n + 1) / 256^(L + 32) + 1 / n`. -/
theorem pr_nz_scalar_le (test : C.S → Prop) :
    pr (fun h : Wide C => test (nz (scalar C.toParams (beBytes (wide C.toParams) h)) : ℕ)) ≤
      pr test + ((C.n + 1) / 256 ^ wide C.toParams + 1 / C.n) := by
  classical
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  set N : ℝ := 256 ^ wide C.toParams with hN
  have hN0 : 0 < N := by positivity
  have hb : ∀ k : C.S, pr (fun h : Wide C => ((h : ℕ) : C.S) = k) ≤ 1 / C.n + 1 / N := fun k => by
    simpa only [scheme_φ] using pr_φ_eq (S := ⟨[], fun _ _ => [], id⟩) k
  have h1 : ∀ h : Wide C, ind (test (nz (scalar C.toParams (beBytes (wide C.toParams) h)) : ℕ)) ≤
      (∑ k : C.S with test k, ind (((h : ℕ) : C.S) = k)) + ind (((h : ℕ) : C.S) = 0) := by
    intro h
    have h0 : 0 ≤ ∑ k : C.S with test k, ind (((h : ℕ) : C.S) = k) :=
      sum_nonneg fun _ _ => ind_nonneg _
    by_cases hz : ((h : ℕ) : C.S) = 0
    · rw [ind_of hz]; exact le_add_of_nonneg_of_le h0 (ind_le_one _)
    · have e : ((nz (scalar C.toParams (beBytes (wide C.toParams) h)) : ℕ) : C.S) = (h : ℕ) := by
        rw [scalar, beNat_beBytes h.2, nz, ite_eq_right, ZMod.natCast_mod]
        intro e; apply hz; rw [← ZMod.natCast_mod, e, Nat.cast_zero]
      rw [e, ind_of_not hz, add_zero]
      by_cases ht : test ((h : ℕ) : C.S)
      · rw [ind_of ht, ← ind_of (rfl : ((h : ℕ) : C.S) = (h : ℕ))]
        exact single_le_sum (f := fun k => ind (((h : ℕ) : C.S) = k)) (fun _ _ => ind_nonneg _)
          (mem_filter.2 ⟨mem_univ _, ht⟩)
      · rw [ind_of_not ht]; exact h0
  have hcard : (#{k : C.S | test k} : ℝ) ≤ C.n := by
    have := card_le_univ ({k : C.S | test k} : Finset C.S)
    rw [ZMod.card] at this
    exact_mod_cast this
  refine (expect_le_expect fun h _ => h1 h).trans ?_
  rw [expect_add_distrib, expect_sum_comm]
  refine (add_le_add (sum_le_card_nsmul _ _ _ fun k _ => hb k) (hb 0)).trans ?_
  rw [pr_eq_card, ZMod.card, nsmul_eq_mul, mul_add, mul_one_div, mul_one_div]
  have h2 : (#{k : C.S | test k} : ℝ) / N ≤ C.n / N := by gcongr
  rw [add_div]
  linarith

/-- STATUS: For `k` independent uniform hash values, reduced in this way, an event is more likely than for
uniform scalars by at most `k ((n + 1) / 256^(L + 32) + 1 / n)`. -/
theorem pr_nz_scalars_le (k : ℕ) (test : (Fin k → C.S) → Prop) :
    pr (fun h : Fin k → Wide C =>
        test fun i => (nz (scalar C.toParams (beBytes (wide C.toParams) (h i))) : ℕ)) ≤
      pr test + k * ((C.n + 1) / 256 ^ wide C.toParams + 1 / C.n) :=
  pr_draws_le (fun h : Wide C => ((nz (scalar C.toParams (beBytes (wide C.toParams) h)) : ℕ) : C.S))
    pr_nz_scalar_le k test

/-- The first term is at most `2^-256`. -/
theorem wide_loss_le : ((C.n : ℝ) + 1) / 256 ^ wide C.toParams ≤ 1 / 2 ^ 256 := by
  have : (C.n : ℝ) + 1 ≤ 256 ^ C.bytes := by exact_mod_cast C.n_lt_bytes
  rw [div_le_div_iff₀ (by positivity) (by positivity), wide, pow_add, one_mul,
    show (256 : ℝ) ^ 32 = 2 ^ 256 by norm_num]
  gcongr

/-! ## The reduction -/

open Classical in
/-- STATUS: In the random-oracle model, for the variant of the Schnorr signature with uniform keys and
fresh uniform nonces, and any finite number of uncorrupted users: if a classical forger outputs with
probability `ε`, within `q` steps (hash questions, at most `qs` signatures, and the forgery), a valid key, message
and signature that no signer gave out, then the explicit reduction, which runs the forger twice,
computes the discrete logarithm of a uniform point with a probability `η` such that
`ε ≤ qs q / n + q (1 / n + 1 / 256^(L + 32)) + sqrt (q η)`. Running time is not modelled. -/
theorem reduction {U Ω : Type} [Fintype U] [Fintype Ω] [Nonempty Ω]
    (forger : Ω → (U → C.Point) → SchnorrGame.Prog U (Ctx × Bytes) Bytes (Wide C) C.S C.Point)
    (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : ((U → C.S) × Ω) × (Fin q → Wide C × C.S) =>
        SchnorrGame.Forges (scheme C S) x.1.1 qs (forger x.1.2 fun j => x.1.1 j • C.G) x.2) ≤
      qs * q / C.n + q * (1 / C.n + 1 / 256 ^ wide C.toParams) +
        √(q * pr fun x : (C.S × (U → C.S) × Ω) × (Fin q → Wide C × C.S) × (Fin q → Wide C × C.S) =>
          SchnorrGame.reduce (scheme C S) (x.1.1 • C.G) x.1.2.1 qs (forger x.1.2.2) x.2.1 x.2.2 =
            some x.1.1) := by
  have := SchnorrGame.reduction (S := scheme C S) C.G_ne_zero scheme_prefixed pr_φ_eq forger qs hq
  rwa [ZMod.card] at this

/-- A hash value reduced modulo `n`, with zero taken as one. -/
def reduceNz (h : Wide C) : C.S := (nz (scalar C.toParams (beBytes (wide C.toParams) h)) : ℕ)

open Classical in
/-- The bound for keys and nonces that are reduced hash values, and any map `φ` to challenges of which no value has
a probability above `δ`. -/
theorem reduction_reduced_of {φ : Wide C → C.S} {δ : ℝ} (hδ : ∀ k, pr (fun h => φ h = k) ≤ δ) {u : ℕ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] (forger : Ω → (Fin u → C.Point) →
      SchnorrGame.Prog (Fin u) (Ctx × Bytes) Bytes (Wide C) C.S C.Point) (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : ((Fin u → Wide C) × Ω) × (Fin q → Wide C × Wide C) =>
        SchnorrGame.Forges (schemeOf C S φ) (fun j => reduceNz (x.1.1 j)) qs
          (forger x.1.2 fun j => reduceNz (x.1.1 j) • C.G) fun i => ((x.2 i).1, reduceNz (x.2 i).2)) ≤
      qs * q / C.n + q * δ +
        √(q * pr fun x : (C.S × (Fin u → C.S) × Ω) × (Fin q → Wide C × C.S) × (Fin q → Wide C × C.S) =>
          SchnorrGame.reduce (schemeOf C S φ) (x.1.1 • C.G) x.1.2.1 qs (forger x.1.2.2) x.2.1 x.2.2 =
            some x.1.1) + (u + q) * (1 / 2 ^ 256 + 1 / C.n) := by
  have one (p : C.S → Prop) : pr (fun h : Wide C => p (reduceNz h)) ≤ pr p + (1 / 2 ^ 256 + 1 / C.n) :=
    (pr_nz_scalar_le p).trans (by linarith [wide_loss_le (C := C)])
  have same {α : Type} [Fintype α] (p : α → Prop) : pr (fun a => p (id a)) ≤ pr p + 0 := by simp
  have := pr_prod_le (pr_prod_le (pr_draws_le _ one u) same)
    (pr_draws_le (Prod.map id reduceNz) (pr_prod_le same one) q)
    fun x : ((Fin u → C.S) × Ω) × (Fin q → Wide C × C.S) =>
      SchnorrGame.Forges (schemeOf C S φ) x.1.1 qs (forger x.1.2 fun j => x.1.1 j • C.G) x.2
  refine this.trans (add_le_add ?_ (le_of_eq (by ring)))
  have := SchnorrGame.reduction (S := schemeOf C S φ) C.G_ne_zero scheme_prefixed hδ forger qs hq
  rw [ZMod.card] at this
  convert this <;> rfl

open Classical in
/-- STATUS: The bound of the security reduction grows by `(u + q) (1 / 2^256 + 1 / n)` for `u` users whose
keys and nonces are uniform hash values of `L + 32` bytes, reduced modulo `n` with zero taken as one.
The values are still drawn afresh, not derived from a seed. -/
theorem reduction_reduced {u : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (forger : Ω → (Fin u → C.Point) →
      SchnorrGame.Prog (Fin u) (Ctx × Bytes) Bytes (Wide C) C.S C.Point) (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : ((Fin u → Wide C) × Ω) × (Fin q → Wide C × Wide C) =>
        SchnorrGame.Forges (scheme C S) (fun j => reduceNz (x.1.1 j)) qs
          (forger x.1.2 fun j => reduceNz (x.1.1 j) • C.G) fun i => ((x.2 i).1, reduceNz (x.2 i).2)) ≤
      qs * q / C.n + q * (1 / C.n + 1 / 256 ^ wide C.toParams) +
        √(q * pr fun x : (C.S × (Fin u → C.S) × Ω) × (Fin q → Wide C × C.S) × (Fin q → Wide C × C.S) =>
          SchnorrGame.reduce (scheme C S) (x.1.1 • C.G) x.1.2.1 qs (forger x.1.2.2) x.2.1 x.2.2 =
            some x.1.1) + (u + q) * (1 / 2 ^ 256 + 1 / C.n) :=
  reduction_reduced_of (pr_φ_eq (S := S)) forger qs hq

end NistP.Curve.Schnorr
