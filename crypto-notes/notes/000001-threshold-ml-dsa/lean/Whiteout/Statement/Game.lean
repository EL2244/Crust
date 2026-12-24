import Common.Hardness
/-! # Whiteout: the protocol and the forgery game

Whiteout is a threshold signer for the stock ML-DSA-65 verifier. It hides the key under wide Gaussian nonces, never rejects on
a secret, and caps the total leakage by a ledger. One dealer makes the key. At most `f < T` of `N` parties are corrupt from
the start, and the adversary is also the network and the coordinator.

The hashes are ideal. The commitment hash `G`, the challenge hash `H` and the masks between two honest parties are uniform
tables. Every other public function (SampleInBall, rotations, masks on seeds that a corrupt party holds, steering) is a
field of `Rule`, which may depend on the matrix and on the adversary's coins. A message is its digest `μ`.

The model leaves out: quantum queries, adaptive corruption, a ledger that moves back or a nonce that is copied, samplers (the
Gaussians are exact), the derivation of the matrix, shares and nonces from seeds, and collisions of `μ`. One honest
opening for a digest ends the game on it. -/
noncomputable section
namespace Whiteout
open Common Classical Finset Function

/-! ## Parameters, classes and the ledger -/
/-- A parameter set: the total widths of the nonce, the width of `s₂` (that of `s₁` is 64), the largest budget in responses
at full noise, and the largest number of parties. -/
structure Params where (σ₁ σ₂ π₂ budget maxParties : ℕ)
def wide : Params := ⟨124000, 24500, 8, 5900000, 157⟩
def narrow : Params := ⟨117000, 22000, 8, 4900000, 132⟩
/-- A small budget under a wider `s₂`, which leaves enough width to reach ML-DSA-65's own MLWE instance. At `f = T - 1`, a fixed set
of `T` signers answers about 9,000, 1,600 and 80 steered sessions at 7 of 10, 17 of 25 and 67 of 100 (simulated in `sessions.py`). -/
def frugal : Params := ⟨117000, 22000, 64, 270000, 132⟩

namespace Params
variable (P : Params) (k : ℕ)
/-- A commitment of class `k` serves signer sets of at most `k` parties. It drops this many low bits. -/
def dropped : ℕ := Nat.findGreatest (fun b => 100 * k * (4 ^ b / 12) ≤ 2 * P.σ₂ ^ 2) 12
/-- The variances of one party's nonce. All three sets subtract `49 * 8 ^ 2` in the second, as the specification does. -/
def hide₁ : ℕ := (P.σ₁ ^ 2 - 49 * 64 ^ 2) / k
def hide₂ : ℕ := (P.σ₂ ^ 2 - 49 * 8 ^ 2) / k - 4 ^ P.dropped k / 12
/-- How far one party's noise lies under the total, in units of `1/1024`. It is close to `1024 k`. -/
def dilution : ℕ := max ((1024 * P.σ₁ ^ 2 ⌈/⌉ (P.hide₁ k - 9))) (1024 * P.σ₂ ^ 2 ⌈/⌉ (P.hide₂ k - 9))
/-- The widths of the MLWE secret that is left when the whole budget is spent: `1/a² = 1/π² + 49 B/σ²`. They are
(7.25, 1.42), (7.50, 1.40) and (28.7, 6.02) at the three sets. -/
def left₁ : ℝ := √(1 / 64 ^ 2 + 49 * P.budget / P.σ₁ ^ 2)⁻¹
def left₂ : ℝ := √(1 / P.π₂ ^ 2 + 49 * P.budget / P.σ₂ ^ 2)⁻¹
end Params

/-- The table of cosines. -/
def cosine (m : ℕ) : ℤ := round (2 ^ 24 * Real.cos (Real.pi * m / 256))
/-- For a challenge `c`, an integer above `2^8 |c(ζ^(2j + 1))|²`, where `ζ = exp(iπ/256)`. -/
def spectrum (c : Fin 256 → ℤ) (j : Fin 128) : ℕ :=
  let re := ∑ i : Fin 256, c i * cosine (i * (2 * j + 1) % 512)
  let im := ∑ i : Fin 256, c i * cosine ((i * (2 * j + 1) + 384) % 512)
  ((re.natAbs + 49) ^ 2 + (im.natAbs + 49) ^ 2) >>> 40 + 1

abbrev Class (N : ℕ) := Icc 1 N
/-- The high bits of a party's commitment. -/
abbrev Opening := Vec 6 (Fin (2 ^ 23))
/-- An input of the challenge hash. -/
abbrev Point := Dig × Vec 6 (ZMod 16)
/-- What a party binds itself to when it opens its commitment: the digest of the message, the class, a salt that the
coordinator picks, the signers, and the hashes of their commitments. -/
abbrev Session (N : ℕ) := (Dig × Class N × (Fin 16 → Fin 256)) × Finset (Fin N) × (Fin N → Seed)
abbrev Session.mu {N : ℕ} (s : Session N) := s.1.1
abbrev Session.cls {N : ℕ} (s : Session N) := s.1.2.1
abbrev Session.signers {N : ℕ} (s : Session N) := s.2.1
abbrev Session.digests {N : ℕ} (s : Session N) := s.2.2
/-- What a party's ledger holds for one session: nothing, a reserve for the worst challenge that steering lets pass, or the
challenge that it answered. -/
inductive Entry | none | reserved | settled (c : Fin 256 → ℤ)

/-- The parameter set, the threshold `T`, the bound `f` on corruption that parties assume, the key's budget, and the
corrupt set. -/
structure Setting (N : ℕ) where (P : Params) (T f budget : ℕ) (corrupt : Finset (Fin N))
def Setting.Valid {N : ℕ} (S : Setting N) : Prop :=
  S.P ∈ [wide, narrow, frugal] ∧ S.f < S.T ∧ S.T ≤ N ∧ N ≤ S.P.maxParties ∧ #S.corrupt ≤ S.f ∧ S.budget ≤ S.P.budget

variable {N : ℕ} (S : Setting N)
/-- One party's allowance. The term `5292 N` leaves room for the tries of the simulator in the proof. -/
def Setting.allowance : ℕ := (49 * S.budget - 5292 * N) / (N - S.f)
/-- The charge of an entry at root `j`, in units of `2^-24`. The weight of a session is `dilution/(1024 (|S| - f)²)`. -/
def Setting.charge (s : Session N) (j : Fin 128) (e : Entry) : ℕ :=
  let weigh (x : ℕ) := 64 * x * S.P.dilution s.cls ⌈/⌉ (#s.signers - S.f) ^ 2
  match e with | .none => 0 | .reserved => weigh (2 ^ 8 * 392) | .settled c => weigh (spectrum c j)
/-- The ledger has room for one more reserve at every root. -/
def Setting.Room (ledger : Session N → Entry) (s : Session N) : Prop :=
  ∀ j, ∑ s', S.charge s' j (ledger s') + S.charge s j .reserved ≤ 2 ^ 24 * S.allowance

/-! ## Public functions -/
/-- `2 γ₂ w₁` lies within `γ₂ + 256` of `w`, outside at most eight places. -/
def Near (w : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : Prop :=
  #{i | 261888 + 256 < (centred (w - fun i => (523776 * (w1 i).val : Fq)) i).natAbs} ≤ 8
/-- The public functions: SampleInBall on the hash's stream, the rotations of commitments, the masks on seeds that a
corrupt party holds, and the two halves of steering. A hash that the specification uses here is a random table among
the coins. -/
structure Rule (N : ℕ) where
  ball : Seed → Fin 256 → ℤ
  spin : Session N → Fin N → ZMod 512
  known : Session N → Fin N × Fin N → Vec 5 Fq
  candidates : Session N → (t w : Vec 6 Fq) → Fin 256 → Vec 6 (ZMod 16)
  pick : Session N → (t w : Vec 6 Fq) → (Fin 256 → Fin 256 → ℤ) → Option (Fin 256)
/-- All that the proof asks of them. Steering lists 256 distinct candidates for `w₁` before it hashes, each near the summed
commitment plus one of `2^18` shifts. It then picks one by any rule, among those whose challenge has no large value at a root.
A valid rule need not be a safe one: if `ball` takes few values, forging is easy and so is SelfTargetMSIS for that `ball`. -/
def Rule.Valid (R : Rule N) : Prop := (∀ x, R.ball x ∈ Ball) ∧ (∀ s t w, Injective (R.candidates s t w)) ∧
  (∀ s t, ∃ shift : Fin 512 × Fin 512 → Vec 6 Fq, ∀ w j, ∃ κ, Near (w + shift κ) (R.candidates s t w j)) ∧
  ∀ s t w c j, R.pick s t w c = some j → ∀ r, spectrum (c j) r ≤ 2 ^ 8 * 392

/-! ## The parties -/
/-- What the set-up fixes: the public vector `t`, the shares of `s₁`, and the ideal tables. -/
structure Setup (N : ℕ) where
  (t : Vec 6 Fq) (share : Fin N → Vec 5 Fq) (G : Fin N × Class N × Opening → Seed) (H : Point → Seed)
  (mask : Session N → Fin N × Fin N → Vec 5 Fq)
/-- Party `i` sits at the point `i + 1`. -/
def place (i : Fin N) : Fq := (i.val + 1 : ℕ)
def setup (A : Mat) : PMF (Setup N) := do
  let s ← gauss₂ 64 S.P.π₂
  let a ← unif (Fin (S.T - 1) → Vec 5 Fq)
  pure ⟨image A s, fun i => modq s.1 + ∑ j, place i ^ (j.val + 1) • a j, ← unif _, ← unif _, ← unif _⟩

inductive Query (N : ℕ)
  | hashG (i : Fin N) (k : Class N) (o : Opening) | hashH (p : Point)
  | commit (i : Fin N) (k : Class N) | reveal (i : Fin N) (s : Session N)
  | respond (i : Fin N) (s : Session N) (o : Fin N → Opening) | expire (i : Fin N) (s : Session N)
inductive Reply | refusal | digest (x : Seed) | opening (o : Opening) | response (z : Vec 5 Fq)
/-- All queries with their replies, newest first. -/
abbrev Log (N : ℕ) := List (Query N × Reply)
/-- Beside the log, each party's unopened nonces by digest, its open nonces by session, and its ledger. -/
structure State (N : ℕ) where
  (log : Log N) (fresh : Fin N → Seed → Option (Class N × Pair)) (opened : Fin N → Session N → Option Pair)
  (ledger : Fin N → Session N → Entry)
def put {α β γ : Type} (f : α → β → γ) (a : α) (b : β) (x : γ) : α → β → γ := update f a (update (f a) b x)

def Setting.cut (k : Class N) (w : Vec 6 Fq) : Opening := fun i => .ofNat _ ((w i).val / 2 ^ S.P.dropped k)
def Setting.lift (k : Class N) (o : Opening) : Vec 6 Fq := fun i => ((o i).val * 2 ^ S.P.dropped k + 2 ^ S.P.dropped k / 2 : ℕ)
def lagrange (s : Session N) (i : Fin N) : Fq := ∏ j ∈ s.signers.erase i, place j * (place j - place i)⁻¹
variable (A : Mat) (R : Rule N) (E : Setup N)
/-- The masks of party `i`, which cancel over the signers. The adversary knows the seed that `i` shares with a corrupt `j`. -/
def maskOf (s : Session N) (i : Fin N) : Vec 5 Fq :=
  let m (j : Fin N) := if j ∈ S.corrupt then R.known s else E.mask s
  ∑ j ∈ s.signers with i < j, m j (i, j) - ∑ j ∈ s.signers with j < i, m j (j, i)
/-- The challenge that steering picks, if any. -/
def challenge (s : Session N) (o : Fin N → Opening) : Option (Fin 256 → ℤ) :=
  let w := ∑ j ∈ s.signers, rot (R.spin s j) (S.lift s.cls (o j))
  let c j := R.ball (E.H (s.mu, R.candidates s E.t w j))
  (R.pick s E.t w c).map c

/-- The answer to one query. A nonce leaves `fresh` when it is opened and leaves `opened` when it is answered or expires, so
it meets one challenge at most. -/
def answer (x : State N) (y : Query N) : PMF (State N) :=
  let say (r : Reply) : State N := { x with log := (y, r) :: x.log }
  match y with
  | .hashG i k o => pure (say (.digest (E.G (i, k, o))))
  | .hashH p => pure (say (.digest (E.H p)))
  | .commit i k => if i ∈ S.corrupt then pure (say .refusal) else do
      let r ← gauss₂ √(S.P.hide₁ k) √(S.P.hide₂ k)
      let d := E.G (i, k, S.cut k (image A r))
      pure { say (.digest d) with fresh := put x.fresh i d (some (k, r)) }
  | .reveal i s => pure <| match x.fresh i (s.digests i) with
      | none => say .refusal
      | some (k, r) =>
        if k = s.cls ∧ i ∉ S.corrupt ∧ i ∈ s.signers ∧ (S.T ≤ #s.signers ∧ #s.signers ≤ s.cls) ∧ S.Room (x.ledger i) s then
          { say (.opening (S.cut k (image A r))) with
            fresh := put x.fresh i (s.digests i) none, opened := put x.opened i s (some r),
            ledger := put x.ledger i s .reserved }
        else say .refusal
  | .respond i s o => pure <| match x.opened i s with
      | none => say .refusal
      | some r =>
        if ∀ j ∈ s.signers, E.G (j, s.cls, o j) = s.digests j then
          match challenge S R E s o with
          | none => { say .refusal with opened := put x.opened i s none, ledger := put x.ledger i s .none }
          | some c =>
            { say (.response (rot (R.spin s i) (modq r.1) + scale c (lagrange s i • E.share i) + maskOf S R E s i)) with
              opened := put x.opened i s none, ledger := put x.ledger i s (.settled c) }
        else say .refusal
  | .expire i s => pure <| match x.opened i s with
      | none => say .refusal
      | some _ => { say .refusal with opened := put x.opened i s none, ledger := put x.ledger i s .none }

/-! ## The adversary and its goal -/
/-- A digest `μ` with a decoded signature `(c~, z, h)`. -/
abbrev Forgery := Dig × Seed × Vec 5 Fq × Vec 6 Bool
/-- An adversary with its coins fixed. It sees `t`, the shares of corrupt parties (0 for the others) and the log. -/
structure Adversary (N : ℕ) where
  next : Vec 6 Fq → (Fin N → Vec 5 Fq) → Log N → Query N
  out : Vec 6 Fq → (Fin N → Vec 5 Fq) → Log N → Forgery
def seen : Fin N → Vec 5 Fq := fun i => if i ∈ S.corrupt then E.share i else 0
/-- The state after `n` queries. -/
def play (B : Adversary N) : ℕ → PMF (State N)
  | 0 => pure ⟨[], fun _ _ => none, fun _ _ => none, fun _ _ => .none⟩
  | n + 1 => do let x ← play B n; answer S A R E x (B.next E.t (seen S E) x.log)
/-- The high bits that the verifier recomputes, as in `Common.recompute`. -/
def recomputed (t : Vec 6 Fq) (x : Seed × Vec 5 Fq × Vec 6 Bool) : Vec 6 (ZMod 16) :=
  fun i => useHint (x.2.2 i) ((A.app x.2.1 - scale (R.ball x.1) (scaleUp (high t))) i)
/-- The signature passes the tests of `Common.verify`, and no honest party opened a commitment for its digest. The limit of
55 hints is left out, which only helps the forger. -/
def Wins (log : Log N) (x : Forgery) : Prop :=
  size (centred x.2.2.1) < 524288 - 196 ∧ E.H (x.1, recomputed A R E.t x.2) = x.2.1 ∧
    ∀ i s o, (.reveal i s, .opening o) ∈ log → s.mu ≠ x.1
/-- The probability of a forgery after `n` queries, over a uniform matrix and coins `ω` of any distribution. -/
def forgery {Ω : Type} (ν : PMF Ω) (R : Ω → Mat → Rule N) (B : Ω → Mat → Adversary N) (n : ℕ) : ℝ :=
  ((do let ω ← ν; let A ← unif Mat; let E ← setup S A; let x ← play S A (R ω A) E (B ω A) n
       pure (Wins A (R ω A) E x.log ((B ω A).out E.t (seen S E) x.log)) : PMF Prop) True).toReal
/-- The bound of the theorems, for `N` parties, `n` queries and the sum `x` of the two computational terms.
Its second term reaches 1 near `n = 2^188`. -/
def bound (N n : ℕ) (x : ℝ) : ℝ := 1 / 2 ^ 198 + (n + 1) ^ 2 * (2 * N + 3) / 2 ^ 384 + (1 + 1 / 2 ^ 29) * x
end Whiteout
