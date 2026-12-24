import LowerBounds.Generic.Dispersed.Statement.Windows
import LowerBounds.Generic.Dispersed.Statement.Wrap
/-! # The dispersed signer: the scheme, its game and Theorem 1 -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact

/-- A format: `g` values on each polynomial, words of `κ` bits, the prime `p₀`, `np` polynomials, values of `b` bits, and the
flooding bound. -/
structure Format where (g κ p₀ np b Bsm : ℕ)
/-- The input of a holder's noise: its index, the request `l` and the hash `h` of all evaluated vectors. -/
structure Slot (N : ℕ) where (i : Fin N) (msg : Bytes) (set : Finset (Fin N)) (format : Format) (h : Bytes)
/-- The noise of one answer, moved from `[-Bsm, Bsm]` to `[0, 2 Bsm]`. -/
abbrev Slot.Noise {N : ℕ} (x : Slot N) := Fin x.format.np → Fin (2 * x.format.Bsm + 1)

/-- The values of a key beside the wrap: the bound `f` on corrupt parties, the number of sharings, the listed formats, the
function for noise, any function for `h`, and a fixed plaintext that the reductions encrypt in place of the keys. -/
structure Params (S : Signer) (F : Type) extends Wrap S F where
  (f gmax : ℕ) (formats : Finset Format)
  noise : Key F → (x : Slot N) → x.Noise
  hash : List ℕ → Bytes
  blank : S.Γ.SK × Key F

/-- The nearest integer to `a / b`. -/
def near (a b : ℕ) : ℕ := (2 * a + b) / (2 * b)

namespace Params
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ρ : Params S F)

/-- The encryption. Its evaluator reads the public key, `η₀`, the set and a scale beside `μ`, and gives one vector for each
bit of the output. -/
abbrev Enc := FHE (S.Γ.SK × Key F) (S.Γ.PK × Key F × Finset (Fin ρ.N) × ℕ) ρ.bits
variable (E : ρ.Enc)

/-- Bit `u` of an output, which is filled with zeros after its end. -/
def bit (o : ρ.Output) (u : ℕ) : Bool :=
  (ρ.byte ((List.ofFn o.1 ++ (List.ofFn fun e => List.ofFn (o.2 e)).flatten).getD (u / 8) 0)).val.testBit (u % 8)
/-- The premise on one ciphertext: each output bit decrypts linearly at each scale, with an error of at most `B'`. -/
def Good (B' : ℕ) (pk : S.Γ.PK) (pub : E.Pub) (dk : Fin E.n → ZMod E.P) (x : S.Γ.SK × Key F) (ct : E.Ct) : Prop :=
  ∀ eta msg A (s : ℕ) (u : Fin ρ.bits), ρ.formed msg → ρ.Names A → ∃ e : ℤ, |e| ≤ B' ∧
    E.dot (E.eval (pk, eta, A, s) (S.rep pk msg) pub ct u) dk =
      (if ρ.bit (ρ.circuit x eta (S.rep pk msg) A) u then (s : ZMod E.P) else 0) + e
/-- The bound never fails, on the keys that key generation can give. -/
def CorrectOn (B' : ℕ) : Prop := ∀ pub dk, (pub, dk) ∈ E.keygen.support → ∀ k ∈ (law S.Γ.keygen).support, ∀ key : Key F,
  ∀ ct ∈ (E.enc pub (k.2, key)).support, ρ.Good E B' k.1 pub dk (k.2, key) ct

/-! ## The scheme -/

/-- The public data: the public key, the encryption's public key, the ciphertext and `η₀`. -/
structure Public where (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct) (eta : Key F)
/-- The shares of one party, one for each `j < gmax`. -/
abbrev Shares := Fin ρ.gmax → Fin E.n → ZMod E.P
/-- The node of a party modulo `P`. -/
def alpha (i : Fin ρ.N) : ZMod E.P := node ρ.N i
/-- The dealer's sharings, with the key at `X^(f + j)` over a uniform polynomial of degree under `f`. -/
def deal (dk : Fin E.n → ZMod E.P) : PMF (Fin ρ.N → ρ.Shares E) :=
  (unif (Fin ρ.gmax → Fin ρ.f → Fin E.n → ZMod E.P)).map fun R i j l =>
    dk l * ρ.alpha E i ^ (ρ.f + j.val) + ∑ d, R j d l * ρ.alpha E i ^ d.val

variable {ρ E} (φ : Format)
/-- The place in the output of bit `t` of the word `ω_(ν j)`, and the scale at which it is read out. -/
def _root_.LowerBounds.Generic.Dispersed.Format.spot (ν j t : ℕ) : ℕ := (ν * φ.g + j) * φ.κ + t
def scale (t : ℕ) : ℕ := near (2 ^ t * E.P) φ.p₀
/-- `ct'_(ν j)`: the sum of the vectors of the bits of a word. The fill has no vector. -/
def packed (d : ρ.Public E) (mu : Bytes) (A : Finset (Fin ρ.N)) (ν j : ℕ) : Fin E.n → ZMod E.P :=
  ∑ t ∈ range φ.κ, if h : φ.spot ν j t < ρ.bits then E.eval (d.pk, d.eta, A, scale (E := E) φ t) mu d.pub d.ct ⟨_, h⟩ else 0
/-- `V_ν` at a holder with the shares `sh`. -/
def value (d : ρ.Public E) (mu : Bytes) (A : Finset (Fin ρ.N)) (sh : ρ.Shares E) (ν : ℕ) : ZMod E.P :=
  ∑ j : Fin ρ.gmax with j.val < φ.g, E.dot (packed φ d mu A ν j) (sh j)
/-- The input of the noise for holder `i`. -/
def slot (d : ρ.Public E) (i : Fin ρ.N) (msg : Bytes) (A : Finset (Fin ρ.N)) : Slot ρ.N :=
  ⟨i, msg, A, φ, ρ.hash ((List.range φ.np).flatMap fun ν => (List.range φ.g).flatMap fun j =>
    List.ofFn fun l => (packed φ d (S.rep d.pk msg) A ν j l).val)⟩
/-- What a holder sends for the values `V` and the noise `e`: the sums, rounded to `b` bits. -/
def send (V : ℕ → ZMod E.P) (e : Fin φ.np → Fin (2 * φ.Bsm + 1)) (ν : Fin φ.np) : ℕ :=
  near (2 ^ φ.b * (V ν + (((e ν).val - φ.Bsm : ℤ) : ZMod E.P)).val) E.P % 2 ^ φ.b
variable (ρ E)

/-! ## The game -/

/-- A request for an answer (holder, message, set and format) or for a token. -/
abbrev Request := (ρ.Ask × Format) ⊕ ρ.Ask
abbrev Response : ρ.Request → Type := Two (fun x => Option (Fin x.2.np → ℕ)) fun _ => Option (Key F)
/-- Tests A1 and A2, at an honest holder. No approval is read. -/
def Answers (C : Finset (Fin ρ.N)) (x : ρ.Ask × Format) : Prop :=
  x.1.1 ∉ C ∧ ρ.formed x.1.2.1 ∧ x.2 ∈ ρ.formats ∧ ρ.Names x.1.2.2
/-- A forger names its corrupt parties first. It sees the public data and the token keys and shares of its parties. -/
structure Forger where
  corrupt : Finset (Fin ρ.N)
  run : ρ.Public E × (Fin ρ.N → Option (Key F)) × (Fin ρ.N → Option (ρ.Shares E)) →
    Prog ρ.Request ρ.Response (Bytes × S.Γ.Sig)
/-- A program that calls the holders' functions for noise. -/
abbrev Noisy := Prog (Fin ρ.N × Slot ρ.N) fun x => x.2.Noise

/-- The game, with the noise of each answer as a call. An answer holds the values of all polynomials. -/
def withNoise (B : ρ.Forger E) : ρ.Noisy Prop := do
  let k ← S.Γ.keygen.via (·.elim)
  let key ← sample (unif (Key F))
  let eta ← sample (unif (Key F))
  let (pub, dk) ← sample E.keygen
  let d : ρ.Public E := ⟨k.1, pub, ← sample (E.enc pub (k.2, key)), eta⟩
  let sh ← sample (ρ.deal E dk)
  let ks := fun i => ρ.master key (.key eta i)
  let (out, given) ← (B.run (d, ρ.held B.corrupt ks, ρ.held B.corrupt sh)).serve (fun
    | .inl ((i, msg, A), φ), given => if ρ.Answers B.corrupt ((i, msg, A), φ) then do
        let e ← call (R := fun x : Fin ρ.N × Slot ρ.N => x.2.Noise) (i, slot φ d i msg A)
        pure (some (send φ (value φ d (S.rep k.1 msg) A (sh i)) e), given)
      else pure (none, given)
    | .inr x, given => pure (ρ.approve k.1 B.corrupt ks x given)) []
  (ρ.wins k.1 B.corrupt given out (ρ.sigAt (k.2, key) (S.rep k.1 out.1))).via (·.elim)
/-- **The game.** Each holder draws a key for its noise. -/
def game (B : ρ.Forger E) : Game Prop := do
  let kn ← sample (unif (Fin ρ.N → Key F))
  (ρ.withNoise E B).via fun x : Fin ρ.N × Slot ρ.N => pure (ρ.noise (kn x.1) x.2)

/-- The requests that get an answer, and those that get a token. -/
def answered (C : Finset (Fin ρ.N)) : ρ.Request → Bool | .inl x => ρ.Answers C x | .inr _ => false
def approved (C : Finset (Fin ρ.N)) : ρ.Request → Bool | .inl _ => false | .inr x => ρ.Gives C x
/-- The forger gets at most `Qs` answers, on at most `Qm` values of `μ`. Refused requests are free. -/
def Asks (B : ρ.Forger E) (Qs Qm : ℕ) : Prop := ∀ v, (B.run v).Calls (ρ.answered B.corrupt) Qs ∧
  Spans (fun x => match x with
    | .inl x => if ρ.Answers B.corrupt x then some (S.rep v.1.pk x.1.2.1) else none
    | .inr _ => none) Qm (B.run v) ∅

/-! ## The reductions -/
variable [Fact E.P.Prime]

/-- `x̄_(ν j)`: the sum of the scales of the bits that are set. -/
def carried (φ : Format) (o : ρ.Output) (ν j : ℕ) : ZMod E.P :=
  ∑ t ∈ range φ.κ, if ρ.bit o (φ.spot ν j t) then (scale (E := E) φ t : ZMod E.P) else 0
/-- G2: the value `F_ν(α_i) + I_ν(α_i)`, from the output `o` in the clear and the shares of the parties in `D`. -/
def simulated (φ : Format) (D : Finset (Fin ρ.N)) (d : ρ.Public E) (mu : Bytes) (A : Finset (Fin ρ.N))
    (sh : Fin ρ.N → ρ.Shares E) (o : ρ.Output) (i : Fin ρ.N) (ν : ℕ) : ZMod E.P :=
  let top := fun x : ZMod E.P => ∑ j ∈ range φ.g, ρ.carried E φ o ν j * x ^ (ρ.f + j)
  top (ρ.alpha E i) + (Lagrange.interpolate D (ρ.alpha E) fun k =>
    value φ d mu A (sh k) ν - top (ρ.alpha E k)).eval (ρ.alpha E i)
/-- The forger as an opener, on a given ciphertext. It draws uniform shares, reads those of `D` alone, keeps a random
function for the noise, asks for one output in the clear at each answer, and passes requests for tokens on. -/
def simulation (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (pub : E.Pub) (ct : E.Ct) : ρ.Opener where
  corrupt := B.corrupt
  run v := do
    let d : ρ.Public E := ⟨v.1, pub, ct, v.2.1⟩
    let sh ← sample (unif (Fin ρ.N → ρ.Shares E))
    aside (fun x : Fin ρ.N × Slot ρ.N => unif x.2.Noise) ((B.run (d, v.2.2, ρ.held B.corrupt sh)).via fun
      | .inl ((i, msg, A), φ) => if ρ.Answers B.corrupt ((i, msg, A), φ) then do
          let o ← call (R := Two ρ.Reply fun x : Fin ρ.N × Slot ρ.N => x.2.Noise) (.inl (.inl (msg, A)))
          let e ← call (R := Two ρ.Reply fun x : Fin ρ.N × Slot ρ.N => x.2.Noise) (.inr (i, slot φ d i msg A))
          pure (o.map fun o => send φ (ρ.simulated E φ D d (S.rep v.1 msg) A sh o i) e)
        else pure none
      | .inr x => call (R := Two ρ.Reply fun x : Fin ρ.N × Slot ρ.N => x.2.Noise) (.inl (.inr x)))
/-- G3, first stage: make the keys, and offer the blank and the keys. -/
def toCpaA (pub : E.Pub) : Game ((S.Γ.SK × Key F) × (S.Γ.SK × Key F) × (S.Γ.PK × S.Γ.SK) × Key F × E.Pub) := do
  let k ← S.Γ.keygen
  let key ← sample (unif (Key F))
  pure (ρ.blank, (k.2, key), k, key, pub)
/-- G3, second stage: run the simulation on the challenge, with outputs and tokens from the keys. -/
def toCpaD (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (st : (S.Γ.PK × S.Γ.SK) × Key F × E.Pub) (ct : E.Ct) : Game Prop := do
  ρ.opened (ρ.simulation E B D st.2.2 ct) st.1 st.2.1 (← sample (unif (Key F)))
/-- The opener after G3: it makes the encryption's keys and encrypts the blank. -/
def toOpener (B : ρ.Forger E) (D : Finset (Fin ρ.N)) : ρ.Opener where
  corrupt := B.corrupt
  run v := do
    let (pub, _) ← sample E.keygen
    (ρ.simulation E B D pub (← sample (E.enc pub ρ.blank))).run v

/-- The terms of G1 to G3: one for each honest key for noise, the encryption, and `δ` for each answer. -/
def dispersal (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (Qs : ℕ) (δ : ℝ) : ℝ :=
  ∑ i ∈ B.corruptᶜ, keyed ρ.noise (toOne ρ.noise B.corrupt (fun _ => ρ.withNoise E B) i) +
    E.cpa (ρ.toCpaA E) (ρ.toCpaD E B D) + Qs * δ
/-- The premises. `D` is the set `C*` of G2: any `f` parties among which all corrupt ones stand. `δ` bounds
`np Γ κ B' / (2 Bsm + 1)` in each listed format. -/
def Premises (B' : ℕ) (δ : ℝ) (B : ρ.Forger E) (D : Finset (Fin ρ.N)) : Prop :=
  ρ.Sized ∧ ρ.N ≤ E.P ∧ ρ.CorrectOn E B' ∧ B.corrupt ⊆ D ∧ #D = ρ.f ∧ 0 ≤ δ ∧
    ∀ φ ∈ ρ.formats, φ.g ≤ ρ.gmax ∧ (φ.np * spread ρ.N ρ.f φ.g * φ.κ * B' : ℝ) ≤ δ * (2 * φ.Bsm + 1)
end Params

/-- **G1 to G3.** The forger wins at most as often as its opener, up to the terms of the dispersal. The opener gets outputs
on no more values of `μ`. -/
def Disperses : Prop := ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc) [Fact E.P.Prime]
    (B' Qs Qm : ℕ) (δ : ℝ) (B : ρ.Forger E) (D : Finset (Fin ρ.N)), ρ.Premises E B' δ B D → ρ.Asks E B Qs Qm →
  Env.closed.Pr (ρ.game E B) ≤ Env.closed.Pr (ρ.toWrap.game (ρ.toOpener E B D)) + ρ.dispersal E B D Qs δ ∧
    ρ.Values (ρ.toOpener E B D) Qm
/-- **Theorem 1**, in both forms, for any scheme that fits. -/
def Unforgeable : Prop := ∀ (S : Signer) (Λ : Stock S) (F : Type) [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc)
    [Fact E.P.Prime] (B' Qs Qm : ℕ) [NeZero Qm] (δ ε : ℝ) (B : ρ.Forger E) (D : Finset (Fin ρ.N)),
  Λ.Fits → ρ.Premises E B' δ B D → ρ.Asks E B Qs Qm → 0 < ε →
  Env.closed.Pr (ρ.game E B) ≤
    ρ.core Λ (ρ.toOpener E B D) ε Qm + ρ.hops (ρ.toOpener E B D) + ρ.dispersal E B D Qs δ
/-- **Theorem 1 at the standard and at the printed numbers.** For ML-DSA-65 with messages in the format of Algorithm 2, any
fixed hash functions and loop bounds, `ε = 1/16`, and `Bsm ≥ 2^192 np Γ κ B'` in each format. -/
def Standard : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (F : Type) [Field F] [Fintype F] (ρ : Params (standard X b) F)
    (E : ρ.Enc) [Fact E.P.Prime] (B' Qs Qm : ℕ) [NeZero Qm] (B : ρ.Forger E) (D : Finset (Fin ρ.N)),
  ρ.formed = Formatted → ρ.Sized → ρ.N ≤ E.P → ρ.CorrectOn E B' → B.corrupt ⊆ D → #D = ρ.f →
  (∀ φ ∈ ρ.formats, φ.g ≤ ρ.gmax ∧ 2 ^ 192 * φ.np * spread ρ.N ρ.f φ.g * φ.κ * B' ≤ φ.Bsm) → ρ.Asks E B Qs Qm →
  let A := ρ.toOpener E B D
  Env.closed.Pr (ρ.game E B) ≤
    17 / 16 * (only (standard X b) Formatted).suf .closed (ρ.toSigner A) +
    289 / 64 * (collision .closed (fun x => pure (X.h x 64)) (ρ.toClash (stock X b) A) + 1 / 2 ^ 256) +
    357 / 64 * Qm * keyed ρ.stream (ρ.toStream (stock X b) A (1 / 16) Qm) + ρ.hops A + ρ.dispersal E B D Qs (1 / 2 ^ 193)
/-- **The counts of calls**, for `Qs` answers on `Qm` values and `Qt` tokens. The strong forger asks its signer at most `Qm`
times, and the distinguisher for the stream makes at most 25 calls. The others make at most `Qs` calls for noise,
`2 Qs + N + 1` for `K'` and `Qs + Qt` for a token key. -/
def Counts : Prop := ∀ (S : Signer) (Λ : Stock S) (F : Type) [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc)
    [Fact E.P.Prime] (Qs Qm Qt : ℕ) [NeZero Qm] (ε : ℝ) (B : ρ.Forger E) (D : Finset (Fin ρ.N)),
  ρ.Asks E B Qs Qm → (∀ v, (B.run v).Calls (ρ.approved B.corrupt) Qt) →
  let A := ρ.toOpener E B D
  (∀ pk, (ρ.toSigner A pk).Calls Sum.isRight Qm) ∧ (ρ.toStream Λ A ε Qm).Calls (fun _ => true) 25 ∧
  (ρ.toMaster A).Calls (fun _ => true) (2 * Qs + ρ.N + 1) ∧
  ∀ i, (toOne ρ.noise B.corrupt (fun _ => ρ.withNoise E B) i).Calls (fun _ => true) Qs ∧
    (toOne ρ.token B.corrupt (ρ.withTokens A) i).Calls (fun _ => true) (Qs + Qt)

end LowerBounds.Generic.Dispersed
