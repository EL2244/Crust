import Gyre.Prf.Records.Statement
import Gyre.Party.Many.Quantum.Statement.Prices
/-! # The party on bytes with many records against quantum queries, with PRFs in place of all private oracles

The solvers of `Gyre.Party.Many.Quantum` hold the translator's private table and the oracles of `Gyre.Records.Quantum`. In `BytesOnFamilies`, `f`
computes the table from a uniform key, and `F` and `F'` are the free families of `Statement/Links`. All three are free, so there a solver may hold a
whole table as its key. In `OnBytes` all three are SHA3-512 in counter form under keys of 64 bytes.

There are `NG + 2` advantages. The `NG` for the online forgers stand under both roots and count up to four times, and the other two stand under the
outer root and count up to twice. One of these two exchanges the table and the parties' oracle together, so that its distinguisher holds no oracle.
It is an advantage for two independent keys at once (`twin`), and no claim splits it into terms for one key. All other terms are means over the key
of the table. A circuit that draws this key attains the mean, and computes the table by uncounted calls of the family (no claim here).

Premises and limits.
* The game, its scope and the premises on the setup, the primitives, the decoder, the callers and the counts are those of
  `Gyre.Party.Many.Quantum.Statement.Claim`: static corruption, ordinary forgery, one width of masks, labels of cSHAKE256 as random functions, drawn
  link seeds, records of at most `p.T ≤ 128` members, and three rules that callers keep. A hand-over from an unfit committee is outside,
  and no claim says that the share a newcomer stores fits the key. The terms of the hash are those of `Quantumly` there. They are void from `d q = 2^247` on, and from `2^218` on if the caps allow 128 members
  with bound 63.
* The assumption on the PRF, the signer on ideal draws with `L ≥ 6` passes, the form for `t₁` alone, the premise on ExpandA and the remarks on words
  and blocks are those of `Gyre.Prf.Records.Statement`. The term for `twin` assumes the two-key form of the PRF, and `Gyre.Prf.Words.ByPlace`
  applies to it too.
* No claim counts time. On bytes each answer to a query parses its input and reads the translator's list of disclosed seeds, in every solver. So all
  terms but those of the PRF say something only with a memory that can be read in superposition. At the sizes of `Corner` a scan of that list at
  each of `2^96` queries costs over `2^158` bit operations, which voids the terms of the KEM. At 128 members the solvers for the key draw `2^94`
  field elements, and their scans cost `2^186` to `2^195` bit operations, around the `2^192` of ML-DSA-65's own level (all estimated). These figures
  are for `2^96` queries, while `Corner` admits `2^128`. At time `2^195` a search for a key of the PRF gains about `2^-122` a term.
* At these sizes a distinguisher makes up to `2^103` classical calls, so `2^128` calls of the hash, and up to `5 * 2^26` single queries for each of
  the adversary's. The solvers ask for up to `2^72` identity signatures or decapsulations, above the usual cap of `2^64`
  (`Gyre.Party.Many.Lifted.CountSizes`). -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum
open Gyre.Engine (Setup lowLoss)
open Gyre.Keyed (Digest)
open Gyre.Keyed.Typed.Lifted (played)
open Gyre.Records (Public)
open Gyre.Records.Typed.Lifted (rooted Wide.Out forgerLayer distinguisherLayer)
open Gyre.Party (Fixed Label Input Table)
open Gyre.Party.Bridge (digestOf mat)
open Gyre.Party.Many (Move Move.Reply Desk Replies primitives enc movesOf alike ahead)
open Gyre.Party.Many.Lifted (Circuit isHash answerQ keysOf code own collided chains forged Premises Corner hashed)
open Gyre.Prf.Words (Writes write Block Asker reader advantage counter share label twin)
open scoped BigOperators
variable {p : Setup} (κ : Fixed) (K : ℕ) (H : Bytes → Out) (E : Rho → Mat) (w : Bool) (Ends : Rho → Prop)

/-- The translator, with its table as a private oracle. -/
def translating : Layer (Fin p.N → Bytes) (Move.Reply (p := p)) (Bytes × Bytes × Sig) (Public p.N (primitives p κ K)) (Replies p κ K)
    (Digest × Bytes × Sig) :=
  ⟨Public p.N (primitives p κ K) × Desk p, Label × Input, fun x => x.1.Out, fun x => unif x.1.Out, fun k => pure (keysOf κ K k, k, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> answerQ κ K w H E Ends s.1 x s.2, fun a _ => pure (digestOf a.1, a.2)⟩
/-- The adversary inside the translator on the table `g`. -/
def translated (A : Circuit p) (g : Table) (n : ℕ) : Rival p (primitives p κ K) :=
  (A.inside (code κ K H E w Ends g)).trimmed Sum.isLeft (0, [], Classical.arbitrary Sig) n
/-- The form of `Gyre.Party.Many.Lifted.Quantumly`, for the terms `P` under the outer root alone and `P'` under both. -/
def Within (p : Setup) (κ : Fixed) (K : ℕ) (win P P' : ℝ) (a b G q d h : ℕ) : Prop :=
  let μ := Party.Many.Drawn.masses K a; let e := collided p q d h a b G
  Near win (P + rooted p (primitives p κ K) (movesOf a G) e (2 * √(d * q / 2 ^ 256)) ((own p a b + h) / 2 ^ 256) (chains p κ K q d h a b G) P')
    (2 * √(d * q * μ 0) + 2 * √(d * q * μ 1) + 2 * √(d * q * μ 2))
    (e + alike p κ + ahead p κ K a + h * μ 0 + h * μ 1 + h * μ 2 + Party.Many.Drawn.guessed p K 0 a)
/-- A quantum adversary with `q` queries in `d` layers, `h` classical calls of the hash, `a` other moves, and deliveries within `b` and `G`. The sum
under both roots is not negative, so `Sized` applies. -/
def BytesOnFamilies : Prop := ∀ (w full : Bool) (p : Setup) κ K H E Ends dec (A : Circuit p) (X : Type) [Fintype X] [Nonempty X] (f : X → Table)
  (F : Family (Wide.Out (p := p) (π := primitives p κ K))) (F' : Family (Gyre.Records.Typed.In.Out (p := p) (π := primitives p κ K)))
  (NG N L a b G q d h r : ℕ) pre R, Premises w p κ dec L a → A.Caps isHash 1 q d h → (∀ k, Party.Many.Lifted.Sends (A.shadow k) a b G) →
  let a' := movesOf a G; let h' := own p a b + h; let m := outerCalls p a' h'; let n := innerCalls p a' h'; let j := 2 * own p a b + 2 * h
  let cl := parties (p := p) (π := primitives p κ K) enc (mat E) H E w NG N; let J := (translating κ K H E w Ends).comp cl
  let B k := translated κ K H E w Ends A (f k) h'
  let under := 𝔼 k, (keyTerms enc (mat E) H E w (B k) F NG N L full pre R r + ∑ g ∈ range NG, gain enc (mat E) H E w (B k) F N n g)
  Within p κ K (forged κ K H E w Ends dec A.shadow NG N)
    ((𝔼 k, (serviceTerms (B k) (keyed cl F') - told Env.closed (B k) cl F' (serviceCode p _ True) m)) +
      told Env.closed A J (Bytes.both f F') (serviceCode p _ False) j) under a b G q d h ∧ 0 ≤ under ∧
  (teller A J (serviceCode p _ False) j).Caps (ownCalls _ _) 2 q d j ∧
  ∀ k, (B k).Caps Sum.isLeft 1 q d h' ∧ (∀ ideal, (teller (B k) cl (serviceCode p _ ideal) m).Caps (ownCalls _ _) 1 q d m) ∧
    Gaining enc (mat E) H E w (B k) N q d n ∧ Outside (B k) (keyed cl F') q d a' ∧ Inside enc (mat E) H E w (B k) F N L full pre R r q d

instance : Writes (primitives p κ K).kem.EK := inferInstanceAs (Writes Bytes)
instance : Writes (primitives p κ K).kem.CT := inferInstanceAs (Writes Bytes)
instance : Writes (primitives p κ K).sig.PK := inferInstanceAs (Writes Bytes)
/-- The translator's table beside the parties' oracle. -/
def joint {π : Gyre.Records.Primitives} : (z : (Label × Input) ⊕ Gyre.Records.Typed.In p π) → Block →
    Two (fun x : Label × Input => x.1.Out) Gyre.Records.Typed.In.Out z
  | .inl x => label x.1 | .inr x => typed x
/-- The adversary inside the translator, whose table the named family computes under the key `k`. -/
def worded (A : Circuit p) (n : ℕ) (k : Dig) : Rival p (primitives p κ K) := translated κ K H E w Ends A (fun x => label x.1 (counter k (write x))) n
/-- The distinguisher around the translator and the parties on the real service. -/
def joining (A : Circuit p) (NG N n : ℕ) : Asker (Bytes ⊕ Bytes) :=
  reader A ((translating κ K H E w Ends).comp (parties enc (mat E) H E w NG N)) (serviceCode p _ False) n
    (Sum.map (write (α := Label × Input)) (write (α := Gyre.Records.Typed.In p (primitives p κ K)))) joint
/-- The same at the named family, for either width of masks, with `t` shown or `t₁` alone. No solver holds an oracle. -/
def OnBytes : Prop := ∀ (w full : Bool) (p : Setup) κ K H E Ends dec (A : Circuit p) (NG N L a b G q d h r : ℕ) pre R,
  Premises w p κ dec L a → A.Caps isHash 1 q d h → (∀ k, Party.Many.Lifted.Sends (A.shadow k) a b G) →
  let a' := movesOf a G; let h' := own p a b + h; let j := 2 * own p a b + 2 * h
  let cl := keyed (parties (p := p) enc (mat E) H E w NG N) (forParties p (primitives p κ K)); let F := forForgers p (primitives p κ K)
  let B := worded κ K H E w Ends A h'; let D := joining κ K H E w Ends A NG N j
  let under := 𝔼 k, (keyTerms enc (mat E) H E w (B k) F NG N L full pre R r + keyGains enc (mat E) H E w (B k) NG N a' q h')
  Within p κ K (forged κ K H E w Ends dec A.shadow NG N)
    ((𝔼 k, (serviceTerms (B k) cl - advantage counter (served enc (mat E) H E w (B k) NG N a' h' True) + share 1 q (outerCalls p a' h'))) +
      (advantage twin D + share 2 q j)) under a b G q d h ∧ 0 ≤ under ∧ D.Caps (ownCalls _ _) 2 q d j ∧
  ∀ k, (B k).Caps Sum.isLeft 1 q d h' ∧ Telling enc (mat E) H E w (B k) NG N a' q d h' ∧ Outside (B k) cl q d a' ∧
    Inside enc (mat E) H E w (B k) F N L full pre R r q d
/-- At the sizes of `Corner`, the terms `P` under one root double, the terms `P'` under both grow fourfold, and each share is negligible. -/
def Sized : Prop := ∀ (p : Setup) κ K (win P P' : ℝ) (a b G q d h : ℕ), Corner p κ K q d h a b G → let a' := movesOf a G; let h' := own p a b + h
  (0 ≤ P' → Within p κ K win P P' a b G q d h → win ≤ 2 * max P 0 + 2 * alike p κ + 4 * P' + hashed p q d) ∧
  share 1 q (outerCalls p a' h') ≤ 1 / 2 ^ 330 ∧ share 2 q (2 * own p a b + 2 * h) ≤ 1 / 2 ^ 330 ∧ share 5 q (innerCalls p a' h') ≤ 1 / 2 ^ 330
/-- The whole bound on a forgery, with the letters of `Total` and each advantage in the mean over the key of the table. The PRF comes `4 NG + 4`
times, the KEM `4 p.T K` times and MLWE `4 NG N` times, and `Corner` caps neither `NG` nor `N`. No figure here puts a number on `l`.
Beside the terms of the key the KEM leads. At `2^96` queries a solver for it evaluates the families about `2^101` times, most of them classically for
honest code. Let each value cost one hash, and let lists be read at no cost. Then a search over coins of 256 bits in that time puts the terms of the
KEM near `2^-17` in all at 25 members and `2^-15` at 128, above the terms of the hash. This is the mildest reading: streams, pads, gifts and
challenges cost one hash for each element that is read, and nothing is left at whole blocks. In that reading `4 e` is near `2^-17` and `4 N m` near `2^-20` for each key generation, as `Gyre.Party.Many.Lifted.Total` says (estimates, outside Lean). -/
def TotalOnBytes : Prop := ∀ (w full : Bool) (p : Setup) κ K H E Ends dec (A : Circuit p) (NG N L a b G q d h r : ℕ) pre R (s c e m t μ l : ℝ),
  Premises w p κ dec L a → Corner p κ K q d h a b G → A.Caps isHash 1 q d h → (∀ k, Party.Many.Lifted.Sends (A.shadow k) a b G) →
  let π := primitives p κ K; let a' := movesOf a G; let h' := own p a b + h
  let cl := keyed (parties (p := p) enc (mat E) H E w NG N) (forParties p π); let F := forForgers p π; let B := worded κ K H E w Ends A h'
  0 ≤ s → 0 ≤ c → 0 ≤ t → (∀ i, (𝔼 k, π.sig.euf Env.closed (played (B k) cl (forgerLayer i) 0)) ≤ s) →
  (∀ i j, (𝔼 k, π.kem.cca Env.closed (played (B k) cl (distinguisherLayer i j) 0)) ≤ c) →
  (∀ g, (𝔼 k, signTerm enc (mat E) H E w (B k) F N L full pre R r g) ≤ e) → (∀ g τ, (𝔼 k, mlweTerm enc (mat E) H E w (B k) F N L g τ) ≤ m) →
  - (𝔼 k, advantage counter (served enc (mat E) H E w (B k) NG N a' h' True)) ≤ t →
  advantage twin (joining κ K H E w Ends A NG N (2 * own p a b + 2 * h)) ≤ t →
  (∀ g, (𝔼 k, advantage counter (keying enc (mat E) H E w (B k) N a' h' g)) ≤ t) → expandTerm E w N ≤ μ →
  (if full then 0 else lowLoss H E L pre r) ≤ l →
  forged κ K H E w Ends dec A.shadow NG N ≤ 2 * p.N * s + 4 * p.T * K * (c + π.failure) + 4 * NG * (e + N * m + μ + N / 2 ^ 299 + l) +
    (4 * NG + 4) * (t + 1 / 2 ^ 330) + 2 * alike p κ + hashed p q d
def BytesClaim : Prop := BytesOnFamilies ∧ OnBytes ∧ Sized ∧ TotalOnBytes
end Gyre.Prf.Records
