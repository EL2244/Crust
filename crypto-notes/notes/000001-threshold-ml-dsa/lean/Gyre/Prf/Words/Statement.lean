import Gyre.Prf.Words.Statement.Read
/-! # The quantum bounds on real links at one named PRF

The bounds of `Gyre.Prf.Links` and `Gyre.Prf.Bytes` hold for free keyed families. Here each family is SHA3-512 in counter form under a uniform key of 64 bytes
(`counter`), on a written code of points, with values read word by word. Each term for a family is then the signed advantage of a named circuit in the game of
`Common.prf`, and a share for reading field elements from words. On bytes all terms but one are means of such advantages over the key of the translator's
table. A circuit that draws this key attains the mean, and computes that table by uncounted calls of `counter` (no claim here). `ByPlace` carries each advantage
to the keyed hash itself (`hashed`), at `2^25` times the calls, which gives over `2^128` calls at 25 parties and `2^64` typed moves. With `Singles` a slot of `k`
calls becomes `2^26 k` single queries in as many layers.

* The assumption is that `hashed` is a PRF against queries in superposition. It is a device of the proof, which no party runs, and it stands beside the other
  assumptions, also with wide masks. On bytes one term is for two independent keys at once (`twin`), and no claim splits it into terms for one key.
* The games do not change: the forgery is the ordinary one, cSHAKE256 is a random oracle, corruption is static, there is one record, the identity signatures
  and the KEM are free, and the other limits of `Gyre.Keyed.Quantum`, `Gyre.Band.Keyed.Quantum` and `Gyre.Party.Quantum` stay.
* With `full = true` the signer shows `t`. With `t₁` alone each forger asks for `r` more signatures, runs a solver `R` of uncounted time, and pays `lowLoss` for each
  key generation. This loss is at least 1 up to `r = 2^37`, and its share of atypical keys is a premise on `H` and ExpandA.
* No claim counts time. Solvers and distinguishers on bytes read the translator's list of disclosed seeds in superposition. On typed inputs and on bytes, those
  around the online forgers draw the coins of all processes first and read their state in superposition. At 17 of 25 with
  `2^20` rows, `2^64` moves and processes and `2^96` queries these are about `2^87` values and, by scans, `2^186` bit operations (estimated in
  `Gyre.Keyed.Quantum.Statement.Stays`). Both grow with rows, members and processes, which no premise ties to the moves. A solver evaluates the family as often as a distinguisher calls it, which its
  counts omit. As written a call computes its whole block, although a place reads one word. At time `T = 2^186` a search for the key gains about
  `T^2 / 2^512 = 2^-140` a term, and a collision in the capacity about `T^3 / 2^1024 = 2^-466` (generic attacks, no proof of security). -/
noncomputable section
namespace Gyre.Prf.Words
open Common Classical Finset Quantum Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup AtMost stockLayer mlweLayer probes lowLoss)
open Gyre.Party.Bridge (suiteOf prims movesOf)
open Gyre.Prf.Links (serviceCode Free Outside)
open scoped BigOperators

/-- The written codes are one to one: for the engine on ideal links, for the typed party if keys and ciphertexts have such codes, and on bytes.
A string of `n` bytes takes at most `3 n + 1`. -/
def Coded : Prop := (∀ p : Setup, Function.Injective (write (α := Engine.Ask p)) ∧ Function.Injective (write (α := Reshare.Ask p))) ∧
  (∀ (p : Setup) (π : Primitives) [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK], Apart π.kem.EK → Apart π.kem.CT → Apart π.sig.PK →
    Function.Injective (write (α := Typed.In p π)) ∧ Function.Injective (write (α := Both p π ⊕ Column p))) ∧
  Apart Bytes ∧ Function.Injective (write (α := Party.Label × Party.Input)) ∧ ∀ b : Bytes, (write b).length ≤ 3 * b.length + 1
/-- The loss for reading values from words, at `q` queries of `k` calls and `n` classical calls. -/
def share (k q n : ℕ) : ℝ := 2 * (2 * k * q + n) * (1 / 2 ^ 463)
/-- The key has 512 bits, and the share is negligible in a range that holds the counts of the bounds for 128 parties, `2^64` moves and frames, deliveries of
`2^96` times nine bytes, `2^96` queries and `2^96` classical calls. -/
def Share : Prop := Fintype.card Dig = 2 ^ 512 ∧ ∀ k q n : ℕ, 2 * k * q + n ≤ 2 ^ 122 → share k q n ≤ 1 / 2 ^ 340
abbrev Asker (X : Type) := Attacker Unit (Empty ⊕ X) (Two (fun _ => Unit) fun _ => Block) Prop
/-- The chance of accepting on random blocks, less that under a key. -/
def advantage {K X : Type} [Fintype K] [Nonempty K] (f : K → X → Block) (D : Asker X) : ℝ := - prf .closed (fun k x => pure (f k x)) (D.shadow ())
/-- A circuit with `k` calls in a slot has the same advantage in single queries, with `2 k` times the queries and layers. This holds for blocks and for words. -/
def Singles : Prop := ∀ (K X Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [AddCommGroup Y] (f : K → X → Y)
  (D : Attacker Unit (Empty ⊕ X) (Two (fun _ => Unit) fun _ => Y) Prop) (k q d n : ℕ), D.Caps (ownCalls _ _) k q d n →
  let enc : (x : Empty ⊕ X) → Two (fun _ => Unit) (fun _ => Y) x → Y := fun | .inl x => x.elim | .inr _ => id
  let D' := D.unrolled (ownCalls _ _) enc k
  D'.Meets (ownCalls _ _) (Once (ownCalls _ _) enc) (2 * k * q) (2 * k * d) n ∧
    prf .closed (fun k x => pure (f k x)) (D.shadow ()) = prf .closed (fun k x => pure (f k x)) (D'.shadow ())
/-- A call for a block, as one call for each word. -/
def spelling {X X' O : Type} {n : ℕ} (spot : X → Fin n → X') : (c : Empty ⊕ X) →
    Prog (Empty ⊕ X') (Two (fun _ => Unit) fun _ => O) (Two (fun _ => Unit) (fun _ => Fin n → O) c)
  | .inl y => y.elim | .inr x => each n fun i => call (R := Two (fun _ => Unit) fun _ => O) (.inr (spot x i))
/-- An advantage against blocks in counter form is one against the function that gives the words. Points with places are one to one. -/
def ByPlace : Prop := (∀ (K X X' : Type) [Fintype K] [Nonempty K] (g : K → X' → Dig) (spot : X → Fin (2 ^ 25) → X') (D : Asker X) (k q d n : ℕ),
    Function.Injective (Function.uncurry spot) → D.Caps (ownCalls _ _) k q d n →
    let D' := D.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> spelling (O := Dig) spot c, fun a _ => pure a⟩
    D'.Caps (ownCalls _ _) (k * 2 ^ 25) q d (2 ^ 25 * n) ∧
      advantage (fun k x i => g k (spot x i)) D = - prf .closed (fun k y => pure (g k y)) (D'.shadow ())) ∧
  Function.Injective (Function.uncurry placed)
/-- The distinguisher: the adversary's circuit inside a layer and a game, which reads each private value from the block at the coded point. -/
def reader {I Q α J G β X : Type} {R : Q → Type} {RG : G → Type} (A : Attacker I Q R α) (L : Layer I R α J RG β) (c : Code J RG β Unit Nil Prop) (n : ℕ)
    (e : L.Z → X) (m : (z : L.Z) → Block → L.V z) : Asker X :=
  (teller A L c n).inside (reading (W' := fun _ : X => Block) (Sum.elim e Empty.elim) (samplers m))

section
variable {p : Setup} {π : Primitives} [Inhabited π.sig.Sig] [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
  (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat) (w : Bool)
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ)
/-- The typed parties over the service, for short or wide masks. -/
def parties : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × Typed.State p π, Typed.In p π, Typed.In.Out, Typed.In.law, fun k => pure (k, k, ⟨∅, none, [], [], [], [], false⟩),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Typed.answer enc mat (suiteOf w) H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
/-- The terms of the identity signatures and the KEM. -/
def linkTerms : ℝ := let cl := Quantum.keyed (parties (p := p) (π := π) enc mat H E w NG N) (forParties p π)
  ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (played A cl (forgerLayer i) 0) +
    ∑ y ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (played A cl (distinguisherLayer y.1 y.2) 0) + #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure
/-- The distinguisher around the parties on the real or the ideal service. -/
def served (ideal : Prop) : Asker Bytes :=
  reader A (parties enc mat H E w NG N) (serviceCode p π ideal) (busy p * (a + 2) + h) (write (α := Typed.In p π)) typed
variable (full : Bool) (pre : Bytes) (R : LowBits.Solver) (r : ℕ)
/-- The forger's first step: nothing, or the recovery of `t` from `r` signatures. -/
def opening : Online.Key → Prog _ (Engine.Signer H E) Online.Key := match full with | true => pure | false => probes H E pre R r
/-- The distinguisher around the forger of key generation number `g`. -/
def keying (g : ℕ) : Asker Bytes := let n := 2 ^ 27 * busy p * (a + 2) + 5 * h
  match w with
  | false => reader A (onlineLayer enc mat H E g N) (onlineCode H E) n (write (α := Both p π ⊕ Column p)) wide
  | true => reader A (Band.Keyed.Lifted.bandLayer enc mat H E g N) (bandCode H E) n (write (α := Both p π ⊕ Column p)) wide
/-- The terms under the root. -/
def keyTerms : ℝ := let W := World.plain H E; let first := opening H E full pre R r
  (match w with
  | false => let on g := Quantum.keyed (onlineLayer (p := p) (π := π) enc mat H E g N) (forForgers p π)
    ∑ g ∈ range NG, (W.euf65 full L (played (β' := Bytes × Sig) A (on g) (stockLayer H E L first) 0) +
      ∑ τ ∈ range N, W.mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) 0))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299)
  | true => let on g := Quantum.keyed (Band.Keyed.Lifted.bandLayer (p := p) (π := π) enc mat H E g N) (forForgers p π)
    ∑ g ∈ range NG, W.euf65 full L (played (β' := Bytes × Sig) A (on g) (Band.Engine.stockLayer H E L first) 0) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299)) +
  NG * (if full then 0 else lowLoss H E L pre r) +
  ∑ g ∈ range NG, (advantage counter (keying enc mat H E w A N a h g) + share 5 q (2 ^ 27 * busy p * (a + 2) + 5 * h))
/-- No solver holds an oracle. Solvers and distinguishers keep the adversary's queries and layers, and their calls are counted. -/
def Counted : Prop := let first := opening H E full pre R r; let asks := N + if full then 0 else r
  (∀ ideal, (served enc mat H E w A NG N a h ideal).Caps (ownCalls _ _) 1 q d (busy p * (a + 2) + h)) ∧
  Outside A (parties enc mat H E w NG N) (forParties p π) q d a ∧
  ∀ g, (keying enc mat H E w A N a h g).Caps (ownCalls _ _) 5 q d (2 ^ 27 * busy p * (a + 2) + 5 * h) ∧ match w with
  | false => let on := Quantum.keyed (onlineLayer (p := p) (π := π) enc mat H E g N) (forForgers p π)
    Free (β := Bytes × Sig) A on (stockLayer H E L first) q d ∧ (∀ τ, Free A on (mlweLayer H E L false τ) q d) ∧
      ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A on (stockLayer H E L first) 0 k) asks
  | true => let on := Quantum.keyed (Band.Keyed.Lifted.bandLayer (p := p) (π := π) enc mat H E g N) (forForgers p π)
    Free (β := Bytes × Sig) A on (Band.Engine.stockLayer H E L first) q d ∧
      ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A on (Band.Engine.stockLayer H E L first) 0 k) asks
end

/-- The typed party, against `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves. There are `NG + 2` advantages. -/
def OnTypes : Prop := ∀ (w full : Bool) (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK] enc mat H E
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (NG N L a q d h r : ℕ) pre R,
  Apart π.kem.EK → Apart π.kem.CT → Apart π.sig.PK → p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L →
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let term ideal := advantage counter (served enc mat H E w A NG N a h ideal)
  chance p.C False (Typed.client enc mat (suiteOf w) H E NG N A.shadow) ≤ linkTerms enc mat H E w A NG N + (term False - term True) + 2 * share 1 q (busy p * (a + 2) + h) +
    rooted p a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a) (keyTerms enc mat H E w A NG N L a q h full pre R r) ∧
  Counted enc mat H E w A NG N L a q d h full pre R r
/-- The family under two keys, one for each of two domains. -/
def twin (k : Dig × Dig) : Bytes ⊕ Bytes → Block := Sum.elim (counter k.1) (counter k.2)
/-- The party on bytes, in the form and with the counts of `Gyre.Prf.Bytes.Unforgeable`. The terms are means over the key of the translator's table. The sum
under both roots is not negative, so `Gyre.Prf.Bytes.Sized` applies. -/
def OnBytes : Prop := ∀ (w full : Bool) (p : Setup) κ H E Ends (A : Attacker (List Bytes) Party.Move Party.Move.Reply (Bytes × Bytes × Sig))
  (NG N L a b G q d h r : ℕ) pre R, Party.Lifted.Premises w p κ L a → A.Caps Party.Lifted.isHash 1 q d h → (∀ k, Party.Lifted.Sends (A.shadow k) a b G) →
  let a' := movesOf p a G; let h' := Party.Lifted.own p a b + h; let n := 2 * Party.Lifted.own p a b + 2 * h
  let enc := Party.Bridge.enc; let mat := Party.Bridge.mat E
  let B (k : Dig) := Bytes.typed (p := p) κ H E w Ends A (fun x => label x.1 (counter k (write x))) h'
  let D := reader A ((Bytes.translating (p := p) κ H E w Ends).comp (parties enc mat H E w NG N)) (serviceCode p _ False) n
    (Sum.map (write (α := Party.Label × Party.Input)) (write (α := Typed.In p (prims κ)))) joint
  let key := 𝔼 k, keyTerms enc mat H E w (B k) NG N L a' q h' full pre R r
  Bytes.Within p κ (Party.Lifted.forged κ H E w p Ends A.shadow NG N)
    ((𝔼 k, (linkTerms enc mat H E w (B k) NG N - advantage counter (served enc mat H E w (B k) NG N a' h' True) + share 1 q (busy p * (a' + 2) + h'))) +
      (advantage twin D + share 2 q n)) key a b G q d h ∧ 0 ≤ key ∧ D.Caps (ownCalls _ _) 2 q d n ∧
  ∀ k, (B k).Caps Sum.isLeft 1 q d h' ∧ Counted enc mat H E w (B k) NG N L a' q d h' full pre R r
def Claim : Prop := Coded ∧ Share ∧ Singles ∧ ByPlace ∧ OnTypes ∧ OnBytes
end Gyre.Prf.Words
