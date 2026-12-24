import Gyre.Prf.Links.Statement
import Gyre.Party.Quantum.Statement.Claim
/-! # The party on bytes against quantum queries, with PRFs in place of all private oracles

The solvers of `Gyre.Party.Quantum` hold the translator's private table and the oracles of `Gyre.Keyed.Quantum`. Here `f` computes the table from a
uniform key in `K`, and `F` and `F'` are the families of `Gyre.Prf.Links`. The scope is that of `Gyre.Party.Quantum.Statement.Claim`: `t` shown, link
seeds drawn, and a term on ExpandA that is 1 for some functions. For wide masks too, the bound now rests on PRFs that are secure against quantum queries.

There are `NG + 2` advantages. The `NG` against `F` stand under both roots and count up to four times, and the other two stand under the outer root and
count up to twice. One of these two exchanges the table and the parties' oracle together, so that its distinguisher holds no oracle. It is an advantage
against `f` and `F'` under two independent keys at once. The term for collisions is paid twice. Each term is a mean over the key of `f`.

No family is named here, and `Gyre.Prf.Words` names one. The terms are read at families with short keys, since `f` may be any table, and neither time nor
calls of `f` are counted. At the corner of `Sized` a distinguisher makes `2^102.9` calls, so a search for a key of 256 bits gains about `2^-50` a term
(not proved), which is above the terms of the hash. The keys must have 512 bits; no party runs these families. The solvers hold no oracle (`Plain`), but the online ones still draw the coins of all `procs`
processes first, as `Gyre.Keyed.Quantum.Statement.Stays` says. -/
noncomputable section
namespace Gyre.Prf.Bytes
open Common Classical Finset Quantum Gyre.Party Gyre.Party.Bridge Gyre.Party.Lifted
open Gyre.Engine (Setup AtMost stockLayer mlweLayer)
open Gyre.Keyed (Public Service Digest)
open Gyre.Keyed.Typed.Lifted (RT Wide.Out busy rooted collisions played onlineLayer ruling)
open Gyre.Prf.Links (serviceCode outer Free Outside)
open scoped BigOperators
variable {p : Setup} (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (wide : Bool) (Ends : Rho → Prop)

/-- The translator, with its table as a private oracle. -/
def translating : Layer (List Bytes) Move.Reply (Bytes × Bytes × Sig) (Public p.N (prims κ)) (Replies p κ) (Digest × Bytes × Sig) :=
  ⟨Public p.N (prims κ) × Desk p, Label × Input, fun x => x.1.Out, fun x => unif x.1.Out, fun k => pure (keysOf κ k, k, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> answerQ κ wide H E Ends s.1 x s.2, fun a _ => pure (digestOf a.1, a.2)⟩
/-- The typed parties over the service, for either form of masks. -/
def parties (NG N : ℕ) : Layer (Public p.N (prims κ)) (RT p (prims κ)) (Digest × Bytes × Sig) (Public p.N (prims κ))
    (Service.Reply (n := p.N) (π := prims κ)) Prop :=
  ⟨Public p.N (prims κ) × Keyed.Typed.State p (prims κ), Keyed.Typed.In p (prims κ), Keyed.Typed.In.Out, Keyed.Typed.In.law,
    fun k => pure (k, k, ⟨∅, none, [], [], [], [], false⟩),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Keyed.Typed.answer enc (mat E) (suiteOf wide) H E s.1 x s.2,
    fun a s => Keyed.closed (ruling H E NG N (a, s.2))⟩
/-- Both families under independent keys. -/
def both {K Z : Type} [Fintype K] [Nonempty K] {W : Z → Type} (f : K → Table) (F' : Family W) : Family (Two (fun x : Label × Input => x.1.Out) W) :=
  ⟨K × F'.κ, (unif K).bind fun k => F'.key.map (k, ·), fun k => fun | .inl x => f k.1 x | .inr z => F'.value k.2 z⟩
/-- The adversary inside the translator on the table `g`. -/
def typed (A : Attacker (List Bytes) Move Move.Reply (Bytes × Bytes × Sig)) (g : Table) (n : ℕ) :=
  (A.inside (code (p := p) κ H E wide Ends g)).trimmed Sum.isLeft (0, [], Classical.arbitrary Sig) n
section
variable (B : Attacker (Public p.N (prims κ)) (Calls p κ) (Replies p κ) (Digest × Bytes × Sig)) (F : Family (Wide.Out (p := p) (π := prims κ)))
  (F' : Family (Keyed.Typed.In.Out (p := p) (π := prims κ))) (NG N L a h : ℕ)
/-- The terms of `Gyre.Prf.Links` for links, less the exchange on the real service. The exchange on the ideal service stays, with the sign turned. -/
def linkPart : ℝ := let m := busy p * (a + 2) + h; let cl := parties κ H E wide NG N
  outer B cl F' m - told Env.closed B cl F' (serviceCode p _ False) m
/-- The terms under the inner root. -/
def keyPart : ℝ := let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h
  match wide with
  | false => let on g := onlineLayer (p := p) (π := prims κ) enc (mat E) H E g N
    ∑ g ∈ range NG, (W.euf65 true L (played (β' := Bytes × Sig) B (keyed (on g) F) (stockLayer H E L pure) 0) +
      ∑ τ ∈ range N, W.mlwe65 (Function.curry (played B (keyed (on g) F) (mlweLayer H E L false τ) 0))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299) + gains H E B on (fun _ => F) (onlineCode H E) NG n
  | true => let on g := Band.Keyed.Lifted.bandLayer (p := p) (π := prims κ) enc (mat E) H E g N
    ∑ g ∈ range NG, W.euf65 true L (played (β' := Bytes × Sig) B (keyed (on g) F) (Band.Engine.stockLayer H E L pure) 0) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) +
    gains H E B on (fun _ => F) (bandCode H E) NG n
/-- The solvers around `B` hold no oracle, keep its queries and layers, and ask for at most `N` signatures of the stock signer. -/
def Plain (q d : ℕ) : Prop := Outside B (parties κ H E wide NG N) F' q d a ∧ match wide with
  | false => let on g := onlineLayer (p := p) (π := prims κ) enc (mat E) H E g N
    Tellers B on (onlineCode H E) 5 q d (2 ^ 27 * busy p * (a + 2) + 5 * h) ∧ ∀ g, Free (β := Bytes × Sig) B (keyed (on g) F) (stockLayer H E L pure) q d ∧
      (∀ τ, Free B (keyed (on g) F) (mlweLayer H E L false τ) q d) ∧
      ∀ x, AtMost Sum.isRight (played (β' := Bytes × Sig) B (keyed (on g) F) (stockLayer H E L pure) 0 x) N
  | true => let on g := Band.Keyed.Lifted.bandLayer (p := p) (π := prims κ) enc (mat E) H E g N
    Tellers B on (bandCode H E) 5 q d (2 ^ 27 * busy p * (a + 2) + 5 * h) ∧ ∀ g, Free (β := Bytes × Sig) B (keyed (on g) F) (Band.Engine.stockLayer H E L pure) q d ∧
      ∀ x, AtMost Sum.isRight (played (β' := Bytes × Sig) B (keyed (on g) F) (Band.Engine.stockLayer H E L pure) 0 x) N
end
/-- The root form of the bound, for the terms `P` under the outer root alone and `k` under both. -/
def Within (p : Setup) (κ : Fixed) (win P k : ℝ) (a b G q d h : ℕ) : Prop :=
  let a' := movesOf p a G; let h' := own p a b + h; let μ := Drawn.masses p a
  Near win (P + rooted p a' (collisions p q d h' a') (2 * √(d * q / 2 ^ 256)) (h' / 2 ^ 256) (Keyed.Typed.Lifted.chains p (prims κ) q d h' a') k)
    (2 * √(d * q * μ 0) + 2 * √(d * q * μ 1) + 2 * √(d * q * μ 2)) (collided p q d h a b G + h * μ 0 + h * μ 1 + h * μ 2 + Drawn.guessed p 0 a)
/-- A quantum adversary with `q` queries in `d` layers, `h` classical calls of the hash, `a` other moves, and deliveries within `b` and `G`. -/
def Unforgeable : Prop := ∀ wide (p : Setup) κ H E Ends (A : Attacker (List Bytes) Move Move.Reply (Bytes × Bytes × Sig))
  (K : Type) [Fintype K] [Nonempty K] (f : K → Table) F F' (NG N L a b G q d h : ℕ), Lifted.Premises wide p κ L a → A.Caps isHash 1 q d h →
  (∀ k, Lifted.Sends (A.shadow k) a b G) →
  let a' := movesOf p a G; let h' := own p a b + h; let B k := typed (p := p) κ H E wide Ends A (f k) h'
  let J := (translating (p := p) κ H E wide Ends).comp (parties κ H E wide NG N); let n := 2 * own p a b + 2 * h
  Within p κ (forged κ H E wide p Ends A.shadow NG N)
    ((𝔼 k, linkPart κ H E wide (B k) F' NG N a' h') + told Env.closed A J (both f F') (serviceCode p _ False) n)
    (𝔼 k, keyPart κ H E wide (B k) F NG N L a' h') a b G q d h ∧
  (teller A J (serviceCode p _ False) n).Caps (ownCalls _ _) 2 q d n ∧
  ∀ k, (B k).Caps Sum.isLeft 1 q d h' ∧ (∀ x, Law.Calls Sum.isRight ((B k).shadow x) a') ∧ Plain κ H E wide (B k) F F' NG N L a' h' q d
/-- At the corner of `Gyre.Party.Lifted.Sized` with `h ≤ 2^95`: the terms under one root double, those under both grow fourfold, and the hash adds `2^-58`. -/
def Sized : Prop := ∀ (p : Setup) κ (win P k : ℝ) (a b G q d h : ℕ), p.N = 25 → p.T = 17 → p.f = 8 → p.rows ≤ 2 ^ 21 → p.procs ≤ 2 ^ 64 → q ≤ 2 ^ 96 →
  d ≤ 2 ^ 96 → h ≤ 2 ^ 95 → a ≤ 2 ^ 55 → G ≤ 2 ^ 55 → b ≤ 2 ^ 77 → 0 ≤ k → Within p κ win P k a b G q d h → win ≤ 2 * max P 0 + 4 * k + 1 / 2 ^ 58
end Gyre.Prf.Bytes
