import Gyre.Async.Links.Statement.Digests
import Gyre.Async.Links.Statement.Around
import Gyre.Async.Quantum.Statement.HashedSeeded
import Common.Hops.Statement.Layers
/-! # Gyre on a log over lasting links, against quantum adversaries

The adversary queries the hash of the links and the hashes of the protocol, the hash on ω among them, in superposition.
The relay of the links, the simulator of records and the translation to the game make one adversary of it, with the same
slots and layers. The bounds for quantum adversaries over ideal frames, with ideal digests (Quantum/Statement/Seeded) and
with hashed digests (HashedSeeded), hold at programs that stand for that adversary. The chance on real links lies under the chance of those programs, but for the
terms of the links and for misfits, which one code removes (Fitting).

Each solver of the protocol's bound is code around a program that stands for that adversary, as the claims over ideal frames
say. Given that code, it lies within η of one named quantum program around A, with A's slots and layers, which holds the solver's oracles and two more, the cells of records and the relay's
table. Their domains are infinite, so they need a quantum-secure PRF, for which the bound has no term. As in the claims
that are joined, no clause counts the classical calls of the solver's own code around A. The solvers of the links call the protocol's queries in
superposition, so the tables below them need a PRF too, and the state a read in superposition. The forgers of the links'
signatures are not named as quantum programs. A query reads one value of a stream, where the claims over ideal frames count
a whole stream once. So a block of 136 bytes counts as up to 46 queries, 5.5 bits on their number. Corruption is static, a win counts only
with no clash, and the limits of Statement and of both claims hold.

The wins are wider than in the claims that are joined, at the same bounds. A held output that has gone astray
(Statement/Digests) is a win. With hashed digests a message counts as given only if an honest process holds
it and approvals back it, since on links a hold can rest on forged records. Framewise states these bounds over ideal
frames. -/
open Gyre.Async.Approval Gyre.Async.Game Common Quantum Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Claim Gyre.Async.Quantum Classical
section
variable {L : Type} {G : Arena L} {κ : Code G} {K C T : Type} [Fintype T] [Nonempty T] [Fintype K] [Nonempty K]
/-- The translation as a layer. -/
def front : Layer Input (Ideal.Reply (net κ)) Forgery Input G.R Forgery :=
  ⟨Kept L, Empty, fun _ => Unit, fun _ => .pure (), fun v => pure (v, [], []), fun x k => left (relay x k), fun a _ => pure a⟩
/-- The three layers as one. -/
def stack (Λ : Link (net κ) K C T) : Layer Λ.Input (Link.Call.Reply (L := Λ)) Forgery Input G.R Forgery :=
  ((Λ.relayFor (Λ.hidden {j | G.cor j})).comp (simulator 0)).comp front
/-- A makes s queries in d layers. Its classical calls are h queries of the links' hash and calls on records, n queries of
the protocol's hashes, a moves, and m records handed over. -/
def Counted {Λ : Link (net κ) K C T} (A : Λ.Foe) (s d h n a m : ℕ) : Prop := let ok := (Law.Plain Link.queried · 1)
  A.Meets Link.keyed ok s d h ∧ A.Meets asks'' ok s d n ∧ A.Meets moves'' ok s d a ∧ A.Meets opens'' ok s d m
/-- The code of a solver, as a layer. -/
def layer {X β : Type} {RX : X → Type} {U : Keeps G.R RX} (w : Wrap U Input Forgery β) : Layer Input G.R Forgery Unit RX β :=
  ⟨w.σ, U.Z, U.V, U.ν, fun _ => w.first, w.host, w.last⟩
/-- The machine fits the claims on links, with their counts for solvers. The three layers read at most 4 h entries of their tables by classical calls. Code around the adversary of the game is
one program around A, which holds all tables as oracles. For each η some lawful program c stands for the adversary of the game and meets the claim, and
the chance on real links lies under its chance of the test. -/
def Carried {Λ : Link (net κ) K C T} (A : Λ.Foe) (s d h n a m : ℕ) (last : Last G) (claim : Adversary G → Prop) : Prop :=
  let foe := around (stack Λ) A
  (∀ S, Link.Fits (world G last S) A (fun _ => true) s d h m) ∧
  (through (stack Λ) A).Meets Sum.isRight (Law.Plain (Sum.elim (queries G) fun _ => true) · 1) s d (4 * h) ∧
  (∀ (X β : Type) (RX : X → Type) (U : Keeps G.R RX) (w : Wrap U _ _ β) mark k, w.Ok (queries G) mark k →
    let M := (stack Λ).comp (layer w)
    Same (aside U.ν ((foe.wrap w).shadow ())) (aside M.ν ((through M A).shadow ())) ∧
    (through M A).Meets (fun _ => false) (Law.Plain (Sum.elim mark fun _ => true) · (k + 1)) s d 0) ∧
  ∀ η, 0 < η → ∃ B c, foe.Stands (queries G) 1 s d n a η B c ∧ claim c ∧ (∀ v, (c v).Calls (strange κ) 0) ∧
    ∀ S, Linked (world G last S) (Λ.hidden {j | G.cor j}) A s d h m (chance G last S c + chance G (Misfit κ) S c + η)
/-- A query leaves the state as it is. -/
def Steady (G : Arena L) : Prop := ∀ t x σ, queries G x → (G.answer t x σ).2 = σ
/-- The chance of a test for any program, the shadow of a quantum adversary among them. -/
def chanceOf (last : Last G) (S : G.Inp) (P : Input → Prog G.Q G.R Forgery) : ℝ := (((G.tables S).bind fun t =>
  (lawWith (fun x σ => .pure (G.answer t x σ)) (P (G.input t)) .init).map fun r => last t r.2 r.1) True).toReal
/-- For each η, a program c stands for A and meets the claim, and the chance of A lies under that of c but for η. -/
def Stood (A : Attacker Input G.Q G.R Forgery) (j s d n a : ℕ) (last : Last G) (claim : Adversary G → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B c, A.Stands (queries G) j s d n a η B c ∧ claim c ∧ ∀ S, chanceOf last S A.shadow ≤ chance G last S c + η
end
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat)
/-- The tables of the game with hashed digests. -/
structure Hashes (L : Type) [Field L] where
  (u : Public) (h : Hashed.In (V L) → Hashed.Ans L) (τ : Place (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
def Hashes.ctx (t : Hashes L) : Ctx Fq (V L) ℕ := Hashed.game p t.u H t.h t.τ t.π
/-- **The game with hashed digests.** An action names paths and totals, which the view shows. Records do not carry them, and
arrivals and injections do not read them. -/
abbrev hashed : Arena L where
  Q := Hashed.Call (V L) ⊕ Omega
  A := Act ℕ (V L) × Hashed.Way (V L)
  View := Hashed.View L
  Tb := Hashes L
  Inp := Hashed.Inputs L
  R := HashedSeeded.Reply
  cor := p.cor
  name a := .inl (.act a.1 a.2)
  shown _ r := r
  refusal | .inl (.act ..) => some none | _ => none
  base a := a.1
  lift b := (b, ⟨fun _ _ => [], fun _ => [], fun _ => []⟩)
  sent v := v.1.net
  view y := let t : Hashes L := ⟨(0, 0, Ex), 0, 0, 0, 0⟩
    (Hashed.see p (Hashed.digs p t.h t.h) (t.ctx p H) ⟨[], [y], []⟩).1.net.headD y
  answer t
    | .inl x, σ => Hashed.reply p t.u H t.h t.τ t.ς t.π x σ
    | .inr ω, σ => (t.u.2.1 ω, σ)
  hear t pid q m σ := let σ' := hearing p (t.ctx p H) pid q m σ
    (σ'.map (Hashed.see p (Hashed.digs p t.h t.h) (t.ctx p H)), σ'.getD σ)
  input t := (t.u.1, t.u.2.2)
  tables S := do
    let u : Public := (← unif Com, ← unif (Omega → Game.Rho), Ex)
    let τ := inField sidOf (table S.1 (← unif (S.1 → V L))); let h := table S.2.1 (← unif (S.2.1 → Hashed.Ans L))
    let ς := bytes S.2.2.1 (← unif (S.2.2.1 → Fin (2 ^ 256))); let π := table S.2.2.2 (← unif (S.2.2.2 → V L))
    pure ⟨u, h, τ, ς, π⟩
/-- A valid signature on a message that no honest process holds. -/
def unheld : Last (hashed p H Ex) := fun t σ f => forged (fun x => pure (H x)) (Hashed.keysIn p t.u (t.ctx p H) σ) f = pure true
/-- **The win with hashed digests**: a valid signature on a message that no honest process holds or that is not backed, or a
held output that has gone astray. Here t is read from the points of the first f + 1 honest members that hold any. -/
def unbacked : Last (hashed p H Ex) := fun t σ f => let c := t.ctx p H; let ks := Hashed.keysIn p t.u c σ
  (∃ y ∈ ks, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true ∧ Circuit.hints f.h ≤ 55 ∧
    (f.msg ∉ y.2 ∨ ¬ Backed p t.u c σ y.1 f.msg)) ∨ Astray p t.u c σ (Hashed.keysIn p t.u c)
/-- An action above the size ℓ. -/
def long (G : Arena L) (ℓ : ℕ) (x : G.Q) : Bool := decide (∃ b, x = G.name b ∧ ¬ Lazy.short ℓ (G.base b))
/-- The bound of Ideal.Holds, for the wider win. -/
def Rooted (s d n a passes : ℕ) (strong : Bool) (c : Claim.Adversary L) : Prop := ∀ᶠ S in Filter.atTop,
  Rule.Close p a (outer s d) (_root_.Quantum.inner n) (chance _ (broken p H Ex strong) S c) (solvers p H Ex S c passes strong)
/-- The bound of Real.Holds, for the wider win. -/
def HashedRooted (s d n a passes : ℕ) (c : HashedSeeded.Adversary L) : Prop :=
  let ε : ℝ := 28 * p.eps / (6 * Common.q ^ 16); let u : ℝ := (2 ^ 16 * a : ℕ); let v : ℝ := (31 * a : ℕ)
  let g := min (chainBound (Hashed.sizes p) ε (s + n) (d + n) u v) (chainBound (Hashed.sizes p) ε s d (u + n) (v + n))
  ∀ᶠ S in Filter.atTop, let 𝒮 := Hashed.sim p H S (HashedSeeded.seeded c)
    Hashed.Close (outer s d (1 / 2 ^ 256)) (_root_.Quantum.inner n (1 / 2 ^ 256)) g (chance _ (unbacked p H Ex) S c)
      (Hashed.commitments p H Ex 𝒮 forged + Ordinary.terms p H Ex 𝒮 passes)
variable (L)
/-- **Over ideal frames**, the bounds for quantum adversaries hold for the wider wins. The counts are those of Seeded.Whole and
HashedSeeded.Whole, where a query reads up to j values of one stream. If A sends only actions of size ℓ, then c meets the
premise of the counts on solvers. -/
def Framewise : Prop := unbound ≤ 1 / 2 ^ 138 ∧ ∀ (p : Game.Setup L) H Ex (j s d n a passes : ℕ), p.Ok → 6 ≤ passes →
  Steady (digests p H Ex) ∧ Steady (hashed p H Ex) ∧
  (Blind p → ∀ strong (A : Seeded.Foe L), Seeded.Counts A j s d n a → Stood A j s d n a (broken p H Ex strong) fun c =>
    Rooted p H Ex s d n a passes strong c ∧ ∀ ℓ, A.Meets (long (digests p H Ex) ℓ) (Law.Plain Solvers.calls · j) s d 0 → Solvers.Brief a ℓ c) ∧
  ∀ A : HashedSeeded.Foe L, HashedSeeded.Counts A j s d n a → Stood A j s d n a (unbacked p H Ex) fun c =>
    HashedRooted p H Ex s d n a passes c ∧ ∀ ℓ, A.Meets (long (hashed p H Ex) ℓ) (Law.Plain HashedSeeded.calls · j) s d 0 →
      HashedSeeded.Brief a ℓ c
/-- **Unforgeability on lasting links, with ideal digests**, in both forms and in runs with no clash. -/
def Quantumly : Prop := ∀ (p : Game.Setup L) H Ex (κ : Code (digests p H Ex)) strong (K C T : Type) [Fintype T] [Nonempty T]
  [Fintype K] [Nonempty K] (Λ : Link (net κ) K C T) (A : Λ.Foe) (ℓ s d h n a m passes : ℕ), p.Ok → Blind p → 6 ≤ passes →
  (∀ b, κ.admits b → Lazy.short ℓ b) → Counted A s d h n a m → Seeded.Counts (around (stack Λ) A) 1 s d n a ∧
  Carried A s d h n a m (broken p H Ex strong) fun c =>
    (Ideal.Holds p H Ex s d n a passes (seeded c) ∧ Rooted p H Ex s d n a passes strong c) ∧ Solvers.Brief a ℓ c
/-- **The same with hashed digests**, in the ordinary form. The arena is sound and is the game, and the win holds its forgery. -/
def Hashedly : Prop := ∀ (p : Game.Setup L) H Ex, Framed (hashed p H Ex) ∧
  (∀ S 𝒜, chance _ (unheld p H Ex) S 𝒜 = Coin.Pr (Hashed.real p H Ex S (HashedSeeded.seeded 𝒜) forged)) ∧
  (∀ t σ f, unheld p H Ex t σ f → unbacked p H Ex t σ f) ∧
  ∀ (κ : Code (hashed p H Ex)) (K C T : Type) [Fintype T] [Nonempty T] [Fintype K] [Nonempty K] (Λ : Link (net κ) K C T) (A : Λ.Foe)
    (ℓ s d h n a m passes : ℕ), p.Ok → 6 ≤ passes → (∀ b, κ.admits b → Lazy.short ℓ b.1) → Counted A s d h n a m →
    HashedSeeded.Counts (around (stack Λ) A) 1 s d n a ∧ Carried A s d h n a m (unbacked p H Ex) fun c =>
      (Real.Holds p H Ex s d n a passes (HashedSeeded.seeded c) ∧ HashedRooted p H Ex s d n a passes c) ∧ HashedSeeded.Brief a ℓ c
def QuantumClaim : Prop := Absorbs ∧ Tied L ∧ unbound ≤ 1 / 2 ^ 138 ∧ Quantumly L
def HashedClaim : Prop := Absorbs ∧ unbound ≤ 1 / 2 ^ 138 ∧ Hashedly L
end Gyre.Async.Links
