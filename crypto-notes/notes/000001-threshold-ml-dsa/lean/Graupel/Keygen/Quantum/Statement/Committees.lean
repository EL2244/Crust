import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.Keygen.Links.Statement.Committees
/-! # Many committees, against quantum adversaries

The committees are fixed before the game, and each has fewer than T static corruptions. They share the public oracles and the fixed
strings of the engine alone, as in Links.Statement.Committees. The definitions on lists repeat those of that file, and a claim ties the
two games for one committee alone. *In this model* each committee has an oracle G of its own for the engine. The specification has one G,
whose inputs for commitments and tosses hold the hash of the session and whose input for matrices names no session. No term pays for
a collision of these names between two committees. The adversary calls the public oracles and each G in superposition.

*The bound* is a sum over named reductions, one for each committee, and each pays at the whole q, d, h and M. So the terms on keys,
the tags and the first root are paid once for each committee, and the second root once for each session of each committee. Theorem 2 of
proofs/graupel-quantum.md pays the hash, the PRF, the tags and its root once. A committee that no move reaches still costs its whole
bound at zero advantages, 2 ^ (-128.85) for one run and one session (computed).
*Size* (computed, in the setting of Claim). With one session and one honest party in each of 2 ^ 10 committees, the five rows of Claim are
-118.8, -113.4, -81.5, -73.5 and -49.6, and the first is -113.6 with 128 honest parties. Theorem 2 of proofs/graupel-quantum.md loses the same 10 bits, since it counts the key generations
of all committees. The bound then says nothing from d q = 2 ^ 241.4, from q = 2 ^ 204 or from 2 ^ 164.2 classical calls. Claim.Figure
applies for h + 17,920 M ≤ 2 ^ 90, since each move is charged twice. A search among challenges (an estimate) voids a bound on forgery once the sessions of all committees times depth times quantum calls near 2^225.
*The solvers* hold G of all other committees as private functions, with values of up to 2 ^ 33.8 bits. They draw all keys and capsules of
these committees at the start and run their tests, evaluators and PRFs. No claim bounds draws or work, so an advantage has a meaning only
if all committees of the list are efficient. All else is as Claim lists it. -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Finset Function Common Common.Threshold Common.Channels Whole Links _root_.Quantum
open MoulinUnaided MoulinUnaided.EngineWire
open Program.Quantum (ByBorn)
variable {α β : Type}

/-! ## Systems -/
/-- A protocol on the public oracles and on oracles Z of its own. The mark names the calls that may come in superposition. -/
structure System (α : Type) : Type 1 where
  (Q S Z : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (mark : Q → Bool) (init : Strings → PMF S)
  (answer : Strings → (x : Q) → S → Prog (Links.Public ⊕ Z) (Two Links.Public.Ans V) (R x × S))
  (last : α → S → Prog (Links.Public ⊕ Z) (Two Links.Public.Ans V) Prop)
namespace System
variable (S S' : System α)
abbrev Adversary := Strings → Prog (Links.Public ⊕ S.Q) (Two Links.Public.Ans S.R) α
abbrev marks : Links.Public ⊕ S.Q → Bool := Sum.elim (fun _ => true) S.mark
/-- The game, as code around the adversary. -/
def code : _root_.Quantum.Code Strings (Two Links.Public.Ans S.R) α Unit (Two Links.Public.Ans S.V) Prop where
  σ := Strings × S.S
  first _ := do let x ← Strings.draw; (fun s => (x, x, s)) <$> sample (S.init x)
  host | .inl z, u => .ask (.inl z) fun r => .ret (r, u) | .inr y, u => (fun r => (r.1, u.1, r.2)) <$> S.answer u.1 y u.2
  last a u := S.last a u.2
def chance (A : S.Adversary) : ℝ := (Env.random (laws Links.Public.dist S.ν)).Pr (S.code.run A ())
/-- A marked call is answered by at most one call of an oracle, with the state kept. Any other call makes at most w calls of oracles. -/
def Suits (w : ℕ) : Prop := ∀ x, Law.Pointwise S.mark (fun _ => true) 1 (S.answer x) ∧
  ∀ y s, ¬ S.mark y → Law.Calls (fun _ => true) (S.answer x y s) w
/-- The code of one of two systems, on the oracles of both. -/
def inLeft (p : Prog (Links.Public ⊕ S.Z) (Two Links.Public.Ans S.V) β) : Prog (Links.Public ⊕ S.Z ⊕ S'.Z) (Two Links.Public.Ans (Two S.V S'.V)) β :=
  p.via fun | .inl z => .ask (.inl z) .ret | .inr z => .ask (.inr (.inl z)) .ret
def inRight (p : Prog (Links.Public ⊕ S'.Z) (Two Links.Public.Ans S'.V) β) : Prog (Links.Public ⊕ S.Z ⊕ S'.Z) (Two Links.Public.Ans (Two S.V S'.V)) β :=
  p.via fun | .inl z => .ask (.inl z) .ret | .inr z => .ask (.inr (.inr z)) .ret
/-- Two systems side by side. The adversary wins if it wins in one of them. -/
@[reducible] def both : System α where
  Q := S.Q ⊕ S'.Q
  S := S.S × S'.S
  Z := S.Z ⊕ S'.Z
  R := Two S.R S'.R
  V := Two S.V S'.V
  ν := laws S.ν S'.ν
  mark := Sum.elim S.mark S'.mark
  init x := do pure (← S.init x, ← S'.init x)
  answer x | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> inLeft S S' (S.answer x y s.1)
           | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> inRight S S' (S'.answer x y s.2)
  last a s := do pure ((← inLeft S S' (S.last a s.1)) ∨ (← inRight S S' (S'.last a s.2)))
/-- The code of a system inside a reduction, which passes the public calls on and holds the system's oracles. -/
def inside {Y : Type} {RY : Y → Type} (p : Prog (Links.Public ⊕ S.Z) (Two Links.Public.Ans S.V) β) :
    Prog ((Links.Public ⊕ Y) ⊕ S.Z) (Two (Two Links.Public.Ans RY) S.V) β :=
  p.via fun | .inl z => .ask (.inl (.inl z)) .ret | .inr z => .ask (.inr z) .ret
/-- The reduction to one system, which runs the other itself. -/
def left : Layer Strings (Two Links.Public.Ans (S.both S').R) α Strings (Two Links.Public.Ans S.R) α :=
  ⟨Strings × S'.S, S'.Z, S'.V, S'.ν, fun x => (fun s => (x, x, s)) <$> sample (S'.init x), fun
    | .inl z, u => .ask (.inl (.inl z)) fun r => .ret (r, u) | .inr (.inl y), u => .ask (.inl (.inr y)) fun r => .ret (r, u)
    | .inr (.inr y), u => (fun r => (r.1, u.1, r.2)) <$> S'.inside (S'.answer u.1 y u.2), fun a _ => pure a⟩
def right : Layer Strings (Two Links.Public.Ans (S.both S').R) α Strings (Two Links.Public.Ans S'.R) α :=
  ⟨Strings × S.S, S.Z, S.V, S.ν, fun x => (fun s => (x, x, s)) <$> sample (S.init x), fun
    | .inl z, u => .ask (.inl (.inl z)) fun r => .ret (r, u) | .inr (.inr y), u => .ask (.inl (.inr y)) fun r => .ret (r, u)
    | .inr (.inl y), u => (fun r => (r.1, u.1, r.2)) <$> S.inside (S.answer u.1 y u.2), fun a _ => pure a⟩
/-- A list of systems side by side, and the sum of the chances of the reductions. -/
@[reducible] def all : List (System α) → System α
  | [] => ⟨Empty, Unit, Empty, Empty.elim, Nothing, fun _ => pure (), Empty.elim, fun _ => pure (), fun _ x => x.elim, fun _ _ => pure False⟩
  | S :: l => S.both (all l)
def total : (l : List (System α)) → (all l).Adversary → ℝ
  | [], _ => 0 | S :: l, A => S.chance ((S.left (all l)).run A) + total l ((S.right (all l)).run A)
end System

/-! ## Committees -/
namespace Committees
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
def onPublic (p : Links.Open β) : Prog (Game.Oracles J) (Game.Oracles.Ans J) β := p.via fun z => .ask (.inl z) .ret
/-- The keys under the network, as keying lays them. The cases are a call of the later rounds, a call of the exchange, a call of the
engine's G for a whole value and for one part, which go to the oracle, and a read of a stream. -/
def keyed : (y : (Own.Later J loads F Q).Z ⊕ (Exchange J (κ := κ) (σ := σ) ⊕ Game.Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R)) →
    Links.Below J (κ := κ) (σ := σ) → Prog (Game.Oracles J) (Game.Oracles.Ans J) (Two (Own.Later J loads F Q).V
      (Two (Two (Exchange.Ans J) (Game.Hashing.Ans J.engine)) fun _ => Wide.Ans J.engine) y × Links.Below J (κ := κ) (σ := σ))
  | .inl z, u => onPublic J (keying J loads F Q party G Φ (.ask (.inl z) .ret) u)
  | .inr (.inl (.inl z)), u => onPublic J (keying J loads F Q party G Φ (.ask (.inr (.inl z)) .ret) u)
  | .inr (.inl (.inr (.inl y))), u => .ask (.inr y) fun r => .ret (Game.Raw.value y r, u)
  | .inr (.inl (.inr (.inr y))), u => (·, u) <$> Early.part (fun x => .ask (.inr x) fun v => .ret (Game.Raw.value x v)) y
  | .inr (.inr y), u => onPublic J (keying J loads F Q party G Φ (.ask (.inr (.inr y)) .ret) u)
end
variable (c : Committee)
/-- **The game of one committee as a system.** Its moves, its state and its verdict are those of the classical system. -/
@[reducible] def system : System (Forgery types) := letI := c.add; let G₀ := Program.setup c.T c.N c.C c.R
  { Q := c.system.Q, S := c.system.S, R := c.system.R
    Z := Tosses.Hash c.J.engine.plan, V := Game.Raw, ν := Game.Raw.law
    mark := Claim.mark
    init x := drawAll.map fun w => (((Program.Fixed.start c.L (x.at G₀), (c.J.late.neN.default, []), []), fun _ => none),
      (fun _ => none, False), w, fun _ => none, fun _ => none)
    answer x y s := (fun r => (r.1.1, r.1.2, r.2)) <$>
      (Game.host c.J c.loads c.F c.Q c.L c.n (x.at G₀) y s.1).serve (keyed c.J c.loads c.F c.Q c.party c.G c.Φ) s.2
    last a s := onPublic c.J (c.system.last a s) }
/-- The adversary of Claim, as in the classical case. -/
def seat (A : (system c).Adversary) := letI := c.add; seated (show c.system.Adversary from A)
/-- The steps of seat. -/
def seating : Layer Strings (Two Links.Public.Ans (system c).R) (Forgery types) (Unit × Moulin.Engine.Crs (Program.setup c.T c.N c.C c.R)) (system c).R
    (Forgery types) :=
  relayed (γ := Strings) (fun y => (fun m : Matrices => (⟨y.2.a, y.2.ka, y.2.ca, y.2.cb, y.2.cm, y.2.Ae, nofun⟩,
    fun k => if h : k.val < c.N then y.2.W ⟨k, h⟩ else m k)) <$> sample (each 128 fun _ => matrix)) id fun _ => fun
    | .inl z => .ask (.inl (.inl (.base (.inl (.pub z))))) fun r => .ret (r.getD z.dist.support_nonempty.some)
    | .inr y => .ask y .ret
/-- The bound of Claim.Holds. -/
def bound (b : Ideal.Bound) (ε : ℝ) (q d h M : ℕ) (A : (system c).Adversary) : ℝ := letI := c.add; letI := c.fin; letI := c.ne
  let B := Claim.left c.party c.G (seat c A)
  Game.keyTerms c.L c.n c.party c.G c.Φ (seat c A) M + 1024 * M / 2 ^ 256 +
    Claim.total c.L c.n B q d h M (Late.summed b ε (Claim.lowered c.L c.n B) q d h M)
abbrev all (l : List Committee) := System.all (l.map system)
/-- The sum of f over the reductions. -/
def sum (f : (c : Committee) → (system c).Adversary → ℝ) : (l : List Committee) → (all l).Adversary → ℝ
  | [], _ => 0 | c :: l, A => f c (((system c).left (all l)).run A) + sum f l (((system c).right (all l)).run A)
variable {c} in
/-- The adversary that the sum names for the committee c behind the committees p, and the layer that makes it. -/
def reach {l : List Committee} : (p : List Committee) → (all (p ++ c :: l)).Adversary → (system c).Adversary
  | [], A => ((system c).left (all l)).run A | c' :: p, A => reach p (((system c').right (all (p ++ c :: l))).run A)
def toward (l : List Committee) : (p : List Committee) → Layer Strings (Two Links.Public.Ans (all (p ++ c :: l)).R) (Forgery types)
    Strings (Two Links.Public.Ans (system c).R) (Forgery types)
  | [] => (system c).left (all l) | c' :: p => ((system c').right (all (p ++ c :: l))).comp (toward l p)
/-- **Down to the game of Claim.** -/
def down (l p : List Committee) := (toward c l p).comp (seating c)

/-! ## Claims -/
/-- **One system counts**, for every program. -/
def All : Prop := ∀ (α : Type) (l : List (System α)) A, (System.all l).chance A ≤ System.total l A
/-- **The system of a committee is the game of Claim, and it is the classical system**, for every program. -/
def Seated : Prop := ∀ (c : Committee) (A : (system c).Adversary), c.N ≤ 128 → letI := c.add
  (system c).chance A = Game.forgery c.L c.n c.party c.G c.Φ (seat c A) ∧ (system c).chance A = c.system.chance A
/-- **A list of committees answers a call in superposition by one call of a random oracle and keeps its state, so the chance of a shadow is
its chance by Born's rule.** -/
def Played : Prop := (∀ c, (system c).Suits 8960) ∧ (∀ l, (all l).Suits 8960) ∧ ∀ (α : Type) (S : System α) w, S.Suits w →
  ∀ (𝒜 : Attacker Strings _ (Two Links.Public.Ans S.R) α) q d h, 𝒜.Caps S.marks 1 q d h →
    ByBorn (laws Links.Public.dist S.ν) ((𝒜.inside S.code).tree ()) 𝒜.start (S.chance 𝒜.shadow)
/-- **The reductions are named layers that pass calls.** At each place of a list a call in superposition costs one call, private or below,
and a move costs 8,960 calls and one move at most. -/
def Named : Prop := (∀ (α : Type) (S S' : System α) w,
    (S'.Suits w → Passes (S.left S') (S.both S').marks S.marks 1 w 1 ∧ (S.left S').Profile (S.both S').marks S.marks (max · 1)) ∧
    (S.Suits w → Passes (S.right S') (S.both S').marks S'.marks 1 w 1 ∧ (S.right S').Profile (S.both S').marks S'.marks (max · 1))) ∧
  ∀ c : Committee, letI := c.add; Is (seating c) (seat c) (system c).marks Claim.mark 0 0 1 ∧ ∀ l p, let o := (all (p ++ c :: l)).marks
    Is (toward c l p) (reach p) o (system c).marks 1 8960 1 ∧ (toward c l p).Profile o (system c).marks (max · 1)
/-- **The sum names these adversaries.** A cap on f at each place of the list caps the sum. -/
def Reaches : Prop := ∀ (f : (c : Committee) → (system c).Adversary → ℝ) (x : ℝ) (l : List Committee) (A : (all l).Adversary),
  (∀ c p l' (e : l = p ++ c :: l'), f c (reach p (e ▸ A)) ≤ x) → sum f l A ≤ l.length * x
/-- **The counts carry to each committee**, and a classical program meets the premise with no quantum call. Acts bounds gains and no cost. -/
def Caps : Prop := (∀ (c : Committee) l p (A : (all (p ++ c :: l)).Adversary) (q d h M : ℕ), letI := c.add; let o := (all (p ++ c :: l)).marks
    Acts o q d h A → Sends o A M → Acts Claim.mark q d (h + 8960 * M) (seat c (reach p A)) ∧ Sends Claim.mark (seat c (reach p A)) M) ∧
  ∀ l (A : (all l).Adversary) h, (∀ x, Law.Calls (all l).marks (A x) h) → Acts (all l).marks 0 0 h A
/-- **The solvers at each place of a list.** Each layer that Claim names, as in KeySolvers, EngineSolvers and Lowers, gives a named layer
with one private call more, 8,960 (k + 1) + 3 w classical calls and 3 m calls of its challenger for each move. At 2 ^ 64 moves the signing
solvers make 2 ^ 99 calls, so the step to the published SelfTargetMSIS would add 2 ^ (-57) to the advantage of each solver, of which the bound has
one for each session of each committee. They are named quantum programs with 2 ^ 35 classical calls for each move. -/
def Solvers : Prop := ∀ (c : Committee) l p, letI := c.add; letI := c.fin; letI := c.ne; let o := (all (p ++ c :: l)).marks
  (∀ (I Q α : Type) (R : Q → Type) (S : Layer _ (system c).R (Forgery types) I R α) F o' k w m, Is S F Claim.mark o' k w m →
    Is ((down c l p).comp S) (fun A => F (seat c (reach p A))) o o' (1 + k) (8960 * (k + 1) + 3 * w) (3 * m)) ∧
  ∀ g (𝒜 : Attacker Strings _ (Two Links.Public.Ans (all (p ++ c :: l)).R) (Forgery types)) q d h M, Program.Quantum.Counts 𝒜 o q d h M →
    let D := ((down c l p).comp (Solvers.lowered c.loads c.F c.Q c.L c.n c.party c.G g)).comp (Ideal.front c.T c.N c.C c.loads c.F)
    D.run 𝒜.shadow = untied c.T c.N c.C c.loads c.F (Late.simulate c.T c.N c.C c.F
      (atRun g (Claim.lowered c.L c.n (Claim.left c.party c.G (seat c (reach p 𝒜.shadow)))))) ∧
    Ideal.Rows c.C c.F D 𝒜 2 q d h (2 ^ 35 * (M + 2)) (2 ^ 14 * (M + 3))
/-- **The oracles that the reduction to one place holds have a finite code, and each code of a solver extends behind it**, those of Claim.Coded
and Claim.KeysCoded among them. In the usual model the solvers on keys then make 4 q calls and those on lattices 8 q. -/
def Coded : Prop := ∀ (c : Committee) l p, KeySeed.Coded (down c l p).V (fun _ => true) ∧
  ∀ (I Q α : Type) (R : Q → Type) (S : Layer _ (system c).R (Forgery types) I R α) (o : Q → Bool),
    KeySeed.Coded (Two R S.V) (Sum.elim o fun _ => true) → KeySeed.Coded (Two R ((down c l p).comp S).V) (Sum.elim o fun _ => true)
/-- The claim for a bound b over ideal channels. The shadow of an adversary with these counts meets the premises Acts and Sends. M counts
the moves in all committees, and a move in another committee costs 8,960 calls of oracles at most. Ok asks M ≤ R of each committee, and R
enters no bound. -/
def Holds (b : Ideal.Bound) : Prop := ∀ (l : List Committee) (A : (all l).Adversary) (q d h M : ℕ) (ε : ℝ),
  Acts (all l).marks q d h A → Sends (all l).marks A M → 0 ≤ ε → (∀ c ∈ l, c.Ok ε M) →
  (all l).chance A ≤ sum (fun c => bound c b ε q d (h + 8960 * M) M) l A
/-- **Theorem 2 for many committees, in a coarser form.** -/
def Secure : Prop := Holds Ideal.plain
/-- The same with the terms of Claim.FromStandard. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, Holds (Ideal.replaced x y)
end Committees
end Graupel.Keygen.Quantum
