import Graupel.Keygen.Joins.Statement.Own
import Graupel.Keygen.Links.Statement.Committees
/-! # Many committees, each with a later game

The systems, the shared public oracles and fixed strings, and the limits are those of Graupel.Keygen.Links.Statement.Committees. Each
committee plays the game of Own in this folder, with a later game of its own, and the adversary wins if its one output wins in one of
them. The bound is a sum over named reductions, one for each committee, and each runs the other committees itself. The later games of
two committees share the oracles of signing alone. So a later game that keeps further oracles in its state has its own copy of them,
where the specification has one copy for all committees. The claims ask for a count of the calls of each later game, which Counts gives
for the forms. The terms have content only if the later games are feasible programs, and no claim counts the solvers of key generation
here. No witness plays this game. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided MoulinUnaided.EngineWire
open Cut (session)
variable {α : Type}

/-! ## One committee -/
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) (F : After J.late.Hist α)
  (Q : ℕ) (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
/-- The keys under a program of the network, as Own.reading, Crossed.real and derived lay them. -/
def keying {β : Type} (p : Named.Open (Own.Later J loads F Q) J.engine (Exchange.Ans J (κ := κ) (σ := σ)) β) (u : Below J (κ := κ) (σ := σ)) :
    Open (β × Below J (κ := κ) (σ := σ)) := let keys := u.2.1.1; let cap := u.2.1.2; let F₀ := OnKem.half party G; let Λ := J.late
  let key (s : Λ.Name) (i : Party) (a : Fin 3) (f : Digest → Coins) : Prog ((Public ⊕ Party × (Digest × Digest × Fin 3 ⊕ CoinInput)) ⊕ Λ.Name × Party)
      (Two (Two Public.Ans fun _ => Coins) fun _ => Digest) Coins := .ask (.inr (s, i)) fun st =>
    .ask (.inl (.inr (i, .inl (st, Λ.sid s, a)))) fun y => .ret (f y.2.2.1)
  (fun r => (r.1.1.1, r.1.1.2, u.2.1, r.1.2, r.2)) <$> (((((p.via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl z) => .ask (.inl (.inr z)) .ret
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1).serve
      (Crossed.gate (O := Outer J) (RO := Outer.Ans) (Y := Broad) party) u.1).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) => pure (Crossed.stream J.prf J.flat (‹AddCommGroup Key›.add (F₀ (cap p.slot).2 (.inr (.inr (J.plan.origin s, b, p.both))))
        (F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (J.plan.origin s, !b, p.both))))) s stored x)).via fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.masks s i) => key s i 0 (Λ.own · .masks)
    | .inr (.errors s i h) => key s i 1 fun k => Λ.own (Λ.own k (.errorKey (Λ.digest h))).2.2.1 .errors
    | .inr (.opening s i h x) => key s i 2 (Λ.own · (.opening (Λ.digest h) x))
    | .inr (.coinKey i h x) => .ask (.inl (.inr (i, .inr (.coinKey (Λ.digest h) x)))) .ret).serve
      (keeps fun _ : Λ.Name × Party => unif Digest) u.2.2.1).serve (underKeys Φ.F) u.2.2.2
/-- **The game of Own as a system.** -/
@[reducible] def committee : System α := let K := Own.Later J loads F Q; let G₀ := Program.setup T N C R
  { Q := (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ Exchange J (κ := κ) (σ := σ)
    S := Own.State J loads F Q × Below J (κ := κ) (σ := σ)
    R := Two (Asking (face J loads F Q) J.engine) (Exchange.Ans J)
    init x := (fun w => (((Program.Fixed.start L (x.at G₀), ((J.late.neN.default, none, F.init), []), []), fun _ => none), (fun _ => none, False), w,
      fun _ => none, fun _ => none)) <$> sample drawAll
    answer x y s := (fun r => (r.1.1, r.1.2, r.2)) <$> keying J loads F Q party G Φ (Own.host J loads F Q L n (x.at G₀) y s.1) s.2
    last a s := (fun r => r.1 = true ∧ ¬ r.2.1.2) <$> keying J loads F Q party G Φ ((K.last a s.1.1.2).via fun y => .ask (.inl y) .ret) s.2 }
variable {J loads F Q L n party G Φ}
/-- The adversary of Own. It draws the matrices that the committee does not read, and it calls the public oracles by moves. -/
def seated (A : (committee J loads F Q L n party G Φ).Adversary) : Player J loads F Q (Exchange.Ans J (κ := κ) (σ := σ)) := fun y => do
  let c : Matrices ← sample (each 128 fun _ => matrix); let s := y.2
  (A (⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, nofun⟩, fun k => if h : k.val < N then s.W ⟨k, h⟩ else c k)).via fun
    | .inl z => .ask (.inl (.inl (.base (.inl (.pub z))))) fun r => .ret (r.getD z.dist.support_nonempty.some)
    | .inr y => .ask y .ret
end

/-! ## A list of committees -/
/-- All that fixes the game of one committee. -/
structure Committee (α : Type) : Type 1 where
  (T N : ℕ) (C : Finset Party) (R : ℕ) (J : Joint (Program.setup T N C R)) (loads : Table → Prop) (F : After J.late.Hist α) (Q : ℕ)
  (L : Limits) (n : ℕ) (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [add : AddCommGroup Key] [fin : Fintype K₀] [ne : Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
namespace Committee
variable (c : Committee α)
@[reducible] def system : System α := letI := c.add; committee c.J c.loads c.F c.Q c.L c.n c.party c.G c.Φ
/-- The sizes fit, and a message costs the later game k calls of oracles at most. -/
def Ok (k m : ℕ) : Prop := Program.Sized c.T c.N c.C ∧ Injective c.party ∧ c.F.Calls k ∧ m ≤ c.R
/-- The bound of Own.Within. -/
def bound (b : Own.Bound c.F) (qH q₂ M m q₁ : ℕ) (A : c.system.Adversary) : ℝ := letI := c.add; letI := c.fin; letI := c.ne
  let B := alone c.party c.G (Own.passed (seated A))
  total c.L c.n B m q₁ (Own.summed c.L c.n b B qH q₂ M) + Own.keyTerms c.L c.n c.party c.G (seated A) c.Φ M + 512 * m / 2 ^ 256
abbrev all (l : List (Committee α)) := System.all (l.map system)
/-- A mark on the moves of each committee, read on the moves of all. -/
def marks (f : (c : Committee α) → c.system.Q → Bool) : (l : List (Committee α)) → (all l).Q → Bool
  | [], x => x.elim | c :: l, x => x.elim (f c) (marks f l)
def later (o : ∀ c : Committee α, Call c.J.late c.F ⊕ Names → Bool) (b : Bool) (c : Committee α) : c.system.Q → Bool :=
  Sum.elim (Program.wireMark (among' (o c) ∘ .inl) b) fun _ => false
/-- The caps of Bounded, summed over all committees and with the direct calls of the public oracles. -/
structure Capped (l : List (Committee α)) (A : (all l).Adversary) (qH q₂ M m q₁ : ℕ) : Prop where
  oracles : ∀ x, Law.Calls (Sum.elim Sum.isLeft (marks (later (fun _ => isOracle) false) l)) (A x) qH
  vows : ∀ x, Law.Calls (Sum.elim Sum.isRight (marks (later (fun _ => isHash) false) l)) (A x) q₂
  moves : ∀ x, Law.Calls (Sum.elim (fun _ => false) (marks (later (fun _ => isMessage) true) l)) (A x) M
  messages : ∀ x, (A x).Calls (Sum.elim (fun _ => false)
    (marks (fun _ y => y matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) l)) m
  hashes : ∀ x, (A x).Calls (Sum.elim (fun _ => false) (marks (fun _ y => y matches .inl (.inl (.G _)) | .inl (.inr _)) l)) q₁
/-- The sum of f over the reductions, and a property of each. -/
def sum (f : (c : Committee α) → c.system.Adversary → ℝ) : (l : List (Committee α)) → (all l).Adversary → ℝ
  | [], _ => 0 | c :: l, A => f c (System.left A) + sum f l (System.right A)
def Each (p : (c : Committee α) → c.system.Adversary → Prop) : (l : List (Committee α)) → (all l).Adversary → Prop
  | [], _ => True | c :: l, A => p c (System.left A) ∧ Each p l (System.right A)

/-! ## Claims -/
/-- **The system of a committee is the game of Own.** -/
def Seated : Prop := ∀ (α : Type) (c : Committee α) A, c.N ≤ 128 →
  c.system.chance A = letI := c.add; Own.forgery c.L c.n c.party c.G (seated A) c.Φ
/-- **Calls of the reductions.** A message in another committee costs k calls of oracles and 128 calls of G at most, and no other move
costs more than the call that it is. So Own.Counts applies. -/
def Caps : Prop := ∀ (α : Type) (l : List (Committee α)) A qH q₂ M m q₁ k, Capped l A qH q₂ M m q₁ → 3 ≤ k → (∀ c ∈ l, c.Ok k m) →
  Each (fun c B => letI := c.add; Bounded (seated B) (qH + k * M) (q₂ + 128 * M) M m q₁) l A
/-- **Bounds after the ideal key generation, one for each committee, carry over to all committees.** -/
def Carries : Prop := ∀ (α : Type) (l : List (Committee α)) (b : (c : Committee α) → Own.Bound c.F) A qH q₂ M m q₁ k,
  Capped l A qH q₂ M m q₁ → 3 ≤ k → (∀ c ∈ l, c.Ok k m) →
  (∀ c ∈ l, ∀ B qH M, Ideal.Counted B qH M → Ideal.chance c.T c.N c.C c.F B ≤ b c B qH M) →
  (all l).chance A ≤ sum (fun c => c.bound (b c) (qH + k * M) (q₂ + 128 * M) M m q₁) l A
end Committee
end Graupel.Keygen.Links.Joins
