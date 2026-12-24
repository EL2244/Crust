import Quantum.Statement.Model
import Quantum.Statement.Independent
import Common.OracleGames.Statement.ReprogramForms
import Common.OracleGames.Statement.ReprogramMany
/-! # The lemmas of the quantum random oracle model, in textbook form

An oracle algorithm makes q queries in superposition, grouped in d parallel layers, and h classical queries. Each claim
below speaks of such an algorithm alone, in the form of a textbook lemma, and the doc comments say which constants and forms are ours and not those of
the cited source. A classical algorithm is the case q = d = 0. Where counting gives a better classical bound, it stands beside the quantum one. -/
noncomputable section
namespace Quantum.Textbook
open Classical Common
variable {I X Y Z α : Type} {V : X → Type} {S : Regs}
/-! ## Algorithms, oracles and probabilities -/
/-- A program with classical access to a function from X to Y. -/
abbrev Program (X Y α : Type) := Prog X (fun _ => Y) α
/-- A quantum algorithm with an input in I and access to a function from X to Y. Its meaning is the program A.shadow z. -/
abbrev Alg (I X Y α : Type) := Attacker I X (fun _ => Y) α
/-- At most q quantum queries in at most d layers, and at most h classical queries. A quantum query reads the oracle at
one point that the slot's input names, and adds any fixed function of the answer to the slot's answer register.
The usual query adds the answer itself, so the bounds cover a few more algorithms than the papers do. -/
def Queries (A : Attacker I X V α) (q d h : ℕ) : Prop := A.Caps (fun _ => true) 1 q d h
/-- At most n classical queries. -/ def Calls (p : Prog X V α) (n : ℕ) : Prop := Law.Calls (fun _ => true) p n
/-- The probability of an event. -/ def pr (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal
/-- The output distribution under a random oracle, whose values are uniform, independent and drawn when first read. -/
def random [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (p : Prog X V α) : PMF α := lazy (fun x => unif (V x)) p fun _ => none
/-- On a finite domain a random oracle is a uniformly drawn function. A program that reads an infinite domain through
an injection e meets a random oracle on the smaller domain. -/
def RandomFunction : Prop := ∀ (X Y α : Type) [Fintype Y] [Nonempty Y] (p : Program X Y α),
  (∀ [Fintype X], random p = (unif (X → Y)).bind fun H => fixed H p) ∧
  ∀ (X' : Type) (e : X ↪ X'), random (p.via fun x => (call (e x) : Program X' Y Y)) = random p
/-- A classical program with n queries is an algorithm with no quantum query. -/
def ClassicalCase : Prop := ∀ (I X Y α : Type) (p : I → Program X Y α) n, (∀ z, Calls (p z) n) →
  ∃ A : Alg I X Y α, Queries A 0 0 n ∧ A.shadow = p

/-! ## One-way to hiding (Ambainis, Hamburg and Unruh, Crypto 2019, Theorem 3) -/
/-- A joint distribution of two functions F true and F false that agree outside the set S, and of an input z. The cited theorem allows any joint distribution.
Ours is discrete, so a random oracle with two values or more is such a function only on a finite domain. -/
structure Pair (I X Y : Type) where
  (Ω : Type) (ω : PMF Ω) (F : Bool → Ω → X → Y) (S : Ω → Set X) (z : Ω → I)
  agree : ∀ w x, x ∉ S w → F true w x = F false w x
/-- The probability of an event E, which may read the whole draw, when p runs on z with the oracle F b. -/
def Pair.pr (D : Pair I X Y) (b : Bool) (p : I → Program X Y α) (E : D.Ω → α → Prop) : ℝ :=
  Textbook.pr (D.ω.bind fun w => (fixed (D.F b w) (p (D.z w))).map (w, ·)) fun r => E r.1 r.2
/-- The probability that B, run with the oracle F false, outputs a set that meets S. -/
def Pair.guess (D : Pair I X Y) (B : Alg I X Y (Set X)) : ℝ := D.pr false B.shadow fun w T => (T ∩ D.S w).Nonempty
/-- The measurement of all registers in the computational basis. -/
def measure (S : Regs) (o : Fin (Fintype.card S.Basis + 1)) : Matrix S.Basis S.Basis ℂ :=
  .diagonal fun z => if (Fintype.equivFin S.Basis z).castSucc = o then 1 else 0
/-- Runs up to layer i, counted from 0, measures, and outputs the points that the layer would query. -/
def atLayer : Tree S X V α → ℕ → Tree S X V (Set X)
  | .ret _, _ => .ret ∅
  | .draw p k, i => .draw p fun b => atLayer (k b) i
  | .ask x k, i => .ask x fun y => atLayer (k y) i
  | .act m op k, i => .act m op fun o => atLayer (k o) i
  | .layer l f _, 0 => .act _ (measure S) fun o =>
      .ret {x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ ∃ u ∈ l, ∃ k, f (z.1 u) = .ask x k}
  | .layer l f k, i + 1 => .layer l f (atLayer k i)
/-- Runs up to classical query i and outputs its point. -/
def atCall : Tree S X V α → ℕ → Tree S X V (Set X)
  | .ret _, _ => .ret ∅
  | .draw p k, i => .draw p fun b => atCall (k b) i
  | .ask x _, 0 => .ret {x}
  | .ask x k, i + 1 => .ask x fun y => atCall (k y) i
  | .act m op k, i => .act m op fun o => atCall (k o) i
  | .layer l f k, i => .layer l f (atCall k i)
/-- The extractor draws i uniformly below n, and stops A there. -/
def extractor (A : Alg I X Y α) (stop : Tree A.S X (fun _ => Y) α → ℕ → Tree A.S X (fun _ => Y) (Set X)) (n : ℕ) :
    Alg I X Y (Set X) := ⟨A.S, A.start, fun z => .draw (unif (Fin (n - 1 + 1))) fun i => stop (A.tree z) i⟩
/-- Both forms of closeness: p and p' differ by at most x + e, and their roots by x once e is added under the root. -/
def Close (p p' x e : ℝ) : Prop := |p - p'| ≤ x + e ∧ √p ≤ √(p' + e) + x ∧ √p' ≤ √(p + e) + x
/-- The computational form. Both extractors are algorithms with A's registers and within A's counts. At h = 0 this is
the theorem as published, with 2 d √P_guess, on discrete joint distributions. -/
def OneWayToHiding : Prop := ∀ (I X Y α : Type) (A : Alg I X Y α) q d h, Queries A q d h →
  let B := extractor A atLayer d; let C := extractor A atCall h
  Queries B q d h ∧ Queries C q d h ∧ ∀ (D : Pair I X Y) E,
    Close (D.pr true A.shadow E) (D.pr false A.shadow E) (2 * d * √(D.guess B)) (h * D.guess C)
/-- The statistical form: given z and F false, each point lies in S with probability at most μ. The last two clauses
show that the extractors do no better than guessing here, so this form also follows from the computational one. -/
def Hiding : Prop := ∀ (I X Y α : Type) (A : Alg I X Y α) q d h (D : Pair I X Y) (μ : ℝ) E, 0 ≤ μ → Queries A q d h →
  (∀ z H x, pr D.ω (fun w => D.z w = z ∧ D.F false w = H ∧ x ∈ D.S w) ≤ μ * pr D.ω fun w => D.z w = z ∧ D.F false w = H) →
  Close (D.pr true A.shadow E) (D.pr false A.shadow E) (2 * √(d * q * μ)) (h * μ) ∧
    d * D.guess (extractor A atLayer d) ≤ q * μ ∧ h * D.guess (extractor A atCall h) ≤ h * μ
/-! ## Search, collisions and small range -/
variable [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
/-- The probability that p outputs a point x with H x in B x. -/
def search (B : X → Set Y) (p : Program X Y X) : ℝ := pr (random do let x ← p; pure ((← call x) ∈ B x)) id
/-- Lemma 2 of Ambainis, Hamburg and Unruh has the same leading term. At q = d = 0 this is the classical bound (h + 1) ε. -/
def Search : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (B : X → Set Y) (ε : ℝ) (A : Alg Unit X Y X) q d h,
  (∀ x, pr (unif Y) (· ∈ B x) ≤ ε) → Queries A q d h → search B (A.shadow ()) ≤ (√((h + 1) * ε) + 2 * √(d * q * ε)) ^ 2
/-- The probability that p outputs two points with one value. -/
def collision (p : Program X Y (X × X)) : ℝ := pr (random do let x ← p; pure (x.1 ≠ x.2 ∧ (← call x.1) = (← call x.2))) id
/-- The quantum bound is about 8 d q²/M, where Chung, Fehr, Huang and Liao (Eurocrypt 2021, Theorem 5.29) have 40 e² d q²/M.
It is loose in h. -/
def Collision : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y], let M : ℝ := Fintype.card Y
  (∀ (A : Alg Unit X Y (X × X)) q d h, Queries A q d h →
    collision (A.shadow ()) ≤ (2 * √(2 * d * q) + h + 2) ^ 2 * (q + h + 2) / M) ∧
  ∀ (p : Program X Y (X × X)) n, Calls p n → collision p ≤ (n + 2) * (n + 1) / 2 / M
/-- The oracle x ↦ (f x, G (f x)), for random oracles f from X to Y and G from Y to Z. -/
def factored (x : X) : Prog (X ⊕ Y) (Two (fun _ => Y) fun _ => Z) (Y × Z) :=
  .ask (.inl x) fun y => .ask (.inr y) fun z => .ret (y, z)
instance : ∀ c : X ⊕ Y, Fintype (Two (fun _ => Y) (fun _ => Z) c) | .inl _ => ‹_› | .inr _ => ‹_›
instance : ∀ c : X ⊕ Y, Nonempty (Two (fun _ => Y) (fun _ => Z) c) | .inl _ => ‹_› | .inr _ => ‹_›
/-- Small-range distributions (Zhandry, thesis, 2015, Theorem 4.16, with the constant of Theorem 7.2): a random function
into Z against G ∘ f, which has at most M values. Here the algorithm also sees f. The cited form has no depth,
and ours, a bound on roots, is the better one only if d < q/36, and there for rare events and few classical queries. -/
def SmallRange : Prop := ∀ (X Y Z : Type) [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z], let M : ℝ := Fintype.card Y
  let P (p : Program X (Y × Z) Bool) := pr (random p) (· = true)
  let P' (p : Program X (Y × Z) Bool) := pr (random (p.via factored)) (· = true)
  (∀ (A : Alg Unit X (Y × Z) Bool) q d h, Queries A q d h →
    |P (A.shadow ()) - P' (A.shadow ())| ≤ Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * M) ∧
    |√(P (A.shadow ())) - √(P' (A.shadow ()))| ≤ 2 * Real.pi * √(3 * (2 * q + h) / M) * (2 * √(d * q) + h)) ∧
  ∀ p n, Calls p n → |P p - P' p| ≤ n * (n - 1) / 2 / M

/-! ## Adaptive reprogramming
The algorithm may also make a classical call set p, which draws a point with side data from the distribution p, returns
both, and in world true gives the point a fresh uniform value. Sets ε D m says that D makes at most m such calls, each on
a distribution that gives no point a mass above ε. masses is the expected sum of these largest masses. -/
/-- With s = q + h queries. Grilo, Hövelmanns, Hülsing and Majenz (Asiacrypt 2021, Theorem 1) give m √(s ε) + m s ε/2, and
the first value under min by Cauchy and Schwarz. Liao, Ge, Xue and Zhou (ePrint 2025/1998, Theorem 7, as quoted by Jaeger,
arXiv 2511.16009, section 4.3) remove a factor √m, at √(8 m s ε). Ours has the constant 1. -/
def Reprogramming : Prop := ∀ (X D Y : Type) [Fintype Y] [Nonempty Y] (m : ℕ) (ε : ℝ), 0 ≤ ε →
  (∀ (A : Attacker Unit (Reprogram.Call X D) (Reprogram.Call.Reply Y) Bool) (q d h : ℕ), A.Caps (· matches .ask _) 1 q d h →
    let s : ℝ := q + h; let p := A.shadow ()
    (Reprogram.Sets (.ofReal ε) p m → Reprogram.gap p ≤ √(m * s * ε) + m * s * ε / 2) ∧
    ∀ P, 0 ≤ P → Law.Calls (· matches .set _) p m → Reprogram.masses p (fun _ => none) ≤ .ofReal P →
      Reprogram.gap p ≤ min (√(m * s * P) + s * P / 2) (√(s * P) + 2 * s * P)) ∧
  (∀ (p : Reprogram.Player X D Y Bool) (n : ℕ), Law.Calls (· matches .ask _) p n → Reprogram.Sets (.ofReal ε) p m →
    Reprogram.gap p ≤ m * n * ε) ∧
  ∀ [Fintype X] (p : Reprogram.Player X D Y Bool) b, Reprogram.law b p (fun _ => none) = (unif (X → Y)).bind (Reprogram.lawOn b p)
/-- Each call draws a list of points, and ε bounds the probability that
a given point is in the list. The cited forms are not for lists. -/
def ReprogrammingLists : Prop := ∀ (X D Y : Type) [Fintype Y] [Nonempty Y] (m : ℕ) (ε : ℝ), 0 ≤ ε →
  (∀ (A : Attacker Unit (ReprogramMany.Call X D) (ReprogramMany.Call.Reply Y) Bool) (q d h : ℕ),
    A.Caps (· matches .ask _) 1 q d h → ReprogramMany.Sets (.ofReal ε) (A.shadow ()) m →
    let s : ℝ := q + h; let P b := ReprogramMany.chance b (A.shadow ())
    |P false - P true| ≤ √(m * s * ε) + m * s * ε / 2 ∧ ∀ b, √(P b) ≤ √(P (!b) + m * s * ε) + √(m * s * ε)) ∧
  ∀ (p : ReprogramMany.Player X D Y Bool) (n : ℕ), Law.Calls (· matches .ask _) p n → ReprogramMany.Sets (.ofReal ε) p m →
    |ReprogramMany.chance false p - ReprogramMany.chance true p| ≤ m * n * ε
/-! ## Independent functions in place of a random oracle (Zhandry, Crypto 2012, Theorem 3.1) -/
/-- A keyed function whose values are uniform and independent on each set of 2 q + h points serves exactly. For 2 q + h
at least 2 and two values or more, no such function exists on an infinite domain. An algorithm that reads finitely many
points is first written on them (RandomFunction). -/
def Independent : Prop := ∀ (I X Y α κ : Type) [Fintype Y] [Nonempty Y] (A : Alg I X Y α) q d h (ω : PMF κ) (f : κ → X → Y) z,
  Queries A q d h → Wise (V := fun _ => Y) ω f (2 * q + h) → random (A.shadow z) = ω.bind fun k => fixed (f k) (A.shadow z)
/-- Polynomials of degree below D over a finite field give such functions, with values cut by any map π that keeps them
uniform. The field with 2^n elements serves each domain of at most 2^n points and each range of 2^b values for b ≤ n. -/
def Polynomials : Prop :=
  (∀ (F X Y : Type) [Field F] [Fintype F] [Fintype Y] [Nonempty Y] (e : X ↪ F) (π : F → Y) D, (unif F).map π = unif Y →
    Wise (V := fun _ => Y) (unif (Fin D → F)) (fun k x => π (∑ i, k i * e x ^ (i : ℕ))) D) ∧
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (n b : ℕ) [Fintype (GaloisField 2 n)], 0 < n → Fintype.card X ≤ 2 ^ n →
    Fintype.card Y = 2 ^ b → b ≤ n → ∃ (_ : X ↪ GaloisField 2 n) (π : GaloisField 2 n → Y), (unif _).map π = unif Y
def Claim : Prop := RandomFunction ∧ ClassicalCase ∧ OneWayToHiding ∧ Hiding ∧ Search ∧ Collision ∧ SmallRange ∧
  Reprogramming ∧ ReprogrammingLists ∧ Independent ∧ Polynomials
end Quantum.Textbook
