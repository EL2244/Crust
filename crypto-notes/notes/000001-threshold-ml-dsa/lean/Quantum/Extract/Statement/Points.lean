import Quantum.Extract.Statement.Moves
import Quantum.Lift.Statement.Circuits
/-! # What holds of extracted points, and of the simulator

The first claims hold for every player, blind or not. q and h count all queries, and q₁ and h₁ those after the first
extraction. -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q Y α : Type} {R : Q → Type} {S : Regs}

/-- A claim on each player with its counts, in terms of the chance pr of events on the lists of extractions and of
classical queries. -/
def EachRun (P : ∀ {C T Y : Type} [Fintype Y] [Inhabited Y], (C → Y → T) → (q d h l q₁ h₁ : ℝ) →
    ((List (T × Option C) → List (C × Y) → Prop) → ℝ) → Prop) : Prop :=
  ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
    (t : Player S C T Y R α) ψ o (j q d h l q₁ h₁ : ℕ) (host : (x : Q) → σ → PMF (R x × σ)) s, mass ψ = 1 → Fits o j q d h l t →
    After (· matches .extract _) (· matches .hash _) t q₁ h₁ → Still o host →
    P mark q d h l q₁ h₁ fun V => chance host s (fun r => V r.1.2.1 r.1.2.2) (simulated mark (logged t [] []) ψ)
/-- An extracted point hashes to its mark. For one query right after the extraction this is the value 2 γ of Don and
others (Theorem 4.3, 4.a). -/
def Marked : Prop := EachRun fun mark _ _ _ _ q₁ h₁ pr => ∀ γ, Rare mark γ →
  pr (fun E H => ∃ e ∈ E, ∃ v ∈ H, e.2 = some v.1 ∧ mark v.1 v.2 ≠ e.1) ≤ 2 * (2 * q₁ + h₁) ^ 2 * γ
/-- Extraction gives no search for free. Don and others have 128 q² ε for extraction after the run (Proposition 4.4). -/
def Avoids : Prop := EachRun fun {C T Y} _ _ mark q d h _ _ _ pr => ∀ (rel : C → T → Prop) ε, 0 ≤ ε →
  (∀ c, Textbook.pr (unif Y) (fun y => rel c (mark c y)) ≤ ε) → let p := pr fun E _ => ∃ e ∈ E, ∃ c, e.2 = some c ∧ rel c e.1
  p ≤ 8 * (q + h) ^ 2 * ε ∧ p ≤ (Real.pi * √(d * q) + 2 * √2 * h) ^ 2 * ε
/-- Binding, where the search for a listed mark starts at the first extraction (compare their Proposition 4.5).
At q₁ = h₁ = 0 the value is 8 (q + h)³ γ'. -/
def BindingAfter : Prop := EachRun fun mark q _ h l q₁ h₁ pr => ∀ γ γ', Rare mark γ → Apart mark γ' →
  pr (Missed mark) ≤ 8 * ((q + h) * √((q + h) * γ') + (q₁ + h₁) * √(l * γ)) ^ 2
/-- Binding with depth. At q = 2^128, d = 2^64, marks of 384 bits and h, l up to 2^80 the value is below 2^-59.
We do not claim that it is tight in the width q/d. -/
def BindingDeep : Prop := EachRun fun mark q d h l _ _ pr => ∀ γ γ', Rare mark γ → Apart mark γ' →
  pr (Missed mark) ≤ (Real.pi * √(2 * d * q) + 2 * √2 * h) ^ 2 * ((q + h) * γ' + l * γ)

/-! ## From the lists to a game -/
/-- Each result of the tree meets P. -/
def Ends (P : α → Prop) : Tree S Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Ends P (k b)
  | .ask _ k => ∀ r, Ends P (k r)
  | .act _ _ k => ∀ i, Ends P (k i)
  | .layer _ _ k => Ends P k
/-- The lists change nothing. A bad result that implies an event V on the lists has at most the chance of V. An event of
the true game happens in the simulated game with no miss, up to the values of Gentle and Binding. -/
def Joint : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ (host : (x : Q) → σ → PMF (R x × σ)) s,
  let G := simulated mark (logged t [] []) ψ
  Prod.fst <$> G = simulated mark t ψ ∧
  (∀ (bad : α → Prop) (V : List (T × Option C) → List (C × Y) → Prop), Ends (fun r => bad r.1 → V r.2.1 r.2.2) (logged t [] []) →
    chance host s (fun r => bad r.1) (simulated mark t ψ) ≤ chance host s (fun r => V r.1.2.1 r.1.2.2) G) ∧
  ∀ o (j q d h l : ℕ) (γ γ' : ℝ) (E : α × σ → Prop), mass ψ = 1 → Fits o j q d h l t → Rare mark γ → Apart mark γ' → Still o host →
    Blind t → let p := chance host s E (real t ψ); let x := 8 * (q + h) * √(l * γ); let e := 8 * (q + h) ^ 2 * ((q + h) * γ' + l * γ)
    let p' := chance host s (fun r => E (r.1.1, r.2) ∧ ¬ Missed mark r.1.2.1 r.1.2.2) G
    p ≤ p' + e + x ∧ √p ≤ √(p' + e) + x

/-! ## The simulator -/
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
/-- The player with the usual list of queries in place of the database. -/
def listed (mark : C → Y → T) : Player S C T Y R α → DB C Y → Tree S Q R α
  | .ret a, _ => .ret a
  | .draw p k, D => .draw p fun b => listed mark (k b) D
  | .ask (.other x) k, D => .ask x fun r => listed mark (k r) D
  | .ask (.hash c) k, D => .draw ((D c).elim (unif Y) .pure) fun y => listed mark (k y) (update D c (some y))
  | .ask (.extract t) k, D => listed mark (k (first mark t D)) D
  | .act m op k, D => .act m op fun i => listed mark (k i) D
  | .layer l f k, D => .layer l (fun x => rest (f x)) (listed mark k D)
/-- With no query in superposition the simulator is the list, and extraction disturbs nothing. -/
def Listed : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ o (j q d : ℕ) (host : (x : Q) → σ → PMF (R x × σ)) s, mass ψ = 1 →
  t.Caps (fun _ => false) (fun f => ∃ g, Law.Plain o g j ∧ f = lift g) q d 0 → Still o host →
  lawWith host (simulated mark t ψ) s = lawWith host ((listed mark t fun _ => none).shadow ψ) s ∧
  (Blind t → lawWith host (simulated mark t ψ) s = lawWith host (real t ψ) s)
/-- The cells that the slots of a layer query on the inputs x. -/
def queried (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) (x : Fin S.K → S.X) : Finset C :=
  Finset.univ.filter fun c => ∃ i ∈ l, ∃ k, f (x i) = .ask (.hash c) k
/-- At each step of the run each database has at most n entries, whatever the other oracles add. -/
def Thin (n : ℕ) : Tree (regs S C Y) Q R α → ((regs S C Y).Basis → ℂ) → Prop
  | .ret _, φ => Within n φ
  | .draw p k, φ => ∀ b ∈ p.support, Thin n (k b) φ
  | .ask _ k, φ => Within n φ ∧ ∀ r, Thin n (k r) φ
  | .act _ op k, φ => Within n φ ∧ ∀ i, Thin n (k i) (op i *ᵥ φ)
  | .layer l _ k, φ => Within n φ ∧ ∀ v, Thin n k (shift l v φ)
/-- A query applies swap at the queried cells alone, and a run holds at most q + h entries. So a list of q + h entries
carries the simulation. Don and others state the time O(q l Time[mark] + q²) for it. No program on lists is written here. -/
def Local : Prop := ∀ (C T Q Y α : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y],
  (∀ L l (f : S.X → Code C T Y R S.V) x (φ : (regs S C Y).Basis → ℂ), (∀ z, φ z ≠ 0 → z.1 = x) →
    query L l f *ᵥ φ = query (L ∪ (queried l f x)ᶜ) l f *ᵥ φ) ∧
  (∀ L (c : C) (v : Y ⊕ Y), look (S := S) L c v = look (L ∪ {c}ᶜ) c v) ∧
  ∀ (mark : C → Y → T) (t : Player S C T Y R α) ψ ok q d h, t.Caps (· matches .hash _) ok q d h →
    Thin (q + h) (compress mark t ∅) (empty ψ)
/-- If each slot makes one query, with the code enc on the other oracles, then each slot of the simulated player makes one
query or adds a known value. Pads of Quantum.Lift then gives an adversary of the usual model with the same counts. -/
def Single : Prop := ∀ (C T Q Y α : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) o (enc : (x : Q) → R x → S.V) (c : Q → Bool) q d n L,
  t.Caps (fun | .other x => c x | _ => false)
    (fun f => (∃ c, ∃ e : Y → S.V, f = .ask (.hash c) fun y => .ret (e y)) ∨ ∃ g, Known o enc g ∧ f = lift g) q d n →
  Tree.Caps (S := regs S C Y) c (Known o enc) (compress mark t L) q d n
end Quantum.Extract
