import Quantum.Extract.Statement
/-! # Moving extractions and queries in a simulated game

Gentle compares a blind player with the true oracle. The claims here compare two simulated games, for players that read
what they extract. They are the counterpart of the rules 2.a and 2.c in Theorem 4.3 of Don, Fehr, Majenz and
Schaffner. A plan is a short program of extractions, in which a mark may depend on earlier answers, as on a path down a
hash tree. -/
noncomputable section
namespace Quantum.Extract
open Classical Common Function
variable {C T Q Y N B α β : Type} {R : Q → Type} {S : Regs}

/-- After the first call that start marks, the tree has at most q slots and h classical calls that c marks. -/
def After (start c : Q → Bool) : Tree S Q R α → (q h : ℕ) → Prop
  | .ret _, _, _ => True
  | .draw p k, q, h => ∀ b ∈ p.support, After start c (k b) q h
  | .ask x k, q, h => ∀ r, if start x then ∃ d, (k r).Caps c (fun _ => True) q d h else After start c (k r) q h
  | .act _ _ k, q, h => ∀ i, After start c (k i) q h
  | .layer _ _ k, q, h => After start c k q h
/-- The counts of the whole run serve as counts after the first marked call. -/
def Whole : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Regs) (start c : Q → Bool) ok (t : Tree S Q R α) q d h,
  t.Caps c ok q d h → After start c t q h
/-- Gentle with the queries after the first extraction alone. At l = 1 Don and others give 8 (q₂ + 1) sqrt(2 γ), where
q₂ + 1 is our q₁ + h₁ (Corollary 4.7). -/
def GentleAfter : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ o (j q d h l q₁ h₁ : ℕ) (γ : ℝ) (host : (x : Q) → σ → PMF (R x × σ)) s E,
  mass ψ = 1 → Fits o j q d h l t → After (· matches .extract _) (· matches .hash _) t q₁ h₁ → Rare mark γ → Still o host →
  Blind t → Textbook.Close (chance host s E (real t ψ)) (chance host s E (simulated mark t ψ)) (8 * (q₁ + h₁) * √(l * γ)) 0

/-! ## Extractions, early or late -/
/-- note n is the early place of the plan n, which shows nothing. recall n is its late place, which shows its result. -/
inductive Step (C T Q N : Type) | call (x : Call C T Q) | note (n : N) | recall (n : N)
abbrev Step.Reply (Y B : Type) (R : Q → Type) : Step C T Q N → Type | .call x => x.Reply Y R | .note _ => Unit | .recall _ => B
abbrev Schedule (S : Regs) (C T Y N B : Type) (R : Q → Type) := Tree S (Step C T Q N) (Step.Reply Y B R)
abbrev Plan (C T : Type) := Prog T fun _ => Option C
def Plan.code (p : Plan C T B) : Code C T Y R B := p.via fun τ => call (Call.extract τ)
def down [Inhabited B] (f : Prog (Step C T Q N) (Step.Reply Y B R) β) : Code C T Y R β :=
  f.via fun | .call x => call x | .note _ => pure () | .recall _ => pure default
/-- If soon holds, a plan runs at note, and recall reads the kept result. Else, or with no note, it runs at recall. -/
def placed [Inhabited B] (plan : N → Plan C T B) (soon : Bool) : Schedule S C T Y N B R α → (N → Option B) → Player S C T Y R α
  | .ret a, _ => .ret a
  | .draw p k, m => .draw p fun b => placed plan soon (k b) m
  | .ask (.call x) k, m => .ask x fun r => placed plan soon (k r) m
  | .ask (.note n) k, m => if soon then after (plan n).code fun b => placed plan soon (k ()) (update m n (some b))
      else placed plan soon (k ()) m
  | .ask (.recall n) k, m => match m n with
    | some b => placed plan soon (k b) m
    | none => after (plan n).code fun b => placed plan soon (k b) m
  | .act n op k, m => .act n op fun i => placed plan soon (k i) m
  | .layer l f k, m => .layer l (fun x => down (f x)) (placed plan soon k m)
/-- n plans of at most w extractions each move from their late to their early places, across q₁ slots and h₁ classical
queries. A note that is recalled twice runs twice in the late game and counts once. The player may read all that it has
recalled or extracted by call. If it never extracts late, the late game is
the game with the true oracle, so extraction along hash trees is gentle too. -/
def Defers : Prop := ∀ (C T Q Y N B α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  [Inhabited B] (mark : C → Y → T) (plan : N → Plan C T B) (t : Schedule S C T Y N B R α) ψ o (j q d n w q₁ h₁ : ℕ) (γ : ℝ)
  (host : (x : Q) → σ → PMF (R x × σ)) s E, mass ψ = 1 → t.Caps (· matches .note _) (fun f => Slot o j (down f)) q d n →
  After (· matches .note _) (· matches .call (.hash _)) t q₁ h₁ → (∀ i, Law.Plain (fun _ => true) (plan i) w) → Rare mark γ →
  Still o host → let x := 8 * (q₁ + h₁) * √(n * w * γ); let G soon := placed plan soon t fun _ => none
  Textbook.Close (chance host s E (simulated mark (G false) ψ)) (chance host s E (simulated mark (G true) ψ)) x 0 ∧
  ((G false).Caps (· matches .extract _) (Slot o j) q d 0 →
    Textbook.Close (chance host s E (real (G false) ψ)) (chance host s E (simulated mark (G true) ψ)) x 0)

/-! ## Classical queries whose answer is not read -/
/-- inr c is a query at c that shows nothing. -/
abbrev Idling (S : Regs) (C T Y : Type) (R : Q → Type) := Tree S (Call C T Q ⊕ C) (Two (Call.Reply Y R) fun _ => Unit)
def busy (f : Prog (Call C T Q ⊕ C) (Two (Call.Reply Y R) fun _ => Unit) β) : Code C T Y R β :=
  f.via fun | .inl x => call x | .inr _ => pure ()
/-- The player that makes these queries, or leaves them out. -/
def idled (made : Bool) : Idling S C T Y R α → Player S C T Y R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => idled made (k b)
  | .ask (.inl x) k => .ask x fun r => idled made (k r)
  | .ask (.inr c) k => if made then .ask (.hash c) fun _ => idled made (k ()) else idled made (k ())
  | .act n op k => .act n op fun i => idled made (k i)
  | .layer l f k => .layer l (fun x => busy (f x)) (idled made k)
/-- n such queries may be dropped from a game with l extractions, whatever the player does with the extracted points. -/
def Unread : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Idling S C T Y R α) ψ o (j q d n l : ℕ) (γ : ℝ) (host : (x : Q) → σ → PMF (R x × σ)) s E,
  mass ψ = 1 → t.Caps Sum.isRight (fun f => Slot o j (busy f)) q d n →
  t.Caps (· matches .inl (.extract _)) (fun _ => True) q d l → Rare mark γ → Still o host →
  Textbook.Close (chance host s E (simulated mark (idled true t) ψ)) (chance host s E (simulated mark (idled false t) ψ))
    (4 * n * l * √γ) 0
end Quantum.Extract
