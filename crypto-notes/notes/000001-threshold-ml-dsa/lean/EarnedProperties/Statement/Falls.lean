import RimeEarned.Statement.NoCheck
/-! # Adaptive corruption for one signer set: the game, the guess and Theorem A1

All T parties start honest, and each runs the party of RimeEarned/Statement/Game on a piece and a key of its own. -/
noncomputable section
namespace EarnedProperties.Fixed
open Classical Finset Function Common RimeCapped Row RimeEarned
variable {ρ : Row} (pr : Price) (D : Draws ρ) {α : Type}

/-! ## The game -/
/-- The calls of one party: H, the hash with labels, and F under its own key. -/
abbrev Call (ρ : Row) := Bytes ⊕ Cell ρ ⊕ Dig
/-- Code on H, the hash with labels, and F under the key of each party. -/
abbrev Code := Prog (Bytes ⊕ Cell ρ ⊕ Fin ρ.T × Dig) (Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig))
def asParty (l : Fin ρ.T) : (c : Call ρ) → Code D (Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig) c)
  | .inl y => call (Sum.inl y)
  | .inr (.inl c) => call (R := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)) (.inr (.inl c))
  | .inr (.inr x) => call (R := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)) (.inr (.inr (l, x)))
/-- All that one party holds: its states, counts, approvals and flags, its credits, and each call that it ever made. The calls hold its fresh bytes. -/
structure Seat (ρ : Row) where (state : RimeCapped.State ρ) (purse : Purse ρ.K Bytes) (calls : List (Call ρ))
structure State (ρ : Row) where (key : Option (Vec 6 Fq)) (gid : Option Dig) (seats : Fin ρ.T → Seat ρ) (fallen : Finset (Fin ρ.T))
/-- A request to the party l, the deal and the name of the group, a fall, and a use of F under the key of a fallen party. -/
inductive Move (ρ : Row)
  | ask (l : Fin ρ.T) (m : Request ρ Bytes) | deal (extra : Vec 6 Fq) | name (gid : Dig) | corrupt (l : Fin ρ.T) | own (l : Fin ρ.T) (label : Dig)
abbrev Move.Reply : Move ρ → Type
  | ask _ m => m.Reply D | deal _ => Option (Fin ρ.T → Vec 6 Fq) | name _ => Unit | corrupt _ => Pair × Seat ρ | own .. => Option Dig
def Move.isOracle : Move ρ → Bool | ask _ m => m.isOracle | own .. => true | _ => false
abbrev Attacker := (Rho × Mat) × (Fin ρ.T → List ρ.Samples) → Prog (Move ρ) (Move.Reply D) Forgery
/-- Deal and name are moves of the game, and no requests to one party. -/
def barred : (m : Request ρ Bytes) → Option (m.Reply D) | .base _ (.deal _) => some none | .base _ (.name _) => some () | _ => none
variable (a : Rho × Mat) (x : Fin ρ.T → Pair)
def images (l : Fin ρ.T) : Vec 6 Fq := image a.2 (whole (x l))
/-- A request runs at its party alone, which writes down its calls. The vector t is the sum of all images and of a vector that the adversary names before the deal
shows them. A fall may come first, so this vector may read fallen pieces. -/
def answer : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)
  | .ask l m, s => (barred D m).elim
    ((fun r => (r.1.1, { s with seats := update s.seats l ⟨r.1.2.1, r.1.2.2, r.2⟩ })) <$>
      (party pr D l a (x l) m ({ (s.seats l).state with key := s.key, gid := s.gid }, (s.seats l).purse)).serve
        (fun c k => (·, c :: k) <$> asParty D l c) (s.seats l).calls) fun no => pure (no, s)
  | .deal extra, s => pure (if s.key.isSome then (none, s) else (some (images a x), { s with key := some (∑ l, images a x l + extra) }))
  | .name gid, s => pure ((), if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s)
  | .corrupt l, s => pure ((x l, s.seats l), { s with fallen := insert l s.fallen })
  | .own l label, s => if l ∈ s.fallen then (fun v => (some v, s)) <$> asParty D l (.inr (.inr label)) else pure (none, s)
/-- The parties of C₀ are named corrupt at the start. -/
def start (C₀ : Finset (Fin ρ.T)) : State ρ := ⟨none, none, fun _ => ⟨(RimeEarned.start (U := Bytes)).1, .empty, []⟩, C₀⟩
/-- The parties at which the static win can be read. They did not fall, passed at most Q_a attempts at Open, had at most cp credits copied, and did not approve the
message (or set no flag at the input). -/
def State.clear (s : State ρ) (cp : ℕ) (w : Win) (msg input : Bytes) : Finset (Fin ρ.T) :=
  {l | l ∉ s.fallen ∧ (s.seats l).state.books.att ≤ ρ.Qa ∧ (s.seats l).purse.copies ≤ cp ∧
    if w = .approval then msg ∉ (s.seats l).state.approved else input ∉ (s.seats l).state.flagged}
/-- **The wins.** All but at most e parties are clear. With w = approval this is the approval win of size e, and with w = released and e = T - 1 the released win of
kind 1. If the search of a party for its piece fails, there is no key. -/
def play (cp : ℕ) (w : Win) (C₀ : Finset (Fin ρ.T)) (e : ℕ) (𝒜 : Attacker D) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (every (← each ρ.T fun _ => sample (D.search 64))).elim (pure False) fun y => do
    let (o, s) ← (𝒜 (a, fun l => (y l).2)).serve (answer pr D a fun l => (y l).1) (start C₀)
    s.key.elim (pure False) fun t => forged (fun z => call (Sum.inl z)) (.of a t) o fun _ input => #(s.clear cp w o.1 input)ᶜ ≤ e
def chance (cp : ℕ) (w : Win) (C₀ : Finset (Fin ρ.T)) (e : ℕ) (𝒜 : Attacker D) : ℝ :=
  Pr (aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) (play pr D cp w C₀ e 𝒜))
/-- The adversary makes at most q calls of the hashes and of F, and at most n other moves. -/
def Counted (𝒜 : Attacker D) (q n : ℕ) : Prop := ∀ y, Law.Calls Move.isOracle (𝒜 y) q ∧ Law.Calls (!·.isOracle) (𝒜 y) n

/-- A request for Open to the party i, and a copy of one of its credits. -/
def Move.opens (i : Fin ρ.T) : Move ρ → Bool | ask l m => m.isOpen && l = i | _ => false
def Move.copies (i : Fin ρ.T) : Move ρ → Bool | ask l m => m.isCopy && l = i | _ => false

/-! ## The reduction for one party i -/
variable (i : Fin ρ.T)
/-- Code on the requests of the static game at i and on a table of its own for F. -/
abbrev Above := Prog (Request ρ Bytes ⊕ Fin ρ.T × Dig) (Two (Request.Reply D) fun _ => Dig)
def down (m : Request ρ Bytes) : Above D (m.Reply D) := call (Sum.inl m)
def route : (c : Bytes ⊕ Cell ρ ⊕ Fin ρ.T × Dig) → Above D (Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig) c)
  | .inl y => down D (.base [] (.hash y)) | .inr (.inl c) => down D (.base [] (.ask c)) | .inr (.inr z) => call (Sum.inr z)
/-- Requests to i go down, and all other parties run inside the layer. A fall of i gets a false answer, and then i does not serve. -/
def layer : (m : Move ρ) → State ρ → Above D (m.Reply D × State ρ)
  | .ask l m, s => if l = i then (·, s) <$> (barred D m).elim (down D m) pure else (answer pr D a x (.ask l m) s).via (route D)
  | .deal extra, s => let rest := ∑ l ∈ univ.erase i, images a x l + extra
    (fun t => (t.map (update (images a x) i), { s with key := s.key <|> t.map (· + rest) })) <$> down D (.base [] (.deal rest))
  | .name gid, s => do down D (.base [] (.name gid)); (answer pr D a x (.name gid) s).via (route D)
  | m, s => (answer pr D a x m s).via (route D)
/-- **The adversary of the static game at i.** It runs the searches of all other parties, and gives up if one fails. -/
def toStatic (C₀ : Finset (Fin ρ.T)) (𝒜 : Attacker D) : RimeEarned.Attacker D Bytes := fun (a, checks) => do
  (every (← each ρ.T fun l => if l = i then pure (some (0, checks)) else sample (D.search 64))).elim (pure ([], ⟨[], 0, fun _ => false⟩)) fun y =>
    aside (fun _ => unif Dig) (Prod.fst <$> (𝒜 (a, fun l => (y l).2)).serve (layer pr D a (fun l => (y l).1) i) (start C₀))

/-! ## The claims -/
/-- The calls of the hashes that the layer makes: those of the adversary, and in each move those of a party. -/
def calls (ρ : Row) (q n : ℕ) : ℕ := q + (ρ.T + 3 * ρ.K + 7) * n
/-- **A party keeps its counts** if it gets at most n requests for Open with K n ≤ Q_a and at most cp copies. Open needs no approval, so any caller can take a party out of the clear
ones by more requests. -/
def Rationed : Prop := ∀ (ρ : Row) pr (D : Draws ρ) a x C₀ (B : Prog (Move ρ) (Move.Reply D) Forgery) i n cp, Law.Calls (Move.opens i) B n →
  Law.Calls (Move.copies i) B cp → ∀ (σ : Type) oracles (t : σ), ∀ r ∈ (lawWith oracles (B.serve (answer pr D a x) (start C₀)) t).support,
    (r.1.2.seats i).state.books.att ≤ ρ.K * n ∧ (r.1.2.seats i).purse.copies ≤ cp
/-- **The union over parties.** Each win has at least T - e clear parties, and each of them serves. It reads no premise on the row, and says nothing at e ≥ T. -/
def ToStatic : Prop := ∀ (ρ : Row) pr (D : Draws ρ) cp w C₀ e (𝒜 : Attacker D),
  (ρ.T - e : ℕ) * chance pr D cp w C₀ e 𝒜 ≤ ∑ i ∉ C₀, RimeEarned.chance pr D i cp w (toStatic pr D i C₀ 𝒜) ∧
    ∀ q n, Counted D 𝒜 q n → ∀ i, RimeEarned.Counted D (toStatic pr D i C₀ 𝒜) (calls ρ q n) n
/-- **Theorem A1 in kind 1.** If B bounds the static win of each reduction, the factor is (T - f₀)/(T - e) for f₀ parties that are named at the start. At f₀ = 0 it is
that of part (a) at N = T, and at e = T - 1 it is the T of part (b). -/
def Guess : Prop := ∀ (ρ : Row) pr (D : Draws ρ) cp w C₀ e (𝒜 : Attacker D) (B : ℝ), e < ρ.T →
  (∀ i ∉ C₀, RimeEarned.chance pr D i cp w (toStatic pr D i C₀ 𝒜) ≤ B) →
  chance pr D cp w C₀ e 𝒜 ≤ (ρ.T - #C₀ : ℕ) / (ρ.T - e : ℕ) * B ∧ (C₀ = ∅ → chance pr D cp w C₀ e 𝒜 ≤ ρ.T.choose e / (ρ.T - 1).choose e * B)
/-- **The same on the bound of Theorem 1,** with the terms of MLWE and SelfTargetMSIS at each party, and on grid pieces also from continuous errors. -/
def Unforgeable : Prop := ∀ ρ κ, Fit ρ κ → ∀ pr cp, Earned ρ pr cp → ∀ D : Draws ρ, D.Near κ → ∀ w C₀ e (𝒜 : Attacker D) q n, Counted D 𝒜 q n →
  let B (i) := front D i (toCounts pr D (toStatic pr D i C₀ 𝒜))
  let right (key : Core.Caller ρ → ℝ) := ∑ i ∉ C₀, bound κ D w (calls ρ q n) (pr.cap * n) (key (B i)) (World.rom.stmsis65 (toTarget D (B i)))
  (ρ.T - e : ℕ) * chance pr D cp w C₀ e 𝒜 ≤ right (keyTerm D w) ∧
    (¬ ρ.stock → (ρ.T - e : ℕ) * chance pr D cp w C₀ e 𝒜 ≤ right fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B)
/-- **The same on Lemma 2,** for rows with no key check, in the form of RimeEarned.NoCheck. -/
def NoCheck : Prop := ∀ ρ κ, Unchecked ρ → Fit (above ρ ρ.Z) κ → (∀ z, κ.p z = rate ρ 130 z) → ∀ pr cp, Earned ρ pr cp →
  ∀ D : Draws (above ρ (cut ρ 130)), D.Near κ → ∀ w C₀ e (𝒜 : Attacker D) q n, Counted D 𝒜 q n →
  let B (i) := front D i (toCounts pr D (toStatic pr D i C₀ 𝒜)); let Qh := hashes ρ (calls ρ q n) (pr.cap * n)
  let right (key : Core.Caller _ → ℝ) := ∑ i ∉ C₀, (onceTerm Qh (pr.cap * n) + guessTerm ρ Qh (pr.cap * n) +
    coreBound κ ρ w Qh (key (B i)) (World.rom.stmsis65 (toTarget D (B i))) / D.passRate)
  (ρ.T - e : ℕ) * chance pr D cp w C₀ e 𝒜 ≤ right (keyTerm D w) ∧
    (¬ ρ.stock → (ρ.T - e : ℕ) * chance pr D cp w C₀ e 𝒜 ≤ right fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B)
end EarnedProperties.Fixed
