import MoulinHelped.Adaptive.Static.Model.Steps
/-! # The course of a run, read from its transcript

The patch at a fall reads the opened relations, the challenges and the sums of the check from the replies of the coordinator. A
challenge is read by fit, which tests a public list. In a packed batch the patch also computes how far the covered openings move. The
written move leaves all plain values in place, so this is 0, but the patch as written still searches for each cover: among 2^20.3
openings at 32 attempts in 2 slots, about 2^46.5 steps for one patch at 128 parties. -/
open Moulin MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check (Sums)
variable {G : Setup} {β : Type}

/-- Follows a program along the replies. n holds the places of the next masks, and seen the relations opened so far. It gives the result,
all opened relations and the replies that are left, or the round at which the replies end. It gives nothing if the program fails. -/
def reach : Program Affine β → (Bool → ℕ) → List OpenedRelation → List (Got G) →
    Option ((β × List OpenedRelation × List (Got G)) ⊕ (List (Relation Affine) × (Bool → ℕ) × List OpenedRelation))
  | .done b, _, seen, γ => some (.inl (b, seen, γ))
  | .fail, _, _, _ => none
  | .step c _, n, seen, [] => some (.inr (c, n, seen))
  | .step c k, n, seen, g :: γ => let y := (List.range c.length).map fun j => (g.1.sum j).1
    reach (k (results c n y)) (assign c n).2 (seen ++ (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip y) γ
/-- The squares that give the random signs, with the values that reply r opens. -/
def squares (P : Plan) (r : Broadcast G) : List OpenedRelation :=
  (List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)
/-- The challenge that the dealers' list opens, if the list fits degree f. -/
def Task.coinOf (t : Task G) (g : Got G) : Option (Kp × Kq) := (fit G.point t.dealers.toFinset t.f g.2).map fun c => wide (c 0)
/-- The sums of a fold, as a reply gives them. -/
def sumsOf (g : Got G) : Sums := fun m => (wide (skip (8 * m, 0) g.1.sum)).1
/-- The outputs of the program, the opened relations, the relations by round (which the patch leaves empty), and the three challenges
and two lists of sums of the check. -/
structure Course where
  (out : Outputs Affine) (seen : List OpenedRelation) (flights : List (List (List (Affine × Affine) × Affine)))
  (r₀ : Kp × Kq) (τ₂ : Sums) (r₁ : Kp) (τ₄ : Sums) (r₂ : Kp)
/-- The first n values of δ, followed by the move of the blind that keeps the sum of the degree test at the challenge r. -/
def blinded (n : ℕ × ℕ) (r : Kp × Kq) (δ : Vals) : Vals := cat n δ (-fitSum n r (cut n δ))
/-- The rounding candidates that are not audited, in order. -/
def lives (t : Task G) (r : Broadcast G) : List ℕ := (List.range t.candidates).filter (· ∉ r.audited)

/-- A session at its commit point: the transcript, the plan, what private parts and draws gave each party, one honest party, and the
result of the steps. -/
structure Scene (G : Setup) where (d : Transcript G) (P : Plan) (own : Party G → Private G × (ℕ → Pair)) (h : Party G) (κ : PrepResult G)
/-- The task, the plan and what each party got. -/
def Scene.crew (X : Scene G) : SessionView G := ⟨X.d.task, X.P, X.own⟩
/-- The values at the point e of the polynomials through the points x of the least honest holders. -/
def Packed.along (t : Task G) (x : Bool → Party G → Vals) : ℕ → Dealt := fun e b n => (through G.point (core t b) (x b) e n).1
/-- The relation that opens under cover n, and the empty relation if none does. It is found by a search through the openings of rounds 3
to 11, which follow from the task and from reply 3. -/
def Packed.Redraw.under (t : Task G) (γ : ℕ → Broadcast G) (n : ℕ) : List (Affine × Affine) × Affine :=
  (((List.range' 3 9).flatMap fun m => (List.range (openedIn t m)).map (m, ·)).find? fun p => coverOf t (γ 3) p.1 p.2 = n).elim ([], 0)
    fun p => (showsAt t (γ 3) p.1)[p.2]?.elim ([], 0) fun x => (x.pairs, x.l)
namespace Scene
variable (X : Scene G)
/-- Party j's points of deal b in a packed batch, on the streams T. -/
abbrev on (T : Table G) (b : Bool) (j : Party G) : Vals := Packed.points X.d.task j (X.crew.holds T j) b
/-- The move of the covers at the point e that keeps each covered opening when the streams T become T'. Cover n moves as the relation
under it does. -/
def veilMove (T T' : Table G) (e : ℕ) : Vals := ofP fun n => onPoints (read (along X.d.task (X.on T') e)) (Redraw.under X.d.task X.d.reply n) -
  onPoints (read (along X.d.task (X.on T) e)) (Redraw.under X.d.task X.d.reply n)
end Scene
end MoulinHelped.Adaptive
