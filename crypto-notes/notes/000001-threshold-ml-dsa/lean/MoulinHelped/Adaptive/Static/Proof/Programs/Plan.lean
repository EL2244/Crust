-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.Plan`.
import MoulinHelped.Adaptive.Static.Model.Steps
open Common MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {β : Type}

def masksOf (c : List (Relation Affine)) (b : Bool) : ℕ := c.countP (·.mask = some b)
def productsOf (c : List (Relation Affine)) : ℕ := (c.map (·.pairs.length)).sum
def Program.Uses (last : β → Prop) : Program Affine β → (s w cl pr : ℕ) → (m : Bool → ℕ) → Prop
  | .done b, _, _, _, _, _ => last b
  | .fail, _, _, _, _, _ => True
  | .step c k, s, w, cl, pr, m => 0 < s ∧ c.length ≤ w ∧ c.length ≤ cl ∧ productsOf c ≤ pr ∧ (∀ b, masksOf c b ≤ m b) ∧
    ∀ r : List (Moulin.Fp × Affine), r.length = c.length →
      (k r).Uses last (s - 1) w (cl - c.length) (pr - productsOf c) fun b => m b - masksOf c b
def Fitted (x : Relation Affine) (r : Moulin.Fp × Affine) : Prop := x.mask = none → r.2 = r.1 • 1
def maskedOf (c : List (Relation Affine)) (r : List (Moulin.Fp × Affine)) (p : Bool → Prop) : Set Affine :=
  {h | ∃ z ∈ c.zip r, (∃ b, z.1.mask = some b ∧ p b) ∧ h = z.2.2}
def Program.Reads (last : Submodule Moulin.Fp Affine → Submodule Moulin.Fp Affine → β → Prop) :
    Program Affine β → Submodule Moulin.Fp Affine → Submodule Moulin.Fp Affine → Prop
  | .done b, A, B => last A B b
  | .fail, _, _ => True
  | .step c k, A, B => (∀ x ∈ c, x.v ∈ A ∧ ∀ z ∈ x.pairs, z.1 ∈ A ∧ z.2 ∈ A) ∧
    ∀ r : List (Moulin.Fp × Affine), List.Forall₂ Fitted c r →
      (k r).Reads last (A ⊔ .span Moulin.Fp (maskedOf c r fun _ => True)) (B ⊔ .span Moulin.Fp (maskedOf c r (· = true)))
def Relation.truth (v : Dealt) (x : Relation Affine) : Moulin.Fp := onPoints (read v) (x.pairs, x.v)
def MeetsAt (v : Dealt) (x : Relation Affine) (r : Moulin.Fp × Affine) : Prop := Fitted x r ∧ (x.mask ≠ none → read v r.2 = x.truth v)
def joinFlights : List (List Moulin.Fp) → List (List Moulin.Fp) → List (List Moulin.Fp)
  | [], l => l
  | l, [] => l
  | a :: l, b :: l' => (a ++ b) :: joinFlights l l'
def Program.Sem (v : Dealt) : (List (List Moulin.Fp) → Prop → β → Prop) → Program Affine β → Prop
  | last, .done b => last [] True b
  | _, .fail => True
  | last, .step c k => ∀ r : List (Moulin.Fp × Affine), List.Forall₂ (MeetsAt v) c r →
      (k r).Sem v fun ys P b => last (r.map (·.1) :: ys) ((∀ z ∈ c.zip r, z.1.mask = none → z.2.1 = z.1.truth v) ∧ P) b

def belowSub (n : Bool → ℕ) : Submodule Moulin.Fp Affine where
  carrier := {x | Below n x}
  add_mem' := fun {x y} hx hy v v' h => by
    show x v' + y v' = x v + y v
    rw [hx v v' h, hy v v' h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx v v' h => by
    show c • x v' = c • x v
    rw [hx v v' h]
def dataSub (n : Bool → ℕ) : Submodule Moulin.Fp Affine := .span Moulin.Fp ({1} ∪ {x | ∃ b k, k < n b ∧ x = cell b k})
def spareSub (a b : ℕ) : Submodule Moulin.Fp Affine := .span Moulin.Fp {x | ∃ k, a ≤ k ∧ k < b ∧ x = cell true k}
theorem mem_spare {a b k : ℕ} (h : a ≤ k) (h' : k < b) : cell true k ∈ spareSub a b := Submodule.subset_span ⟨k, h, h', rfl⟩
def spareOf (a n : ℕ) (v : Dealt) : ℕ → Moulin.Fp := below n fun i => v true (a + i)
def withSpare (n : ℕ) (g : ℕ → Moulin.Fp) (H : Output → ℕ → Moulin.Fp) : Output → ℕ → Moulin.Fp
  | .macKeys => below n g | .tagTest => after n g | x => H x
def mergeWith (Fr : Bool → ℕ → Prop) (base : Dealt) (x : Fresh) : Dealt := fun b n => if Fr b n then nth (x b) n else base b n

def ShapeMake : Prop := ∀ (r : Row) (y : Vals), let p := keygenProgram r (cell true) (signsOf y)
  p.Uses (fun out => ∀ τ, out.revealed τ = none) 20 (2 ^ 21) (2 ^ 22 - 30984) 13321 (fun b => if b then 4482 else 6151) ∧
  p.Reads (fun _ B out => ∀ x k, out.shared x k ∈ B ⊔ spareSub 10147 13171) (dataSub fun b => if b then 5665 else 30984)
    (dataSub fun b => if b then 5665 else 0)
def ShapeBatch : Prop := ∀ (r : Row) (y : Vals) (K : ℕ) (live : ℕ → ℕ), 4 ≤ K → K ≤ 32 → (∀ i, live i < 2 * K) →
  let p := batchProgram r (cell true) (signsOf y) K live
  p.Uses (fun out => ∀ τ, (out.revealed τ).isSome → τ < K ∧ ∀ g < 2816, ∃ y, ∀ v : Dealt, out.shared (.nonce τ) g v = v true (2816 * live τ + g) + y)
    20 (2 ^ 21) (2 ^ 22 - 62716 * K) (9613 * K) (fun b => if b then 498 * K else 3981 * K) ∧
  p.Reads (fun _ B out => ∀ x k, out.shared x k ∈ B ⊔ spareSub (6130 * K + 2816) (6130 * K + 2816 + (4 + 1284 * K)))
    (dataSub fun b => if b then 5632 * K + 2816 else 62716 * K) (dataSub fun b => if b then 5632 * K + 2816 else 0)
def WithinOf : Prop := ∀ {β : Type} (p : Program Affine β) (top n : Bool → ℕ) (s w cl pr : ℕ) (A B : Submodule Moulin.Fp Affine)
  (last₁ last₂ : β → Prop), (∀ b, n b ≤ top b) → w ≤ 2 ^ 21 → p.Uses last₁ s w cl pr (fun b => top b - n b) →
  p.Reads (fun _ B' b => B' ≤ belowSub (if · then top true else 0) → last₂ b) A B → A ≤ belowSub top →
  B ≤ belowSub (if · then top true else 0) → p.Within top (fun b => last₁ b ∧ last₂ b) n s cl pr

def Solves : Prop := ∀ {G : Setup} {β : Type} (p : Program Affine β) (n : Bool → ℕ) (seen₀ : List OpenedRelation) (γ : List (Broadcast G))
  (b : β) (seen : List OpenedRelation) (γ' : List (Broadcast G)) (s w cl pr : ℕ) (m : Bool → ℕ) (A B : Submodule Moulin.Fp Affine),
  walk p n seen₀ γ = some (b, seen, γ') → p.Uses (fun _ => True) s w cl pr m → p.Reads (fun _ _ _ => True) A B →
  A ≤ belowSub n → ∃ (M : Finset (Bool × ℕ)) (fill : Dealt → Dealt), (∀ z ∈ M, n z.1 ≤ z.2 ∧ z.2 < n z.1 + m z.1) ∧
    (∀ v v', (∀ b k, (b, k) ∉ M → v b k = v' b k) → fill v = fill v') ∧ (∀ v b k, (b, k) ∉ M → fill v b k = v b k) ∧
    (∀ v, Met v seen ↔ (∀ z ∈ M, v z.1 z.2 = fill v z.1 z.2) ∧ Met (fill v) seen) ∧
    ∃ ys : List (List Moulin.Fp), ∀ v (last : List (List Moulin.Fp) → Prop → β → Prop), p.Sem (fill v) last →
      ∃ P, last ys P b ∧ (Met (fill v) seen ↔ Met (fill v) seen₀ ∧ P)
def LawSolved : Prop := ∀ {α : Type} (Fr : Bool → ℕ → Prop) (base : Dealt) (M : Finset (Bool × ℕ)) (fill : Dealt → Dealt)
  (Φ : Dealt → Prop) (F : Dealt → α), (∀ z ∈ M, Fr z.1 z.2 ∧ z.2 < 2 ^ 22) →
  (∀ v v', (∀ b k, (b, k) ∉ M → v b k = v' b k) → fill v = fill v') → (∀ v b k, (b, k) ∉ M → fill v b k = v b k) →
  (∀ v, Φ v ↔ (∀ z ∈ M, v z.1 z.2 = fill v z.1 z.2) ∧ Φ (fill v)) → (∃ x, Φ (mergeWith Fr base x)) →
  (given (unif Fresh) fun x => Φ (mergeWith Fr base x)).map (fun x => F (mergeWith Fr base x)) =
    (given (unif Fresh) fun x => Φ (fill (mergeWith Fr base x))).map fun x => F (fill (mergeWith Fr base x))
def Traced : Prop := ∀ (G : Setup) (t : Task G) (j : Party G) (d : Transcript G) (κ : PrepResult G), d.task = t → t.slots = 0 → t.receivers = ∅ →
  ((Task.plan t).party t j).after d.gots = .done κ →
  ((∀ n < (Task.plan t).signs, ((d.reply 3).sum n).1 ≠ 0 ∧ IsSquare ((d.reply 3).sum n).1) ∧
    #(d.reply 3).audited = t.attempts ∧ (d.reply 3).audited ⊆ range (2 * t.attempts)) ∧
    ∃ out seen γ, (Task.plan t).trace d = some (out, seen, γ) ∧ out.revealed = κ.revealed
def ProgramsMake : Prop := ∀ (G : Setup) (w : World G), G.Ok → w.Seen → ∀ c a κ, w.runs[c]? = some a →
  w.Fine Task.plan c a → a.result = some κ → w.Sound Task.plan a.transcript → (a.transcript.task matches .keygen _) →
  w.redraw Task.plan a κ = w.ideal a κ
def ProgramsBatch : Prop := ∀ (G : Setup) (w : World G), G.Ok → w.Seen → ∀ c a κ, w.runs[c]? = some a →
  w.Fine Task.plan c a → a.result = some κ → w.Sound Task.plan a.transcript → (a.transcript.task matches .batch ..) → a.transcript.task.slots = 0 →
  w.redraw Task.plan a κ = w.ideal a κ
end MoulinHelped.Adaptive
