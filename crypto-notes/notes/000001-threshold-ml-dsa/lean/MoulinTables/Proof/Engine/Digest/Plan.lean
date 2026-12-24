import MoulinTables.Statement.Engine.Forest
import MoulinTables.Proof.Engine.Layer.Tools

/-! # Streams on digests against streams on forests: the general step and its parts -/
noncomputable section
namespace MoulinTables
open Finset Function Classical Common
open scoped ENNReal

/-- All trees of a forest, those below among them. -/
def Forest.trees {Tag : Type} : Forest Tag → List (Tag × Forest Tag) | .nil => [] | .cons t b r => (t, b) :: (b.trees ++ r.trees)

namespace Digest
open Forest
/-- Oracles `A`, tags and digests, uses of streams, and for each use the labels `Z` of honest calls with their forests and their places among the oracles. -/
structure Scheme where
  (A : Type) (V : A → Type) (ν : (z : A) → PMF (V z))
  (Tag U D : Type) [d : Fintype D] [d' : Nonempty D]
  (Val : U → Type) (μ : (u : U) → PMF (Val u))
  (Z : U → Type) (wood : (u : U) → Z u → Forest Tag) (Good : (u : U) → Z u → Prop)
  (place : (u : U) → Z u → A) (read : ∀ u z, V (place u z) → Val u)
attribute [instance] Scheme.d Scheme.d'
namespace Scheme
variable (B : Scheme)
structure Ok : Prop where
  (small : ∀ z, Countable (B.V z)) (small' : ∀ u, Countable (B.Val u))
  one : ∀ u z z', B.Good u z → B.Good u z' → B.wood u z = B.wood u z' → z = z'
  apart : Injective fun y : Σ u, B.Z u => B.place y.1 y.2
  law : ∀ u z, (B.ν (B.place u z)).map (B.read u z) = B.μ u
/-- Calls for a digest and for a stream. -/
abbrev Raw := (B.Tag ⊕ B.U) × List B.D
@[reducible] def Raw.Ans : B.Raw → Type | (.inl _, _) => B.D | (.inr u, _) => B.Val u
def Raw.law : (z : B.Raw) → PMF (Raw.Ans B z) | (.inl _, _) => unif B.D | (.inr u, _) => B.μ u
/-- What honest code asks: the stream under a label, or a test of a digest against a tree. -/
abbrev Want := (Σ u, B.Z u) ⊕ B.Tag × Forest B.Tag × B.D
abbrev Want.Ans : B.Want → Type := Two (fun y => B.Val y.1) fun _ => Prop
abbrev Call := (B.A ⊕ B.Raw) ⊕ B.Want
abbrev Below : B.A ⊕ B.Raw → Type := Two B.V (Raw.Ans B)
abbrev Ans : B.Call → Type := Two B.Below (Want.Ans B)
abbrev Code := Prog B.Call B.Ans
abbrev Low := Prog (B.A ⊕ B.Raw) B.Below
def laws : (z : B.A ⊕ B.Raw) → PMF (B.Below z) := Layer.both B.ν (Raw.law B)
def raw (z : B.Raw) : B.Low (Raw.Ans B z) := call (R := B.Below) (.inr z)
/-- The answers from digests. -/
def real : (c : B.Call) → B.Low (B.Ans c)
  | .inl c => call (R := B.Below) c
  | .inr (.inl y) => do B.raw (.inr y.1, ← (B.wood y.1 y.2).digests fun t ds => B.raw (.inl t, ds))
  | .inr (.inr (t, b, d)) => (· = [d]) <$> (one t b).digests fun t ds => B.raw (.inl t, ds)
/-- The label that a forest reads back as. -/
def label (u : B.U) (f : Option (Forest B.Tag)) : Option (B.Z u) := if h : ∃ z, B.Good u z ∧ f = some (B.wood u z) then some h.choose else none
/-- The answers from the places of labels. -/
def ideal : (c : B.Call) → Seen B.Tag B.D → B.Low (B.Ans c × Seen B.Tag B.D)
  | .inl (.inl z), k => (·, k) <$> call (R := B.Below) (.inl z)
  | .inl (.inr (.inl t, ds)), k => (fun d : B.D => (d, k.note t ds d)) <$> B.raw (.inl t, ds)
  | .inl (.inr (.inr u, ds)), k => (·, k) <$> (B.label u (k.read ds)).elim (B.raw (.inr u, ds)) fun z => B.read u z <$> call (R := B.Below) (.inl (B.place u z))
  | .inr (.inl y), k => (fun v => (B.read y.1 y.2 v, k)) <$> call (R := B.Below) (.inl (B.place y.1 y.2))
  | .inr (.inr (t, b, d)), k => pure (k d = some (t, b), k)
/-- Calls at the place of a label, and honest calls outside the class. -/
def stray : B.Call → Bool
  | .inl (.inl a) => decide (∃ u z, a = B.place u z) | .inr (.inl y) => decide (¬ B.Good y.1 y.2) | _ => false
/-- The trees and digests that a call may bring. -/
def weight : B.Call → ℕ
  | .inl (.inl _) => 0 | .inl (.inr _) => 1 | .inr (.inl y) => (B.wood y.1 y.2).trees.length | .inr (.inr (t, b, _)) => (one t b).trees.length + 1
end Scheme
/-- **Streams on digests serve as streams on labels.** -/
def Hashed : Prop := ∀ B : Scheme, B.Ok → ∀ (P : B.Code Prop) (n : ℕ), P.Calls B.stray 0 → P.Spent B.weight n →
  lazy B.laws (P.via B.real) (fun _ => none) True ≤
    lazy B.laws (Prod.fst <$> P.serve B.ideal fun _ => none) (fun _ => none) True + .ofReal ((n : ℝ) ^ 2 / Fintype.card B.D)

/-! ## The parts: both hosts on one family with a cell for each tree -/
namespace Scheme
variable (B : Scheme)
abbrev Tree := B.Tag × Forest B.Tag
abbrev Wide := (B.A ⊕ B.Raw) ⊕ B.Tree
abbrev Wide.Ans : B.Wide → Type := Two B.Below fun _ => B.D
abbrev Mid := Prog B.Wide (Wide.Ans B)
def wide : (z : B.Wide) → PMF (Wide.Ans B z) := Layer.both B.laws fun _ => unif B.D
def low (z : B.A ⊕ B.Raw) : B.Mid (B.Below z) := call (R := Wide.Ans B) (.inl z)
def tree (τ : B.Tree) : B.Mid B.D := call (R := Wide.Ans B) (.inr τ)
/-- The digests that were given, and the trees whose cells were read. -/
abbrev Memo := (B.Tag × List B.D → Option B.D) × Set B.Tree
variable {B}
/-- A digest: the old one, or else from the cell of the tree `(t, b)` if this is new, or else from the cell of the call. -/
def take (t : B.Tag) (ds : List B.D) (pick : Option (Forest B.Tag)) (m : B.Memo) : B.Mid (B.D × B.Memo) :=
  (m.1 (t, ds)).elim ((pick.filter fun b => decide ((t, b) ∉ m.2)).elim
      ((fun d : B.D => (d, update m.1 (t, ds) (some d), m.2)) <$> B.low (.inr (.inl t, ds)))
      fun b => (fun d => (d, update m.1 (t, ds) (some d), insert (t, b) m.2)) <$> B.tree (t, b))
    fun d => pure (d, m)
/-- The digests of a forest. -/
def grow : Forest B.Tag → B.Memo → B.Mid (List B.D × B.Memo)
  | .nil, m => pure ([], m)
  | .cons t b r, m => do
    let (ds, m) ← grow b m; let (d, m) ← take t ds (some b) m
    (fun x => (d :: x.1, x.2)) <$> grow r m
variable (B) in
/-- The streams that were given, and the labels whose places were read. -/
abbrev Kept := ((y : B.U × List B.D) → Option (B.Val y.1)) × Set (Σ u, B.Z u)
/-- A stream, in the same way. -/
def fetch (u : B.U) (ds : List B.D) (pick : Option (B.Z u)) (m : B.Kept) : B.Mid (B.Val u × B.Kept) :=
  (m.1 (u, ds)).elim ((pick.filter fun z => decide (⟨u, z⟩ ∉ m.2)).elim
      ((fun v : B.Val u => (v, update m.1 (u, ds) (some v), m.2)) <$> B.low (.inr (.inr u, ds)))
      fun z => (fun w => (B.read u z w, update m.1 (u, ds) (some (B.read u z w)), insert ⟨u, z⟩ m.2)) <$> B.low (.inl (B.place u z)))
    fun v => pure (v, m)
variable (B)
/-- The real host, on new cells. -/
def real' : (c : B.Call) → B.Memo × Seen B.Tag B.D × B.Kept → B.Mid (B.Ans c × B.Memo × Seen B.Tag B.D × B.Kept)
  | .inl (.inl z), s => (·, s) <$> B.low (.inl z)
  | .inl (.inr (.inl t, ds)), (m, k, c) => (fun r => (r.1, r.2, k.note t ds r.1, c)) <$> take t ds (k.read ds) m
  | .inl (.inr (.inr u, ds)), (m, k, c) => (fun r => (r.1, m, k, r.2)) <$> fetch u ds (B.label u (k.read ds)) c
  | .inr (.inl y), (m, k, c) => do
    let (ds, m) ← grow (B.wood y.1 y.2) m
    (fun r => (r.1, m, k, r.2)) <$> fetch y.1 ds (some y.2) c
  | .inr (.inr (t, b, d)), (m, k, c) => (fun r => (r.1 = [d], r.2, k, c)) <$> grow (one t b) m
/-- The ideal host with a log of the trees in use and of digests that came in calls before they were seen. -/
structure Log where (memo : B.Memo) (seen : Seen B.Tag B.D) (trees : List B.Tree) (early : List B.D)
variable {B} in
/-- One digest of the list that was not seen, if there is one. -/
def Log.miss (s : B.Log) (ds : List B.D) : List B.D := (ds.find? fun d => decide (s.seen d = none)).toList
def ideal' : (c : B.Call) → B.Log → B.Mid (B.Ans c × B.Log)
  | .inl (.inl z), s => (·, s) <$> B.low (.inl z)
  | .inl (.inr (.inl t, ds)), s => (fun r => (r.1, ⟨r.2, s.seen.note t ds r.1, ((s.seen.read ds).map (t, ·)).toList ++ s.trees, s.miss ds ++ s.early⟩)) <$>
      take t ds (s.seen.read ds) s.memo
  | .inl (.inr (.inr u, ds)), s => (·, { s with early := s.miss ds ++ s.early }) <$>
      (B.label u (s.seen.read ds)).elim (B.low (.inr (.inr u, ds))) fun z => B.read u z <$> B.low (.inl (B.place u z))
  | .inr (.inl y), s => (fun v => (B.read y.1 y.2 v, { s with trees := (B.wood y.1 y.2).trees ++ s.trees })) <$> B.low (.inl (B.place y.1 y.2))
  | .inr (.inr (t, b, d)), s => pure (s.seen d = some (t, b), { s with trees := (one t b).trees ++ s.trees, early := s.miss [d] ++ s.early })
variable {B}
/-- Two trees of the log have one digest, or a tree has an early digest. -/
def Log.clash (s : B.Log) : B.Mid Prop :=
  (fun l : List (B.Tree × B.D) => (∃ x ∈ l, ∃ y ∈ l, x.1 ≠ y.1 ∧ x.2 = y.2) ∨ ∃ d ∈ s.early, ∃ x ∈ l, x.2 = d) <$> s.trees.mapM fun τ => (τ, ·) <$> B.tree τ
def realRun (P : B.Code Prop) : B.Mid Prop := Prod.fst <$> P.serve B.real' ((fun _ => none, ∅), fun _ => none, (fun _ => none, ∅))
def idealRun (P : B.Code Prop) : B.Mid (Prop × B.Log) := P.serve B.ideal' ⟨(fun _ => none, ∅), fun _ => none, [], []⟩
end Scheme
open Scheme
def RealForm : Prop := ∀ B : Scheme, B.Ok → ∀ P : B.Code Prop, P.Calls B.stray 0 →
  lazy B.laws (P.via B.real) (fun _ => none) True ≤ lazy B.wide (realRun P) (fun _ => none) True
def IdealForm : Prop := ∀ (B : Scheme) (P : B.Code Prop),
  lazy B.wide (Prod.fst <$> idealRun P) (fun _ => none) True ≤ lazy B.laws (Prod.fst <$> P.serve B.ideal fun _ => none) (fun _ => none) True
def Agree : Prop := ∀ B : Scheme, B.Ok → ∀ P : B.Code Prop, P.Calls B.stray 0 → ∀ g : (z : B.Wide) → Wide.Ans B z,
  fixed g (realRun P) True ≤ fixed g (Prod.fst <$> idealRun P) True + fixed g (idealRun P >>= fun r => r.2.clash) True
def Rare : Prop := ∀ (B : Scheme) (P : B.Code Prop) (n : ℕ), P.Spent B.weight n →
  lazy B.wide (idealRun P >>= fun r => r.2.clash) (fun _ => none) True ≤ .ofReal ((n : ℝ) ^ 2 / Fintype.card B.D)

theorem hashed_of (a : RealForm) (b : IdealForm) (c : Agree) (e : Rare) : Hashed := fun B ok P n s w => by
  haveI : ∀ z, Countable (Wide.Ans B z) := by
    rintro ((z | ⟨t | u, ds⟩) | τ)
    exacts [ok.small z, inferInstanceAs (Countable B.D), ok.small' u, inferInstanceAs (Countable B.D)]
  have z (g : (z : B.Wide) → Wide.Ans B z) : fixed g (pure False : B.Mid Prop) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy B.wide (pure False : B.Mid Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := KeyOnly.Whole.lift B.wide (realRun P) (Prod.fst <$> idealRun P) (idealRun P >>= fun r => r.2.clash) (pure False) 1 0 fun g => by
    simpa [z] using c B ok P s g
  rw [z', add_zero, add_zero, one_mul] at this
  exact (a B ok P s).trans (this.trans (add_le_add (b B P) (e B P n w)))

end Digest
end MoulinTables
