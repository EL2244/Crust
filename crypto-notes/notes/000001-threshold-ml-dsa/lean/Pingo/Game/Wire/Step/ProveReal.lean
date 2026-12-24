import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Step.ProveFold

/-! # Pingo: the proof that the real vault makes, as a function of the radius -/
noncomputable section
namespace Pingo.Game.Prove
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α : Type} {X : Ctx Γ} {i : Party Γ} {w : Ideal Γ}

theorem real_after {β : Type} {c : Code Γ α} {a} (h : X.real i c w = .pure (a, w)) (f : α → Code Γ β) :
    X.real i (c >>= f) w = X.real i (f a) w := by rw [X.real_bind, h, PMF.pure_bind]
theorem real_each {n : ℕ} {f : Fin n → Code Γ α} {a : Fin n → α} (h : ∀ k, X.real i (f k) w = .pure (a k, w)) :
    X.real i (each n f) w = .pure (a, w) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, w)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, X.real_bind, h, PMF.pure_bind, X.real_bind, ih fun k => h k.succ, PMF.pure_bind, X.real_pure]
    exact congrArg (fun v => PMF.pure (v, w)) (Fin.cons_self_tail a)
theorem real_every {ι : Type} [Fintype ι] {f : ι → Code Γ α} {a : ι → α} (h : ∀ k, X.real i (f k) w = .pure (a k, w)) :
    X.real i (every f) w = .pure (a, w) := by
  rw [every, X.real_map, real_each fun k => h _, PMF.pure_map]
  exact congrArg (fun v => PMF.pure (v, w)) (funext fun k => by simp)

/-- The tapes as party `i` reads them. -/
def seen (T : Tapes Γ) (i : Party Γ) : Tapes Γ := fun G c => if ∃ l ∈ some i, l ∈ G then T G c else default
variable (Y : Layout Γ) (j : Place Γ)
theorem real_cells (c : Cell Γ) : X.real i (cells Y c) w = .pure (cellsAt (seen w.tapes i) Y c, w) := real_every fun _ => rfl
theorem real_pieces (x : Masked Γ) : X.real i (pieces Y x) w = .pure (piecesAt (seen w.tapes i) Y x, w) := by
  rw [pieces, X.real_map, real_cells, PMF.pure_map]; rfl
theorem real_masks (n : Name Γ) : X.real i (masksOf Y n (turnOf j n.b) j) w = .pure (masksAt (seen w.tapes i) Y n j, w) :=
  (real_after (real_every fun t => real_pieces Y (.kappa n.pid (turnOf j n.b) n.i t)) _).trans <|
  (real_after (real_every fun e => real_pieces Y (.leaf n.pid n.b n.i e)) _).trans <|
  (real_after (real_every fun e => real_pieces Y (.later n.ct n.k n.i e)) _).trans <|
  real_after (real_every fun l => real_cells Y (.bit n.pid n.b n.k j l)) _
theorem real_folds (n : Name Γ) : X.real i (foldsOf Y n) w = .pure (foldsAt (seen w.tapes i) Y n, w) :=
  real_every fun _ => real_cells ..
theorem seen_cells (T : Tapes Γ) (c : Cell Γ) (U) (h : j ∉ U.1) : cellsAt (seen T (Y.S j)) Y c U = cellsAt T Y c U :=
  if_pos ⟨_, rfl, mem_map_of_mem _ (mem_compl.2 h)⟩
theorem without_congr {R : Type} [Zero R] {p q : Sets Γ.row.T Γ.row.f → R} (h : ∀ U, j ∉ U.1 → p U = q U) :
    without j p = without j q := funext fun U => by
  unfold without; split
  · rfl
  · exact h U ‹_›
theorem seen_masks (T : Tapes Γ) (n : Name Γ) : masks j (masksAt (seen T (Y.S j)) Y n j) = masks j (masksAt T Y n j) := by
  have p : ∀ x, without j (piecesAt (seen T (Y.S j)) Y x) = without j (piecesAt T Y x) := fun x =>
    without_congr j fun U h => by rw [piecesAt, seen_cells Y j T _ U h]; rfl
  simp only [masks, Shared.map, masksAt, p]
  congr 1
  exact funext fun l => congrArg value (without_congr j fun U h => by rw [bitsAt, seen_cells Y j T _ U h]; rfl)

/-- The proof for the entries `val` under the masks `r`. -/
def folded (g : Table Γ) (T : Tapes Γ) (n : Name Γ) (P : Relation.Public) (val : Shared ℤ) (v : Sent) : Folding.Shown F 9 :=
  let h : Dig × (Fin 37 → F) := g (.first ⟨n, P.sent, v.leaf, v.later⟩)
  let μ := foldMask T Y n.ct n.k j; let c := claim (Γ := Γ) P (val.map Int.cast) (μ none) h.2
  (foldOn g (levelAt μ) 9 0 h.1 c.X c.Y).1
/-- The entries at the radius `ϱ`. -/
def entries (T : Tapes Γ) (part : Finset (Party Γ) → Part) (n : Name Γ) (P : Relation.Public) (a : Secret Γ) (ϱ : ℤ) :=
  (⟨(part (Y.team n.b)).kappa, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, (masks j (masksAt T Y n j)).sums⟩ :
    Squares.Secrets).entries Γ.row P
/-- The proof at the radius `ϱ`. -/
def proofOn (g : Table Γ) (T : Tapes Γ) (part : Finset (Party Γ) → Part) (n : Name Γ) (P : Relation.Public) (a : Secret Γ) (ϱ : ℤ) :
    Option Proof :=
  (entries Y j T part n P a ϱ).elim none fun val => let v := val.masked (masks j (masksAt T Y n j))
    if v.Lengths Γ.row then some ⟨a.salt, [], v.leaf, v.later, (folded Y j g T n P val v).v, (folded Y j g T n P val v).x⟩ else none
theorem real_prove (part : Finset (Party Γ) → Part) (n : Name Γ) (e : n.i = Y.S j) (P : Relation.Public) (a : Secret Γ) :
    X.real (Y.S j) (prove part Y j n P a) w = (Γ.draws.radius a.held).bind fun ϱ => .pure (proofOn Y j X.g w.tapes part n P a ϱ, w) := by
  rw [prove, X.real_bind, X.real_sample, PMF.bind_map]
  refine congrArg _ (funext fun ϱ => ?_)
  simp only [comp]
  rw [X.real_bind, real_masks, PMF.pure_bind, seen_masks, proofOn, entries]
  dsimp only
  generalize Squares.Secrets.entries _ _ _ = o
  cases o with
  | none => rfl
  | some val =>
    simp only [Option.elim_some]
    split
    · have m : (fun m => value (without j (foldsAt (seen w.tapes (Y.S j)) Y n m))) = foldMask w.tapes Y n.ct n.k j := funext fun m => by
        rw [foldMask, foldsAt, e]; exact congrArg value (without_congr j (seen_cells Y j _ _))
      have f := fun h A B => fold_fixed X.g (levelAt (foldMask w.tapes Y n.ct n.k j)) 9 0 h A B pure
      simp only [bind_pure, ← levelAt_eq] at f
      refine (real_after (a := X.g (.first _)) rfl _).trans ((real_after (real_folds Y n) _).trans ?_)
      rw [show value (without j (foldsAt (seen w.tapes (Y.S j)) Y n none)) = _ from congrFun m none, m]
      exact real_after ((X.real_onOracles _ _ _).trans ((congrArg (PMF.map _) (f _ _ _)).trans (PMF.pure_map ..))) _
    · rfl
end Pingo.Game.Prove
