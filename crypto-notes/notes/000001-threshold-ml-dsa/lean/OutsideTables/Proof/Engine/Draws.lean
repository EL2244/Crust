import OutsideTables.Statement.Engine.Joined
import MoulinCores.Proof.Cells

/-! # The two games for each way to draw the noise and each value that is shown first -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Shares Shift KeyShown maskedKey exactNoise)
/-- The value that is shown first, and the noise from the deviations, the shares and the move of the centres. -/
class Draws where
  W : Type
  shown : Key → PMF W
  noise : ℝ × ℝ → Shares → Shift → PMF Pair
variable [Draws]
/-- The noise of a maker. -/
def noiseBy {p : Profile} {R : Rings p} (m : Mine R) (ν : Named R) (a : p.Helper) (n : Name) : PMF Pair :=
  Draws.noise p.dev (m.shares (ν.slot n) n a) (ν.move n a)
section Left
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder)
variable (cap : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
def turnBy (key : Key) (υ : F.Dg → F.Rounds) : (x : F.Turn C C' Z) → F.Home → Frame.Code F Q A (x.Reply β B × F.Home)
  | .hand a n ν, s => (s.runs a n).elim (pure (none, s)) fun r => if (a, n) ∈ s.done then pure (none, s) else do
      (← port (E.result a n)).elim (pure (none, s)) fun out => do
        let b := F.number r.1; let x := r.2.toOrder; let ν := s.desk.naming b (parts ν)
        let W : Desk F.R := { s.desk with
          book := (List.range x.attempts).foldl (fun B i => counted cap B (nameOf b i)) s.desk.book, named := update s.desk.named b (some ν) }
        if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
          let k := (truth key {} (← look .locks) 0).fill C'.1 0 (fun l => { toKeyPart := W.key l }) a
          let m := { learn fun s o => ((out.held s o).map (·.point)).getD 0 with toKeyPart := k.toKeyPart }
          (fun u => (some u, { s with desk := { W with handed := insert (a, b) W.handed }, done := insert (a, n) s.done })) <$>
            hand C Cs m ν key.1.2 a (noiseBy m ν a) b x
        else pure (none, { s with desk := W })
  | x, s => turn Cs cap E key υ x s
def playBy (P : Draws.W → F.Player C C' Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key); let υ ← sample (unif (F.Dg → F.Rounds))
  let ((msg, σ), s) ← (P w).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnBy Cs cap E key υ x s) {}
  pure (s.clash ∨ (← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
def onRunsBy (X : F.Rules C C') (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : ℝ := (func X.profile matching).Pr (playBy Cs cap (F.runPorts C C') P)
end Left
section Right
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
def moveBy (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .hand a b ν, (W, V) => (W.book.orders b).elim (pure (none, W, V)) fun x => if W.Ready C a b x then do
      let ν := W.naming b ν
      let (W, _) ← (List.range x.attempts).foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
        let m ← points C' key V ν b a
        (fun u => (some u, { W with handed := insert (a, b) W.handed }, V)) <$> hand C Cs m ν W.matrix a (noiseBy m ν a) b x
      else pure (none, W, V)
    else pure (none, W, V)
  | x, s => move C C' Cs cap key x s
def gameBy (P' : Draws.W → Wire.Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (Draws.shown key)
  let ((msg, σ), W, _) ← aside Table.law ((P' w).serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveBy C C' Cs cap key x s) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
end Right
end OutsideTables.Run

namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Shares Shift KeyShown maskedKey exactNoise)
/-- Exact noise, and nothing shown. -/
@[reducible] def exactDraws : Draws := { W := Unit, shown _ := .pure (), noise := exactNoise 17 }
/-- A sampler, and the masked values. -/
@[reducible] def drawsBy (ν : Shares → PMF Pair) : Draws := { W := KeyShown, shown key := maskedKey key.2, noise _ a _ := ν a }
theorem noise_exact {p : Profile} {R : Rings p} (m : Mine R) (ν : Named R) (a : p.Helper) : @noiseBy exactDraws p R m ν a = (m.noise ν · a) := by
  funext n
  unfold noiseBy Mine.noise Mine.shares
  refine congrArg₂ indep₂ (funext fun i => ?_) (funext fun i => ?_) <;> dsimp only <;> split <;> simp only [Option.elim_some, Option.elim_none, Nat.cast_ofNat]
section
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder)
variable (cap : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
theorem same_aside {Y α : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {x y : Prog (Q ⊕ Y) (Two A U) α} (e : x.Same y) :
    (aside ν x).Same (aside ν y) := (e.serve _ _).map _
theorem turn_exact (key υ) : @turnBy exactDraws p F C C' Cs cap Q Z β A B E key υ = turn Cs cap E key υ := by
  funext x s
  cases x
  case hand => simp only [turnBy, turn, noise_exact]
  all_goals rfl
theorem turn_with (ν key υ) : @turnBy (drawsBy ν) p F C C' Cs cap Q Z β A B E key υ = turnWith ν Cs cap E key υ := by
  funext x s; cases x <;> rfl
theorem play_exact (P : F.Player C C' Z β B (Bytes × Sig)) : (@playBy exactDraws p F C C' Cs cap Q Z β A B E fun _ => P).Same (play Cs cap E P) := by
  refine same_aside _ (same_aside _ (Prog.Same.right _ fun key => (Prog.Same.sample_pure _ _).trans (.of_eq ?_)))
  simp only [turn_exact]
  congr! 8
theorem play_with (ν) (P : KeyShown → F.Player C C' Z β B (Bytes × Sig)) : @playBy (drawsBy ν) p F C C' Cs cap Q Z β A B E P = playShown ν Cs cap E P := by
  simp only [playBy, playShown, turn_with]
  congr! 8
end
section
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
theorem move_exact (key) : @moveBy exactDraws p R C C' Cs cap key = Wire.move C C' Cs cap key := by
  funext x s; obtain ⟨W, V⟩ := s
  cases x
  case hand => simp only [moveBy, move, noise_exact]
  all_goals rfl
theorem move_with (ν key) : @moveBy (drawsBy ν) p R C C' Cs cap key = moveWith ν C C' Cs cap key := by
  funext x s; obtain ⟨W, V⟩ := s; cases x <;> rfl
theorem game_exact (A : Wire.Player R (Bytes × Sig)) : (@gameBy exactDraws p R C C' Cs cap fun _ => A).Same (Wire.game C C' Cs cap A) := by
  refine Prog.Same.right _ fun key => (Prog.Same.sample_pure _ _).trans (.of_eq ?_)
  simp only [move_exact, Wire.run]
  congr! 8
theorem game_with (ν) (A : KeyShown → Wire.Player R (Bytes × Sig)) : @gameBy (drawsBy ν) p R C C' Cs cap A = Wire.gameShown ν C C' Cs cap A := by
  simp only [gameBy, Wire.gameShown, move_with]
  congr! 8
end
end OutsideTables.Run
