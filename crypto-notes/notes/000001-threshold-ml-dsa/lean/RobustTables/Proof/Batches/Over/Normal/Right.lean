import RobustTables.Proof.Batches.Over.Normal.Left

/-! # The game on ideal batches as one program under one family of random oracles -/
noncomputable section
namespace RobustTables.Batch.Over.Norm
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open Common.Prog
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α : Type}
  (X : Rules F C C') (N : ℕ) (ν : Shares → PMF Pair)

/-- The code of the translator. -/
def transCode : (x : Bytes ⊕ Turn Y E) → Copy Y E → Relay Y E (Two (fun _ => Out) Turn.Reply x × Copy Y E)
  | .inl z, s => (·, s) <$> lift (call (R := Two (fun _ => Out) (Firm.Move.Reply (X := Y.firm))) (.inl z))
  | .inr x, s => s.move X x
variable (C C') in
/-- The code of the holders. -/
def gameCode (key : Key) : (x : Bytes ⊕ Y.firm.Move) → Y.firm.State → Y.firm.Whole (Two (fun _ => Out) Firm.Move.Reply x × Y.firm.State)
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z)))
  | .inr x, s => Firm.move C C'.1 N key x s
theorem translate_eq (P : Player Y E α) : translate X P = aside Own.law (Prod.fst <$> P.serve (transCode X) (firstR (Y := Y) (E := E)).1) := by
  rw [← aside_map, translate]
  congr 3
theorem played_eq (key : Key) (A : Y.firm.Player α) : played C C'.1 N key A = A.serve (gameCode C C' N key) ({}, {}, {}) := by
  rw [played]
  congr 1
  funext x s; rcases x with x | x <;> rfl
def lawC : (z : Cells Y) → PMF z.Val := two (two (two (fun _ => unif Out) Table.law) After.law) (Ahead.law ν)
variable (P : KeyShown → Player Y E (Bytes × Sig))
/-- The run under a key, with the last test. -/
def runUnder (key : Key) (w : KeyShown) : Prog (Cells Y ⊕ Own Y E) (Two Cells.Val Own.Val) Prop := do
  let r ← (Prod.fst <$> (P w).serve (transCode X) (firstR (Y := Y) (E := E)).1).serve (plus (gameCode C C' N key)) ({}, {}, {})
  lift (lift (lift (lift (forged key r.2.2.1.desk.book r.1))))
/-- The whole game as one program. -/
def gameR : Prog (Cells Y ⊕ Own Y E) (Two Cells.Val Own.Val) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); runUnder X N P key w
theorem right_lazy : Pr (game C C'.1 N ν fun w => translate X (P w)) = (lazy (two (lawC ν) Own.law) (gameR X N P) (fun _ => none) True).toReal := by
  rw [Common.Pr, law_eq_lazy]
  have one (key w) : lazy (fun _ => unif Out) (closed ν (played C C'.1 N key (translate X (P w))) >>= fun r => forged key r.2.2.1.desk.book r.1)
      (fun _ => none) = lazy (two (lawC ν) Own.law) (runUnder X N P key w) fun _ => none := by
    rw [played_eq, translate_eq, serve_aside, closed, aside_bind, lazy_aside, aside_bind, lazy_aside, aside_bind, lazy_aside, aside_bind, lazy_aside]
    rfl
  exact congrArg (fun l : PMF Prop => (l True).toReal)
    (congrArg (PMF.bind (ideal Stock.key)) (funext fun key => congrArg (PMF.bind (maskedKey key.2)) (funext fun w => one key w)))
/-- The functions of the right side, as one family. -/
def famR (g : Fns Y E) : (z : Cells Y ⊕ Own Y E) → Two Cells.Val Own.Val z
  | .inl z => g.right z | .inr (.inl z) => g.hash z | .inr (.inr z) => g.own z
theorem fixed_game (g : Fns Y E) (key : Key) : (fun x w => fixed (famR g) (plus (gameCode C C' N key) x w)) = hostR N g key := by
  funext x w
  rcases x with (z | x) | z | z
  · rfl
  · exact fixed_lift _ _
  · rfl
  · rfl
theorem under_trans (g : Fns Y E) (key : Key) : Common.under (hostR N g key) (transCode X) = host g.right (right X N g key) := by
  funext x r
  rcases x with z | x
  · show PMF.map _ (lawWith _ ((·, r.1) <$> lift (call (R := Two (fun _ => Out) (Firm.Move.Reply (X := Y.firm))) (Sum.inl z))) r.2) = _
    rw [lawWith_map, lawWith_first, lawWith_call]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · rfl
theorem right_fixed (g : Fns Y E) : fixed (famR g) (gameR X N P) True = valueR X N g P := by
  rw [gameR, fixed_bind, fixed_sample, ← mean_ind_true, mean_bind, valueR]
  refine congrArg _ (funext fun key => ?_)
  rw [fixed_bind, fixed_sample, mean_bind]
  refine congrArg _ (funext fun w => ?_)
  rw [runUnder, fixed_bind, mean_bind, fixed_served, fixed_game, mean_lawWith_map, mean_lawWith_serve, under_trans, winBy, win]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_lift, fixed_lift, fixed_lift, fixed_lift, mean_ind_true]; rfl

end RobustTables.Batch.Over.Norm
