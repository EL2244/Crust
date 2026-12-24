import RobustTables.Proof.Chain.Over.FixedTools

/-! # The game on the functionality, with the run on own points, as one program under one family of random oracles -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Flat
open Common.Prog Batch.Over.Norm
variable (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (ν : Shares → PMF Pair) (P : KeyShown → Chain.Player E R (Bytes × Sig))

/-- The code that answers the adversary. -/
def hallCode (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds) :
    (x : Bytes ⊕ Act E R) → Hall R → Chain.Over R C E.Call (Extra.Call.Ans E) (Two (fun _ => Out) Act.Reply x × Hall R)
  | .inl z, s => (·, s) <$> below (hashed z)
  | .inr x, s => act X N true ports code key υ x s
/-- The game around the batches. -/
def around : Code Y E.Call (Extra.Call.Ans E) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let ws ← sample (wordStreams (R.words C)); let ts ← sample (tallyStreams (R.tallying C))
  let r ← tooled (trueTools ws ts) (.start _, ()) ((P w).serve (hallCode X N code key υ) {})
  (· ∨ r.2.split) <$> (forged key r.2.home.held.desk.book r.1).via hashed
theorem lately_eq : Chain.lately X N code ν P = aside (Inner.law ν) (around X N code P) := by
  rw [Chain.lately, Chain.play, around]
  congr
/-- The whole game as one program. -/
def wholeL : Prog (HZ E ⊕ Inner Y) (Two HV Inner.Val) Prop := do
  let t ← sample (unif (F.Dg → F.Sources × F.Values))
  Prod.fst <$> (Prod.fst <$> (around X N code P).serve (plus (Batch.Over.code X)) (.start, firstSim)).serve (plus (funcCode X)) (firstFunc t)
theorem left_lazy : E.ideal X.profile matching (Chain.lately X N code ν P) = lazy (two lawH (Inner.law ν)) (wholeL X N code P) fun _ => none := by
  show (E.beside (func X.profile matching)).law (Prod.fst <$> (Chain.lately X N code ν P).serve (Batch.Over.code X) (.start, firstSim)) = _
  rw [lately_eq, serve_aside, aside_map, beside_law]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  rw [serve_aside, aside_map, lazy_aside]; rfl
theorem under_hall {σ : Type} (g : Fns Y E) (sd : Side R C σ) (key υ) :
    Common.under (beside (hostL X g) sd) (hallCode X N code key υ) = hostBy g.left (actL X N code g sd key υ) := by
  funext x l
  rcases x with z | x
  · show PMF.map _ (lawWith _ ((·, l.1) <$> below (hashed z)) l.2) = _
    rw [lawWith_map, below, lawWith_first, lawWith_first, hashed, own, lawWith_call]
    exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.pure_map ..))
  · rfl
theorem left_fixed (g : Fns Y E) : fixed (famL g) (wholeL X N code P) True = mean (tallyStreams (R.tallying C)) fun ts =>
    mean (wordStreams (R.words C)) fun ws => worthL X N code g (trueSide ws ts) (firstTools R C) P := by
  have one : fixed (famL g) (wholeL X N code P) True = mean (unif (F.Dg → F.Sources × F.Values)) fun t => mean (ideal Stock.key) fun key =>
      mean (maskedKey key.2) fun w => mean (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ => mean (wordStreams (R.words C)) fun ws =>
      mean (tallyStreams (R.tallying C)) fun ts => chanceL g key (actL X N code g (trueSide ws ts) key υ) t (firstTools R C) (P w) := by
    rw [wholeL, fixed_bind, fixed_sample, ← mean_ind_true, mean_bind]
    refine congrArg _ (funext fun t => ?_)
    rw [fixed_map, mean_map, fixed_served, mean_lawWith_map, mean_lawWith_serve, under_left, around, mean_lawWith_sample_seq]
    refine congrArg _ (funext fun key => ?_)
    rw [mean_lawWith_sample_seq]
    refine congrArg _ (funext fun w => ?_)
    rw [mean_lawWith_sample_seq]
    refine congrArg _ (funext fun υ => ?_)
    rw [mean_lawWith_sample_seq]
    refine congrArg _ (funext fun ws => ?_)
    rw [mean_lawWith_sample_seq]
    refine congrArg _ (funext fun ts => ?_)
    rw [mean_lawWith_seq, mean_tooled, mean_lawWith_serve, under_hall, chanceL, chance]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_lawWith_map, lawWith_fixed (k := hashed) (v := g.left.H) fun z => lawWith_call (hostL X g) (.inr (.inl (.inl (.inl (.inl z))))) _, mean_map]
    exact mean_or ..
  rw [one]
  simp only [mean_comm _ (wordStreams (R.words C))]
  simp only [mean_comm _ (tallyStreams (R.tallying C))]
  refine congrArg _ (funext fun ts => congrArg _ (funext fun ws => ?_))
  exact (mean_comm _ _ _).trans (congrArg _ (funext fun key => (mean_comm _ _ _).trans (congrArg _ (funext fun w => mean_comm _ _ _))))
end Flat

end RobustTables.Chain.Onto
