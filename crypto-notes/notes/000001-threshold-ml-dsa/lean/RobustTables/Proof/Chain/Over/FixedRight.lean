import RobustTables.Proof.Chain.Over.FixedTools

/-! # The game on ideal batches, with the run on messages, as one program under one family of random oracles -/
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
variable (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (ν : Shares → PMF Pair) {α : Type}

variable (Y E) in
abbrev Notes := Copy Y E × (p.Party → Name → Finset Name)
/-- The code of the translator. -/
def relayCode : (x : Bytes ⊕ Act E R) → Notes Y E → Chain.Relay E R (Two (fun _ => Out) Act.Reply x × Notes Y E)
  | .inl z, s => (·, s) <$> Chain.relay (.inl z)
  | .inr x, s => Chain.move X code x s
def firstNotes : Notes Y E := ((firstR (Y := Y) (E := E)).1, fun _ _ => ∅)
theorem translate_eq (P : Chain.Player E R α) : Chain.translate X code P = aside Own.law (Prod.fst <$> P.serve (relayCode X code) firstNotes) := by
  rw [← aside_map, Chain.translate]
  congr 3
/-- The run of the game, with the oracles of the translator handed on. -/
def shownWith (key : Key) (c : Chain.Relay E R α) : Prog (Cells Y ⊕ Own Y E) (Two Cells.Val Own.Val) (α × Y.firm.State × R.Track × Prop × Cut) := do
  let ws ← sample (wordStreams (R.words C)); let ts ← sample (tallyStreams (R.tallying C))
  Prod.fst <$> (c.serve (plus (shownHost C' N key)) (({}, {}, {}), {}, False, fun _ => none)).serve (plus (base ws ts)) (firstTools R C)
theorem shown_aside (key : Key) (c : Chain.Relay E R α) : shownRan C' N key (aside Own.law c) = aside Own.law (shownWith N key c) := by
  refine congrArg (Prog.draw (wordStreams (R.words C))) (funext fun ws => congrArg (Prog.draw (tallyStreams (R.tallying C))) (funext fun ts => ?_))
  show tooled (trueTools ws ts) (.start _, ()) ((aside Own.law c).serve (shownHost C' N key) _) = aside Own.law (Prod.fst <$> _)
  rw [serve_aside, tooled_aside]
variable (P : KeyShown → Chain.Player E R (Bytes × Sig))
/-- The run under a key, with the last test. -/
def underKey (key : Key) (w : KeyShown) : Prog (Cells Y ⊕ Own Y E) (Two Cells.Val Own.Val) Prop := do
  let r ← shownWith N key (Prod.fst <$> (P w).serve (relayCode X code) firstNotes)
  lift (lift (lift (lift ((· ∨ r.2.2.2.1) <$> forged key r.2.1.2.1.desk.book r.1))))
/-- The whole game as one program. -/
def wholeR : Prog (Cells Y ⊕ Own Y E) (Two Cells.Val Own.Val) Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); underKey X N code P key w
theorem right_lazy : Pr (shownGame C' N ν fun w => Chain.translate X code (P w)) =
    (lazy (two (lawC ν) Own.law) (wholeR X N code P) (fun _ => none) True).toReal := by
  rw [Common.Pr, law_eq_lazy]
  have one (key w) : lazy (fun _ => unif Out) (closed ν (shownRan C' N key (Chain.translate X code (P w))) >>= fun r =>
      (· ∨ r.2.2.2.1) <$> forged key r.2.1.2.1.desk.book r.1) (fun _ => none) = lazy (two (lawC ν) Own.law) (underKey X N code P key w) fun _ => none := by
    rw [translate_eq, shown_aside, closed, aside_bind, lazy_aside, aside_bind, lazy_aside, aside_bind, lazy_aside, aside_bind, lazy_aside]
    rfl
  exact congrArg (fun l : PMF Prop => (l True).toReal)
    (congrArg (PMF.bind (ideal Stock.key)) (funext fun key => congrArg (PMF.bind (maskedKey key.2)) (funext fun w => one key w)))
variable (g : Fns Y E) (key : Key)
theorem under_shown (ws : (R.words C).Table) (ts : (R.tallying C).Table) :
    Common.under (fun x u => fixed (famR g) (plus (base ws ts) x u)) (plus (shownHost C' N key)) = hostS N g (trueSide ws ts) key := by
  funext x s
  rcases x with x | z | z
  · show PMF.map _ (lawWith _ (lift (shownHost C' N key x s.1)) s.2) = PMF.map _ (lawWith (sided g.right (trueSide ws ts)) _ _)
    rw [lawWith_first]
    congr 2
    funext z u
    exact (fixed_lift _ _).trans (base_fixed ws ts g.right z u)
  · show PMF.map _ (lawWith _ ((·, s.1) <$> own (V := Own.Val) (Sum.inl z)) s.2) = _
    rw [lawWith_map, own, lawWith_call]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · show PMF.map _ (lawWith _ ((·, s.1) <$> own (V := Own.Val) (Sum.inr z)) s.2) = _
    rw [lawWith_map, own, lawWith_call]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
/-- The state of the right side, from the states of the translator, the game and the tools. -/
def joined {σ : Type} (s : Notes Y E × (Y.firm.State × R.Track × Prop × Cut) × σ) : HallR E R σ :=
  ((s.1.1, s.2.1.1), ⟨s.1.2, s.2.1.2.1, s.2.1.2.2.1, s.2.2, s.2.1.2.2.2⟩)
theorem under_relay {σ : Type} (sd : Side R C σ) (x s) : (Common.under (hostS N g sd key) (relayCode X code) x s).map (fun r => (r.1, joined r.2)) =
    hostBy g.right (actR X N code g sd key) x (joined s) := by
  rcases x with z | x
  · show (PMF.map _ (lawWith _ ((·, s.1) <$> Chain.relay (.inl z)) s.2)).map _ = _
    rw [lawWith_map, Chain.relay, lawWith_first, lawWith_call]
    show (PMF.map _ (PMF.map _ (PMF.map _ (lawWith _ ((·, s.2.1) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))) s.2.2)))).map _ = _
    rw [lawWith_map, lawWith_first, lawWith_first, lawWith_call]
    simp only [sided, PMF.pure_map]
    rfl
  · exact PMF.map_comp ..
theorem right_fixed : fixed (famR g) (wholeR X N code P) True = mean (tallyStreams (R.tallying C)) fun ts =>
    mean (wordStreams (R.words C)) fun ws => worthR X N code g (trueSide ws ts) (firstTools R C) P := by
  have one : fixed (famR g) (wholeR X N code P) True = mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun w => mean (wordStreams (R.words C)) fun ws =>
      mean (tallyStreams (R.tallying C)) fun ts => chanceR g key (actR X N code g (trueSide ws ts) key) (firstTools R C) (P w) := by
    rw [wholeR, fixed_bind, fixed_sample, ← mean_ind_true, mean_bind]
    refine congrArg _ (funext fun key => ?_)
    rw [fixed_bind, fixed_sample, mean_bind]
    refine congrArg _ (funext fun w => ?_)
    rw [underKey, fixed_bind, mean_bind, shownWith, fixed_bind, fixed_sample, mean_bind]
    refine congrArg _ (funext fun ws => ?_)
    rw [fixed_bind, fixed_sample, mean_bind]
    refine congrArg _ (funext fun ts => ?_)
    have a := lawWith_abs joined (under_relay X N code g key (trueSide ws ts)) (P w) (firstNotes, (({}, {}, {}), {}, False, fun _ => none), firstTools R C)
    rw [fixed_map, mean_map, fixed_served, mean_lawWith_serve, under_shown, mean_lawWith_map, mean_lawWith_serve, chanceR, chance]
    refine Eq.trans ?_ (congrArg (mean · _) a)
    rw [mean_map]
    refine congrArg _ (funext fun r => ?_)
    rw [fixed_lift, fixed_lift, fixed_lift, fixed_lift, fixed_map, mean_map]
    exact mean_or g.right ..
  rw [one]
  simp only [mean_comm _ (wordStreams (R.words C))]
  simp only [mean_comm _ (tallyStreams (R.tallying C))]
  rfl
end Flat

end RobustTables.Chain.Onto
