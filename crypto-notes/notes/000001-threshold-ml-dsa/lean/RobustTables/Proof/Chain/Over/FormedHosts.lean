import RobustTables.Proof.Chain.Over.Plan

/-! # The host of the game with the run, call by call -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {α β σ : Type}
namespace Form
variable {N : ℕ} {g : Fns Y E} {sd : Side R C σ} {key : Key}

theorem sided_below {Q : Type} {A : Q → Type} (o : (x : Q) → A x) (x : Prog Q A α) (u : σ) :
    lawWith (sided o sd) (lift (lift x)) u = (fixed o x).map (·, u) := by
  rw [lift, lawWith_via, lift]
  refine lawWith_fixed (fun z => ?_) x
  rw [lawWith_call]
  exact lawWith_call (sided o sd) (.inl (.inl z)) u
theorem law_relay (x : R.Calls C) (s) : lawWith (hostS N g sd key) (relay x) s = hostS N g sd key (.inl x) s := lawWith_call (hostS N g sd key) (.inl x) s
theorem law_own (z : Own Y E) (s) : lawWith (hostS N g sd key) (own (V := Own.Val) z) s = hostS N g sd key (.inr z) s := lawWith_call (hostS N g sd key) (.inr z) s
variable (w : Y.firm.State) (T : R.Track) (b : Prop × Cut) (u : σ)
theorem host_hash (z : Bytes) : hostS N g sd key (.inl (.inl z)) ((w, T, b), u) = .pure (g.right.H z, (w, T, b), u) := by
  show PMF.map _ (lawWith _ ((·, (w, T, b)) <$> lift (lift (call (R := Oracle.Val) (.inl (.inl (.inl z)))))) u) = _
  rw [lawWith_map, sided_below]
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.pure_map ..))
/-- A move of the holders that the game passes on as it is. -/
theorem host_move (x : Y.firm.Move) (e : ∀ (M : Type → Type 1) [Monad M] (play : (x : Y.firm.Move) → Y.firm.State → M (x.Reply × Y.firm.State)),
    shownMoved R play x w = play x w) (d : leaving (Y := R) (C := C) b.2 (.inr (.inl x)) = b.2) : hostS N g sd key (.inl (.inr (.inl x))) ((w, T, b), u) =
      (fixed g.right (Firm.move C C'.1 N key x w)).map fun r => (r.1, (r.2, T, b), u) := by
  show PMF.map _ (lawWith _ ((fun r => (r.1, r.2, T, b.1, leaving (Y := R) (C := C) b.2 (.inr (.inl x)))) <$> shownMoved R _ x w) u) = _
  rw [e, d, lawWith_map, sided_below]
  exact (PMF.map_comp ..).trans (PMF.map_comp ..)
/-- The naming of the attempts that a run leaves out. -/
theorem host_leave (j n K) : hostS N g sd key (.inl (.inr (.inl (.pass j n K)))) ((w, T, b), u) = .pure ((), (w, T, b.1, update b.2 n (some ((b.2 n).getD K))), u) :=
  PMF.pure_map ..
/-- A move of the run. -/
theorem host_run (x : R.Turn C) : let D := leaving b.2 (.inr (.inr x)); hostS N g sd key (.inl (.inr (.inr x))) ((w, T, b), u) =
    (lawWith (sided g.right sd) (Course.running C' (unnamed w.1 D) ((trueUnder key w.2.2).less Y.firm D) T x) u).map fun a => (a.1.1,
      a.1.2.2.elim (w, a.1.2.1, b.1, D) (fun y => ((w.1.note ∅ (.pass y.1 y.2.1 y.2.2.first.2), w.2), a.1.2.1, b.1 ∨ BreaksRead w D y.2.1 y.2.2, D)), a.2) := by
  intro D
  show PMF.map _ (lawWith _ (Course.running C' (unnamed w.1 D) ((trueUnder key w.2.2).less Y.firm D) T x >>= _) u) = _
  rw [lawWith_seq, PMF.map_bind, PMF.map]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨⟨r, T', _ | y⟩, u'⟩ := a
  · exact PMF.pure_map ..
  · show PMF.map _ (lawWith _ (_ <$> lift (lift (Firm.move C C'.1 N key (.pass y.1 y.2.1 y.2.2.first.2) w))) u') = _
    rw [lawWith_map, sided_below]
    exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.pure_map ..))
/-- The same, in the form of the right side. -/
theorem run_inGame (x : R.Turn C) (r : HallR E R σ) : (hostS N g sd key (.inl (.inr (.inr x))) ((r.1.2, r.2.track, r.2.broken, r.2.cut), r.2.side)).map
    (fun a => (a.1, (r.1.1, a.2.1.1), (⟨r.2.K, a.2.1.2.1, a.2.1.2.2.1, a.2.2, a.2.1.2.2.2⟩ : Rest R σ))) = inGame g sd key x r := by
  rw [host_run, PMF.map_comp, inGame]
  refine congrArg (PMF.map · _) (funext fun a => ?_)
  obtain ⟨⟨y, T', _ | z⟩, u'⟩ := a <;> rfl
end Form

end RobustTables.Chain.Onto
