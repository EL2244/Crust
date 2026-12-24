import MoulinHelped.LateNames.Proof.SimBase
/-! # The game with tests and late names as a caller of the box of lies -/
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinHelped.Brief
noncomputable section
namespace MoulinHelped.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Brief (Caller CallerP Trail RuledP Fits probing boxE boxL boxR boxI)
open MoulinHelped.LateNames
open scoped ENNReal
variable {G : Setup} {α β : Type} (g : Oracles) (z : Bool) (aim : Aim G)

abbrev renamedAt (x : Move G) (y : St G) : St G := (y.1.late Task.plan x, y.2)
def moveL (x : Move G) (y : St G) : CallerP G (x.Reply × St G) := moveP g z aim x (renamedAt x y)
def callerL (A : Prog (Move G) Move.Reply α) : CallerP G (α × St G) := A.serve (moveL g z aim) start
def kernelL (h : Brief.Host G) (x : Move G) (y : St G × Brief.Box G) : PMF (x.Reply × St G × Brief.Box G) := kernelP g z aim h x (renamedAt x y.1, y.2)
theorem worth_callerL (h : Brief.Host G) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) :
    Brief.worthP h (payAt pay) (callerL g z aim A) = Hop.val (kernelL g z aim h) (fun a y => pay a y.1.2) A (start, {}) := by
  unfold Brief.worthP Hop.val callerL
  rw [lawWith_serve, avg_map]; rfl
variable {g z aim}
theorem factorL (parts : Parts) {pad : Pad G} {h : Brief.Host G} (pay : α → State G × Bool → ℝ≥0∞) (A) (acts : Acts g z pad h) (opens : Opens h)
    (fair : Fair pay) : playL g (hooksOf (fun _ => drawWideMask) false pad) aim pay A = Brief.worthP h (payAt pay) (callerL g z aim A) := by
  rw [worth_callerL, hooksOf_plain]
  let η : Hooks G X := plainHooks (fun _ => drawWideMask) pad
  refine val_eq_live (h := fun x (y : St G) => (stepL (modeOn g η aim) (tests g) x y : PMF (x.Reply × St G)))
    (fun (y : St G) (y' : St G × Brief.Box G) => y.2.2 = false ∧ ∃ u, y' = ((y.1, blank y.2.1, false), boxOf y.2.1 u))
    (·.2.2 = true) (·.1.2.2 = true) (val_dead _ (fun a y d => fair.void a _ (.inl d)) fun x y d => ?_)
    (val_dead _ (fun a y d => fair.void a _ (.inl d)) fun x y d => kernelP_keeps (·.1.2.2 = true) (kernel_stays parts aim) x (renamedAt x y.1, y.2) d)
    ?_ ?_ A start _ ⟨rfl, 0, rfl⟩
  · rcases peek_or x with ⟨c, r, rfl⟩ | e
    · intro r hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    · intro r hr
      exact stepAt_lost parts η aim x (renamedAt x y) d r
        ((congrArg (fun p => r ∈ PMF.support p) (stepP_other (modeOn g η aim) (tests g) e (renamedAt x y))).mp hr)
  · rintro a ⟨w, s, _⟩ _ ⟨rfl, u, rfl⟩
    exact (fair.seen a _ _ _ (seen_blank s)).symm
  rintro x ⟨w, s, _⟩ _ F F' ⟨rfl, u, rfl⟩ dead dead' rel
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  · rw [kernelP_peek]
    refine (Up.mean_pure ..).trans (Eq.symm ((Up.mean_pure ..).trans ?_))
    simp only [Bool.false_eq_true, if_false, tested_eq]
    exact (rel _ (w, s, false) _ ⟨rfl, u, rfl⟩).symm
  · rw [kernelP_other g z aim h e]
    exact (congrArg (avg · F) (stepP_other (modeOn g η aim) (tests g) e _)).trans
      (factor_step parts aim acts opens x (w.late Task.plan x) s u F F' dead dead' rel)
theorem inv_late (hG : G.Ok) (x : Move G) {y l} (inv : Inv g z y l) : Inv g z (renamedAt x y) l :=
  inv.imp_right fun ⟨ds, W, R⟩ => ⟨ds, late_well hG W, (Up.crowds_congr (late_committed (w := y.1) (ρ := Task.plan) (x := x)) ds).symm ▸ R⟩
theorem rulesL (hG : G.Ok) (bare : z → Bare aim) (A : Prog (Move G) Move.Reply α) : RuledP (Both G) (callerL g z aim A) [] := by
  refine ruledP_serve _ (Inv g z) (fun x y l inv => ?_) A _ _
    (.inr ⟨[], (kept_holds G g hG).1, fun _ => by simp, nofun, nofun, rfl, fun _ => nofun⟩)
  unfold moveL
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  swap; · rw [moveP_other g z aim e]; exact obeysP_lift _ _ (rules_step fronts_holds firsts_holds kept_holds hG bare x _ l (inv_late hG x inv))
  simp only [moveP]
  split_ifs with lost
  · exact inv
  obtain ⟨ds, W, R⟩ := inv.resolve_left lost
  rcases fl : onwardOf g y.2.1 c r 0 with F | s
  · obtain ⟨C, hC, key, L⟩ := flights G g y.1 y.2.1 ds (.fastNext c r 0) F hG W (congrArg Sum.getLeft? fl)
    have hC' := W.tidy.at_no hC
    exact ⟨(L.ok hG W.tidy hC' R (Up.crowds_length y.1 ds ▸ (List.getElem?_eq_some_iff.1 hC').1)).1, fun _ => inv⟩
  · exact inv
theorem linked_late (hG : G.Ok) (x : Move G) {y y'} (lk : Linked g y y') : Linked g (renamedAt x y.1, y.2) (renamedAt x y'.1, y'.2) := by
  obtain ⟨ds, p, γ, e, W, J, e'⟩ := lk
  exact ⟨ds, p, γ, e, late_well hG W, J.passed late_committed, by rw [e']; exact congrArg (·, _) (late_put_committed p)⟩
theorem movesL (hG : G.Ok) (pay : α → State G × Bool → ℝ≥0∞) (A) (fair : Fair pay) :
    Brief.worthP boxL (payAt pay) (callerL g false World.ideal A) ≤ Brief.worthP boxR (payAt pay) (callerL g true (Aim.unguarded World.ideal) A) := by
  rw [worth_callerL, worth_callerL]
  refine val_le_alive (Linked g) Dead (val_dead _ (fun a y d => fair.void a _ d) fun x y d => kernelP_keeps Dead (dead_stays parts _) x (renamedAt x y.1, y.2) d) ?_ ?_ A _ _
    ⟨[], [], 0, rfl, (kept_holds G g hG).1, ⟨rfl, nofun, nofun, nofun, ⟨rfl, rfl⟩, fun _ _ => iff_of_false nofun nofun, rfl⟩, rfl⟩
  · rintro a ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ ⟨ds, p, γ, rfl, W, J, rfl⟩
    exact (fair.seen a _ _ _ (seen_less W J)).ge
  intro x y y' F F' lk live dead rel
  unfold kernelL
  rcases peek_or x with ⟨c, r, rfl⟩ | e
  swap
  · rw [kernelP_other _ _ _ _ e, kernelP_other _ _ _ _ e]
    exact moves_step parts fronts_holds firsts_holds kept_holds (calm_of truth) (entering_of enters_holds) sending firstly hG x _ _ F F'
      (linked_late hG x lk) live dead rel
  rw [kernelP_peek, kernelP_peek, Up.mean_pure, Up.mean_pure]
  refine le_of_eq_of_le (congrArg (fun o => F (o, y)) ?_) (rel _ _ _ lk)
  obtain ⟨⟨w, s, _⟩, b⟩ := y; obtain ⟨_, b'⟩ := y'
  obtain ⟨ds, p, γ, rfl, W, J, rfl⟩ := lk
  simp only [Bool.false_eq_true, if_false]
  rcases fl : onwardOf g s c r 0 with F | s₁
  · have e := (sending G g w s ds p γ b b' (.fastNext c r 0) F hG W J (congrArg Sum.getLeft? fl)).1
    rcases fl' : onwardOf g (less s γ) c r 0 with F' | s₂
    · obtain rfl := Option.some.inj ((congrArg Sum.getLeft? fl').symm.trans e)
      have hm : b'.marks = b.marks := J.tables.2
      simp only [tested, hm]; rfl
    · cases (congrArg Sum.getLeft? fl').symm.trans e
  · have e := (calm_of truth G g w s ds p γ b b' (.fastNext c r 0) hG W J (congrArg Sum.getLeft? fl)).1
    rcases fl' : onwardOf g (less s γ) c r 0 with F' | s₂
    · cases (congrArg Sum.getLeft? fl').symm.trans e
    · rfl
theorem tests_leL (A : Prog (Move G) Move.Reply α) : ∀ y M, Law.Calls Move.isPeek A M → Law.Calls Sum.isRight (A.serve (moveL g z aim) y) M := by
  induction A with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun y M h b hb => ih b y M (h b hb)
  | ask x k ih =>
    intro y M h
    have less (r y) := calls_more (ih r y _ (h.2 r)) (Nat.sub_le ..)
    show Law.Calls _ ((moveP g z aim x (renamedAt x y)).bind _) M
    rcases peek_or x with ⟨c, r, rfl⟩ | e
    swap; · rw [moveP_other g z aim e]; exact calls_lift (fun r : x.Reply × St G => less r.1 r.2) _
    simp only [moveP]
    split_ifs
    · exact less _ _
    rcases onwardOf g y.2.1 c r 0 with F | s
    · exact ⟨h.1, fun o => ih _ _ _ (h.2 _)⟩
    · exact less _ _
theorem briefsL : BriefsL := by
  intro G α g pay A M hG fair hM
  have rules (z) (aim : Aim G) := rulesL (g := g) (z := z) (aim := aim) (α := α) hG
  rw [factorL (z := false) parts pay A (acts_padded g) opens_eager fair, factorL (z := true) parts pay A (acts_ideal g) (opens_lazy _) fair,
    Brief.padsP G _ _ _ (rules false _ nofun A)]
  exact (movesL hG pay A fair).trans
    (Brief.veilsP G _ _ _ M (fun r => fair.most _ _) (ruledP_mono (fun _ _ => And.left) _ _ (rules true _ (fun _ => bare_unguarded _) A)) (tests_leL A _ M hM))
end MoulinHelped.Gap
