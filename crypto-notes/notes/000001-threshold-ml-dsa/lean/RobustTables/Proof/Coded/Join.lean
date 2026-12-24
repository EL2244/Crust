import RobustTables.Proof.Coded.Plan
import RobustTables.Proof.Sworn.Join

/-! # Accounts on finite data: the steps joined -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Adaptive.Records (Scheme)
open Firm Coded Coded.Sworn
open scoped ENNReal

theorem codedGame_of (same : GameSame) (names : GameNames) (calls : DecodedCalls) : CodedGame := fun p X _ Y _ C C' Q _ _ ok =>
  ⟨fun key α A test => same p X Y C C' Q key α A test ok, fun η ν logs G => congrArg (fun l : PMF Prop => (l True).toReal) (names p X Y C η ν logs G),
    fun α A h h' m => calls p X Y C α A h h' m⟩

namespace Coded
variable {p : Profile} {X : Firm p}
theorem call_reply (x : Call p) : Nonempty x.Reply := ⟨x.refuse⟩
theorem step_reply (x : X.Step) : Nonempty x.Reply := by
  cases x with
  | hash z => cases z <;> exact ⟨0⟩
  | ask z => exact ⟨(After.law (.inl z)).support_nonempty.some⟩
  | call x n => exact ⟨x.refuse, none⟩
  | _ => infer_instance
/-- Each call of the game with ideal tools has a reply. -/
theorem move_reply (x : Bytes ⊕ X.Move) : Nonempty (Two (fun _ => Out) Firm.Move.Reply x) := by
  rcases x with z | x
  · exact ⟨0⟩
  cases x with
  | ask z => exact ⟨(Firm.Ahead.law (fun _ => pure 0) (.inl z)).support_nonempty.some⟩
  | late x => exact step_reply x
  | keys a => exact ⟨0⟩
  | _ => infer_instance
end Coded

theorem codedSimulator_of (same : SimSame) (pass : SameCalls) (calls : DecodedCalls) (bare : BareOnly) (counts : RobustTables.Sworn.Counts) : CodedSimulator := by
  intro p X _ Y _ C C' ε α A _ ok
  have e := same p X Y C C' α A ok
  refine ⟨e, fun h h' m hA => ?_, bare p X Y C C' α A⟩
  obtain ⟨a, b, c⟩ := ((counts p X Y C C' 0 h h' m ok).1 α _ (calls p X Y C α A h h' m hA)).1
  exact ⟨pass _ _ _ _ _ _ _ move_reply e.symm a, pass _ _ _ _ _ _ _ move_reply e.symm b, pass _ _ _ _ _ _ _ move_reply e.symm c⟩

theorem codedStep_of (logs : RobustTables.Sworn.Logs) (game' : GameSame) (names : GameNames) (sim : SimSame) (calls : DecodedCalls) (signs : ForgerSigns) :
    CodedStep := by
  intro p X _ Y _ C C' Q ε ν A h h' m fine ok hA
  refine ⟨?_, signs p X Y C C' Q A h h' m ok hA⟩
  have two : (Y.Γ.beside p.N True (oraclesBy Y C (fun _ => unif Out) ν)).law (sworn C' Q A) True ≤
      law (game C C' Q ν fun w => unsworn C' (A w)) (fun _ => none) True + RobustTables.Sworn.slack Y h' m := by
    rw [sworn, Env.law_sample_seq, ← mean_ind_true, ← mean_ind_true, mean_bind]
    show _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, ← mean_add_const]
    refine mean_mono _ fun key _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    show _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, ← mean_add_const]
    refine mean_mono _ fun w _ => ?_
    rw [mean_ind_true, mean_ind_true, names, (game' p X Y C C' Q key _ (A w) _ ok).env_law]
    refine (logs p X Y C C' Q ε _ ν key _ (decoded (A w)) (RobustTables.Sworn.forgery key) h h' m fine ok (calls p X Y C _ _ h h' m (hA w))
      fun y F W V => ?_).trans_eq ?_
    · simp only [RobustTables.Sworn.forgery, lift, via_via, via_call]
      exact (Prog.Calls.via (o := fun _ => false) (k := 0) (fun z => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)).law
    · have e : (played C C' Q key (unsworn C' (A w))).Same (played C C' Q key (Ledger.unsworn C' (decoded (A w)))) := (sim p X Y C C' _ (A w) ok).serve _ _
      have e' : (closed ν (played C C' Q key (unsworn C' (A w)))).Same (closed ν (played C C' Q key (Ledger.unsworn C' (decoded (A w))))) :=
        (((((e.serve _ _).map _).serve _ _).map _).serve _ _).map _
      have := (e'.left fun r => forged key r.2.2.1.desk.book r.1).lazy_eq (fun _ => unif Out) fun _ => none
      rw [← law_eq_lazy, ← law_eq_lazy] at this
      rw [← law_eq_lazy]
      simp only [RobustTables.Sworn.forgery, closed, ← RobustTables.Sworn.Flat.aside_seq]
      exact congrArg (fun l : PMF Prop => l True + _) this.symm
  have a := RobustTables.Sworn.slack_le fine h' m (PMF.apply_ne_top _ _) two
  have b := (Adaptive.Records.logged _ _ Y.Γ p.N (oraclesBy Y C (fun _ => unif Out) ν)).1 (sworn C' Q A)
  simp only [price, Env.Pr, Pr] at b ⊢
  linarith

attribute [local irreducible] Pr Firm.game Firm.reduce Law.Calls Coded.Sworn.price Coded.Sworn.unsworn Coded.Sworn.sworn forger latticeTerm floor factors
  Firm.Player.Calls Env.Pr in
theorem codedLattices_of (a : CodedStep) (s : CodedSimulator) (b : ToLattices) : CodedLattices := by
  intro p X _ Y _ d C C' Q ε z A h h' m fine ok fit dev hQ calls
  obtain ⟨e, -⟩ := a p X Y C C' Q ε (MoulinTables.drawn 17 d) A h h' m fine ok calls
  obtain ⟨e', c'⟩ := b p X d C C' Q ε z _ _ _ _ fine fit dev hQ fun w => (s p X Y C C' ε _ (A w) fine ok).2.1 h h' m (calls w)
  exact ⟨e.trans (add_le_add le_rfl e'), c'⟩

end RobustTables
