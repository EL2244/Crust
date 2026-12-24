import MoulinTables.Proof.Two.Plan
import MoulinTables.Proof.Two.Calls
import Common.KeyOnly.Proof.Fixed
import Common.Tools.Law

/-! # Four short steps in two rounds -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)

theorem stepCounts : StepCounts := fun _ C C' Q _ _ _ _ hA => ⟨around_hashes C C' Q hA, around_asks C C' Q hA⟩
theorem stepThrough : StepThrough := by
  intro p τ τ' h h' s s' E E' Φ b D
  have := b (D.via Ask.prog)
  simp only [Run.odds, lawWith_via] at this
  exact this

theorem fitted_true {r : Row} {m : ℕ} (s x : Pair) (φ : Cover r m) : (fitted s x φ).True s :=
  ⟨by simp only [fitted]; abel, by simp only [fitted]; abel⟩
theorem formOk (known : KnownErrors) (verdict : Verdict) : FormOk := by
  intro r m p' fits
  have small (c : Chal) (hc : Fit c) (v) : ((form r m p').coverLaw v).toOuterMeasure {φ | ¬ φ.Small c} ≤ .ofReal (bits 340) := by
    show (PMF.map _ _).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    refine (mean_ind _ fun y : (Fin m → Piece r m) × Opened r => ¬ Cover.Small ⟨v, y.1, y.2⟩ c).symm.trans_le ?_
    rw [mean_unif_prod]
    refine le_trans (le_of_eq ?_) ((known r m c hc).1 v 0)
    rw [← mean_ind]
    exact congrArg _ (funext fun υ => mean_const _ (ind (¬ Cover.Small ⟨v, υ, 0⟩ c)))
  have zero : Fit 0 := ⟨by simp [Admitted, MoulinCores.sideSquares, Negacyclic.mul], by simp, by simp⟩
  refine ⟨?_, fun v c hc => small c hc v, fun _ => by simp, fun s x φ _ c D hc hν h _ => ?_⟩
  · have s0 : Cover.Small (r := r) (m := m) ⟨0, 0, 0⟩ 0 := by
      have : 0 ≤ scatter m := by unfold scatter; positivity
      simpa [Cover.Small, Piece.error, weigh, weight, slip, scaled, Negacyclic.mul] using this
    exact (verdict r m p' 0 0 (fitted 0 0 ⟨0, 0, 0⟩) 0 fits zero (by
      simp [ShortShift, shift, size, scale, ringMul]) s0 (fitted_true ..)).1
  · exact ⟨(PMF.toOuterMeasure_mono _ (Set.inter_subset_left.trans (Set.subset_univ _))).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)),
      (verdict r m p' s c (fitted s x φ) D fits hc hν h (fitted_true ..)).2⟩

theorem fixed_values {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ {n : ℕ} (f : Fin n → Prog Z V α) (y : Fin n → α),
    (∀ i, fixed g (f i) = .pure (y i)) → fixed g (each n f) = .pure y
  | 0, _, _, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, f, y, h => by
    rw [each, fixed_bind, h, PMF.pure_bind, fixed_bind, fixed_values g _ (fun i => y i.succ) fun i => h _, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail y)
variable {p : Profile}
/-- The state of the general simulator. -/
def Sim.blind (s : Sim p) : Blind p.form p.toProfile := ⟨s.covers, default, s.ahead, s.plans, s.shifts⟩
theorem blindWalk_eq (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) : ∀ i live (s : Sim p),
    blindWalk A l κ xs i live s.blind = (fun w => (w.1, w.2.blind)) <$> walk A l κ xs i live s := by
  induction xs with
  | nil => intro i live s; simp [blindWalk, walk]
  | cons x xs ih =>
    intro i live s
    rw [blindWalk, walk, _root_.map_bind]
    refine bind_congr fun r => ?_
    have tail (o : Fin 16 → Out) (v b) := congrArg (· >>= fun w => (pure (opened A l x r.1 o :: w.1, w.2) : PMF (Writes × Blind p.form p.toProfile)))
      (ih (i + 1) ((live && (s.ahead x.attempt).chal.isSome) && !b) ⟨s.covers, s.ahead,
        if live && (s.ahead x.attempt).chal.isSome then update s.plans x.kit (some (x.attempt, (s.ahead x.attempt).chal.getD 0, v, b)) else s.plans, r.2⟩)
    dsimp only
    split <;> simp only [_root_.map_bind, LawfulApplicative.map_pure] <;> refine bind_congr fun o => bind_congr fun v => bind_congr fun b => (tail o v b).trans ?_ <;>
      rw [bind_map_left] <;> rfl
theorem pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem bind_eq' {α β : Type} (μ : PMF α) (f : α → PMF β) : μ >>= f = μ.bind f := rfl
theorem through_blind (ball : Seed → Out) (k : Public) (x : Ask p) (s : Sim p) :
    through (blind ball k) x s.blind = (fixed ball (simulate k x s)).map fun r => (r.1, r.2.blind) := by
  cases x with
  | key | coin => simp only [through, Ask.prog, lawWith_call, blind, simulate, fixed_pure, PMF.pure_map]; rfl
  | attempt a v =>
    simp only [through, Ask.prog, lawWith_call_seq, blind, simulate, fixed_map, fixed_sample, PMF.map_comp, lawWith_pure, PMF.monad_map_eq_map,
      PMF.bind_map, PMF.pure_map, pure_eq, PMF.pure_bind, Function.comp_def]
    exact congrArg _ (funext fun x => congrArg (fun f => PMF.pure (_, Blind.mk _ f _ _ _)) (Subsingleton.elim _ _))
  | commit a C split =>
    have e (o : Fin 16 → Out) : fixed ball (each 16 fun j => sampleInBall <$> (call fun i => o j (i.castLE (by norm_num)) : Prog Seed (fun _ => Out) Out)) =
        .pure fun j => sampleInBall (ball fun i => o j (i.castLE (by norm_num))) := fixed_values _ _ _ fun _ => rfl
    simp only [through, Ask.prog, lawWith_call, blind, simulate, fixed_bind, fixed_sample, e, PMF.pure_bind, fixed_pure, PMF.map_bind, PMF.pure_map,
      pure_eq, bind_eq', pickOf, Sim.blind]
    have r : (split.moves C a).response p.form.row = split.response C a := by
      simp only [Moves.response, Split.moves, Split.response, add_assoc]
    rw [r]
  | plus κ l i =>
    simp only [through, Ask.prog, lawWith_call, blind, simulate, fixed_map, fixed_sample, PMF.map_comp]
    rfl
  | complete l =>
    simp only [through, Ask.prog, lawWith_call, blind, simulate, fixed_bind, fixed_sample, fixed_pure, PMF.map_bind, PMF.pure_map, blindWalk_eq,
      Functor.map_map]
    refine bind_congr fun κ => bind_congr_support _ fun w hw => ?_
    rw [List.take_of_length_le ((walk_length _ _ _ _ _ _ _ w hw).le.trans (List.length_take_le ..))]
    rfl
  | answer a c =>
    simp only [through, Ask.prog, lawWith_call_seq, blind, simulate, fixed_map, fixed_sample, PMF.map_comp, lawWith_pure, PMF.monad_map_eq_map,
      PMF.bind_map, pure_eq, PMF.pure_bind, Function.comp_def]
    rfl
theorem stepSame : StepSame := by
  intro p ball k D
  have e (s : Sim p) : lawWith (through (blind ball k)) D s.blind =
      (lawWith (fun x s => fixed ball (simulate k x s)) D s).map fun r => (r.1, r.2.blind) := by
    induction D generalizing s with
    | ret a => exact (PMF.pure_map (fun r : Prop × Sim p => (r.1, r.2.blind)) (a, s)).symm
    | draw q f ih => simp only [lawWith, ih, PMF.map_bind]
    | ask x f ih => simp only [lawWith, through_blind, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]
  refine le_of_eq ?_
  show ((lawWith (through (blind ball k)) D ({} : Sim p).blind).toOuterMeasure _).toReal = _
  rw [e, PMF.toOuterMeasure_map_apply]
  rfl

end MoulinTables.Two
