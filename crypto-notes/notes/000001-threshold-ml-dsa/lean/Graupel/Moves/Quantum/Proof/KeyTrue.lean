import Graupel.Moves.Quantum.Proof.KeyTrueDet
/-! # World true of each host is its level -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} {F : Prims E L kem.CT} {i w : ℕ} {N : Naming L kem} {Ok : Ghost L kem N.H → Prop}

theorem shut_later {j : ℕ} (le : j ≤ w) {h : Label L kem.CT} (o : Steady.Shut j h) : Steady.Shut w h := by
  unfold Steady.Shut at o ⊢; split at o <;> exact le_trans o le
variable (i w) in
/-- The reads with the names f in the place of written points. -/
def naming (f : N.H → Key) (s : State N) (c : Sight N) : Prog (Cell L kem) Cell.Ans c.Ans :=
  ((noting i w s c).via fun z => (byName z).read).via (filled f)
theorem eval_naming (le : i - 1 ≤ w) (g) (f : N.H → Key) (s : State N) (c : Sight N) :
    eval g (naming i w f s c) = eval g (reader i (point w open') { s with f := f } c) := by
  obtain ⟨γ, r, k, x⟩ := c
  have one (p : At L x) (o : Option (N.H × Key)) : eval g (((p.2 <$> call (R := Noted.Ans) (p.1, o)).via fun z => (byName z).read).via (filled f)) =
      eval g ((o.bind fun c => (keyed p.1).map fun m => p.2 (m (xor (f c.1) c.2))).elim (Pt.read (V := Cell.Ans) ⟨.inl p.1, p.2⟩) pure) := by
    simp only [Common.via_map, via_call, Pt.read, eval_map, byName]
    cases o
    · rfl
    · cases keyed p.1 <;> rfl
  refine (one ..).trans ?_
  rw [reader, written]
  rcases e : within (i - 1) r with _ | h
  · simp only [site, point]
    cases within w r <;> rfl
  obtain rfl := of_within e
  have e' : within w (some h) = some h := by simp [within, shut_later le (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2)]
  rw [site, point]; dsimp only; rw [e']; rfl
/-- A level with a ghost is the mean, over the names, of the run with written points. -/
theorem Writes.runs (a : Writes i Ok) (p : Guest L kem α) (s : State N) (o : Ok s.γ) (φ : α → State N → ℝ≥0∞) (top : ∀ a s, φ a s ≤ 1) :
    runs Spot.law (plainly F i fun s c => (site w s.v c.2).read) p s φ =
      mean (unif (N.H → Key)) fun f => runs Cell.law (plainly F i (naming i w f)) p s φ := by
  have d := a.det (F := F) (w := w) p s (fun _ => none) o fun _ n => absurd rfl n
  have e : (fun (s : State N) (c : Sight N) => (noting i w s c).via fun z => (direct z).read) = fun (s : State N) (c : Sight N) => (site w s.v c.2).read := by
    funext s c; simp only [noting, Common.via_map, via_call, Pt.read, direct, id_map]; rfl
  have one := twins _ _ _ _ _ _ _ Spot.law _ _ _ _ _ byName_law d (fun r => φ r.1 r.2) (fun r => φ r.1 r.2) (fun _ => top ..) fun _ _ z => z ▸ le_rfl
  have two := twins _ _ _ _ _ _ _ _ Spot.law _ _ _ _ (fun c => (byName_law c).symm) d.swap (fun r => φ r.1 r.2) (fun r => φ r.1 r.2)
    (fun _ => top ..) fun _ _ z => z ▸ le_rfl
  rw [one_mul, add_zero] at one two
  have := le_antisymm one two
  rw [mean_filled] at this
  simp only [Common.via_serve, plainly_via, e] at this
  exact this
/-- The run with the names f is world true for the names f', if both agree on all handles that are written. -/
theorem runs_named (le : i - 1 ≤ w) (P : Ghost L kem N.H → Prop) (f : N.H → Key) (keep : ∀ x v γ c, P γ → P (N.plant x v γ c)) (s s' : State N)
    (same : ∀ γ I ρ, P γ → written i f I (γ, ρ) = written i s'.f I (γ, ρ)) (r : s.v = s'.v ∧ s.l = s'.l ∧ s.γ = s'.γ) (o : P s.γ)
    (φ : α → List (Mark L kem.CT) → ℝ≥0∞) (p : Guest L kem α) :
    runs Cell.law (plainly F i (naming i w f)) p s (fun a s => φ a s.l) = runs Cell.law (hosted F i w true) p s' fun a s => φ a s.l := by
  have n := noDraw_plainly F i (N := N) (rd := naming i w f) fun s c => noDraw_via (noDraw_via (noDraw_map _ (noDraw_call _))
    fun _ => noDraw_map _ (noDraw_call _)) fun z => by cases z; exacts [noDraw_call _, trivial]
  have n' := noDraw_plainly F i (N := N) (noDraw_reader i (point w open'))
  have e (g) (t t' : State N) (γ ρ) (a : t.v = t'.v) (b : t'.f = s'.f) (o : P γ) :
      eval g (naming i w f t (γ, ρ)) = eval g (reader i (point w open') t' (γ, ρ)) := by
    rw [eval_naming le]; simp only [reader, point, open', b, same γ _ ρ o]; rw [a]
  rw [hosted_true]
  refine le_antisymm (runs_le n n' fun g => ?_) (runs_le n' n fun g => ?_) <;> rw [ev_plainly, ev_plainly]
  · exact goes_le F i P s.f s'.f keep (fun t t' γ ρ a _ b o => e g t t' γ ρ a b o) φ p ⟨r.1, r.2.1, r.2.2, rfl, rfl, o⟩
  · exact goes_le F i P s'.f s.f keep (fun t t' γ ρ a b _ o => (e g t' t γ ρ a.symm b o).symm) φ p
      ⟨r.1.symm, r.2.1.symm, r.2.2.symm, rfl, rfl, r.2.2 ▸ o⟩
/-- **World true of each host is its level.** -/
theorem trues : Trues := fun E L kem F i N m n u b _ _ laws w hw fin B => by
  have le : i - 1 ≤ w := by omega
  rw [level_eq, total]
  refine congrArg _ (funext fun κ => ?_)
  rcases laws.drawn with ⟨a, a', law⟩ | ⟨same, Ok, o, a⟩
  · have wr : Writes i fun γ : Ghost L kem N.H => ∀ z, γ.W z = none := fun γ o =>
      ⟨fun z _ _ _ _ e => by simp [o] at e, fun z e => absurd (o z) e, fun x v c => ⟨fun z => (congrFun (a' x v γ c) z).trans (o z), fun z => .inl (by rw [a'])⟩⟩
    rw [law]
    refine congrArg _ (funext fun e => congrArg _ (funext fun f => ?_))
    refine (runs_storey F i w (fun b l => ind (fin b l)) B (begin N m n u κ e f)).trans ?_
    rw [wr.runs _ _ a _ fun _ _ => ind_le_one _]
    refine (congrArg _ (funext fun f' => runs_named le (fun γ => ∀ z, γ.W z = none) f' (fun x v γ c o z => (congrFun (a' x v γ c) z).trans (o z)) _ _
      (fun γ I ρ o => by simp only [written, o, Option.bind_none]) ⟨rfl, rfl, rfl⟩ a (fun b l => ind (fin b l)) _)).trans (mean_const ..)
  · refine congrArg _ (funext fun e => ?_)
    have := runs_storey F i w (fun b l => ind (fin b l)) B (begin N m n u κ e 0)
    rw [Writes.runs (Ok := Ok) a _ _ o _ fun _ _ => ind_le_one _] at this
    refine Eq.trans (by simp only [begin, same]; rfl) (this.trans (congrArg _ (funext fun f => ?_)))
    exact runs_named le (fun _ => True) f (fun _ _ _ _ _ => trivial) (begin N m n u κ e 0) (begin N m n u κ e f) (fun _ _ _ _ => rfl)
      ⟨by simp only [begin, same], rfl, rfl⟩ trivial (fun b l => ind (fin b l)) _
end Graupel.Reshare.Moves.Named
