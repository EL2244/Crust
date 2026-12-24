import Nunatak.Engine.Proof.Posterior.Join
import Nunatak.Engine.Proof.Tools.Defer
/-! # The two forms of the box agree

Each form of the box, over a uniform table, agrees with the host without its table (deferred draws, with the table drawn given
what was shown). The two hosts without the table agree once the copies are dropped, by the law at delivery. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open scoped ENNReal
variable {F : Field₂} {M : EtaMac} {A : Mat} {keeps : Bool} {u : Book F M × Copies M}
attribute [local instance] sidEq

theorem step_agrees (hN : Setting.Next F M) (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (I : Sound A keeps u)
    {x : Question F M} (ok : InOrder A u.1 x) : StepAgrees A keeps u x := by
  cases x with
  | first D => exact step_first hN I ok
  | half D g m t o => exact step_half hN hC I ok
  | join D g m t held => exact step_join hN hZ hC I ok
  | free s => exact step_free hN I ok
  | peek => exact ok.elim

theorem passes_init (A : Mat) (T) : Passes A ((Book.init : Book F M), fun _ => none) T :=
  fun _ => (test_none rfl _).2 fun _ h => by simp [Book.init] at h

theorem sound_init : Sound A keeps ((Book.init : Book F M), fun _ => none) :=
  ⟨fun _ _ h => by simp [Book.init] at h, ⟨fun _ => 0, fun _ _ h => by simp [Book.init] at h⟩,
    ⟨Classical.arbitrary _, passes_init A _⟩,
    fun _ _ _ _ h => by simp [Book.init] at h, fun s => by cases keeps <;> simp [Book.init]⟩

theorem late_sound (hN : Setting.Next F M) (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (x : Question F M)
    (u : Book F M × Copies M) (I : Sound A keeps u) : ∀ r ∈ (late A keeps x u).support, ¬ r.2.1.spoiled → Sound A keeps r.2 := by
  intro r hr hl
  rw [late_book hr, note_spoiled, not_or, not_not] at hl
  exact (step_agrees hN hZ hC I hl.2).2 r hr

theorem late_spoiled (x : Question F M) (u : Book F M × Copies M) (h : ¬ ¬ u.1.spoiled) :
    ∀ r ∈ (late A keeps x u).support, ¬ ¬ r.2.1.spoiled := by
  intro r hr
  rw [late_book hr, note_spoiled]
  exact not_not.2 (.inl (not_not.1 h))

/-- The box with its table in its state. -/
def boxWith (A : Mat) (keeps : Bool) (x : Question F M) (v : Book F M × (Sid → Omega M)) :
    PMF (x.Reply × (Book F M × (Sid → Omega M))) := (box A keeps v.2 x v.1).map fun r => (r.1, (r.2, v.2))

/-- Each form of the box over a uniform table agrees with the host without its table. -/
theorem box_late (hN : Setting.Next F M) (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (A : Mat) (keeps : Bool) {α : Type}
    (p : Prog (Question F M) Question.Reply α) (f : α × Book F M → ℝ≥0∞) (hf : ∀ r, r.2.spoiled → f r = 0) :
    mean (unif (Sid → Omega M)) (fun T => mean (lawWith (box A keeps T) p Book.init) f) =
      mean (lawWith (late A keeps) p (Book.init, fun _ => none)) fun r => f (r.1, r.2.1) := by
  have key := Tools.deferLive (boxWith A keeps) (late A keeps) (fun u => (posterior A u).map (u.1, ·))
    (fun v => ¬ v.1.spoiled) (fun u => ¬ u.1.spoiled) (Sound A keeps) (fun x v h r hr => ?_) late_spoiled
    (fun x u I _ => late_sound hN hZ hC x u I) (fun x u I hl Φ hΦ => ?_) p (Book.init, fun _ => none) sound_init
    (fun h => h) (fun r => f (r.1, r.2.1)) (fun r h => hf _ (not_not.1 h))
  · rw [mean_bind, mean_map, posterior, given_true _ (passes_init A)] at key
    refine Eq.trans (mean_congr _ fun T _ => ?_) (key.trans (mean_congr _ fun r _ => ?_))
    · rw [← lawWith_abs (h := box A keeps T) (fun b => (b, T)) (h' := boxWith A keeps) (fun _ _ => rfl), mean_map]
    · unfold Tools.after
      split
      · rw [mean_map]; exact mean_const (posterior A r.2) (f (r.1, r.2.1))
      · next h => exact (hf _ (not_not.1 h)).symm
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
    exact not_not.2 ((note_spoiled _ _ _).2 (.inl (not_not.1 h)))
  · simp only [mean_bind, mean_map, boxWith, box]
    by_cases ok : InOrder A u.1 x
    · rw [(step_agrees hN hZ hC I ok).1 fun y T => Φ (y, (u.1.note A x y, T))]
      refine mean_congr _ fun r hr => ?_
      unfold Tools.after
      rw [if_pos (by beta_reduce; rw [late_book hr, note_spoiled]; exact fun h => h.elim hl fun h => h ok), mean_map, late_book hr]
    · have e (y T) : Φ (y, (u.1.note A x y, T)) = 0 := hΦ _ (not_not.2 ((note_spoiled _ _ _).2 (.inr ok)))
      simp only [e, mean_const]
      rw [mean_congr _ (g' := fun _ => 0) fun r hr => ?_, mean_const]
      unfold Tools.after
      rw [if_neg (by beta_reduce; rw [late_book hr, note_spoiled]; exact not_not.2 (.inr ok))]

/-- The two hosts without the table agree once the copies are dropped. -/
theorem late_late (hN : Setting.Next F M) (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) (A : Mat) {α : Type}
    (p : Prog (Question F M) Question.Reply α) (f : α × Book F M → ℝ≥0∞) (hf : ∀ r, r.2.spoiled → f r = 0) :
    mean (lawWith (late A false) p (Book.init, fun _ => none)) (fun r => f (r.1, r.2.1)) =
      mean (lawWith (late A true) p (Book.init, fun _ => none)) fun r => f (r.1, r.2.1) := by
  refine Tools.abstractLive (late A false) (late A true) (fun u => (u.1, fun _ => none)) (fun u => ¬ u.1.spoiled) (Sound A true)
    late_spoiled late_spoiled (fun x u I _ => late_sound hN hZ hC x u I) (fun x u I hl r hr => ?_) p
    (Book.init, fun _ => none) sound_init (fun h => h) (fun r => f (r.1, r.2.1)) (fun r h => hf _ (not_not.1 h))
  by_cases ok : InOrder A u.1 x
  · refine congrFun (congrArg DFunLike.coe ?_) r
    cases x with
    | first D => simp only [late, PMF.map_comp]; rfl
    | half D g m t o => simp only [late, PMF.map_comp]; rfl
    | join D g m t held =>
      simp only [late, if_true, Bool.false_eq_true, if_false, PMF.map_comp]
      rw [← kept_fields hZ hC I ok, PMF.map_comp]; rfl
    | free s =>
      have e : (unif (Omega M)).map (·.1) = unif (Fields M) := by
        rw [show (fun ω : Omega M => ω.1) = Prod.fst ∘ (·.toward 0) from rfl, ← PMF.map_comp, map_toward]
        exact ext_mean fun φ => by rw [mean_map, mean_unif_prod]; simp only [mean_const]
      simp only [late, if_true, Bool.false_eq_true, if_false, PMF.map_comp]
      rw [← e, PMF.map_comp]; rfl
    | peek => exact ok.elim
  · have z1 : late A false x (u.1, fun _ => none) r = 0 := by
      by_contra h
      exact hr (by rw [late_book h, note_spoiled]; exact .inr ok)
    have z2 : ((late A true x u).map fun r' => (r'.1, (r'.2.1, fun _ => none))) r = 0 := by
      by_contra h
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact hr (by show r'.2.1.spoiled; rw [late_book hr', note_spoiled]; exact .inr ok)
    rw [z1, z2]

/-- **The two forms of the box agree**, from the law of the next value, the law at delivery, and that a half reads the openings
below it alone. -/
theorem boxAgree (hN : Setting.Next F M) (hZ : Setting.Delivery F M) (hC : HalfReadsBelow F M) : BoxAgree F M := by
  intro A α p f hf
  rw [box_late hN hZ hC A true p f hf, box_late hN hZ hC A false p f hf, late_late hN hZ hC A p f hf]
end Nunatak.Engine.Posterior
