import Nunatak.Engine.Proof.Posterior.Late
import Nunatak.Engine.Proof.Tools.Given
/-! # One question to the box, with and without the table

For each question in order: the law of the answer given what was shown before, the tests after the answer, and what holds of
the host without its table afterwards. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open scoped ENNReal
variable {F : Field₂} {M : EtaMac} {A : Mat} {keeps : Bool} {u : Book F M × Copies M}
attribute [local instance] sidEq

/-- The table given what the host without its table showed. -/
def posterior (A : Mat) (u : Book F M × Copies M) : PMF (Sid → Omega M) := given (unif (Sid → Omega M)) (Passes A u)

/-- A step of the box from a table drawn given what was shown has the law of a step of the host without its table followed by
that draw, and the step keeps `Sound`. -/
def StepAgrees (A : Mat) (keeps : Bool) (u : Book F M × Copies M) (x : Question F M) : Prop :=
  (∀ Φ : x.Reply → (Sid → Omega M) → ℝ≥0∞,
    mean (posterior A u) (fun T => mean (answer A keeps T x) fun y => Φ y T) =
      mean (late A keeps x u) fun r => mean (posterior A r.2) (Φ r.1)) ∧
  ∀ r ∈ (late A keeps x u).support, Sound A keeps r.2

/-- A step that shows a value of the table. -/
theorem shown_step (I : Sound A keeps u) {Y R : Type} (f : (Sid → Omega M) → Y) (m : PMF Y) (π : Y → R)
    (u' : Y → Book F M × Copies M) (law : (posterior A u).map f = m)
    (tests : ∀ y ∈ m.support, ∀ T, Passes A (u' y) T ↔ Passes A u T ∧ f T = y) :
    (∀ Φ : R → (Sid → Omega M) → ℝ≥0∞, mean (posterior A u) (fun T => Φ (π (f T)) T) =
      mean (m.map fun y => (π y, u' y)) fun r => mean (posterior A r.2) (Φ r.1)) ∧
    ∀ y ∈ m.support, ∃ T, Passes A (u' y) T := by
  refine ⟨fun Φ => ?_, fun y hy => ?_⟩
  · rw [mean_map, posterior, mean_shown _ _ f I.ne fun y => Φ (π y)]
    rw [posterior] at law
    rw [law]
    refine mean_congr _ fun y hy => ?_
    rw [posterior, show Passes A (u' y) = fun T => Passes A u T ∧ f T = y from funext fun T => propext (tests y hy T)]
  · rw [← law] at hy
    obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ⟨T, (tests _ (law ▸ hy) T).2 ⟨given_passes I.ne hT, rfl⟩⟩

/-- A step whose answer has one law for all tables that pass the tests, and that leaves the tests as they are. -/
theorem drawn_step (I : Sound A keeps u) {R : Type} (k : (Sid → Omega M) → PMF R) (m : PMF R)
    (u' : R → Book F M × Copies M) (law : ∀ T, Passes A u T → k T = m) (tests : ∀ y T, Passes A (u' y) T ↔ Passes A u T)
    (Φ : R → (Sid → Omega M) → ℝ≥0∞) : mean (posterior A u) (fun T => mean (k T) fun y => Φ y T) =
      mean (m.map fun y => (y, u' y)) fun r => mean (posterior A r.2) (Φ r.1) := by
  rw [mean_map, mean_congr _ fun T hT => by rw [law T (given_passes I.ne hT)], mean_comm]
  refine mean_congr _ fun y _ => ?_
  rw [posterior, posterior, show Passes A (u' y) = Passes A u from funext fun T => propext (tests y T)]

theorem step_first (hN : Setting.Next F M) (I : Sound A keeps u) {D : Known F M} (ok : InOrder A u.1 (.first D)) :
    StepAgrees A keeps u (.first D) := by
  obtain ⟨hv, ho, hD, rank, hr, hD'⟩ := ok
  have hc := I.copy_none ho
  have hne : ∀ x ∈ D.rq.plan.old, x.1 ≠ D.sid := fun x hx e => by have := hD' x hx; rw [e] at this; omega
  let f (T : Sid → Omega M) := ((D.setting A (nonces T) 0).tags ((T D.sid).toward D.i),
    (D.setting A (nonces T) 0).viewDealt ((T D.sid).toward D.i))
  let u' (y : Tags M × ((s : Side) → Halves s)) : Book F M × Copies M := (u.1.note A (.first D) y, u.2)
  have hv' (y) : (u' y).1.view D.sid = some ⟨D, y.1, y.2, 0, [], []⟩ := update_self ..
  have hvo (y) (s) (hs : s ≠ D.sid) : (u' y).1.view s = u.1.view s := note_view_ne _ (.first D) y hs
  have tests (y T) : Passes A (u' y) T ↔ Passes A u T ∧ f T = y := by
    refine passes_iff D.sid (hvo y) (fun _ _ => rfl) fun _ => ?_
    rw [test_view (u := u' y) hc (hv' y), test_none hc, hv]
    simp [View.Cons, Setting.Cons, Setting.sent, f, Prod.ext_iff]
  have law : (posterior A u).map f = firstLaw A D := by
    refine I.law hN hr D.sid f _ (fun j hj hjr T ω => ?_) fun T _ => ?_
    · simp only [f]
      rw [setting_update D 0 T (fun x hx e => by have := hD' x hx; rw [e] at this; omega), update_of_ne hj.symm]
    · rw [given_true _ fun ω => by rw [test_none hc, hv]; simp]
      simp only [f, setting_update D 0 T hne, update_self]
      have := (hN _ (setting_ok A D (nonces T) 0 hD hne)).1
      rw [← map_toward D.i, PMF.map_comp] at this
      exact this
  obtain ⟨a, b⟩ := shown_step I f _ id u' law fun y _ => tests y
  refine ⟨fun Φ => (by simp only [answer, mean_pure]; rfl : _ = _).trans (a Φ), fun r hr' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
  refine ⟨fun s V h => ?_, ⟨rank, fun s V h => ?_⟩, b y hy, fun T hT s V h h' => ?_, I.copies⟩
  · by_cases hs : s = D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      exact ⟨rfl, hD, Nat.zero_le _, Nat.zero_le _, fun h => absurd ho h⟩
    · exact I.views s V ((hvo y s hs).symm.trans h)
  · by_cases hs : s = D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      exact hD'
    · exact hr s V ((hvo y s hs).symm.trans h)
  · by_cases hs : s = D.sid
    · subst hs; exact absurd ho h'
    · exact I.opened T ((tests y T).1 hT).1 s V ((hvo y s hs).symm.trans h) h'

theorem step_half (hN : Setting.Next F M) (hC : HalfReadsBelow F M) (I : Sound A keeps u) {D : Known F M} {g m t o}
    (ok : InOrder A u.1 (.half D g m t o)) : StepAgrees A keeps u (.half D g m t o) := by
  obtain ⟨V, hv, rfl, rfl, rfl, hlt, hle, hg⟩ := ok
  obtain ⟨rank, hr⟩ := I.ranked
  obtain ⟨-, hD, -, hVt, hVo⟩ := I.views _ V hv
  have ho : u.1.out V.D.sid = none := by
    by_contra h
    have := hVo h
    omega
  have hc := I.copy_none ho
  have hne := hr.ne hv
  have hcons (T) : V.Cons A T ↔ (V.D.setting A (nonces T) g).Cons t V.m.length V.U V.h V.m ((T V.D.sid).toward V.D.i) := by
    unfold View.Cons
    rcases hg with hm | ⟨rfl, hp⟩
    · rw [hm]; exact cons_nil ..
    · exact cons_prefix hC _ hp hVt ..
  let f (T : Sid → Omega M) := ((V.D.setting A (nonces T) g).inputs ((T V.D.sid).toward V.D.i)).myHalf
    ((V.D.setting A (nonces T) g).part ((T V.D.sid).toward V.D.i)) (runState V.m t) V.m.length
  let u' (y : Opening .commit) : Book F M × Copies M := (u.1.note A (.half V.D g V.m t V.m.length) y, u.2)
  have hv' (y) : (u' y).1.view V.D.sid = some { V with gOld := g, m := V.m ++ [y], t := t } := by
    simp only [u', Book.note]
    rw [update_self, hv]; rfl
  have hvo (y) (s) (hs : s ≠ V.D.sid) : (u' y).1.view s = u.1.view s :=
    note_view_ne _ (.half V.D g V.m t V.m.length) y hs
  have tests (y T) : Passes A (u' y) T ↔ Passes A u T ∧ f T = y := by
    refine passes_iff V.D.sid (hvo y) (fun _ _ => rfl) fun _ => ?_
    rw [test_view (u := u' y) hc (hv' y), test_view hc hv, hcons]
    exact cons_succ ..
  have law : (posterior A u).map f = halfLaw A V.D V.m.length := by
    refine I.law hN hr V.D.sid f _ (fun j hj hjr T ω => ?_) fun T _ => ?_
    · simp only [f]
      rw [setting_update V.D g T (fun x hx e => by have := hr _ V hv x hx; rw [e] at this; omega), update_of_ne hj.symm]
    · simp only [f, test_view hc hv, hcons, setting_update V.D g T hne, update_self]
      obtain ⟨T₀, hT₀⟩ := I.met
      have h0 := (hcons T₀).1 ((test_view hc hv T₀).1 (hT₀ _))
      have h1 := mass_ne_zero.1 (mass_old hN A V.D hD hne (nonces T₀) (nonces T) g t V.U V.h V.m hlt.le ▸
        mass_ne_zero.2 ⟨_, h0⟩)
      have := (hN _ (setting_ok A V.D (nonces T) g hD hne)).2 t _ V.U V.h V.m hlt h1
      rw [← map_toward V.D.i, Tools.givenMap, PMF.map_comp] at this
      refine Eq.trans ?_ this
      obtain ⟨ω₁, hω₁⟩ := h1
      have hsur : ∃ ω : Omega M, ω.toward V.D.i = ω₁ := ⟨(ω₁.1, ω₁.2, ω₁.2), by simp [Omega.toward]⟩
      obtain ⟨ω₂, rfl⟩ := hsur
      refine bind_congr_support _ fun ω hω => ?_
      have := given_passes (test := fun ω : Omega M => (V.D.setting A (nonces T) g).Cons t V.m.length V.U V.h V.m
        (ω.toward V.D.i)) (event_ne_zero_iff.2 ⟨ω₂, hω₁, PMF.mem_support_uniformOfFintype ω₂⟩) hω
      simp only [Function.comp_apply, half_of_cons this]
  obtain ⟨a, b⟩ := shown_step I f _ id u' law fun y _ => tests y
  refine ⟨fun Φ => (by simp only [answer, mean_pure]; rfl : _ = _).trans (a Φ), fun r hr' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
  refine ⟨fun s V' h => ?_, ⟨rank, fun s V' h => ?_⟩, b y hy, fun T hT s V' h h' => ?_, I.copies⟩
  · by_cases hs : s = V.D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      refine ⟨rfl, hD, ?_, ?_, fun h => absurd ho h⟩ <;> simp only [List.length_append, List.length_singleton] <;> omega
    · exact I.views s V' ((hvo y s hs).symm.trans h)
  · by_cases hs : s = V.D.sid
    · subst hs
      obtain rfl := Option.some.inj ((hv' y).symm.trans h)
      exact hr _ V hv
    · exact hr s V' ((hvo y s hs).symm.trans h)
  · by_cases hs : s = V.D.sid
    · subst hs; exact absurd ho h'
    · exact I.opened T ((tests y T).1 hT).1 s V' ((hvo y s hs).symm.trans h) h'

theorem step_free (hN : Setting.Next F M) (I : Sound A keeps u) {k : Sid} (ok : InOrder A u.1 (.free k)) :
    StepAgrees A keeps u (.free k) := by
  obtain ⟨hv, ho⟩ := ok
  obtain ⟨rank, hr⟩ := I.ranked
  have hc := I.copy_none ho
  have hoo (y) (s) (hs : s ≠ k) : (u.1.note A (.free k) y).out s = u.1.out s := note_out_ne _ (.free k) y hs
  have hviews (y) (s V) (h : (u.1.note A (.free k) y).view s = some V) : V.D.sid = s ∧ V.D.rq.plan.Ok ∧
      V.m.length ≤ V.D.total ∧ V.m.length ≤ V.t.length + 1 ∧ ((u.1.note A (.free k) y).out s ≠ none → V.m.length = V.D.total) := by
    have hs : s ≠ k := fun e => by rw [e] at h; exact absurd (hv.symm.trans h) (by simp)
    rw [hoo y s hs]; exact I.views s V h
  have hopen (y T) (hT : Passes A u T) (s V) (h : (u.1.note A (.free k) y).view s = some V)
      (h' : (u.1.note A (.free k) y).out s ≠ none) := by
    have hs : s ≠ k := fun e => by rw [e] at h; exact absurd (hv.symm.trans h) (by simp)
    exact I.opened T hT s V h (hoo y s hs ▸ h')
  cases keeps
  · let u' (y : Fields M) : Book F M × Copies M := (u.1.note A (.free k) y, u.2)
    have tests (y T) : Passes A (u' y) T ↔ Passes A u T := Iff.rfl
    refine ⟨drawn_step I _ _ u' (fun _ _ => rfl) tests, fun r hr' => ?_⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
    exact ⟨hviews y, ⟨rank, hr⟩, I.met, fun T hT => hopen y T hT, I.copies⟩
  · let u' (ω : Omega M) : Book F M × Copies M := (u.1.note A (.free k) ω.1, update u.2 k (some ω))
    have tests (y T) : Passes A (u' y) T ↔ Passes A u T ∧ T k = y := by
      refine passes_iff k (fun _ _ => rfl) (fun s hs => update_of_ne hs ..) fun _ => ?_
      rw [test_some (u := u' y) (update_self ..), test_none hc, hv]
      simp
    have law : (posterior A u).map (· k) = unif (Omega M) := by
      refine I.law hN hr k _ _ (fun j hj _ T ω => update_of_ne hj.symm ..) fun T _ => ?_
      rw [given_true _ fun ω => by rw [test_none hc, hv]; simp]
      simp only [update_self]
      exact PMF.map_id _
    obtain ⟨a, b⟩ := shown_step I (· k) _ Prod.fst u' law fun y _ => tests y
    refine ⟨fun Φ => (by simp only [answer, if_true, mean_pure] : _ = _).trans (a Φ), fun r hr' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
    refine ⟨hviews y.1, ⟨rank, hr⟩, b y hy, fun T hT => hopen y.1 T ((tests y T).1 hT).1, fun s => ?_⟩
    have := I.copies s
    by_cases hs : s = k
    · subst hs; simp [Book.note]
    · simpa [Book.note, hs] using this
end Nunatak.Engine.Posterior
