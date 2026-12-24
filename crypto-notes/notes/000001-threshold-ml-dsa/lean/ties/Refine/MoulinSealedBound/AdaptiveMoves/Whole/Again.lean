import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Proof
/-! # The state of the code is the code run again, and a premise on one call suffices -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive (Setup Party)
open Refine.Moulin (Tables Rest Point)
variable {G : Setup} {α β γ : Type} {T : Site} {X : Tables} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}

/-- The stores are s, and each state is the code run again. -/
def Rerun (T : Site) (X : Tables) (s : Party G → Store G) (w : World X.K G) : Prop := w.store = s ∧ ∀ i, again T X i (s i) (w.taken i) = some (w.bench i)
theorem rerun_move {s w} (h : Rerun T X s w) (x) : ∀ z ∈ (fixed e (World.move T X x w)).support, Rerun T X s z.2 := fun z mz => by
  cases x with
  | ora | fn | spare | key => cases (PMF.mem_support_pure_iff ..).1 mz; exact h
  | step i run x =>
    obtain ⟨z', ez, hz⟩ := step_cases T X i run x w
    rw [ez] at mz
    cases (PMF.mem_support_pure_iff ..).1 mz
    obtain ⟨b, rfl⟩ | ⟨y, g, q, rfl⟩ := hz
    · exact h
    refine ⟨h.1, fun j => ?_⟩
    rw [h.1] at q
    by_cases a : j = i
    · subst a; simp only [stepped, update_self, Whole.again, h.2, Option.bind_some, q, Option.map_some]
    · simp only [stepped, update_of_ne a]; exact h.2 j
  | fall i =>
    rw [World.move] at mz
    split_ifs at mz
    · cases (PMF.mem_support_pure_iff ..).1 mz; exact h
    · rw [Hop.fixed_map] at mz
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mz
      exact h
theorem rerun_serve {R : Call G → Type} {mv : (x : Call G) → World X.K G → Spare G (R x × World X.K G)} {s}
    (hm : ∀ x w, Rerun T X s w → ∀ z ∈ (fixed e (mv x w)).support, Rerun T X s z.2) (p : Prog (Call G) R α) :
    ∀ w, Rerun T X s w → ∀ r ∈ (fixed e (p.serve mv w)).support, Rerun T X s r.2 := by
  induction p with
  | ret a => intro w h r m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih =>
    intro w h r m
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 (show r ∈ (q.bind fun b => fixed e ((k b).serve mv w)).support from m)
    exact ih b w h r m
  | ask x k ih =>
    intro w h r m
    have left : fixed e ((Prog.ask x k).serve mv w) = (fixed e (mv x w)).bind fun r => fixed e ((k r.1).serve mv r.2) := Hop.fixed_bind ..
    rw [left] at m
    obtain ⟨z, mz, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih z.1 z.2 (hm x w h z mz) r m
theorem determined_holds : Determined := fun G α T X e y => by
  refine ⟨fun A r m => (rerun_serve (fun x w h => rerun_move h x) _ _ ⟨rfl, fun _ => rfl⟩ r m).2, fun A r m => (rerun_serve (fun x w h z mz => ?_) _ _ ⟨rfl, fun _ => rfl⟩ r m).2⟩
  cases x with
  | fall i =>
    rw [move, Hop.fixed_map] at mz
    obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 mz
    exact rerun_move h _ u mu
  | ora x => exact rerun_move h (.ora x) z mz
  | fn x => exact rerun_move h (.fn x) z mz
  | spare x => exact rerun_move h (.spare x) z mz
  | key x => exact rerun_move h (.key x) z mz
  | step i run x => exact rerun_move h (.step i run x) z mz

theorem plain_mono {p : Prog Point Point.Ans β} : ∀ {m n}, Law.Plain (fun _ => true) p m → m ≤ n → Law.Plain (fun _ => true) p n := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw => exact fun h _ => h
  | ask z k ih => exact fun h u => ⟨h.1, h.2.1.trans_le u, fun r => ih r (h.2.2 r) (Nat.sub_le_sub_right u 1)⟩
theorem plain_bind {p : Prog Point Point.Ans β} {f : β → Prog Point Point.Ans γ} {n} (v : ∀ a, Law.Plain (fun _ => true) (f a) n) :
    ∀ {m}, Law.Plain (fun _ => true) p m → Law.Plain (fun _ => true) (p >>= f) (m + n) := by
  induction p with
  | ret a => exact fun _ => plain_mono (v a) (Nat.le_add_left ..)
  | draw => exact fun h => h
  | ask z k ih => exact fun h => ⟨h.1, by have := h.2.1; omega, fun r => plain_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem fromOnce_holds : FromOnce := fun G T K ρ one c h => by
  refine ⟨fun i s l => ?_, fun d i spare hedge seeds l => ?_⟩
  · induction l with
    | nil => trivial
    | cons x l ih => rw [List.length_cons, Nat.mul_succ]; exact plain_bind (fun b => h.1 i s b x) ih
  · induction l with
    | nil => intro b s _ e; cases e; rfl
    | cons x l ih =>
      intro b s sh e
      obtain ⟨b', e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, e₃, rfl⟩ := Option.map_eq_some_iff.1 e₂
      have sl : ∀ z ∈ l, Short z := fun z m => sh z (List.mem_cons_of_mem _ m)
      rw [fold, Hop.fixed_bind, ih b' sl e₁, PMF.pure_bind]
      exact h.2 d i spare hedge seeds l b' x y sl (sh x (List.mem_cons_self ..)) e₁ e₃
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
