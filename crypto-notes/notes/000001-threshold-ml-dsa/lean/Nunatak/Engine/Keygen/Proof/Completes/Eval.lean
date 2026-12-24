import Nunatak.Engine.Keygen.Statement.Game
import Common.Tools.Law
import Common.Tools.Prog
/-! # Running a party's program on fixed answers

A result that a program reaches under random oracles is a result that it reaches under some fixed functions. On fixed
answers, a party's program that draws nothing has one result, which `ev` computes. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

section General
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

/-- A result under random oracles from the table `T` is a result under some fixed functions that extend `T`. -/
theorem lazy_support (ν : (z : Q) → PMF (R z)) (p : Prog Q R α) (T : (z : Q) → Option (R z)) {a : α}
    (ha : a ∈ (lazy ν p T).support) : ∃ g : (z : Q) → R z, (∀ z v, T z = some v → g z = v) ∧ a ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp [e], ha⟩
  | draw l k ih =>
    obtain ⟨b, hb, hb'⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    obtain ⟨g, h1, h2⟩ := ih b T hb'
    exact ⟨g, h1, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h2⟩⟩
  | ask z k ih =>
    rw [lazy] at ha
    cases e : T z with
    | some v =>
      simp only [e] at ha
      obtain ⟨g, h1, h2⟩ := ih v T ha
      exact ⟨g, h1, by rw [fixed, h1 z v e]; exact h2⟩
    | none =>
      simp only [e] at ha
      obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      obtain ⟨g, h1, h2⟩ := ih v _ hv
      refine ⟨g, fun y w hy => h1 y w ?_, by rw [fixed, h1 z v (update_self ..)]; exact h2⟩
      rw [update_of_ne (by rintro rfl; simp [e] at hy), hy]

theorem fixed_seq (g : (z : Q) → R z) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _

theorem fixed_via (g : (z : Q') → R' z) (h : (x : Q) → R x) (k : (x : Q) → Prog Q' R' (R x))
    (e : ∀ x, fixed g (k x) = .pure (h x)) (p : Prog Q R α) : fixed g (p.via k) = fixed h p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext ih)
  | ask x f ih =>
    show fixed g (k x >>= fun r => (f r).via k) = fixed h (f (h x))
    rw [fixed_seq, e, PMF.pure_bind, ih]

/-- The result of a program on the answers `h`, or nothing if it draws. -/
def result (h : (x : Q) → R x) : Prog Q R α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask x k => result h (k (h x))

theorem result_seq (h : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    result h (p >>= f) = (result h p).bind fun a => result h (f a) := by
  induction p with
  | ret a => rfl
  | draw l k ih => rfl
  | ask x k ih => exact ih _

theorem fixed_of_result (h : (x : Q) → R x) (p : Prog Q R α) {a : α} (e : result h p = some a) : fixed h p = .pure a := by
  induction p with
  | ret b => cases e; rfl
  | draw l k ih => cases e
  | ask x k ih => exact ih _ e
end General

variable {G : FieldQ} {κ : Kem} {α β : Type}

/-- The result of a party's program on the answers `h`, or nothing if it stops or draws. -/
def ev (h : (x : PCall G κ) → x.Reply) (p : PProg G κ α) : Option α := (result h p.run).bind id

variable (h : (x : PCall G κ) → x.Reply)

theorem fixed_of_ev {p : PProg G κ α} {a : α} (e : ev h p = some a) : fixed h p.run = .pure (some a) := by
  refine fixed_of_result h _ ?_
  unfold ev at e
  cases e' : result h p.run with
  | none => simp [e'] at e
  | some o => simp only [e', Option.bind_some, id] at e; rw [e]

@[simp] theorem ev_pure (a : α) : ev h (pure a : PProg G κ α) = some a := rfl
@[simp] theorem ev_failure : ev h (failure : PProg G κ α) = none := rfl
@[simp] theorem ev_bind (p : PProg G κ α) (f : α → PProg G κ β) : ev h (p >>= f) = (ev h p).bind fun a => ev h (f a) := by
  unfold ev
  rw [OptionT.run_bind, Option.elimM, result_seq]
  rcases result h p.run with _ | _ | a <;> rfl
@[simp] theorem ev_map (f : α → β) (p : PProg G κ α) : ev h (f <$> p) = (ev h p).map f := by
  rw [← bind_pure_comp, ev_bind]; cases ev h p <;> rfl
@[simp] theorem ev_ask (x : Call G κ) : ev h (ask x) = some (h (.oracle x)) := rfl
@[simp] theorem ev_kem (x : PCall G κ) : ev h (kem x) = some (h x) := rfl
theorem ev_need {b : Prop} (hb : b) : ev h (need b) = some () := by unfold need; rw [if_pos hb]; rfl
theorem ev_mapM (f : α → PProg G κ β) (g : α → β) (l : List α) (e : ∀ a ∈ l, ev h (f a) = some (g a)) :
    ev h (l.mapM f) = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, ev_bind, e a (by simp), Option.bind_some, ev_bind, ih fun b hb => e b (by simp [hb])]; rfl

end Nunatak.Engine.Keygen.Honest
