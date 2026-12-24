import Stateless.Steps.Proof.Realizes.Price
/-! # A request adds at most one test

Under the ideal answers an operation logs a test only if it is a test of a MAC and answers that it failed. Such an answer ends the
request. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Function Common
open Nunatak.Engine (B32 B64)

variable {P : Setup} {α β : Type}
/-- The count of logged tests. -/
def logged (g : Log P × Kept P) : ℕ := g.1.tests.length + g.1.etaTests.length
/-- From a state with at most `L` logged tests, each path ends with a result and a state that meet `Φ`. -/
def From (L : ℕ) (p : Step P α) (Φ : α → Log P × Kept P → Prop) : Prop :=
  ∀ g, logged g ≤ L → Leaves (fun r => Φ r.1 r.2) (p.run g)
/-- The step logs no test, and its result meets `T`. -/
abbrev Quiet (L : ℕ) (p : Step P α) (T : α → Prop := fun _ => True) : Prop := From L p fun a g => logged g ≤ L ∧ T a
variable {L : ℕ} {T : α → Prop} {Φ : β → Log P × Kept P → Prop}
theorem leaves_seq {Q : Type} {R : Q → Type} {T : α → Prop} {U : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (h : Leaves T p) (hf : ∀ a, T a → Leaves U (f a)) : Leaves U (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
namespace From
theorem bind {p : Step P α} {f : α → Step P β} (h : Quiet L p T) (hf : ∀ a, T a → From L (f a) Φ) : From L (p >>= f) Φ :=
  fun g e => leaves_seq (h g e) fun r e' => hf r.1 e'.2 r.2 e'.1
theorem ite {e : Prop} [Decidable e] {p p' : Step P β} (h : From L p Φ) (h' : From L p' Φ) : From L (if e then p else p') Φ := by
  split <;> assumption
theorem pure (a : α) : Quiet L (Pure.pure a : Step P α) := fun _ e => ⟨e, trivial⟩
theorem lift (p : OnBase P α) : Quiet L (liftM p : Step P α) := fun g e => by
  rw [st_lift, ← bind_pure_comp]; exact leaves_seq (leaves_true p) fun _ _ => ⟨e, trivial⟩
theorem map {p : Step P α} {f : α → β} (h : Quiet L p) : Quiet L (f <$> p) := by
  rw [← bind_pure_comp]; exact bind h fun _ _ => pure _
theorem read {p : OnBase P α} {f : α → Step P β} (h : ∀ a, From L (f a) Φ) : From L (liftM p >>= f) Φ :=
  bind (lift p) fun a _ => h a
theorem get {f : Log P × Kept P → Step P β} (h : ∀ g, logged g ≤ L → From L (f g) Φ) : From L (get >>= f) Φ :=
  fun g e => h g e g e
theorem set {g : Log P × Kept P} {f : Unit → Step P β} (h : From L (f ()) Φ) (e : logged g ≤ L) : From L (set g >>= f) Φ :=
  fun _ _ => h g e
theorem modify {u : Log P × Kept P → Log P × Kept P} {f : Unit → Step P β} (h : From L (f ()) Φ)
    (e : ∀ g, logged (u g) = logged g := by exact fun _ => by simp only [logged]) : From L (modify u >>= f) Φ := fun g l => h _ ((e g).le.trans l)
theorem clash {f : Unit → Step P β} (h : From L (f ()) Φ) : From L (clash >>= f) Φ := modify h
theorem of_quiet {p : Step P α} {b : α → ℕ} (h : Quiet L p) : From L p fun a g => logged g ≤ L + b a :=
  fun g e => by simpa using leaves_seq (h g e) (f := Pure.pure) fun r e' => e'.1.trans le_self_add
end From

variable (J : Party) (held : Held P) (k k₁ k₂ : KeyName) (V V₀ VP : B64)
theorem quiet_padOf (i l : Party) (b : Body P) : Quiet L (padOf J held i l V b) :=
  .ite (.pure _) (.read fun _ => .get fun _ _ => .modify (.pure _))
theorem quiet_viewOf (y : Place) (sh : Planes) : Quiet L (viewOf J held y V V₀ k sh) :=
  .ite (.lift _) (.read fun _ => .read fun _ => .get fun _ e => .ite (.set (.pure _) e) (.ite (.pure _) (.clash (.pure _))))
theorem quiet_proveAt (T₁ T₂ : Side) : Quiet L (proveAt J held k₁ k₂ V₀ VP T₁ T₂) := by
  refine .ite (.lift _) (.get fun _ _ => ?_)
  split
  · exact .ite (.pure _) (.clash (.pure _))
  · exact .ite (.ite (.read fun _ => .modify (.pure _)) (.read fun _ => .modify (.modify (.pure _)))) (.clash (.pure _))
theorem quiet_firstAt (c : Coins P) (T : Side) : Quiet L (firstAt J held k₁ VP c T) := by
  refine .ite (.lift _) (.get fun _ _ => ?_)
  split
  exacts [.ite (.pure _) (.clash (.pure _)), .clash (.pure _)]
theorem quiet_secondAt (ms : Levels P) (T : Side) : Quiet L (secondAt J held k₂ V₀ VP ms T) := by
  refine .ite (.lift _) (.get fun _ _ => ?_)
  split
  exacts [.ite (.pure _) (.clash (.pure _)), .clash (.pure _)]
/-- An answer logs at most the tests that its price counts. -/
theorem from_answer {Memo : Type} (x : Core P) :
    From L (answer J held x) fun a g => logged g ≤ L + price (Memo := Memo) 0 0 0 1 (.inl x) a := by
  cases x
  case check =>
    refine .ite (.of_quiet (.pure _)) (.read fun _ => .get fun _ _ => .ite (.of_quiet (.pure _)) fun g e => ?_)
    simp only [logged] at e; show logged _ ≤ _; simp [logged, price]; omega
  case etaCheck =>
    refine .ite (.of_quiet (.pure _)) (.get fun _ _ => ?_)
    split
    · exact .of_quiet (.clash (.pure _))
    split
    · exact .of_quiet (.map (.lift _))
    · intro g e
      simp only [logged] at e; show logged _ ≤ _; simp [logged, price]; omega
  all_goals refine .of_quiet ?_
  case ro => exact .lift _
  case stream => exact .ite (.lift _) (.pure _)
  case issue => exact .ite (.pure _) (.read fun _ => .modify (.pure _))
  case «seal» | «unseal» => exact .map (quiet_padOf J held _ _ _ _)
  case etaMac =>
    refine .ite (.pure _) (.read fun _ => .read fun _ => .get fun _ _ => ?_)
    split
    · exact .modify (.pure _)
    split
    exacts [.pure _, .clash (.pure _)]
  case proveD => exact quiet_proveAt J held _ _ _ _ _ _
  case proveE => exact .bind (quiet_viewOf J held _ _ _ _ _) fun _ _ => .map (quiet_proveAt J held _ _ _ _ _ _)
  case first => exact quiet_firstAt J held _ _ _ _
  case secondD => exact quiet_secondAt J held _ _ _ _ _
  case secondE => exact .bind (quiet_viewOf J held _ _ _ _ _) fun _ _ => .map (quiet_secondAt J held _ _ _ _ _)
/-- **A request ends at its first refused test.** -/
theorem fewTests : FewTests := by
  intro P Memo τ α F settle A H pk J held Cl e t p n hn r hr
  have := costs_play (a := 0) (u := 0) (k := 0) (δ := 1) (c := 0) F settle A H pk J (.inl rfl) hn
  have step (x : Op P Memo) (u : St P × τ) (r) (hr : r ∈ (world (ideal J held Cl) e x u).support) :
      logged r.2.1.1 ≤ logged u.1.1 + price 0 0 0 1 x r.1 := by
    rcases x with x | x
    · obtain ⟨r₁, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨r₂, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
      exact lawWith_leaves (from_answer J held x u.1.1 le_rfl) _ r₂ h₂
    · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact le_self_add
  obtain ⟨m, hm, le⟩ := Pays.law (μ := fun u : St P × τ => logged u.1.1) step this _ r hr
  have : logged (St.init (P := P)).1 = 0 := rfl
  simp only [logged] at le this
  omega
end Stateless.Steps.Ops
