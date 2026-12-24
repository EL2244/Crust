import Common.Oracle
/-! # Programs at fixed oracles

At fixed oracles a program is a distribution on its results. These lemmas compute that distribution through the ways in
which programs are put together. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Function Common

variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

@[simp] theorem Pg.ret_bind (a : α) (k : α → Prog Q R β) : (Prog.ret a >>= k) = k a := rfl
@[simp] theorem Pg.draw_bind {γ : Type} (p : PMF γ) (f : γ → Prog Q R α) (k : α → Prog Q R β) :
    (Prog.draw p f >>= k) = Prog.draw p fun b => f b >>= k := rfl
@[simp] theorem Pg.ask_bind (x : Q) (f : R x → Prog Q R α) (k : α → Prog Q R β) :
    (Prog.ask x f >>= k) = Prog.ask x fun r => f r >>= k := rfl
@[simp] theorem Pg.bind_ret_left (a : α) (k : α → Prog Q R β) : Prog.bind (Prog.ret a) k = k a := rfl
@[simp] theorem Pg.pure_eq (a : α) : (pure a : Prog Q R α) = Prog.ret a := rfl
theorem Pg.map_eq (f : α → β) (p : Prog Q R α) : f <$> p = p >>= fun a => Prog.ret (f a) := rfl
theorem Pg.bind_assoc {γ : Type} (p : Prog Q R α) (k : α → Prog Q R β) (k' : β → Prog Q R γ) :
    (p >>= k >>= k') = p >>= fun a => k a >>= k' := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem Pg.bind_ret (p : Prog Q R α) : (p >>= Prog.ret) = p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
@[simp] theorem call_bind (x : Q) (k : R x → Prog Q R β) : (call x >>= k) = Prog.ask x k := rfl
@[simp] theorem sample_bind (p : PMF α) (k : α → Prog Q R β) : (sample p >>= k) = Prog.draw p k := rfl

variable (g : (x : Q) → R x)
@[simp] theorem fixed_ret (a : α) : fixed g (Prog.ret a : Prog Q R α) = PMF.pure a := rfl
@[simp] theorem fixed_draw {γ : Type} (p : PMF γ) (f : γ → Prog Q R α) :
    fixed g (Prog.draw p f) = p.bind fun b => fixed g (f b) := rfl
@[simp] theorem fixed_ask (x : Q) (f : R x → Prog Q R α) : fixed g (Prog.ask x f) = fixed g (f (g x)) := rfl
theorem fixed_bind (p : Prog Q R α) (k : α → Prog Q R β) : fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => simp
  | draw p f ih => simp only [Pg.draw_bind, fixed_draw, ih, PMF.bind_bind]
  | ask x f ih => simp only [Pg.ask_bind, fixed_ask, ih]
@[simp] theorem fixed_bind' (p : Prog Q R α) (k : α → Prog Q R β) : fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) :=
  fixed_bind g p k
theorem fixed_map (f : α → β) (p : Prog Q R α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [Pg.map_eq, fixed_bind]; simp [PMF.map]; rfl

/-- Under a host with fixed answers and no state, the distribution is that of `fixed`. -/
theorem lawWith_fixed (p : Prog Q R α) :
    lawWith (fun x (_ : Unit) => PMF.pure (g x, ())) p () = (fixed g p).map fun a => (a, ()) := by
  induction p with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw p f ih => simp [lawWith, ih, PMF.map_bind]
  | ask x f ih => simp [lawWith, ih]
theorem Env.law_fixed (p : Prog Q R α) : (Env.fixed g).law p = Common.fixed g p := by
  simp only [Env.law, Env.fixed, PMF.pure_bind, lawWith_fixed, PMF.map_comp]
  exact PMF.map_id _
theorem Env.Pr_fixed (p : Prog Q R Prop) : (Env.fixed g).Pr p = (Common.fixed g p True).toReal := by
  simp [Env.Pr, Env.law_fixed]

/-- A result of a sequence is possible exactly when some possible result of the first part makes it possible in the
rest. -/
theorem mem_support_fixed_bind {p : Prog Q R α} {k : α → Prog Q R β} {b : β} :
    b ∈ (fixed g (p >>= k)).support ↔ ∃ a ∈ (fixed g p).support, b ∈ (fixed g (k a)).support := by
  simp [fixed_bind]
/-- A proposition that each possible result makes true has chance 1. -/
theorem fixed_true_of_support {p : Prog Q R Prop} (h : ∀ a ∈ (fixed g p).support, a) : fixed g p True = 1 := by
  rw [PMF.apply_eq_one_iff]
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx; exact eq_true (h x hx)
  · rintro rfl
    obtain ⟨b, hb⟩ := (fixed g p).support_nonempty
    rwa [← eq_true (h b hb)]

/-- At fixed oracles, independent draws may be taken in any order: draw the `j`-th first. -/
theorem fixed_each_swap {α : Type} : ∀ {n : ℕ} (f : Fin n → Prog Q R α) (j : Fin n),
    fixed g (each n f) = (fixed g (f j)).bind fun a => fixed g (each n fun i => if i = j then Prog.ret a else f i)
  | 0, _, j => j.elim0
  | n + 1, f, j => by
    have e : ∀ (h : Fin (n + 1) → Prog Q R α), fixed g (each (n + 1) h) =
        (fixed g (h 0)).bind fun a => (fixed g (each n fun i => h i.succ)).bind fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → α) := by
      intro h
      show fixed g (h 0 >>= fun a => each n (fun i => h i.succ) >>= fun w => Prog.ret (Fin.cons a w : Fin (n + 1) → α)) = _
      rw [fixed_bind]; congr 1; funext a; rw [fixed_bind]; rfl
    rw [e]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [e, if_true, fixed_ret, PMF.pure_bind, Fin.succ_ne_zero, if_false]
    · rw [fixed_each_swap (fun i => f i.succ) j]
      simp only [e, Fin.succ_inj, (Fin.succ_ne_zero j).symm, if_false, PMF.bind_bind]
      rw [PMF.bind_comm]

/-- Each possible result at fixed oracles meets what every result of the program meets. -/
theorem leaves_support {P : α → Prop} (p : Prog Q R α) (h : Leaves P p) (a : α) (ha : a ∈ (fixed g p).support) : P a := by
  induction p with
  | ret b => simp at ha; subst ha; exact h
  | draw p f ih =>
    rw [fixed_draw, PMF.mem_support_bind_iff] at ha
    obtain ⟨b, -, hb⟩ := ha; exact ih b (h b) hb
  | ask x f ih => exact ih _ (h _) ha

theorem bind_congr_support {α β : Type} (p : PMF α) (f f' : α → PMF β) (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
/-- A program that draws nothing gives one result at fixed oracles. -/
theorem fixed_noDraw (p : Prog Q R α) (h : NoDraw p) : ∃ a, fixed g p = PMF.pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
end Common.Threshold.Witness
