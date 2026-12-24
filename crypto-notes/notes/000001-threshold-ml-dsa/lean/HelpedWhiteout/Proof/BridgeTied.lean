import HelpedWhiteout.Proof.Base
/-! # Two programs at one fixed table, tied by a relation on their results -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Function
open scoped ENNReal
variable {Z Q α β γ δ σ : Type} {V : Z → Type} {R : Q → Type} {g : (z : Z) → V z}

theorem leaves_fixed {I : α → Prop} {p : Prog Z V α} (h : Leaves I p) : ∀ a ∈ (fixed g p).support, I a := by
  induction p with
  | ret a => intro b m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro b m; obtain ⟨c, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih c (h c) b m
  | ask z k ih => exact ih _ (h _)
theorem leaves_serve {I : α → Prop} {p : Prog Q R α} (h : Leaves I p) (k : (x : Q) → σ → Prog Z V (R x × σ)) (s : σ) :
    Leaves (fun r => I r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_bind (leaves_true (k x s)) fun r _ => ih r.1 (h r.1) r.2
theorem leaves_of_map {I : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves I (f <$> p)) : Leaves (fun a => I (f a)) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {I I' : α → Prop} {p : Prog Q R α} (h : Leaves I p) (i : ∀ a, I a → I' a) : Leaves I' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem avg_fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind, avg_bind]; rfl

variable (g) in
/-- A bound that holds on related results holds on the means. -/
def Tied (P : α → β → Prop) (p : Prog Z V α) (q : Prog Z V β) : Prop :=
  ∀ F F', (∀ a b, P a b → F a ≤ F' b) → avg (fixed g p) F ≤ avg (fixed g q) F'
variable {P P' : α → β → Prop} {p : Prog Z V α} {q : Prog Z V β}
theorem Tied.mono (h : Tied g P p q) (i : ∀ a b, P a b → P' a b) : Tied g P' p q := fun F F' e => h F F' fun a b c => e a b (i a b c)
theorem Tied.eval (h : NoDraw p) (h' : NoDraw q) (e : P (eval g p) (eval g q)) : Tied g P p q := fun F F' c => by
  rw [fixed_eval g h, fixed_eval g h', avg_pure, avg_pure]; exact c _ _ e
theorem Tied.pure {a : α} {b : β} (e : P a b) : Tied g P (pure a) (pure b) := .eval trivial trivial e
theorem Tied.bind {S : γ → δ → Prop} {f : α → Prog Z V γ} {f' : β → Prog Z V δ} (h : Tied g P p q)
    (h' : ∀ a b, P a b → Tied g S (f a) (f' b)) : Tied g S (p >>= f) (q >>= f') := fun F F' c => by
  rw [avg_fixed_bind, avg_fixed_bind]; exact h _ _ fun a b e => h' a b e F F' c
theorem Tied.map {S : γ → δ → Prop} {f : α → γ} {f' : β → δ} (h : Tied g (fun a b => S (f a) (f' b)) p q) :
    Tied g S (f <$> p) (f' <$> q) := h.bind fun _ _ e => .pure e
theorem Tied.draw {μ : PMF γ} {f : γ → Prog Z V α} {f' : γ → Prog Z V β} (h : ∀ c ∈ μ.support, Tied g P (f c) (f' c)) :
    Tied g P (.draw μ f) (.draw μ f') := fun F F' c => by
  simp only [fixed, avg_bind]; exact avg_le_avg fun a m => h a m F F' c
/-- What holds of each result on the left may join the relation. -/
theorem Tied.left {I : α → Prop} (h : Tied g P p q) (l : Leaves I p) : Tied g (fun a b => P a b ∧ I a) p q := fun F F' c =>
  (avg_le_avg fun a m => (if_pos (leaves_fixed l a m)).ge).trans <| h (fun a => if I a then F a else 0) F' fun a b e => by
    split_ifs with i
    exacts [c a b ⟨e, i⟩, zero_le]
theorem Tied.dead {D : α → Prop} (l : Leaves D p) : Tied g (fun a _ => D a) p q := fun F _ c =>
  (avg_le_avg fun a m => (avg_const (fixed g q) (F a)).ge.trans (avg_le_avg fun b _ => c a b (leaves_fixed l a m))).trans
    (avg_const ..).le
end HelpedWhiteout.Bridge
