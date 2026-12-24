import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Coupled
-- A copy of `Glaze.Centred.Proof.Plants.Ends` at the constants of ML-DSA-87.
/-! # Runs that may end early, and costs of calls -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common Classical Function
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Costs -/
/-- On each path inside the supports, the calls of the program cost at most `n` in all. -/
def Paid {α : Type} (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Paid c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Paid c (k r) (n - c x)
namespace Paid
variable {c : Q → ℕ} {c' : Q' → ℕ} {p : Prog Q R α} {m n : ℕ}
theorem mono (h : Paid c p m) (le : m ≤ n) : Paid c p n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (Nat.sub_le_sub_right le _)⟩
theorem bind {f : α → Prog Q R β} (h : Paid c p m) (hf : ∀ a, Paid c (f a) n) : Paid c (p >>= f) (m + n) := by
  induction p generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_left ..)
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem pure (a : α) : Paid c (pure a : Prog Q R α) n := trivial
theorem call {x : Q} (h : c x ≤ n) : Paid c (call x : Prog Q R _) n := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF α) : Paid c (sample l : Prog Q R α) n := fun _ _ => trivial
theorem first {f : α → Prog Q R β} (h : Paid c p n) (hf : ∀ a, Paid c (f a) 0) : Paid c (p >>= f) n := h.bind hf
theorem next {f : α → Prog Q R β} (h : Paid c p 0) (hf : ∀ a, Paid c (f a) n) : Paid c (p >>= f) n := (h.bind hf).mono (Nat.zero_add n).le
theorem map (f : α → β) (h : Paid c p n) : Paid c (f <$> p) n := h.first fun _ => trivial
theorem each {k : ℕ} {f : Fin k → Prog Q R α} (hf : ∀ i, Paid c (f i) n) : Paid c (each k f) (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ((hf 0).bind fun _ => (ih fun i => hf i.succ).first fun _ => pure _).mono (by rw [Nat.succ_mul]; omega)
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Paid c' (h x s) (c x)) (hp : Paid c p n) (s : σ) : Paid c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact ((hh x s).bind fun r => ih r.1 (hp.2 r.1) r.2).mono (by have := hp.1; omega)
theorem via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Paid c' (h x) (c x)) (hp : Paid c p n) : Paid c' (p.via h) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ((hh x).bind fun r => ih r (hp.2 r)).mono (by have := hp.1; omega)
theorem free (p : Prog Q R α) : Paid (fun _ => 0) p n := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
end Paid

/-! ## Runs -/
/-- A host whose answer may end the run with a verdict. -/
abbrev Host {Q : Type} (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (Bool ⊕ R x × σ)
def ends (h : Host R σ) : Prog Q R α → σ → PMF (Bool ⊕ α × σ)
  | .ret a, s => .pure (.inr (a, s))
  | .draw p k, s => p.bind fun b => ends h (k b) s
  | .ask x k, s => (h x s).bind fun r => r.elim (fun b => .pure (.inl b)) fun r => ends h (k r.1) r.2
/-- The mean of `E` at an early end and of `F` at the last step. -/
def val (h : Host R σ) (E : Bool → ℝ≥0∞) (p : Prog Q R α) (F : α × σ → ℝ≥0∞) (s : σ) : ℝ≥0∞ := mean (ends h p s) (Sum.elim E F)
/-- The host that a program `k` makes over the host `h`. -/
def atop (h : Host R' τ) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) : Host R (σ × τ) := fun x u =>
  (ends h (k x u.1) u.2).map (Sum.map id fun r => (r.1.1, r.1.2, r.2))
section Val
variable {h : Host R σ} {E : Bool → ℝ≥0∞} {F F' : α × σ → ℝ≥0∞} {G : β × σ → ℝ≥0∞} {s : σ}
theorem val_ret (a : α) : val h E (.ret a) F s = F (a, s) := mean_pure ..
theorem val_pure (a : α) : val h E (pure a) F s = F (a, s) := mean_pure ..
theorem val_draw (l : PMF β) (k : β → Prog Q R α) : val h E (.draw l k) F s = mean l fun b => val h E (k b) F s := mean_bind ..
theorem val_ask (x : Q) (k : R x → Prog Q R α) : val h E (.ask x k) F s = mean (h x s) (Sum.elim E fun r => val h E (k r.1) F r.2) :=
  (mean_bind ..).trans (congrArg _ (funext fun r => by cases r <;> [exact mean_pure ..; rfl]))
theorem val_seq (p : Prog Q R α) (f : α → Prog Q R β) : val h E (p >>= f) G s = val h E p (fun r => val h E (f r.1) G r.2) s := by
  induction p generalizing s with
  | ret a => exact (val_ret (F := fun r => val h E (f r.1) G r.2) a).symm
  | draw l k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b)).trans (val_draw ..).symm)
  | ask x k ih => exact (val_ask ..).trans ((congrArg _ (congrArg _ (funext fun (r : R x × σ) => ih r.1))).trans (val_ask ..).symm)
theorem val_map (f : α → β) (p : Prog Q R α) : val h E (f <$> p) G s = val h E p (fun r => G (f r.1, r.2)) s :=
  (val_seq p _).trans (congrArg (val h E p · s) (funext fun _ => val_ret _))
theorem val_sample (l : PMF α) : val h E (sample l) F s = mean l fun a => F (a, s) :=
  (val_draw ..).trans (congrArg _ (funext fun _ => val_ret _))
theorem val_call (x : Q) {F : R x × σ → ℝ≥0∞} : val h E (call x) F s = mean (h x s) (Sum.elim E F) :=
  (val_ask ..).trans (congrArg _ (congrArg _ (funext fun _ => val_ret _)))
theorem val_mono (p : Prog Q R α) (le : ∀ r, F r ≤ F' r) : val h E p F s ≤ val h E p F' s :=
  mean_mono _ fun r _ => by cases r <;> [exact le_rfl; exact le _]
/-- Only the results that the run can reach count. -/
theorem val_mono_on (p : Prog Q R α) (le : ∀ r, .inr r ∈ (ends h p s).support → F r ≤ F' r) : val h E p F s ≤ val h E p F' s :=
  mean_mono _ fun r hr => by cases r <;> [exact le_rfl; exact le _ hr]
theorem val_le (p : Prog Q R α) {e : ℝ≥0∞} (hE : ∀ b, E b ≤ e) (hF : ∀ r, F r ≤ e) : val h E p F s ≤ e :=
  mean_le _ fun r _ => by cases r <;> [exact hE _; exact hF _]
theorem val_add (p : Prog Q R α) (e : ℝ≥0∞) : val h E p (fun r => F r + e) s ≤ val h E p F s + e := by
  rw [val, val, ← mean_add_const]
  exact mean_mono _ fun r _ => by cases r <;> [exact le_self_add; exact le_rfl]
theorem val_mean (p : Prog Q R α) (l : PMF β) (F : β → α × σ → ℝ≥0∞) :
    val h E p (fun r => mean l (F · r)) s = mean l fun b => val h E p (F b) s := by
  simp only [val]; rw [mean_comm]
  exact congrArg _ (funext fun r => by cases r <;> [exact (mean_const ..).symm; rfl])
theorem mean_atop (h : Host R' τ) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (u : σ × τ) (F : R x × σ × τ → ℝ≥0∞) :
    mean (atop h k x u) (Sum.elim E F) = val h E (k x u.1) (fun r => F (r.1.1, r.1.2, r.2)) u.2 :=
  (mean_map ..).trans (congrArg _ (funext fun r => by cases r <;> rfl))
theorem val_serve (h : Host R' τ) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (F : (α × σ) × τ → ℝ≥0∞) (s : σ) (t : τ) :
    val h E (p.serve k s) F t = val (atop h k) E p (fun r => F ((r.1, r.2.1), r.2.2)) (s, t) := by
  induction p generalizing s t with
  | ret a => rw [val_ret]; exact val_ret ..
  | draw l f ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t)).trans (val_draw ..).symm)
  | ask x f ih =>
    rw [val_ask, mean_atop]
    exact (val_seq ..).trans (congrArg (val h E (k x s) · t) (funext fun r => ih r.1.1 r.1.2 r.2))
/-- A host that never ends the run. -/
theorem val_plain (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) :
    val (fun x s => (g x s).map .inr) E p F s = mean (lawWith g p s) F := by
  induction p generalizing s with
  | ret a => exact (val_ret _).trans (mean_pure ..).symm
  | draw l k ih => rw [val_draw, lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b)
  | ask x k ih => rw [val_ask, lawWith, mean_bind, mean_map]; exact congrArg _ (funext fun r => ih r.1)
/-- What each answer keeps holds at the last step. -/
theorem ends_inv {I : σ → Prop} (hh : ∀ x s r, I s → .inr r ∈ (h x s).support → I r.2) (p : Prog Q R α) (i : I s) :
    ∀ r, .inr r ∈ (ends h p s).support → I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact i
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b i r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases y with b | y
    · cases (PMF.mem_support_pure_iff ..).1 hb
    · exact ih y.1 (hh x s y i hy) r hb
end Val

/-! ## One program under two hosts -/
section Two
variable {h : Host R σ} {h' : Host R τ} {E : Bool → ℝ≥0∞} {c : Q → ℕ} {p : Prog Q R α} {n : ℕ}
/-- A simulation along a relation with a budget, where `pot` pays for what is to come. -/
theorem follows {I : ℕ → σ → τ → Prop} {pot : ℕ → σ → τ → ℝ≥0∞} {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (hE : ∀ b, E b ≤ 1) (hF : ∀ r, F r ≤ 1)
    (last : ∀ n a s t, I n s t → F (a, s) ≤ F' (a, t) + pot n s t)
    (step : ∀ x n s t (G : R x × σ → ℝ≥0∞) (G' : R x × τ → ℝ≥0∞), c x ≤ n → I n s t → (∀ r, G r ≤ 1) →
      (∀ a s' t', I (n - c x) s' t' → G (a, s') ≤ G' (a, t') + pot (n - c x) s' t') →
      mean (h x s) (Sum.elim E G) ≤ mean (h' x t) (Sum.elim E G') + pot n s t)
    (hp : Paid c p n) {s t} (i : I n s t) : val h E p F s ≤ val h' E p F' t + pot n s t := by
  induction p generalizing n s t with
  | ret a => rw [val_ret, val_ret]; exact last _ _ _ _ i
  | draw l k ih => rw [val_draw, val_draw, ← mean_add_const]; exact mean_mono _ fun b hb => ih b (hp b hb) i
  | ask x k ih =>
    rw [val_ask, val_ask]
    exact step x n s t _ _ hp.1 i (fun _ => val_le _ hE hF) fun a _ _ i' => ih a (hp.2 a) i'
variable {Φ : ℕ → τ → (σ → ℝ≥0∞) → ℝ≥0∞} {Good : ℕ → τ → Prop} {F : α → ℝ≥0∞}
/-- The value under `h'` lies below `Φ` of the values under `h`, such as a mean over secrets of the least value at a state that fits, plus a potential. -/
theorem below (hE : ∀ b, E b ≤ 1) (hF : ∀ a, F a ≤ 1) (last : ∀ n t e, Good n t → e ≤ 1 → e ≤ Φ n t fun _ => e)
    (draw : ∀ n t (β : Type) (l : PMF β) (f : β → σ → ℝ≥0∞), Good n t → mean l (fun b => Φ n t (f b)) ≤ Φ n t fun s => mean l (f · s))
    (step : ∀ x n t (f : R x × σ → ℝ≥0∞) (g : R x × τ → ℝ≥0∞), c x ≤ n → Good n t → (∀ r, f r ≤ 1) → (∀ r, g r ≤ 1) →
      (∀ a t', Good (n - c x) t' → g (a, t') ≤ Φ (n - c x) t' fun s => f (a, s)) →
      mean (h' x t) (Sum.elim E g) ≤ Φ n t fun s => mean (h x s) (Sum.elim E f))
    (hp : Paid c p n) {t} (i : Good n t) : val h' E p (F ·.1) t ≤ Φ n t (val h E p (F ·.1)) := by
  induction p generalizing n t with
  | ret a => rw [val_ret, show val h E (.ret a) (F ·.1) = fun _ => F a from funext fun _ => val_ret _]; exact last _ _ _ i (hF a)
  | draw l k ih =>
    rw [val_draw, show val h E (.draw l k) (F ·.1) = fun s => mean l fun b => val h E (k b) (F ·.1) s from funext fun _ => val_draw ..]
    exact (mean_mono _ fun b hb => ih b (hp b hb) i).trans (draw _ _ _ _ _ i)
  | ask x k ih =>
    rw [val_ask, show val h E (.ask x k) (F ·.1) = fun s => mean (h x s) (Sum.elim E fun r => val h E (k r.1) (F ·.1) r.2) from funext fun _ => val_ask ..]
    exact step x n t _ _ hp.1 i (fun _ => val_le _ hE fun _ => hF _) (fun _ => val_le _ hE fun _ => hF _) fun a _ i' => ih a (hp.2 a) i'
/-- The other way: `Φ` of the values under `h` lies below the value under `h'` and a potential. -/
theorem above {pot : ℕ → τ → ℝ≥0∞} (hE : ∀ b, E b ≤ 1) (hF : ∀ a, F a ≤ 1) (last : ∀ n t e, Good n t → e ≤ 1 → Φ n t (fun _ => e) ≤ e + pot n t)
    (draw : ∀ n t (β : Type) (l : PMF β) (f : β → σ → ℝ≥0∞), Good n t → Φ n t (fun s => mean l (f · s)) ≤ mean l fun b => Φ n t (f b))
    (step : ∀ x n t (f : R x × σ → ℝ≥0∞) (g : R x × τ → ℝ≥0∞), c x ≤ n → Good n t → (∀ r, f r ≤ 1) → (∀ r, g r ≤ 1) →
      (∀ a t', Good (n - c x) t' → Φ (n - c x) t' (fun s => f (a, s)) ≤ g (a, t') + pot (n - c x) t') →
      Φ n t (fun s => mean (h x s) (Sum.elim E f)) ≤ mean (h' x t) (Sum.elim E g) + pot n t)
    (hp : Paid c p n) {t} (i : Good n t) : Φ n t (val h E p (F ·.1)) ≤ val h' E p (F ·.1) t + pot n t := by
  induction p generalizing n t with
  | ret a => rw [val_ret, show val h E (.ret a) (F ·.1) = fun _ => F a from funext fun _ => val_ret _]; exact last _ _ _ i (hF a)
  | draw l k ih =>
    rw [val_draw, show val h E (.draw l k) (F ·.1) = fun s => mean l fun b => val h E (k b) (F ·.1) s from funext fun _ => val_draw .., ← mean_add_const]
    exact (draw _ _ _ _ _ i).trans (mean_mono _ fun b hb => ih b (hp b hb) i)
  | ask x k ih =>
    rw [val_ask, show val h E (.ask x k) (F ·.1) = fun s => mean (h x s) (Sum.elim E fun r => val h E (k r.1) (F ·.1) r.2) from funext fun _ => val_ask ..]
    exact step x n t _ _ hp.1 i (fun _ => val_le _ hE fun _ => hF _) (fun _ => val_le _ hE fun _ => hF _) fun a _ i' => ih a (hp.2 a) i'
end Two

/-! ## Distributions that are near -/
/-- No test with values in `[0, 1]` gains more than `ε`. -/
def Near (ε : ℝ≥0∞) (p p' : PMF α) : Prop := ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) → mean p F ≤ mean p' F + ε
theorem Near.symm {ε} {p p' : PMF α} (h : Near ε p p') : Near ε p' p := fun F le => by
  have one (l : PMF α) : mean l F + mean l (fun a => 1 - F a) = 1 := by
    rw [← mean_add]; exact (congrArg _ (funext fun a => add_tsub_cancel_of_le (le a))).trans (mean_const ..)
  refine (ENNReal.add_le_add_iff_right (a := mean p' fun a => 1 - F a) (mean_ne_top _ fun _ => tsub_le_self)).1 ?_
  rw [one, add_assoc, add_comm ε]
  exact (one p).ge.trans (add_le_add_right (h _ fun _ => tsub_le_self) _)
theorem Near.trans {ε ε'} {p p' p'' : PMF α} (h : Near ε p p') (h' : Near ε' p' p'') : Near (ε' + ε) p p'' := fun F le =>
  (h F le).trans (by rw [← add_assoc]; exact add_le_add_left (h' F le) _)

end Glaze.Game.Generated.Plants
