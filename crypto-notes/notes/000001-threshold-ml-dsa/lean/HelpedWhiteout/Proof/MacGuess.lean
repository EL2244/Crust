import Common.Hops.Proof.On
import Common.Tools.Mean
import Common.Tools.Prog
/-! # A test of a cell that nobody has read passes by a guess alone -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Function
open scoped ENNReal
variable {I Q Z α σ τ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- Points that a program does not call keep their entries. -/
theorem lazyT_avoid {c : Z → Bool} {p : Prog Z V α} (h : Law.Calls c p 0) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, ∀ z, c z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  | draw q k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b (h b hb) T r hr
  | ask x k ih =>
    intro r hr z hz
    have n (v) : Law.Calls c (k v) 0 := by simpa using h.2 v
    cases e : T x with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (n v) T r hr z hz
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      refine (ih v (n v) _ r hr z hz).trans (update_of_ne (fun e' => ?_) _ _)
      have := h.1; subst e'; simp [hz] at this

variable (h : (x : Q) → σ → Prog Z V (R x × σ)) (h' : (x : Q) → τ → Prog Z V (R x × τ)) (π : τ → σ) (hid : τ → Z → Prop)
/-- The hosts agree, and the cells that stay hidden were hidden before and are not read. -/
def Alike (x : Q) (t : τ) : Prop := h x (π t) = (fun r => (r.1, π r.2)) <$> h' x t ∧
  ∃ c : Z → Bool, Law.Calls c (h' x t) 0 ∧ Leaves (fun r => ∀ z, hid r.2 z → hid t z ∧ c z) (h' x t)
/-- Both hosts read a hidden cell. The right one gives a fixed reply, and the left one gives another with chance at most `ε`. -/
def Guess (ε : ℝ≥0∞) (x : Q) (t : τ) : Prop := ∃ (z : Z) (f : V z → R x) (r₀ : R x), hid t z ∧
  h x (π t) = (fun v => (f v, π t)) <$> call z ∧ h' x t = (fun _ => (r₀, t)) <$> call z ∧ mean (ν z) (fun v => ind (f v ≠ r₀)) ≤ ε
variable {ν h h' π hid} {o : Q → Bool} {ε : ℝ≥0∞}
theorem guess_run (step : ∀ x t, Alike h h' π hid x t ∨ o x ∧ Guess ν h h' π hid ε x t) (l : α → σ → Prog Z V Bool) (p : Prog Q R α) :
    ∀ n t T, Law.Calls o p n → (∀ z, hid t z → T z = none) → lazy ν (p.serve h (π t) >>= fun r => l r.1 r.2) T true ≤
      lazy ν (p.serve h' t >>= fun r => l r.1 (π r.2)) T true + n * ε := by
  induction p with
  | ret a => exact fun n t T _ _ => le_self_add
  | draw q k ih =>
    intro n t T c i
    refine (bind_true _ _).trans_le (le_of_le_of_eq (mean_mono q fun b hb => ih b n t T (c b hb) i) ?_)
    exact (mean_add_const ..).trans (congrArg (· + n * ε) (bind_true ..).symm)
  | ask x k ih =>
    intro n t T c i
    simp only [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]
    rcases step x t with ⟨e, m, a, b⟩ | ⟨ox, z, f, r₀, hz, e, e', small⟩
    · rw [e, bind_map_left, lazy_bind, lazy_bind, bind_true, bind_true, avg_eq_mean, avg_eq_mean, ← mean_add_const]
      refine mean_mono _ fun r hr => (ih r.1.1 _ r.1.2 r.2 (c.2 _) fun z hz => ?_).trans (by gcongr; omega)
      have := leaves_of_path b r hr z hz
      exact (lazyT_avoid ν a T r hr z this.2).trans (i z this.1)
    · have l1 : 1 ≤ n := by simpa [ox] using c.1
      have c' : Law.Calls o (k r₀) (n - 1) := by simpa [ox] using c.2 r₀
      rw [e, e', bind_map_left, bind_map_left, extra, ← Prog.ask_eq, lazy_ask_none _ (i z hz), bind_true, avg_eq_mean]
      refine (mean_le_add_bad (ν z) (B := fun v => f v ≠ r₀) (g' := fun v => lazy ν ((k r₀).serve h (π t) >>= fun r => l r.1 r.2)
        (update T z (some v)) true) (fun _ => PMF.coe_le_one ..) fun v _ e => by rw [not_not.1 e]).trans ?_
      rw [← avg_eq_mean, ← bind_true, fill _ (i z hz)]
      refine (add_le_add (ih r₀ _ t T c' i) small).trans (le_of_eq ?_)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l1
      rw [add_assoc, Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul]
theorem mean_guess {T : Type} [Fintype T] [Nonempty T] (v : T) {P : T → Prop} (h : ∀ u, P u → u = v) :
    mean (unif T) (fun u => ind (P u ≠ False)) ≤ (Fintype.card T : ℝ≥0∞)⁻¹ :=
  (mean_ind_mono _ fun u _ e => h u (by simpa using e)).trans ((mean_ind_eq _ v).trans (unif_apply v)).le
theorem toReal_guess {a b : ℝ≥0∞} {n k : ℕ} (hb : b ≠ ⊤) (hk : 0 < k) (h : a ≤ b + n * (k : ℝ≥0∞)⁻¹) :
    a.toReal ≤ b.toReal + n / k := by
  have := toReal_le_add hb (ENNReal.mul_ne_top (by simp) (by simpa using hk.ne')) h
  simpa [div_eq_mul_inv] using this
end HelpedWhiteout
