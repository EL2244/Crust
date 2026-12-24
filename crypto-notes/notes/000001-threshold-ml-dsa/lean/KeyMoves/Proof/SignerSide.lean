import Common.Ladder.Statement.Interleave
import Common.Tools.Law
import Common.Tools.Ratio

/-! # Hosts side by side, and programs that are cut at a count -/
noncomputable section
namespace ManyBooks
open Common Common.Ladder Function Classical
open scoped ENNReal

section One
variable {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (ok : σ → Prop)
/-- The chance that the program returns a true value and the last state is fine. -/
def worth (D : Prog Q R Prop) (s : σ) : ℝ≥0∞ := mean (lawWith h D s) fun r => ind (r.1 ∧ ok r.2)
theorem worth_ret (a : Prop) (s : σ) : worth h ok (.ret a) s = ind (a ∧ ok s) := mean_pure ..
theorem worth_draw {β : Type} (p : PMF β) (k : β → Prog Q R Prop) (s : σ) : worth h ok (.draw p k) s = mean p fun b => worth h ok (k b) s := mean_bind ..
theorem worth_ask (x : Q) (k : R x → Prog Q R Prop) (s : σ) : worth h ok (.ask x k) s = mean (h x s) fun r => worth h ok (k r.1) r.2 := mean_bind ..
theorem worth_ne_top (D : Prog Q R Prop) (s : σ) : worth h ok D s ≠ ⊤ := mean_ind_ne_top _ _
/-- The program stops with a false value before a call that passes `a` marked calls or `n` calls in all. -/
def cut (o : Q → Bool) : Prog Q R Prop → ℕ × ℕ → Prog Q R Prop
  | .ret a, _ => .ret a
  | .draw p k, c => .draw p fun b => cut o (k b) c
  | .ask x k, c => if (o x).toNat ≤ c.1 ∧ 1 ≤ c.2 then .ask x fun r => cut o (k r) (c.1 - (o x).toNat, c.2 - 1) else .ret False
theorem cut_calls (o : Q → Bool) (D : Prog Q R Prop) (c : ℕ × ℕ) : Law.Calls o (cut o D c) c.1 ∧ Law.Calls (fun _ => true) (cut o D c) c.2 := by
  induction D generalizing c with
  | ret a => exact ⟨trivial, trivial⟩
  | draw p k ih => exact ⟨fun b _ => (ih b c).1, fun b _ => (ih b c).2⟩
  | ask x k ih =>
    rw [cut]; split_ifs with e
    exacts [⟨⟨e.1, fun r => (ih r _).1⟩, e.2, fun r => (ih r _).2⟩, ⟨trivial, trivial⟩]
theorem cut_le (o : Q → Bool) (D : Prog Q R Prop) (c : ℕ × ℕ) (s : σ) : worth h ok (cut o D c) s ≤ worth h ok D s := by
  induction D generalizing c s with
  | ret a => exact le_rfl
  | draw p k ih => rw [cut, worth_draw, worth_draw]; exact mean_mono _ fun b _ => ih b c s
  | ask x k ih =>
    rw [cut]; split_ifs
    · rw [worth_ask, worth_ask]; exact mean_mono _ fun r _ => ih _ _ _
    · rw [worth_ret, ind_neg fun e => e.1]; exact zero_le
/-- Each marked call costs one factor. -/
theorem worth_ratio {h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {c : ℝ≥0∞} (c1 : 1 ≤ c) (e : ∀ x s, RatioLe (c ^ (o x).toNat) (h x s) (h' x s))
    {D : Prog Q R Prop} {n : ℕ} (hD : Law.Calls o D n) (s : σ) : worth h ok D s ≤ c ^ n * worth h' ok D s := by
  induction D generalizing n s with
  | ret a => exact le_mul_of_one_le_left zero_le (one_le_pow₀ c1)
  | draw p k ih => rw [worth_draw, worth_draw, ← mean_mul]; exact mean_mono _ fun b hb => ih b (hD b hb) s
  | ask x k ih =>
    rw [worth_ask, worth_ask]
    refine (mean_mono _ fun r _ => ih r.1 (hD.2 _) r.2).trans ?_
    rw [mean_mul]
    refine (mul_le_mul_right (mean_law_le (e x s) _) _).trans_eq ?_
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD.1]
end One

variable {ι : Type} {U : ι → Type} {V : (i : ι) → U i → Type}
/-- A host with its state and its test. -/
structure Machine (U : Type) (V : U → Type) where
  (τ : Type) (host : (x : U) → τ → PMF (V x × τ)) (ok : τ → Prop) (now : τ)
def Machine.worth {U : Type} {V : U → Type} (M : Machine U V) (D : Prog U V Prop) : ℝ≥0∞ := ManyBooks.worth M.host M.ok D M.now
def Machine.fine {U : Type} {V : U → Type} (M : Machine U V) : Prop := M.ok M.now
def Machine.next {U : Type} {V : U → Type} (M : Machine U V) (x : U) (ψ : V x → Machine U V → ℝ≥0∞) : ℝ≥0∞ :=
  mean (M.host x M.now) fun r => ψ r.1 { M with now := r.2 }
abbrev Calls (V : (i : ι) → U i → Type) (α : Type) := Prog (Σ i, U i) (fun y => V y.1 y.2) α
def beside : Calls V Prop → ((i : ι) → Machine (U i) (V i)) → ℝ≥0∞
  | .ret a, M => ind (a ∧ ∀ i, (M i).fine)
  | .draw p k, M => mean p fun b => beside (k b) M
  | .ask x k, M => (M x.1).next x.2 fun r m => beside (k r) (update M x.1 m)
theorem beside_joint {τ : ι → Type} (h : (i : ι) → (x : U i) → τ i → PMF (V i x × τ i)) (ok : (i : ι) → τ i → Prop) (D : Calls V Prop) (s : (i : ι) → τ i) :
    worth (joint h) (fun s => ∀ i, ok i (s i)) D s = beside D fun i => ⟨τ i, h i, ok i, s i⟩ := by
  induction D generalizing s with
  | ret a => exact worth_ret ..
  | draw p k ih => simp only [worth_draw, beside, ih]
  | ask x k ih =>
    simp only [worth_ask, beside, ih, joint, mean_map', Machine.next]
    refine mean_congr _ fun r _ => congrArg _ (funext fun j => ?_)
    by_cases e : j = x.1
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
/-- The program as machine `i` sees it. -/
def focus (i : ι) : Calls V Prop → ((i : ι) → Machine (U i) (V i)) → Prog (U i) (V i) Prop
  | .ret a, M => .ret (a ∧ ∀ j, j ≠ i → (M j).fine)
  | .draw p k, M => .draw p fun b => focus i (k b) M
  | .ask ⟨j, x⟩ k, M => if e : j = i then by subst e; exact .ask x fun r => focus j (k r) M else
      .draw ((M j).host x (M j).now) fun r => focus i (k r.1) (update M j { M j with now := r.2 })
theorem beside_focus (i : ι) (D : Calls V Prop) (M : (i : ι) → Machine (U i) (V i)) (m : Machine (U i) (V i)) :
    beside D (update M i m) = m.worth (focus i D M) := by
  induction D generalizing M m with
  | ret a =>
    rw [beside, focus, Machine.worth, worth_ret]
    refine ind_congr ⟨fun e => ⟨⟨e.1, fun j n => ?_⟩, ?_⟩, fun e => ⟨e.1.1, fun j => ?_⟩⟩
    · simpa only [update_of_ne n] using e.2 j
    · have := e.2 i; rwa [update_self] at this
    · by_cases n : j = i
      · subst n; rw [update_self]; exact e.2
      · simpa only [update_of_ne n] using e.1.2 j n
  | draw p k ih => simp only [beside, focus, Machine.worth, worth_draw] at ih ⊢; simp only [ih]
  | ask x k ih =>
    obtain ⟨j, x⟩ := x
    rw [beside, focus]
    by_cases e : j = i
    · subst e
      simp only [dite_true, update_self, update_idem, ih]
      simp only [Machine.worth, worth_ask, Machine.next]
    · rw [dif_neg e, Machine.worth, worth_draw]
      simp only [update_of_ne e, update_comm (Ne.symm e), ih]
      simp only [Machine.worth, Machine.next]
theorem beside_le (D : Calls V Prop) {M M' : (i : ι) → Machine (U i) (V i)} (e : ∀ i D, (M i).worth D ≤ (M' i).worth D) : beside D M ≤ beside D M' := by
  induction D generalizing M M' with
  | ret a =>
    refine ind_mono fun w => ⟨w.1, fun i => by_contra fun n => ?_⟩
    have := e i (.ret True)
    rw [Machine.worth, Machine.worth, worth_ret, worth_ret, ind_pos ⟨trivial, w.2 i⟩, ind_neg fun z => n z.2] at this
    exact absurd this (by simp)
  | draw p k ih => exact mean_mono _ fun b _ => ih b e
  | ask x k ih =>
    calc _ = beside (.ask x k) (update M x.1 (M x.1)) := by rw [update_eq_self]
      _ ≤ beside (.ask x k) (update M x.1 (M' x.1)) := by rw [beside_focus, beside_focus]; exact e ..
      _ ≤ _ := by
        simp only [beside, update_self, update_idem]
        refine mean_mono _ fun r _ => ih _ fun j D => ?_
        by_cases n : j = x.1
        · subst n; simp only [update_self, le_refl]
        · simp only [update_of_ne n, e]
/-- **Bounds with no loss hold side by side.** -/
theorem joint_le {τ τ' : ι → Type} {h : (i : ι) → (x : U i) → τ i → PMF (V i x × τ i)} {h' : (i : ι) → (x : U i) → τ' i → PMF (V i x × τ' i)}
    {ok : (i : ι) → τ i → Prop} {ok' : (i : ι) → τ' i → Prop} {s : (i : ι) → τ i} {s' : (i : ι) → τ' i}
    (e : ∀ i D, worth (h i) (ok i) D (s i) ≤ worth (h' i) (ok' i) D (s' i)) (D : Calls V Prop) :
    worth (joint h) (fun s => ∀ i, ok i (s i)) D s ≤ worth (joint h') (fun s => ∀ i, ok' i (s i)) D s' := by
  rw [beside_joint, beside_joint]; exact beside_le D e

end ManyBooks
