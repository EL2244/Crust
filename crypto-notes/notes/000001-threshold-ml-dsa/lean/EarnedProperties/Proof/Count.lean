import EarnedProperties.Proof.Tools
import RimeEarned.Keygen.Proof.Counts
/-! # Counts of calls, independent draws and numbers of sets -/
noncomputable section
namespace EarnedProperties
open Classical Finset Function Common Common.Hop RimeCapped.Counts
open scoped ENNReal
variable {Q Q' W α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {U : W → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem calls_serve_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {a c : ℕ} (hh : ∀ x s, Law.Calls o' (h x s) (if o x then a else c)) {p : Prog Q R α} :
    ∀ {q n}, Law.Calls o p q → Law.Calls (!o ·) p n → ∀ s, Law.Calls o' (p.serve h s) (a * q + c * n) := by
  induction p using Prog.induction_do with
  | hp a => exact fun _ _ _ => trivial
  | hs β l f ih => exact fun c c' s b hb => ih b (c b hb) (c' b hb) s
  | hc x f ih =>
    intro q n h1 h2 s
    simp only [serve_seq, serve_call]
    refine Law.calls_mono (calls_add (hh x s) fun r => ih r.1 (h1.2 r.1) (h2.2 r.1) r.2) ?_
    have e1 := h1.1; have e2 := h2.1
    cases e : o x <;> simp only [e, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at e1 e2 ⊢
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' e2
      simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.mul_add]; omega
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' e1
      simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.mul_add]; omega
theorem calls_serve_all {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c n : ℕ} (hh : ∀ x s, Law.Calls o' (h x s) c) {p : Prog Q R α}
    (hp : Law.Calls (fun _ => true) p n) (s : σ) : Law.Calls o' (p.serve h s) (c * n) := by
  have := calls_serve_two (o := fun _ => true) (a := c) (c := 0) (n := 0) (fun x s => hh x s) hp (Prog.Calls.none p 0).law s
  simpa using this
/-- The mark of a call of the first family. -/
def onLeft (W : Type) (o : Q → Bool) : Q ⊕ W → Bool | .inl x => o x | .inr _ => false
theorem calls_aside (ω : (w : W) → PMF (U w)) {p : Prog (Q ⊕ W) (Two R U) α} {n : ℕ} (h : Law.Calls (onLeft W o) p n) : Law.Calls o (aside ω p) n := by
  refine Nat.one_mul n ▸ RimeEarned.law_serve (k := 1) (fun x T => ?_) h _
  rcases x with x | w
  · exact ((Prog.Calls.call x).mono (Nat.one_mul _).ge).map
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]

/-! ## Independent draws -/
/-- The program makes no call and draws its result from l. -/
def Draws (d : Prog Q R α) (l : PMF α) : Prop := ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s (φ : α × σ → ℝ≥0∞),
  mean (lawWith h d s) φ = mean l fun a => φ (a, s)
theorem Draws.sample (l : PMF α) : Draws (sample l : Prog Q R α) l := fun _ h s φ => mean_lawWith_sample h φ l s
theorem Draws.pure (a : α) : Draws (pure a : Prog Q R α) (pure a) := fun _ h s φ => by rw [mean_lawWith_pure, mean_pure']
theorem Draws.each {n : ℕ} {d : Fin n → Prog Q R α} {l : Fin n → PMF α} (h : ∀ j, Draws (d j) (l j)) : Draws (each n d) (each n l) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    intro σ g s φ
    simp only [each_succ, mean_lawWith_seq, h 0 σ, ih (fun j => h j.succ) σ, mean_lawWith_pure, mean_bind', mean_pure']
theorem mean_each_plant {n : ℕ} (p : Fin n → PMF α) (i : Fin n) (a : α) (g : (Fin n → α) → ℝ≥0∞) :
    mean (each n fun l => if l = i then pure a else p l) g = mean (each n p) fun v => g (update v i a) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each_succ, mean_bind', mean_pure']
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [if_true, mean_pure', Fin.succ_ne_zero, if_false, Fin.update_cons_zero, mean_const]
    · simp only [(Fin.succ_ne_zero i).symm, if_false, Fin.succ_inj, ← Fin.cons_update]
      exact congrArg _ (funext fun b => ih (fun j => p j.succ) i fun v => g (Fin.cons b v))

/-! ## Sets that hold a given set -/
theorem card_holding {N t : ℕ} (W : Finset (Fin N)) (h : #W ≤ t) :
    #{V : {U : Finset (Fin N) // #U = t} | W ⊆ V.1} = (N - #W).choose (t - #W) := by
  have : #(powersetCard (t - #W) Wᶜ) = (N - #W).choose (t - #W) := by rw [card_powersetCard, card_compl, Fintype.card_fin]
  rw [← this]
  refine card_bij (fun V _ => V.1 \ W) (fun V hV => ?_) (fun V hV V' hV' e => ?_) fun X hX => ?_
  · simp only [mem_filter, mem_univ, true_and] at hV
    exact mem_powersetCard.2 ⟨fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, by rw [card_sdiff_of_subset hV, V.2]⟩
  · simp only [mem_filter, mem_univ, true_and] at hV hV'
    exact Subtype.ext (by rw [← sdiff_union_of_subset hV, ← sdiff_union_of_subset hV', e])
  · obtain ⟨a, b⟩ := mem_powersetCard.1 hX
    have d : Disjoint X W := disjoint_left.2 fun x hx => mem_compl.1 (a hx)
    exact ⟨⟨X ∪ W, by rw [card_union_of_disjoint d, b]; omega⟩, by simp, union_sdiff_cancel_right d⟩
theorem holding_anti {N t w e : ℕ} (h : w ≤ e) (he : e ≤ t) (ht : t ≤ N) : (N - e).choose (t - e) ≤ (N - w).choose (t - w) := by
  rw [← Nat.choose_symm (show t - e ≤ N - e by omega), ← Nat.choose_symm (show t - w ≤ N - w by omega),
    show N - e - (t - e) = N - t by omega, show N - w - (t - w) = N - t by omega]
  exact Nat.choose_le_choose _ (by omega)
theorem holding_ratio {N t e : ℕ} (he : e ≤ t) (ht : t ≤ N) : (N.choose t : ℝ) / (N - e).choose (t - e) = N.choose e / t.choose e := by
  have a : (0 : ℝ) < (N - e).choose (t - e) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have b : (0 : ℝ) < t.choose e := Nat.cast_pos.2 (Nat.choose_pos he)
  rw [div_eq_div_iff a.ne' b.ne']
  exact_mod_cast Nat.choose_mul (n := N) he
/-- From a sum of terms below B to the factor. -/
theorem le_factor {ι : Type} {I : Finset ι} {n : ℕ} {x B : ℝ} {y : ι → ℝ} (hn : 0 < n) (h : n * x ≤ ∑ i ∈ I, y i) (hB : ∀ i ∈ I, y i ≤ B) :
    x ≤ (#I : ℝ) / n * B := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hn), mul_comm]
  exact h.trans ((sum_le_card_nsmul I y B hB).trans_eq (nsmul_eq_mul ..))
end EarnedProperties
