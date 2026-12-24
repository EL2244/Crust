import Quantum.Weak.Proof.LuckTwo
/-! # A reporter for one part of the tested set, against a run that does not read that part -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset
open scoped ENNReal
variable {Q G α σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-- On the states of I the set hit is W with O, the hosts agree off W, and a win is a point of W. The second host, W, O and
the stops do not see the map φ. -/
structure Frame (h h₀ : (x : Q) → σ → Prog G RG (R x × σ)) (I : σ → Prop) (hit stop W O : σ → Q → Prop) (φ : σ → σ)
    (win : Option (Set Q × σ) → Prop) : Prop where
  keep : ∀ s x, I s → ¬ stop s x → Leaves (fun r => I r.2) (h x s)
  keep₀ : ∀ s x, I s → ¬ stop s x → Leaves (fun r => I r.2) (h₀ x s)
  ag : ∀ s x, I s → ¬ W s x → h₀ x s = h x s
  hid : ∀ s x, I s → (hit s x ↔ W s x ∨ O s x)
  comm : ∀ x s, h₀ x (φ s) = Prod.map id φ <$> h₀ x s
  mW : ∀ s x, W (φ s) x ↔ W s x
  mO : ∀ s x, O (φ s) x ↔ O s x
  mS : ∀ s x, stop (φ s) x ↔ stop s x
  none : ¬ win none
  some : ∀ X s, I s → (∃ x ∈ X, hit s x) → (win (some (X, s)) ↔ ∃ x ∈ X, W s x)

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) {h h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {I : σ → Prop}
  {hit stop W O : σ → Q → Prop} {φ : σ → σ} {win : Option (Set Q × σ) → Prop} (F : Frame h h₀ I hit stop W O φ win)
  {o c : Q → Bool} {q d n : ℕ} {t : Tree S Q R α} (ht : t.Caps c (Law.Plain o · 1) q d n) (ψ : S.Basis → ℂ) {s₀ : σ} (e : ε)
  (hs : I (φ s₀))
include F hs
theorem Frame.report (cl : Bool) {w : ℝ} (hw : w ^ 2 ≤ 1) : fm E val (Weak.wreport h cl hit stop w t (φ s₀)) (Textbook.ind win) ψ e =
    .ofReal (1 - w ^ 2) * Weak.wt2 E val h (fun s x => hit s x ∧ W s x) hit (fun s x => hit s x ∨ stop s x) w t ψ (φ s₀) e +
      (if cl then 1 else 0) * Weak.cl2 E val h (fun s x => hit s x ∧ W s x) hit (fun s x => hit s x ∨ stop s x) w t ψ (φ s₀) e := by
  rw [← Weak.report_two E val h (fun s x u => u.1) hw]
  refine Weak.report_congr E val h (I := I) (fun s x i _ b => F.keep s x i b) ((if_neg F.none).trans met_none.symm)
    (fun X s i u => ?_) t ψ _ e hs
  unfold met Textbook.ind
  congr 1
  refine propext ((F.some X s i u).trans ?_)
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  exact exists_congr fun x => and_congr_right fun _ => ⟨fun w => ⟨(F.hid s x i).2 (.inl w), w⟩, And.right⟩
theorem Frame.wt {w : ℝ} : Weak.wt2 E val h₀ (fun s x => hit s x ∧ W s x) O (fun s x => hit s x ∨ stop s x) w t ψ (φ s₀) e ≤
    Weak.wt2 E val h₀ W O (fun s x => O s x ∨ stop s x) w t ψ s₀ e := by
  rw [Weak.wt2_congr E val h₀ (I := I) (C' := fun s x => (O s x ∨ stop s x) ∨ W s x) (W' := W) (L' := O)
    (fun s x i a => F.keep₀ s x i fun b => a (.inr b)) (fun s x i => ⟨And.right, fun w => ⟨(F.hid s x i).2 (.inl w), w⟩⟩)
    (fun _ _ _ => .rfl) (fun s x i => by rw [F.hid s x i]; tauto) t ψ _ e hs,
    Weak.wt2_map E val h₀ φ F.comm F.mW F.mO (fun s x => by rw [F.mO, F.mS, F.mW])]
  exact Weak.wt2_anti E val h₀ (fun s x u => .inl u) t ψ s₀ e
theorem Frame.cl {w : ℝ} : Weak.cl2 E val h₀ (fun s x => hit s x ∧ W s x) O (fun s x => hit s x ∨ stop s x) w t ψ (φ s₀) e ≤
    Weak.cnt2 E val h₀ W O (fun s x => O s x ∨ stop s x) w t ψ s₀ e := by
  rw [Weak.cl2_congr E val h₀ (I := I) (C' := fun s x => (O s x ∨ stop s x) ∨ W s x) (W' := W) (L' := O)
    (fun s x i a => F.keep₀ s x i fun b => a (.inr b)) (fun s x i => ⟨And.right, fun w => ⟨(F.hid s x i).2 (.inl w), w⟩⟩)
    (fun _ _ _ => .rfl) (fun s x i => by rw [F.hid s x i]; tauto) t ψ _ e hs]
  exact (Weak.cl2_le_cnt2 E val h₀ t ψ _ e).trans (le_of_eq
    (Weak.cnt2_map E val h₀ φ F.comm F.mW F.mO (fun s x => by rw [F.mO, F.mS]) t ψ s₀ e))
include ht
theorem Frame.lay {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : fm E val (Weak.wreport h false hit stop w t (φ s₀)) (Textbook.ind win) ψ e ≤
    .ofReal (4 * (1 + w) / (1 - w)) * Weak.wt2 E val h₀ W O (fun s x => O s x ∨ stop s x) w t ψ s₀ e +
      .ofReal 0 * Weak.cnt2 E val h₀ W O (fun s x => O s x ∨ stop s x) w t ψ s₀ e := by
  have core := Weak.luck_two_core E val (h := h) (h₀ := h₀) (W := fun s x => hit s x ∧ W s x) (T := hit) (T₂ := O)
    (C := fun s x => hit s x ∨ stop s x) (I := I) (fun s x i a => F.keep s x i fun b => a (.inr b))
    (fun s x i a => F.ag s x i fun b => a ⟨(F.hid s x i).2 (.inl b), b⟩) (fun s x i => by rw [F.hid s x i]; tauto)
    (fun s x _ u => .inl u.1) h0 h1 ht ψ ψ _ e hs
  rw [sub_self, mass_zero, ENNReal.ofReal_zero, zero_add] at core
  rw [F.report E val ψ e hs false (by nlinarith), if_neg Bool.false_ne_true, zero_mul, ENNReal.ofReal_zero, zero_mul, add_zero, add_zero]
  have e1 : ENNReal.ofReal (1 - w ^ 2) = 2 * .ofReal ((1 - w ^ 2) / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  have e2 : ENNReal.ofReal (4 * (1 + w) / (1 - w)) = 2 * .ofReal (2 * (1 + w) / (1 - w)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  rw [e1, e2, mul_assoc, mul_assoc]
  exact mul_le_mul_right (core.trans (mul_le_mul_right (F.wt E val ψ e hs) _)) _
theorem Frame.calls {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : 0 < x) :
    fm E val (Weak.wreport h true hit stop 1 t (φ s₀)) (Textbook.ind win) ψ e ≤
    .ofReal ((1 + 1 / τ) * (4 * (x + d))) * Weak.wt2 E val h₀ W O (fun s x => O s x ∨ stop s x) 1 t ψ s₀ e +
      .ofReal (1 + τ) * Weak.cnt2 E val h₀ W O (fun s x => O s x ∨ stop s x) 1 t ψ s₀ e := by
  have core := Weak.calls_two_core E val (h := h) (h₀ := h₀) (W := fun s x => hit s x ∧ W s x) (T := hit) (T₂ := O)
    (C := fun s x => hit s x ∨ stop s x) (I := I) (fun s x i a => F.keep s x i fun b => a (.inr b))
    (fun s x i a => F.ag s x i fun b => a ⟨(F.hid s x i).2 (.inl b), b⟩) (fun s x i => by rw [F.hid s x i]; tauto)
    (fun s x _ u => .inl u.1) zero_le_one le_rfl hτ t ψ ψ _ e x hx ht hs
  rw [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add] at core
  rw [F.report E val ψ e hs true (by norm_num), if_pos rfl, one_mul, one_pow, sub_self, ENNReal.ofReal_zero, zero_mul, zero_add,
    add_comm, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact core.trans (add_le_add (mul_le_mul_right (F.cl E val ψ e hs) _)
    (mul_le_mul_right (mul_le_mul_right (F.wt E val ψ e hs) _) _))
theorem Frame.guess (all : ∀ s x, I s → h₀ x s = h x s) : fm E val (Weak.wreport h true hit stop 1 t (φ s₀)) (Textbook.ind win) ψ e ≤
    .ofReal 0 * Weak.wt2 E val h₀ W O (fun s x => O s x ∨ stop s x) 1 t ψ s₀ e +
      .ofReal 1 * Weak.cnt2 E val h₀ W O (fun s x => O s x ∨ stop s x) 1 t ψ s₀ e := by
  rw [F.report E val ψ e hs true (by norm_num), if_pos rfl, one_mul, one_pow, sub_self, ENNReal.ofReal_zero, zero_mul, zero_add,
    zero_mul, zero_add, ENNReal.ofReal_one, one_mul]
  exact (Weak.cl2_one E val h (I := I) (L' := O) (fun s x i a => F.keep s x i fun b => a (.inr b)) all ht ψ _ e hs).trans
    (F.cl E val ψ e hs)
end Adaptive.Tables
