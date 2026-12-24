import Frm.RunFor
set_option linter.unusedSectionVars false
namespace Comp.Pw
open Skel Skel.Prog Skel.Dist Frm.Ev Unif Arith Classical
variable (K : Type) [FinT K]

/-- A uniform bit for the honest interface. -/
noncomputable def plain : Res Unit Bool Empty Empty := ⟨Bool, unif [false, true], fun b _ => .pure (b, b), fun _ q => q.elim⟩
/-- The same, and the adversary gets the bit for a uniform password in K. -/
noncomputable def locked : Res Unit Bool K (Option Bool) :=
  ⟨Bool × K, (unif [false, true]).bind fun b => (unifT K).map (b, ·), fun s _ => .pure (s.1, s),
    fun s w => .pure (if w = s.2 then some s.1 else none, s)⟩
@[reducible] def refuse : Simu K (Option Bool) Empty Empty := ⟨Unit, (), fun _ _ => .ret (none, ())⟩

noncomputable def stL : Step (Bool × K) (Unit ⊕ K) (Bool ⊕ Option Bool) := (locked K).sys.step
noncomputable def stP (σ : Simu K (Option Bool) Empty Empty) : Step (σ.τ × Bool) (Unit ⊕ K) (Bool ⊕ Option Bool) := (σ.on plain).sys.step
noncomputable def adP : Step Bool Empty Empty := plain.adv
theorem l_hon (s G) : (stL K s (.inl ())).E G = G (.inl s.1, s) := (E_map _ _ _).trans (E_pure _ _)
theorem l_adv (s v G) : (stL K s (.inr v)).E G = G (.inr (if v = s.2 then some s.1 else none), s) := (E_map _ _ _).trans (E_pure _ _)
theorem p_hon (σ s G) : (stP K σ s (.inl ())).E G = G (.inl s.2, s) := (E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))
theorem p_adv (σ t b v G) : (stP K σ (t, b) (.inr v)).E G = ((σ.step t v).run adP b).E fun r => G (.inr r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem pr_l (D) : pr (locked K) D = (unif [false, true]).E fun b => (unifT K).E fun w => (D.run (stL K) (b, w)).E fun r => ind r.1 :=
  (E_out _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => E_map _ _ _))
theorem pr_p (σ D) : pr (σ.on plain) D = (unif [false, true]).E fun b => (D.run (stP K σ) (σ.t0, b)).E fun r => ind r.1 :=
  (E_out _ _ _).trans (E_map _ _ _)
theorem few (D : Prog (Unit ⊕ K) (Bool ⊕ Option Bool) Bool) (b : Bool) : ∀ q, Budget (Sum.elim (fun _ => 0) fun _ => 1) D q →
    (unifT K).E (fun w => (D.run (stL K) (b, w)).E fun r => ind r.1) ≤
      (D.run (stP K (refuse K)) ((), b)).E (fun r => ind r.1) + q * (1 / (card K : Nat)) := by
  have c : (0 : Rat) ≤ 1 / (card K : Nat) := div_nonneg' (by decide) Rat.natCast_nonneg
  have n : ∀ q : Nat, (0 : Rat) ≤ q * (1 / (card K : Nat)) := fun q => Rat.mul_nonneg Rat.natCast_nonneg c
  induction D with
  | ret x =>
    intro q _; simp only [E_ret]
    have := E_le_const (unifT K) (f := fun _ => ind x) (ind_nonneg x) fun _ _ => Rat.le_refl
    have := n q; grind
  | coin d k ih =>
    intro q h; simp only [E_coin]; rw [E_comm]
    refine Rat.le_trans (E_mono_supp fun x hx => ih x q (h x hx)) ?_
    rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ (n q) fun _ _ => Rat.le_refl)
  | ask z k ih =>
    intro q h
    rcases z with ⟨⟨⟩⟩ | v
    · have := ih (.inl b) q (h.2 _)
      rw [E_ask, p_hon K (refuse K) ((), b)]
      simpa only [E_ask, l_hon] using this
    · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := h.1; simp at this; omega⟩
      have a := ih (.inr none) q (h.2 _)
      have e : (Prog.run (stP K (refuse K)) (.ask (.inr v) k) ((), b)).E (fun r => ind r.1) =
          ((k (.inr none)).run (stP K (refuse K)) ((), b)).E fun r => ind r.1 := by
        rw [E_ask, p_adv]; exact E_ret _ _ _ _
      have l : (unifT K).E (fun w => (Prog.run (stL K) (.ask (.inr v) k) (b, w)).E fun r => ind r.1) ≤
          (unifT K).E fun w => ind (decide (w = v)) + ((k (.inr none)).run (stL K) (b, w)).E fun r => ind r.1 :=
        E_mono _ fun w => by
          have p := E_nonneg ((k (.inr none)).run (stL K) (b, w)) (f := fun r => ind r.1) fun _ => ind_nonneg _
          have u := E_test_le_one ((k (.inr (some b))).run (stL K) (b, w)) (test_ind fun r => r.1)
          by_cases x : v = w
          · subst x; simp only [E_ask, l_adv, if_true, decide_true, ind_true]; grind
          · have y : ¬ w = v := fun z => x z.symm
            simp only [E_ask, l_adv, if_neg x, y, decide_false, ind_false, Rat.zero_add]; exact Rat.le_refl
      rw [E_add, Mac.unif_point] at l
      rw [e, Rat.natCast_add]; grind
/-- **The error depends on the distinguisher.** It is q/|K| for q calls of the adversary. -/
theorem locked_at {D q} (h : Budget (Sum.elim (fun _ => 0) fun _ => 1) D q) :
    RealizesAt D (q * (1 / (card K : Nat))) (locked K) (refuse K) plain := by
  rw [RealizesAt, pr_l, pr_p]
  refine Rat.le_trans (E_mono _ fun b => few K D b q h) ?_
  rw [E_add, E_const _ (_ * _), mass_unif (List.cons_ne_nil _ _), Rat.one_mul]; exact Rat.le_refl

/-- Try the passwords of l, and keep the last answer. -/
def tryAll : List K → Bool → Prog (Unit ⊕ K) (Bool ⊕ Option Bool) Bool
  | [], g => .ask (.inl ()) fun a => .ret (match a with | .inl b => g == b | _ => false)
  | w :: l, g => .ask (.inr w) fun a => tryAll l (match a with | .inr (some b) => b | _ => g)
theorem real_try (b : Bool) (w : K) : ∀ l g, (w ∈ l ∨ g = b) → ((tryAll K l g).run (stL K) (b, w)).E (fun r => ind r.1) = 1
  | [], g, h => by simp at h; simp [tryAll, E_ask, l_hon, E_ret, h]
  | v :: l, g, h => by
    have ih := real_try b w l
    by_cases x : v = w
    · subst x; simp only [tryAll, E_ask, l_adv, if_true]; exact ih b (.inr rfl)
    · simp only [tryAll, E_ask, l_adv, if_neg x]
      exact ih g (h.imp_left fun m => (List.mem_cons.1 m).resolve_left fun z => x z.symm)
theorem closed {α : Type} (U : Prog Empty Empty α) (b : Bool) (G) :
    (U.run adP b).E G = (U.run adP false).E fun r => G (r.1, b) := by
  induction U with
  | ret x => simp only [E_ret]
  | ask q => exact q.elim
  | coin d k ih => simp only [E_coin, ih]
theorem ideal_try (σ : Simu K (Option Bool) Empty Empty) : ∀ l g t,
    ((tryAll K l g).run (stP K σ) (t, false)).E (fun r => ind r.1) +
      ((tryAll K l g).run (stP K σ) (t, true)).E (fun r => ind r.1) ≤ 1
  | [], g, t => by cases g <;> simp [tryAll, E_ask, p_hon, E_ret, Rat.add_zero, Rat.zero_add]
  | v :: l, g, t => by
    simp only [tryAll, E_ask, p_adv]
    rw [closed _ false, closed _ true, ← E_add]
    exact E_le_const _ (by decide) fun _ _ => ideal_try σ l _ _
/-- **It is no realization with a small statistical error**, for any simulator. -/
theorem locked_not [Nonempty K] {δ : Rat} (σ) (h : Realizes δ (locked K) σ plain) : 1 / 2 ≤ δ := by
  have := h.at (tryAll K (univ K) false)
  rw [RealizesAt, pr_l, pr_p] at this
  have a := ideal_try K σ (univ K) false σ.t0
  have r := fun b w => real_try K b w (univ K) false (.inl (mem_univ w))
  simp only [r, E_const, unifT_mass, mass_unif (List.cons_ne_nil _ _)] at this
  rw [E_unif] at this
  simp at this; grind

end Comp.Pw
