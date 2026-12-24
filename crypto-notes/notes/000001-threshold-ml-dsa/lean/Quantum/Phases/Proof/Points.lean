import Quantum.Phases.Proof.Phases
import Quantum.Weak.Proof.SharpTop
/-! # Two hosts with no test: the points of an event and the run with the bit -/
noncomputable section
namespace Quantum.Phases
open Classical Common Matrix Reset Puncture Quantum.Weak
open Textbook (M M_op M_shift pr_nonneg)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

section
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (halt : σ → Q → Prop)
theorem caps_dual {t : Tree S Q R α} {c ok ok' q d n} (ht : t.Caps c ok q d n)
    (hok : ∀ f s b, ok f → ok' (Prod.fst <$> f.serve (h b) s)) (s) :
    (dual h halt t s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => exact ⟨by convert read_keeps, fun _ => trivial⟩
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    rw [dual]; split_ifs
    · exact ⟨by convert read_keeps, fun _ => trivial⟩
    · exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨Unrolled.widen_keeps apart ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun xb => hok _ s xb.2 (ht.1 xb.1), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
/-- Weights on verdicts that meet a bound at each leaf meet it on the runs under the two hosts, against the gap. -/
theorem joint2 {B C B' C' : Verdict β → ℝ≥0∞} (hB : B (.found true) = 0) (hC : C (.found true) = 0)
    (ag : ∀ s x, ¬ halt s x → h true x s = h false x s)
    (leaf : ∀ x (u v : S.Basis → ℂ), B x * M u + C x * M v ≤ M (u - v) + (B' x * M u + C' x * M v)) (T : Tree S Q R α) (s u v e) :
    fm E val (weak (h false) fin halt (fun _ _ => False) 1 T s) B u e + fm E val (weak (h true) fin halt (fun _ _ => False) 1 T s) C v e ≤
      gap E val h halt T s u v e +
        (fm E val (weak (h false) fin halt (fun _ _ => False) 1 T s) B' u e + fm E val (weak (h true) fin halt (fun _ _ => False) 1 T s) C' v e) := by
  induction T generalizing s u v e with
  | ret a =>
    simp only [weak, fm_after, gap, fm_ret, ← wsum_add]
    rw [← psum_const (lawWith E (fin a s) e) (M (u - v)), ← wsum_add]
    exact wsum_le fun r _ => leaf _ u v
  | draw p k ih => simp only [weak, fm_draw, gap, ← wsum_add]; exact wsum_le fun b _ => ih b s u v e
  | ask x k ih =>
    simp only [weak, gap]
    by_cases hx : halt s x
    · simp only [if_pos hx]; exact leaf _ u v
    · simp only [if_neg hx, if_neg not_false, fm_after, ag s x hx, ← wsum_add]
      exact wsum_le fun r _ => ih r.1.1 r.1.2 u v r.2
  | act m op k ih =>
    simp only [weak, fm_act, gap, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun o _ => ih o s _ _ e
  | layer l f k ih =>
    simp only [fm_weak_layer_pass, gap, hB, hC, zero_mul, add_zero, scale_one]
    exact (ih s _ _ e).trans (add_le_add le_rfl (add_le_add le_self_add le_self_add))
end
theorem mass_pair (ψ : S.Basis → ℂ) (hψ : mass ψ = 1) : mass (pair ψ ψ) = 1 := by
  rw [pair, mass_smul, mass_copy_add, hψ]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (by norm_num)]; norm_num

variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
theorem at_dual (F : Sits L E A o c a k q d n) {h : Host L} (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h) (hit) (φ g e) :
    Term.at E ⟨(dualRun L A h hit).shadow i, φ⟩ g e = ∑' r, first L E i g e r *
      fm (S := twin A.S) (tab E g) (sure E g) (dual (fun b => if b then h else L.host) hit (A.tree r.1.1) r.1.2) φ (pair A.start A.start) r.2 := by
  have caps : ∀ y : I × L.σ, (dual (fun b => if b then h else L.host) hit (A.tree y.1) y.2).Caps (fun _ => false)
      (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 := fun y =>
    caps_dual _ _ (F.counts.2 y.1) (fun f s b u => by cases b; exacts [served F.pointwise f s u, served hp f s u]) y.2
  exact (at_shadow E F.still (caps_after_none caps) (mass_pair _ F.counts.1) φ g e).trans (fm_after _ _ _ _ _ _ _)
theorem sure_of {G Z : Type} {RG : G → Type} {V : Z → Type} {S : Regs} (E : Env G RG) {g : (z : Z) → V z} {e}
    {f : Prog (G ⊕ Z) (Two RG V) S.V} {v} (h : lawWith (tab E g) f e = .pure (v, e)) : sure E g e f = v := by
  have := (Exists.choose_spec (⟨v, h⟩ : ∃ v, lawWith (tab E g) f e = .pure (v, e))).symm.trans h
  rw [sure, dif_pos ⟨v, h⟩]
  exact congrArg Prod.fst (Set.singleton_injective (by simpa only [PMF.support_pure] using congrArg PMF.support this))
theorem calls_dual {σ G : Type} {RG : G → Type} {S : Regs} {mark : G → Bool} (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt)
    (t : Tree S Q R α) (s) {N} (c : Law.Calls mark (t.skel.serve (h false) s) N) : Law.Calls mark (dual h halt t s).skel N := by
  induction t generalizing s N with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun b hb => ih b s (c b hb)
  | ask x k ih =>
    rw [dual]; split_ifs
    · exact fun _ _ => trivial
    · rw [skel_after]; exact Law.calls_bind.2 ((Law.calls_bind.1 c).imp fun r _ u => ih r.1 r.2 u)
  | act m op k ih => exact fun o ho => ih o s (c o ho)
  | layer l f k ih => exact ih s c
theorem counts : Counts := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h hit hp
  refine ⟨⟨mass_pair _ F.counts.1, fun j => caps_after_none fun y => caps_dual _ _ (F.counts.2 y.1)
    (fun f s b u => by cases b; exacts [served F.pointwise f s u, served hp f s u]) y.2⟩, fun mark N c => ?_⟩
  simp only [dualRun, skel_after]
  exact Law.calls_bind.2 ((Law.calls_bind.1 c).imp fun y _ u => calls_dual _ hit _ _ u)
set_option maxHeartbeats 800000 in
theorem bit : Bit := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h hit V hp ag hV
  have hs {E' : Env Q' R'} : Sits L E' A o c a k q d n → Sits (withHost L h) E' A o c a k q d n := fun s => ⟨s.counts, hp, s.still⟩
  have F' : Fits (withHost L h) E A o c a k q d n := ⟨F.counts, hp, F.tabled⟩
  let V' (v : Verdict α') : Prop := ¬ V v ∧ v ≠ .found true
  let φ (x y : ℝ) (v : Verdict α') : ℝ≥0∞ := ENNReal.ofReal x * Textbook.ind V v + ENNReal.ofReal y * Textbook.ind V' v
  have p0 (W) : 0 ≤ outcome L E i A hit (fun _ _ => False) 1 W := chance_nonneg _ _
  have p1 (W) : 0 ≤ outcome (withHost L h) E i A hit (fun _ _ => False) 1 W := chance_nonneg _ _
  have c0 : 0 ≤ chance L E i (dualRun L A h hit) (· = true) := chance_nonneg _ _
  have e4 : 2 * √(chance L E i (dualRun L A h hit) (· = true)) = √(4 * chance L E i (dualRun L A h hit) (· = true)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e4]
  refine joint_real (p0 _) (p0 _) (p1 _) (p1 _) fun l hl l' hl' => ?_
  have zero : φ 1 1 (.found true) = 0 := by simp [φ, V', Textbook.ind, hV]
  let hb : Bool → Host L := fun b => if b then h else L.host
  let D : Term R' L.V := ⟨(dualRun L A h hit).shadow i, Textbook.ind (· = true)⟩
  have li := F.lift33 ![pterm L A i hit (fun _ _ => False) 1 (φ 1 1), pterm (withHost L h) A i hit (fun _ _ => False) 1 (φ 1 1), D]
    ![pterm L A i hit (fun _ _ => False) 1 (φ l l'), pterm (withHost L h) A i hit (fun _ _ => False) 1 (φ (1 / l) (1 / l')), D]
    ![1, 1, 0] ![1, 1, 4] fun E' hs' g e => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, at_pterm hs' _ _ zero_le_one le_rfl, at_pterm (hs hs') _ _ zero_le_one le_rfl, D, at_dual hs' hp]
      refine wsum3 _ _ _ _ _ _ _ _ _ _ _ _ _ fun r => ?_
      rw [one_mul, one_mul, one_mul, one_mul, zero_mul, add_zero]
      have j := joint2 hb L.last hit (tab E' g) (sure E' g) (B' := φ l l') (C' := φ (1 / l) (1 / l')) zero zero
        (fun s x hx => by simp [hb, ag s x hx]) (fun x u v => ?_) (A.tree r.1.1) r.1.2 A.start A.start r.2
      · have dg := dual_gap (tab E' g) (sure E' g) hb hit (A.tree r.1.1) r.1.2 A.start A.start r.2
        have : gap (tab E' g) (sure E' g) hb hit (A.tree r.1.1) r.1.2 A.start A.start r.2 =
            4 * fm (S := twin A.S) (tab E' g) (sure E' g) (dual hb hit (A.tree r.1.1) r.1.2) (Textbook.ind (· = true)) (pair A.start A.start) r.2 := by
          have f : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 := by
            rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
          erw [dg]
          rw [mul_comm _ (ENNReal.ofReal (1 / 4)), ← mul_assoc, f, one_mul]
        rw [this] at j
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at j
        exact j.trans (le_of_eq (add_comm _ _))
      · by_cases a : V x
        · simpa [φ, V', Textbook.ind, a] using leaf_lam hl u v
        by_cases b : x = .found true
        · simp [φ, V', Textbook.ind, b, hV]
        · simpa [φ, V', Textbook.ind, a, b] using leaf_lam hl' u v
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul, zero_mul, add_zero, φ] at li
  have w1 : (pterm (withHost L h) A i hit (fun _ _ => False) 1 (φ 1 1)).val E L.ν =
      ENNReal.ofReal (1 * outcome (withHost L h) E i A hit (fun _ _ => False) 1 V + 1 * outcome (withHost L h) E i A hit (fun _ _ => False) 1 V') :=
    val_two (L := withHost L h) _ _ _ _ _ zero_le_one zero_le_one
  have w2 : (pterm (withHost L h) A i hit (fun _ _ => False) 1 (φ (1 / l) (1 / l'))).val E L.ν =
      ENNReal.ofReal (1 / l * outcome (withHost L h) E i A hit (fun _ _ => False) 1 V + 1 / l' * outcome (withHost L h) E i A hit (fun _ _ => False) 1 V') :=
    val_two (L := withHost L h) _ _ _ _ _ (by positivity) (by positivity)
  simp only [φ] at w1 w2
  rw [val_two _ _ _ _ _ zero_le_one zero_le_one, val_two _ _ _ _ _ hl.le hl'.le, w1, w2,
    show D = ⟨(dualRun L A h hit).shadow i, Textbook.ind (· = true)⟩ from rfl, val_pr,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at li
  have := p0 V; have := p0 V'; have := p1 V; have := p1 V'
  change _ ≤ _ + ENNReal.ofReal (4 * chance L E i (dualRun L A h hit) (· = true)) at li
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at li
  linarith
end Quantum.Phases
