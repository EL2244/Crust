import Quantum.Witness.ModelClaims
import Quantum.Proof.BaseForm
import Quantum.Proof.BaseLaw
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Basis vectors, the operation tilt and the adversary reads -/
noncomputable section
namespace Quantum.More
open Classical Common Matrix
variable {Q α β : Type} {R : Q → Type} {S : Regs}

theorem mass_point (z : S.Basis) : mass (point z) = 1 := by
  unfold mass point
  rw [Finset.sum_eq_single z (fun y _ h => by simp [h]) (by simp)]; simp
theorem point_ne (z : S.Basis) : point z ≠ 0 := mass_pos.1 (by rw [mass_point]; exact one_pos)
theorem shift_point (l : Finset (Fin S.K)) (v : S.X → S.V) (z : S.Basis) :
    shift l v (point z) = point (z.1, fun i => if i ∈ l then z.2.1 i + v (z.1 i) else z.2.1 i, z.2.2) := by
  funext y
  obtain ⟨x, a, w⟩ := z; obtain ⟨x', a', w'⟩ := y
  simp only [shift, point, Prod.mk.injEq]
  refine if_congr (and_congr_right fun hx => and_congr_left fun _ => ?_) rfl rfl
  subst hx
  simp only [funext_iff]
  refine forall_congr' fun i => ?_
  split
  · exact sub_eq_iff_eq_add
  · rfl
theorem mass_diagonal (c : S.Basis → ℂ) (z : S.Basis) : mass (diagonal c *ᵥ point z) = ‖c z‖ ^ 2 := by
  have : diagonal c *ᵥ point z = c z • point z := by
    funext y; rw [mulVec_diagonal]; simp only [point, Pi.smul_apply, smul_eq_mul]; split <;> simp_all
  rw [this, mass_smul, mass_point, mul_one]
/-- The matrices of tilt. -/
abbrev tiltOp (t : ℝ) (o : Fin 2) : Matrix S.Basis S.Basis ℂ := diagonal fun z =>
  if ∃ i, z.2.1 i ≠ 0 then ((√(if o = 1 then t else 1 - t) : ℝ) : ℂ) else if o = 1 then 0 else 1
theorem tilt_keeps {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∑ o, (tiltOp (S := S) t o)ᴴ * tiltOp t o = 1 := by
  simp only [tiltOp, diagonal_conjTranspose, diagonal_mul_diagonal, Fin.sum_univ_two, diagonal_add]
  rw [← diagonal_one]; congr 1; funext z
  have a := Real.mul_self_sqrt h0; have b := Real.mul_self_sqrt (sub_nonneg.2 h1)
  by_cases h : ∃ i, z.2.1 i ≠ 0
  · simp only [Pi.star_apply, if_pos h, Complex.star_def, Complex.conj_ofReal, if_true, show ¬ ((0 : Fin 2) = 1) by decide,
      if_false]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, a, b]; push_cast; ring
  · simp only [Pi.star_apply, if_neg h]; simp
theorem tilt_caps {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {o ok q d h} : (tilt t : Tree S Q R Bool).Caps o ok q d h :=
  ⟨tilt_keeps h0 h1, fun _ => trivial⟩
/-- The outcome 1 has chance t. -/
def toss (t : ℝ) (h : 0 ≤ t ∧ t ≤ 1) : PMF (Fin 2) := PMF.ofFintype (fun o => .ofReal (if o = 1 then t else 1 - t)) (by
  rw [Fin.sum_univ_two, if_neg (by decide), if_pos rfl, ← ENNReal.ofReal_add (sub_nonneg.2 h.2) h.1]; simp)
theorem toss_one (h) : toss 1 h = PMF.pure 1 := by
  ext o; fin_cases o <;> simp [toss]
theorem tilt_shadow {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) (z : S.Basis) : (tilt t : Tree S Q R Bool).shadow (point z) =
    .draw (if ∃ i, z.2.1 i ≠ 0 then toss t h else .pure 0) fun o => .ret (o = 1) := by
  refine congrArg (Prog.draw · _) (PMF.ext fun o => ?_)
  refine (born_apply (tilt_keeps h.1 h.2) (point_ne z) o).trans ?_
  rw [mass_point, div_one, mass_diagonal]
  have p : 0 ≤ if o = 1 then t else 1 - t := by split <;> linarith [h.1, h.2]
  by_cases e : ∃ i, z.2.1 i ≠ 0
  · rw [if_pos e, if_pos e, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt p]; rfl
  · rw [if_neg e, if_neg e]; fin_cases o <;> simp
theorem every_unit {K : ℕ} (f : Prog Q R (ZMod 2)) : every (S := reg Unit K) (fun _ => f) = f.bind fun v => .ret fun _ => v := by
  show (f.bind fun a => Prog.ret (Fin.cons a Fin.elim0 : Fin 1 → ZMod 2)).bind _ = _
  refine (Law.bind_assoc _ _ _).trans (congrArg _ (funext fun a => congrArg Prog.ret (funext fun x => ?_)))
  exact (show ∀ i : Fin 1, (Fin.cons a Fin.elim0 : Fin 1 → ZMod 2) i = a from fun i => by fin_cases i; rfl) _
theorem layer_unit {K : ℕ} (l) (f : Prog Q R (ZMod 2)) (k : Tree (reg Unit K) Q R α) (ψ) :
    (Tree.layer l (fun _ => f) k).shadow ψ = f.bind fun v => k.shadow (shift l (fun _ => v) ψ) := by
  rw [shadow_layer, every_unit, Law.bind_assoc]; rfl
/-- The step after the layer of reads, on the value v of the routine. -/
def last (t : ℝ) (h : 0 ≤ t ∧ t ≤ 1) (v : ZMod 2) : Prog Q R Bool :=
  .draw (if v ≠ 0 then toss t h else .pure 0) fun o => .ret (o = 1)
theorem layer_tilt (f : Prog Q R (ZMod 2)) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    (Tree.layer (S := reg Unit 1) Finset.univ (fun _ => f) (tilt t)).shadow (point (fun _ => (), 0, ())) = f.bind (last t h) := by
  rw [layer_unit]
  refine congrArg _ (funext fun v => ?_)
  rw [shift_point, tilt_shadow h]
  simp [last]
theorem reads_shadow (f : Prog Q R (ZMod 2)) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : (reads f t).shadow () = f.bind (last t h) :=
  layer_tilt f h
theorem reads_meets {f : Prog Q R (ZMod 2)} {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) {o} {ok : Prog Q R (ZMod 2) → Prop} (u : ok f) :
    (reads f t).Meets o ok 1 1 0 := ⟨mass_point _, fun _ => ⟨fun _ => u, (Finset.card_fin 1).le, le_rfl, tilt_caps h.1 h.2⟩⟩
theorem unit : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
theorem bit_ne (r : Bool) : bit r ≠ 0 ↔ r = true := by cases r <;> simp [bit]
theorem bit_injective : Function.Injective bit := by intro a b; cases a <;> cases b <;> simp [bit]
theorem last_bit (r : Bool) : (last 1 unit (bit r) : Prog Q R Bool) = .draw (.pure (if r then 1 else 0)) fun o : Fin 2 => .ret (o = 1) := by
  cases r <;> simp [last, bit, toss_one]
theorem fixed_last_bit (g : (x : Q) → R x) (r : Bool) : fixed g (last 1 unit (bit r)) = .pure r := by
  rw [last_bit]; cases r <;> simp [fixed]
theorem plain_one (x : Q) {o : Q → Bool} (h : o x) : Law.Plain o (one x) 1 := ⟨h, one_pos, fun _ => trivial⟩
end Quantum.More
