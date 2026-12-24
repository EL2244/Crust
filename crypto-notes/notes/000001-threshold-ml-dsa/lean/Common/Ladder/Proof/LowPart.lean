import Common.Ladder.Proof.Each
import Common.Ladder.Proof.Ring
import Common.Ladder.Statement.Forgery
/-! # Refilling the low part of a uniform key -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β ι : Type} {R : Q → Type} {n : ℕ}

theorem each_bind (p : Fin n → PMF α) (f : Fin n → α → PMF β) :
    each n (fun i => (p i).bind (f i)) = (each n p).bind fun v => each n fun i => f i (v i) := by
  induction n with
  | zero => simp only [each, pmf_pure, PMF.pure_bind]
  | succ n ih =>
    simp only [each_succ', ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
theorem map_unif_apply [Fintype ι] [Nonempty ι] {φ : ι → α} (hφ : Injective φ) (u : α) :
    (unif ι).map φ u = if u ∈ Set.range φ then (Fintype.card ι : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · obtain ⟨v, rfl⟩ := h
    rw [tsum_eq_single v fun w hw => if_neg fun e => hw (hφ e).symm, if_pos rfl, unif, PMF.uniformOfFintype_apply]
  · exact ENNReal.tsum_eq_zero.2 fun w => if_neg fun e => h ⟨w, e.symm⟩
/-- A uniform value, drawn again within its class, is uniform. -/
theorem unif_redraw [Fintype α] [Nonempty α] (g : α → β) (r : β → PMF α)
    (hr : ∀ u, r (g u) u = ({t | g t = g u}.ncard : ℝ≥0∞)⁻¹) (h0 : ∀ j u, g u ≠ j → r j u = 0) :
    ((unif α).bind fun t => r (g t)) = unif α := by
  ext u
  simp only [PMF.bind_apply, unif, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← mul_sum]
  have : ∑ t, r (g t) u = ∑ t with g t = g u, ({t | g t = g u}.ncard : ℝ≥0∞)⁻¹ := by
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : g t = g u
    · rw [if_pos h, h, hr]
    · rw [if_neg h, h0 _ _ (Ne.symm h)]
  have c : {t | g t = g u}.ncard = #{t | g t = g u} := by rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [this, sum_const, nsmul_eq_mul, c, ENNReal.mul_inv_cancel, mul_one]
  · exact Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨u, by simp⟩)
  · exact ENNReal.natCast_ne_top _

/-- The high part of one coefficient. -/
def high₁ (x : Fq) : Fin 1024 := .ofNat _ ((x.val - modpm x.val 8192) / 8192).toNat
def loOf (j : Fin 1024) : ℤ := max 0 (8192 * j.val - 4095)
def hiOf (j : Fin 1024) : ℤ := min (q - 1) (8192 * j.val + 4096)
def refill₁ (j : Fin 1024) : PMF Fq := Int.cast <$> interval (loOf j) (hiOf j - loOf j).toNat
theorem hiOf_eq (j : Fin 1024) : hiOf j = min 8380416 (8192 * (j.val : ℤ) + 4096) := by
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  unfold hiOf; omega
theorem high₁_iff (x : Fq) (j : Fin 1024) : high₁ x = j ↔ loOf j ≤ x.val ∧ x.val ≤ hiOf j := by
  have hx : x.val < 8380417 := ZMod.val_lt x
  have hj := j.isLt
  rw [Fin.ext_iff, high₁, Fin.val_ofNat, hiOf_eq, loOf, modpm]
  generalize x.val = a at *
  split_ifs <;> omega
theorem refill₁_apply (j : Fin 1024) (u : Fq) :
    (high₁ u = j → refill₁ j u = ({t | high₁ t = j}.ncard : ℝ≥0∞)⁻¹) ∧ (high₁ u ≠ j → refill₁ j u = 0) := by
  have hj := j.isLt
  have l0 : 0 ≤ loOf j := le_max_left _ _
  have h0 : hiOf j ≤ 8380416 := by rw [hiOf_eq]; omega
  have lh : loOf j ≤ hiOf j := by rw [hiOf_eq, loOf]; omega
  let φ : Fin ((hiOf j - loOf j).toNat + 1) → Fq := fun v => ((loOf j + v.val : ℤ) : Fq)
  have val : ∀ v, ((φ v).val : ℤ) = loOf j + v.val := fun v => by
    have := v.isLt
    have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
    rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have inj : Injective φ := fun v w e => Fin.ext (by have := val v; rw [e, val w] at this; omega)
  have ran : ∀ u, u ∈ Set.range φ ↔ high₁ u = j := fun u => by
    rw [high₁_iff]
    constructor
    · rintro ⟨v, rfl⟩; have := v.isLt; rw [val]; omega
    · rintro ⟨a, b⟩
      refine ⟨⟨(u.val - loOf j).toNat, by omega⟩, ?_⟩
      have : loOf j + ((u.val - loOf j).toNat : ℤ) = u.val := by omega
      simp only [φ, this, Int.cast_natCast, ZMod.natCast_zmod_val]
  have card : {t | high₁ t = j}.ncard = Fintype.card (Fin ((hiOf j - loOf j).toNat + 1)) := by
    rw [show {t | high₁ t = j} = Set.range φ from Set.ext fun u => (ran u).symm, Set.ncard_range_of_injective inj,
      Nat.card_eq_fintype_card]
  have : refill₁ j = (unif _).map φ := by
    simp only [refill₁, interval, pmf_map, PMF.map_comp]; rfl
  rw [this, map_unif_apply inj, card]
  exact ⟨fun h => if_pos ((ran u).2 h), fun h => if_neg fun h' => h ((ran u).1 h')⟩
theorem refill_eq (t1 : Vec 6 (Fin 1024)) : refill t1 = each _ fun i => refill₁ (t1 i) := rfl
theorem high_refill {t1 : Vec 6 (Fin 1024)} {u : Vec 6 Fq} (hu : u ∈ (refill t1).support) : high u = t1 := by
  funext i
  have := each_support hu i
  rw [PMF.mem_support_iff] at this
  by_contra h
  rw [high_form] at h
  exact this ((refill₁_apply _ _).2 h)
theorem unif_refill : ((unif (Vec 6 Fq)).bind fun t => refill (high t)) = unif (Vec 6 Fq) := by
  rewrite [← each_unif, high_fun]
  exact (each_bind (fun _ => unif Fq) fun _ x => refill₁ (high₁ x)).symm.trans
    (congrArg _ (funext fun _ => unif_redraw high₁ refill₁ (fun u => (refill₁_apply _ u).1 rfl)
      fun j u => (refill₁_apply j u).2))

variable (W : World)
theorem nma_real (full : Bool) (χ : PMF Pair) (ω : ℕ) (B : KeyOnly W) :
    W.nma full χ ω B = W.env.Pr (W.matrix >>= fun a => sample χ >>= fun s => toMlwe W full ω B a (image a.2 s)) := by
  simp only [World.nma, SigScheme.nma, World.mldsa, bind_assoc, pure_bind, toMlwe, of_shown]
theorem lowPart : LowPart := fun W χ ω B => by
  constructor
  · have : W.env.Pr (W.matrix >>= fun a => sample (unif (Vec 6 Fq)) >>= toMlwe W false ω (withRefill B) a) =
        W.env.Pr (W.matrix >>= fun a => sample (unif (Vec 6 Fq)) >>= toMlwe W true ω B a) := by
      refine Same.pr (Same.right _ fun a => ?_) _
      conv_rhs => rw [← unif_refill]
      refine Same.trans (Same.right _ fun t => ?_) (Same.sample_bind _ (fun t => refill (high t)) _).symm
      simp only [toMlwe, withRefill, bind_assoc, high_shown]
      refine Same.sample_right _ fun u hu => Same.of_eq ?_
      unfold toMlwe
      simp only [PK.of, high_refill hu, shown, if_true]
    rw [nma_real, nma_real]
    unfold World.mlwe lwe
    linarith
  · exact (nma_real W false χ ω B).trans (nma_real W true χ ω fun k => B (k.1, shown false k.2)).symm
end Common.Ladder
