import Rime.Mldsa87.Proof.Lemmas.Open
import Rime.Mldsa87.Proof.Lemmas.Sums
import Rime.Mldsa87.Proof.Lemmas.TokenInd
import Rime.Mldsa87.Proof.Lemmas.TrySpec
open Rime.Constants Rime.Lemmas.Binding Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw piPMF_apply)
open Rime.Lemmas.Hybrids (coin cond)
open Rime.Lemmas.GaussianHints (Flat Within)
open Rime.Lemmas.OneRound.Tok (unif)
variable {α β : Type}

theorem Ex_ind (p : PMF α) (E : α → Prop) : Ex p (fun a => ind (E a)) = share p E :=
  tsum_congr fun a => by by_cases h : E a <;> simp [ind, h]
theorem share_mul_cond [Inhabited α] (p : PMF α) (E : α → Prop) (a : α) :
    share p E * Hybrids.cond p E a = if E a then p a else 0 := by
  by_cases h : share p E = 0
  · rw [h, zero_mul]; exact (le_zero_iff.1 ((le_share p E a).trans h.le)).symm
  · rw [cond_apply h, mul_left_comm,
      ENNReal.mul_inv_cancel h (ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one p E)), mul_one]
theorem prod_apply (p : PMF α) (q : PMF β) (a : α) (b : β) : prodPMF p q (a, b) = p a * q b :=
  bind_pair_apply p (fun _ => q) a b
theorem coin_bind {c : ℝ≥0∞} (hc : c ≤ 1) (p q : PMF α) (a : α) :
    ((Hybrids.coin c).bind fun b => if b then p else q) a = c * p a + (1 - c) * q a := by
  rw [PMF.bind_apply, tsum_fintype]
  simp [Hybrids.coin, min_eq_left hc]

theorem tries : Tries := by
  intro Ω E Z N V _ _ _ _ _ _ T hT v ⟨r, e⟩
  obtain ⟨h0, h1, ht⟩ := hT
  have hpos : ∀ n, ENNReal.ofReal (T.top n) ≠ 0 := fun n => (ENNReal.ofReal_pos.2 (ht n).1).ne'
  have hc : ∀ r, ENNReal.ofReal T.thin * ∏ n, T.table n (T.img r n) / ENNReal.ofReal (T.top n) ≤ 1 := fun r =>
    mul_le_one' (ENNReal.ofReal_le_one.2 h1) (Finset.prod_le_one' fun n _ =>
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (ht n).2 _))
  rw [Tables.once, PMF.bind_apply, tsum_eq_single r]
  · rw [coin_bind (hc r), PMF.pure_apply, if_neg (by simp), mul_zero, add_zero]
    have inj : Function.Injective fun p : N → V × E => some ((fun n => (p n).1, r, fun n => (p n).2) :
        (N → V) × Ω × (N → E)) := fun p q h => by
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
      exact funext fun n => Prod.ext (congrFun h.1 n) (congrFun h.2 n)
    have hm := map_inj_apply inj
      (piPMF fun n => Hybrids.cond (prodPMF (unif V) (T.P₂ n)) (T.Hits n (T.img r n))) fun n => (v n, e n)
    simp only at hm
    rw [hm, piPMF_apply, mul_assoc, ← Finset.prod_mul_distrib]
    have each : ∀ n, T.table n (T.img r n) / ENNReal.ofReal (T.top n) *
        Hybrids.cond (prodPMF (unif V) (T.P₂ n)) (T.Hits n (T.img r n)) (v n, e n) =
        (ENNReal.ofReal (T.top n))⁻¹ * (unif V (v n) * (T.P₂ n (e n) * ind (T.Hits n (T.img r n) (v n, e n)))) := fun n => by
      rw [div_eq_mul_inv, mul_right_comm, Tables.table, Ex_ind, share_mul_cond, prod_apply, mul_comm]
      unfold ind; split_ifs <;> simp
    have hind : ∏ n, ind (T.Hits n (T.img r n) (v n, e n)) =
        ind (∀ n, T.inCell n (T.image (r, e) n - T.gad n (v n))) := by
      by_cases h : ∀ n, T.inCell n (T.image (r, e) n - T.gad n (v n))
      · rw [ind_true h]; exact Finset.prod_eq_one fun n _ => ind_true (h n)
      · obtain ⟨n, hn⟩ := not_forall.1 h
        rw [ind_false h]; exact Finset.prod_eq_zero (Finset.mem_univ n) (ind_false hn)
    have htop : ENNReal.ofReal (T.thin / ∏ n, T.top n) =
        ENNReal.ofReal T.thin * ∏ n, (ENNReal.ofReal (T.top n))⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (Finset.prod_pos fun n _ => (ht n).1),
        ENNReal.ofReal_prod_of_nonneg fun n _ => (ht n).1.le, div_eq_mul_inv,
        ENNReal.prod_inv_distrib fun i _ j _ _ => Or.inl (hpos i)]
    simp only [each, Finset.prod_mul_distrib, hind]
    rw [htop, ← pi_unif, piPMF_apply, Tables.whole, prod_apply, piPMF_apply]
    ring
  · intro r' hr
    rw [coin_bind (hc r'), PMF.pure_apply, if_neg (by simp), PMF.map_apply]
    simp [Ne.symm hr]

theorem share_shift {Ω X D : Type} [AddCommGroup X] {P : PMF Ω} {φ : Ω → X} {e : ℝ≥0∞} (hf : Flat P φ e)
    (Round : X → D) (d : D) (g g' : X) :
    share P (fun r => Round (φ r - g) = d) ≤ e * share P fun r => Round (φ r - g') = d := by
  have key : ∀ g, share P (fun r => Round (φ r - g) = d) = ∑' x, P.map φ (x + g) * ind (Round x = d) := fun g => by
    rw [← Ex_ind, ← Ex_map P φ fun x => ind (Round (x - g) = d), Ex, ← (Equiv.addRight g).tsum_eq]
    simp
  rw [key, key, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => by rw [← mul_assoc]; gcongr; exact hf _ _
theorem share_prod (p : PMF α) (q : PMF β) (E : α × β → Prop) :
    share (prodPMF p q) E = Ex p fun a => share q fun b => E (a, b) := by
  rw [← Ex_ind, Ex_prod]; simp only [Ex_ind]
theorem map_fst_apply (p : PMF (α × β)) (a : α) : p.map Prod.fst a = ∑' b, p (a, b) := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single a] <;> simp +contextual [eq_comm]

theorem served_of (cuts : Cuts) : Served := by
  intro Ω E Z N V D _ _ _ _ _ _ _ _ T Round d φ ep k hT hR hf s₀ h15 hk hφ hep h32
  set cell := fun (r : Ω × (N → E)) (v : N → V) => Round fun n => T.image r n - T.gad n (v n) with hcell
  let base := prodPMF (unif (N → V)) T.whole
  let Ev : (N → V) × Ω × (N → E) → Prop := fun x => cell x.2 x.1 = d
  let mass := fun v => share T.whole fun r => cell r v = d
  have hshift : ∀ v v', mass v ≤ expo ep * mass v' := fun v v' =>
    share_shift hf Round d (fun n => T.gad n (v n)) fun n => T.gad n (v' n)
  have hcellW : ∀ v, mass v ≤ expo ep * cellLaw Round d ∧ cellLaw Round d ≤ expo ep * mass v := fun v => by
    have h := within_cell hf Round (-fun n => T.gad n (v n)) d
    have e : (T.whole.map fun r => Round (T.image r + -fun n => T.gad n (v n))) d = mass v := by
      rw [PMF.map_apply]; refine tsum_congr fun r => ?_
      simp only [← sub_eq_add_neg, eq_comm (a := d)]; congr
    rwa [e] at h
  have hZ : share base Ev = Ex (unif (N → V)) mass := share_prod _ _ _
  have hZt : share base Ev ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one _ _)
  have hq : 0 ≤ T.thin / ∏ n, T.top n := div_nonneg hT.1 (Finset.prod_nonneg fun n _ => (hT.2.2 n).1.le)
  have hs₀ : s₀ = T.thin / (∏ n, T.top n) * (cellLaw Round d).toReal := by simp only [s₀]; ring
  have real : ∀ {x y : ℝ≥0∞}, y ≠ ⊤ → x ≤ expo ep * y → x.toReal ≤ Real.exp ep * y.toReal := fun {x y} hy h => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have up : share base Ev ≤ expo ep * cellLaw Round d := hZ ▸ Ex_le_const _ fun v => (hcellW v).1
  have down : cellLaw Round d ≤ expo ep * share base Ev := by
    rw [hZ, ← Ex_mul_left, ← Ex_const (unif (N → V)) (cellLaw Round d)]
    exact Ex_mono _ fun v => (hcellW v).2
  have hcl : cellLaw Round d ≠ 0 := fun h => by
    rw [hs₀, h] at hk; simp at hk; linarith
  have hm0 : ∀ v, mass v ≠ 0 := fun v h => hcl (le_zero_iff.1 (by simpa [h] using (hcellW v).2))
  have hZ0 : share base Ev ≠ 0 := fun h => hcl (le_zero_iff.1 (by simpa [h] using down))
  have hπ : ∀ v r, Hybrids.cond base Ev (v, r) = unif (N → V) v * (if cell r v = d then T.whole r else 0) * (share base Ev)⁻¹ :=
    fun v r => by rw [cond_apply hZ0, prod_apply]; simp only [Ev, mul_ite, mul_zero]
  have hfst : ∀ v, (Hybrids.cond base Ev).map Prod.fst v = unif (N → V) v * mass v * (share base Ev)⁻¹ := fun v => by
    rw [map_fst_apply]; simp only [hπ, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]; rfl
  have hW := cuts (N → V) (Ω × (N → E)) T.once (Hybrids.cond base Ev) (unif _)
    (T.thin / (∏ n, T.top n) * (share base Ev).toReal) s₀ φ ep k (mul_nonneg hq ENNReal.toReal_nonneg)
    (fun ⟨v, r⟩ => by
      rw [tries _ _ _ _ _ T hT, ENNReal.ofReal_mul hq, ENNReal.ofReal_toReal hZt, mul_assoc _ (share base Ev),
        share_mul_cond, prod_apply]
      congr 1
      by_cases h : Ev (v, r)
      · rw [if_pos h, ind_true ((hR _).1 h), mul_one]
      · rw [if_neg h, ind_false fun h' => h ((hR _).2 h'), mul_zero])
    (fun v => by
      rw [hfst]
      constructor
      · have : mass v ≤ expo ep * share base Ev := by
          rw [hZ, ← Ex_mul_left, ← Ex_const (unif (N → V)) (mass v)]
          exact Ex_mono _ fun v' => hshift v v'
        calc _ ≤ unif (N → V) v * (expo ep * share base Ev) * (share base Ev)⁻¹ := by gcongr
          _ = expo ep * unif (N → V) v * (share base Ev * (share base Ev)⁻¹) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hZ0 hZt, mul_one]
      · have : share base Ev ≤ expo ep * mass v := hZ ▸ Ex_le_const _ fun v' => hshift v' v
        calc unif (N → V) v = unif (N → V) v * (share base Ev * (share base Ev)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hZ0 hZt, mul_one]
          _ ≤ unif (N → V) v * (expo ep * mass v * (share base Ev)⁻¹) := by gcongr
          _ = _ := by ring)
    (by rw [hs₀, mul_left_comm]; exact mul_le_mul_of_nonneg_left (real (PMF.apply_ne_top _ _) up) hq)
    (by rw [hs₀, mul_left_comm]; exact mul_le_mul_of_nonneg_left (real hZt down) hq) h15 hk hφ hep h32
  have same : ((unif (N → V)).bind fun u => Tok.mix φ (PMF.pure (u, none))
      ((Hybrids.cond (Hybrids.cond base Ev) (·.1 = u)).map fun x => (u, some x.2))) = late T.whole cell φ d := by
    unfold late
    congr 1; funext u; congr 1
    have hsh : share (Hybrids.cond base Ev) (·.1 = u) = unif (N → V) u * mass u * (share base Ev)⁻¹ := by
      rw [← hfst, PMF.map_apply]; exact tsum_congr fun x => by simp only [eq_comm (a := u)]; congr
    have hu0 : unif (N → V) u ≠ 0 := by simp
    have hsh0 : share (Hybrids.cond base Ev) (·.1 = u) ≠ 0 :=
      hsh ▸ mul_ne_zero (mul_ne_zero hu0 (hm0 u)) (ENNReal.inv_ne_zero.2 hZt)
    have snd : (Hybrids.cond (Hybrids.cond base Ev) (·.1 = u)).map Prod.snd = Hybrids.cond T.whole fun r => cell r u = d := by
      ext r
      rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single u, tsum_eq_single r, if_pos rfl, cond_apply hsh0,
        if_pos rfl, hπ, hsh, cond_apply (hm0 u)]
      · have a := ENNReal.mul_inv_cancel hu0 (PMF.apply_ne_top _ _)
        rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hZ0)) (Or.inr (ENNReal.inv_ne_zero.2 hZt)),
          ENNReal.mul_inv (Or.inl hu0) (Or.inl (PMF.apply_ne_top _ _)), inv_inv]
        calc _ = (unif (N → V) u * (unif (N → V) u)⁻¹) * (share base Ev * (share base Ev)⁻¹) *
              ((if cell r u = d then T.whole r else 0) * (mass u)⁻¹) := by ring
          _ = _ := by rw [a, ENNReal.mul_inv_cancel hZ0 hZt, one_mul, one_mul]
      · intro r' hr; rw [if_neg (Ne.symm hr)]
      · intro v hv; simp [cond_apply hsh0, hv]
    rw [← snd, PMF.map_comp]; rfl
  rw [same] at hW
  set x := ep * (1 + 64 * k)
  have hx : 0 ≤ x := by positivity
  refine (Rime.tv_le_of_mul _ _ (ENNReal.ofReal (Real.exp (-x))) fun a => ?_).trans ?_
  · calc _ ≤ ENNReal.ofReal (Real.exp (-x)) * (expo x * late T.whole cell φ d a) := by gcongr; exact (hW a).1
      _ = _ := by
        rw [← mul_assoc, expo, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ENNReal.ofReal_one, one_mul]
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-x)])
end Rime.Lemmas.OneRound.Lat
