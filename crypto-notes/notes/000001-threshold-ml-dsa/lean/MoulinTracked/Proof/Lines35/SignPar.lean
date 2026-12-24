import MoulinTracked.Proof.Lines35.SharpZd
import MoulinTracked.Proof.Lines35.SignAlgB
import MoulinTracked.Proof.Lines35.SignClosed
import MoulinTracked.Proof.Lines35.SignComp

open Finset
open scoped Classical

set_option maxRecDepth 4000

namespace MoulinTracked.Proof.Lines35.Sign

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names
open List (replicate)

def tr (x : ℕ) : Tr :=
  if x < 4 then (65, 65, 65) else ((weightOf 0 x).natAbs ^ 2, (weightOf 1 x).natAbs ^ 2, (weightOf 2 x).natAbs ^ 2)

noncomputable def W35 (e : Fin PRO.H × Fin 93) : ℝ := (s3 (PRO.kindN e.1) (tr e.2) : ℕ)

lemma W35_nn (e) : 0 ≤ W35 e := Nat.cast_nonneg _
lemma tr_runs : (List.range 93).map tr = cls.flatMap fun c => replicate c.1 c.2 := by decide +kernel
lemma tr_mem : ∀ x < 93, (∃ c ∈ cls, c.2 = tr x) ∧ le3 (tr x) (121, 121, 121) := by decide +kernel

lemma sum_cls (F : Tr → ℕ) : ∑ x : Fin 93, F (tr x) = (cls.map fun c => c.1 * F c.2).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun x => F (tr x)) 93, show ∑ x ∈ range 93, F (tr x) = (((List.range 93).map tr).map F).sum
    by rw [List.map_map]; rfl, tr_runs]
  induction cls with
  | nil => rfl
  | cons c l ih => simp [ih]

lemma s3_mono {a b : Tr} (h : le3 a b) (t : ℕ) : s3 t a ≤ s3 t b := by
  unfold s3; split_ifs; exacts [h.1, h.2.1, h.2.2]

lemma s3_ln (t k : ℕ) (P : Tr → ℕ) : s3 t (ln k P) = ∑ x : Fin 93, s3 t (tr x) ^ k * P (tr x) := by
  rw [sum_cls fun w => s3 t w ^ k * P w]
  unfold s3; split_ifs <;> rfl

lemma point_le (a : Fin PRO.H) (x : Fin 93) (v : Tr) : ∑ b ∈ nb PRO.lines a x, s3 (PRO.kindN b) v ≤ ps v := by
  let env : Fin 35 → ℕ := fun d => if d.val < 21 then v.1 else if d.val < 22 then max v.1 (max v.2.1 v.2.2) else v.2.2
  have h1 : ∀ b : Fin PRO.H, s3 (PRO.kindN b) v ≤ env (Sharp.dir b) := fun b => by
    have hk : PRO.kindN b = PRO.kind (Sharp.dir b).val (PRO.dirOf b).2 := rfl
    simp only [env]
    split_ifs with h0 h1
    · rw [hk, Prof.kind, if_pos (show _ < PRO.type0 from h0)]; rfl
    · unfold s3; split_ifs <;> omega
    · rw [hk, Prof.kind, if_neg (show ¬ _ < PRO.type0 from h0), if_pos (show PRO.type2 ≤ _ from not_lt.1 h1)]; rfl
  have inj : ∀ {b b' : Fin PRO.H}, PRO.lines.pt b x = PRO.lines.pt b' x → Sharp.dir b = Sharp.dir b' → b = b' :=
    fun h e => same_dir PRO_good h (congrArg Fin.val e)
  have h2 : ∑ b ∈ nb PRO.lines a x, env (Sharp.dir b) ≤ ∑ d ∈ univ.erase (Sharp.dir a), env d := by
    rw [← sum_image (s := nb PRO.lines a x) (g := Sharp.dir) (f := env) fun b hb b' hb' e =>
      inj ((mem_filter.1 hb).2.2.trans (mem_filter.1 hb').2.2.symm) e]
    refine sum_le_sum_of_subset fun d hd => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hd
    exact mem_erase.2 ⟨fun e => (mem_filter.1 hb).2.1 (inj (mem_filter.1 hb).2.2 e), mem_univ _⟩
  have h3 := sum_erase_add univ env (mem_univ (Sharp.dir a))
  have h4 : ∑ d, env d = 21 * v.1 + 13 * v.2.2 + max v.1 (max v.2.1 v.2.2) := by
    refine (Fin.sum_univ_eq_sum_range (fun d => if d < 21 then v.1 else if d < 22 then max v.1 (max v.2.1 v.2.2) else v.2.2) 35).trans ?_
    simp only [sum_range_succ, sum_range_zero, Nat.reduceLT, ↓reduceIte]; ring
  have h5 : min v.1 v.2.2 ≤ env (Sharp.dir a) := by simp only [env]; split_ifs <;> omega
  have h6 : ∑ b ∈ nb PRO.lines a x, s3 (PRO.kindN b) v ≤ ∑ b ∈ nb PRO.lines a x, env (Sharp.dir b) :=
    Finset.sum_le_sum fun b _ => h1 b
  unfold ps; omega

lemma step_line {k : ℕ} {w} (hw : ∀ e, w e = W35 e ^ k) {ws} {P : Tr → ℕ}
    (h : ∀ e, Tot PRO.lines ws false e ≤ (P (tr e.2) : ℕ)) (e) :
    Tot PRO.lines (w :: ws) true e ≤ (s3 (PRO.kindN e.1) (ln k P) : ℕ) := by
  obtain ⟨a, x⟩ := e
  rw [Tot_cons, sum_line, s3_ln]
  push_cast
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset x univ) fun _ _ _ => by positivity)
  rw [hw]
  exact mul_le_mul_of_nonneg_left (h (a, y)) (pow_nonneg (W35_nn _) k)

lemma step_point {k : ℕ} {w} (hw : ∀ e, w e = W35 e ^ k) {ws} {L : Tr}
    (h : ∀ e, Tot PRO.lines ws true e ≤ (s3 (PRO.kindN e.1) L : ℕ)) (e) :
    Tot PRO.lines (w :: ws) false e ≤ (pt k L (tr e.2) : ℕ) := by
  obtain ⟨a, x⟩ := e
  rw [Tot_cons, sum_point]
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (by rw [← Nat.cast_sum]; exact Nat.cast_le.2 (point_le a x _))
  rw [hw]
  refine (mul_le_mul_of_nonneg_left (h (b, x)) (pow_nonneg (W35_nn _) k)).trans (le_of_eq ?_)
  simp only [W35, s3]; split_ifs <;> push_cast <;> rfl

variable {Lm : ℕ} {tl : ℕ → Tr} {μt μf : List ℕ} {q1 q0 : Tr} {T z : ℕ → ℕ}

lemma tot_le (h : ParOK Lm tl μt μf q1 q0 T z) : ∀ k, k ≤ 2 * Lm - 4 →
    (∀ e, Tot PRO.lines (replicate k W35) true e ≤ (s3 (PRO.kindN e.1) (tl k) : ℕ)) ∧
    ∀ e, Tot PRO.lines (replicate k W35) false e ≤ (tp tl k (tr e.2) : ℕ)
  | 0, _ => ⟨fun e => by
      have := s3_mono h.tl0 (PRO.kindN e.1)
      rw [show s3 (PRO.kindN e.1) (1, 1, 1) = 1 by unfold s3; split_ifs <;> rfl] at this
      show (1 : ℝ) ≤ _
      exact_mod_cast this, fun e => by show (1 : ℝ) ≤ _; simp [tp]⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := tot_le h k (by omega)
    exact ⟨fun e => (step_line (fun e => (pow_one _).symm) h2 e).trans (Nat.cast_le.2 (s3_mono (h.step k (by omega)) _)),
      step_point (fun e => (pow_one _).symm) h1⟩

theorem par35 (h : ParOK Lm tl μt μf q1 q0 T z) : Par PRO.lines W35 121 (2 * Lm - 1) (muOf μt μf) where
  nn := W35_nn
  le e := Nat.cast_le.2 ((s3_mono (tr_mem _ e.2.2).2 _).trans (by unfold s3; split_ifs <;> rfl))
  long b g e h4 hK := by
    obtain ⟨j, rfl⟩ : ∃ j, g = j + 4 := ⟨g - 4, by omega⟩
    obtain ⟨h1, h2⟩ := tot_le h (j + 1) (by omega)
    rw [show j + 4 - 3 = j + 1 from rfl, muOf, Nat.add_sub_cancel]
    cases b
    · obtain ⟨c, hc, e1⟩ := (tr_mem _ e.2.2).1
      refine (mul_le_mul_of_nonneg_left (h2 e) (by positivity)).trans ?_
      exact_mod_cast e1 ▸ h.muF j (by omega) c hc
    · refine (mul_le_mul_of_nonneg_left (h1 e) (by positivity)).trans ?_
      exact_mod_cast (Nat.mul_le_mul_left _ (by unfold s3; split_ifs <;> omega)).trans (h.muT j (by omega))

lemma sum_edges {A B : Fin PRO.H × Fin 93 → ℝ} (hA : ∀ e, 0 ≤ A e) {P : Tr → ℕ} {u v : Tr}
    (h1 : ∀ e, A e ≤ (P (tr e.2) : ℕ)) (h2 : ∀ e, B e ≤ (s3 (PRO.kindN e.1) v : ℕ)) (h3 : le3 (ln 1 P) u) :
    ∑ e, W35 e * A e * B e ≤ (dot3 u v : ℕ) := by
  have e : ((dot3 u v : ℕ) : ℝ) = ∑ a : Fin PRO.H, ((s3 (PRO.kindN a) u * s3 (PRO.kindN a) v : ℕ) : ℝ) := by
    rw [R1.sum_kind_PRO fun t => ((s3 t u * s3 t v : ℕ) : ℝ)]; simp [dot3, s3]
  rw [e, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  have := Nat.mul_le_mul_right (s3 (PRO.kindN a) v) (s3_mono h3 (PRO.kindN a))
  rw [s3_ln, Finset.sum_mul] at this
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (by rw [← Nat.cast_sum]; exact Nat.cast_le.2 this)
  rw [pow_one]
  push_cast
  exact (mul_le_mul_of_nonneg_left (h2 _) (mul_nonneg (W35_nn _) (hA _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 _) (W35_nn _)) (Nat.cast_nonneg _))

lemma closed35 (h : ParOK Lm tl μt μf q1 q0 T z) (l : ℕ) (h4 : 4 ≤ l) (hl : l ≤ Lm) :
    ∑ e, W35 e * Kn PRO.lines (replicate (2 * l - 1) W35) true e e ≤ T l := by
  obtain ⟨h1, h2⟩ := tot_le h (2 * l - 8) (by omega)
  have o : ∀ e, W35 e = W35 e ^ 1 := fun e => (pow_one _).symm
  have t1 := fun e => (step_line (k := 2) (fun _ => rfl) (step_point (k := 2) (fun _ => rfl) (step_line (k := 2) (fun _ => rfl)
    (step_point (ws := []) (L := (1, 1, 1)) o fun e => by unfold s3; split_ifs <;> simp [Tot, Wm]))) e).trans
    (Nat.cast_le.2 (s3_mono h.sq1 _))
  have t0 := step_point (k := 2) (fun _ => rfl) (step_line (k := 2) (fun _ => rfl) (step_point (k := 2) (fun _ => rfl)
    (step_line (ws := []) (P := fun _ => 1) o fun e => by simp [Tot, Wm])))
  have a := sum_edges (Tot_nn (pos_rep W35_nn _) false) h2 t1
    (by have := h.step (2 * l - 8) (by omega); rwa [show 2 * l - 8 + 1 = 2 * l - 7 by omega] at this)
  have b := sum_edges (Tot_nn ((pos_rep (fun e => sq_nonneg (W35 e)) 3).append (pos_rep W35_nn 1)) false) t0 h1 h.sq0
  have c := closed_le (geo8 PRO_good) W35_nn h4
  have d : ((dot3 (tl (2 * l - 7)) q1 : ℕ) : ℝ) + (dot3 q0 (tl (2 * l - 8)) : ℕ) ≤ 2 * T l := by
    have := h.closed l hl h4
    rw [show dot3 (tl (2 * l - 8)) q0 = dot3 q0 (tl (2 * l - 8)) by simp only [dot3, mul_comm]] at this
    exact_mod_cast this
  simp only [mul_right_comm _ (Tot PRO.lines (replicate (2 * l - 8) W35) true _)] at c
  exact le_of_mul_le_mul_left (c.trans ((add_le_add a b).trans d)) two_pos

def cq (s : Bool) : ℚ := if s then 65 ^ 2 else 6422 ^ 2

lemma four35 : Z0 PRO.lines W35 4 ≤ (Sharp.cyc fun a b c d => cq a * cq b * cq c * cq d : ℚ) := by
  have w : ∀ l l' x, W35 (l, x) * W35 (l', x) = (cq (cs x) : ℝ) * (oL PRO.lines l x * oL PRO.lines l' x) := fun l l' x => by
    have s : ∀ l : Fin PRO.H, ¬ x.val < 4 → W35 (l, x) = (PRO.lines.w l x : ℝ) ^ 2 := fun l h => by
      have hk := kind3 l
      rw [W35, tr, if_neg h, w_eq]
      generalize PRO.kindN l = t at hk
      interval_cases t <;> simp [s3]
    by_cases h : x.val < 4
    · simp [W35, tr, s3, cq, cs, oL, h]; norm_num
    · rw [s l h, s l' h]; simp [cq, cs, oL, h]; ring
  simp only [Z0, ZH, mul_one]
  refine Sharp.cyc_sum (pw (lw W35)) (fun S ⟨a, ha⟩ => prod_eq_zero (mem_univ a) ?_) _
    (fun _ _ _ _ => by unfold cq; split_ifs <;> positivity) fun t S r => le_of_eq ?_
  · rw [lw, haf, if_neg (Nat.not_even_iff_odd.2 ha)]; simp
  obtain ⟨c1, c2, c3, c4, -⟩ := r.closed
  rw [pw, ← prod_subset (subset_univ (lns S)) fun a _ ha => by simp [lw, haf, S_empty ha], r.lns,
    prod_insert (by simp [c2, r.ac, c1.symm]), prod_insert (by simp [c3, r.bd]), prod_pair c4, r.sa, r.sb, r.sc, r.sd]
  simp only [lw, card_pair r.wx, card_pair r.xy, card_pair r.yz, card_pair r.zw, prod_pair r.wx, prod_pair r.xy,
    prod_pair r.yz, prod_pair r.zw, show haf 2 = 1 from rfl, Nat.cast_one, one_mul]
  have := congrArg₂ (· * ·) (congrArg₂ (· * ·) (w t.1.2.2.2 t.1.1 t.2.1) (w t.1.1 t.1.2.1 t.2.2.1))
    (congrArg₂ (· * ·) (w t.1.2.1 t.1.2.2.1 t.2.2.2.1) (w t.1.2.2.1 t.1.2.2.2 t.2.2.2.2))
  unfold Sharp.o8
  push_cast
  linear_combination this

theorem z35 (h : ParOK Lm tl μt μf q1 q0 T z) (h4 : (Sharp.cyc fun a b c d => cq a * cq b * cq c * cq d) ≤ z 4) :
    ∀ n, n ≤ Lm → Z0 PRO.lines W35 n ≤ z n :=
  Z0_le (geo8 PRO_good) W35_nn (closed35 h) h.z0 fun n _ hn => (h.zs n hn).imp_left fun e => by
    subst e; exact four35.trans (by exact_mod_cast h4)

end MoulinTracked.Proof.Lines35.Sign
