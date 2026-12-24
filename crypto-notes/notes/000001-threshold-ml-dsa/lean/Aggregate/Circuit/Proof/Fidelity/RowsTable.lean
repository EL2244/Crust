import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.RowsParts
import Aggregate.Circuit.Proof.Fidelity.RowsTableAlg
open Aggregate.Iop.Fidelity.Tree

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows.Table

open Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K}

theorem val_ofList (l : List (Lc R)) (i : ℕ) : val φ σ (ofList l i) = vals φ σ l i := rfl

theorem tv {t : List (Lc R)} {n : ℕ} {f : ℕ → E} (h : TabV φ σ t n f) (i : ℕ) (hi : i < n) :
    vals φ σ t i = f i := h.2 i hi

theorem spec_ladder (n : ℕ) (x : Lc R) :
    Spec X σ (ladder X.O n x) fun l => TabV φ σ l (n + 1) fun i => val φ σ x ^ 2 ^ i := by
  induction n generalizing x with
  | zero =>
    refine Spec.pure fun _ => ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp
  | succ n ih =>
    refine (bindM (V.sq φ x) fun y => bindM (ih y) fun r => pureM (x :: r)).mono ?_
    rintro _ - ⟨y, hy, r, hr, rfl⟩
    refine ⟨by simp [hr.1], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i => rw [V.vals_cons_succ, tv φ hr i (by omega), hy, ← pow_mul, ← pow_succ']

theorem prime_add (i : ℕ) :
    2 ^ 23 + 2 ^ 0 = prime (if i < 9 then 0 else 1) + 2 ^ (if i < 9 then 13 else 17) := by
  by_cases h : i < 9
  · rw [if_pos h, if_pos h, show prime 0 = 8380417 from rfl]; norm_num
  · rw [if_neg h, if_neg h, show prime 1 = 8257537 from rfl]; norm_num

theorem spec_primeLadder (S : Shape) (e : List (List (Lc R))) (i : ℕ) :
    Spec X σ (primeLadder X.O S e i) fun l => ∀ η : E, η ≠ 0 →
      TabV φ σ (e.getD (i % 9) []) 24 (fun k => η ^ 2 ^ k) →
      TabV φ σ l (S.kb - 1 + 1) fun k => (η ^ prime (if i < 9 then 0 else 1)) ^ 2 ^ k := by
  refine (bindM (V.mul φ _ _) fun top => bindM spec_hintE fun q => bindM (V.assertMul φ _ _ _) fun _ =>
    spec_ladder φ _ q).mono ?_
  rintro l - ⟨top, ht, q, -, _, hq, hl⟩ η h0 he
  rw [ht, val_ofList, val_ofList, val_ofList, tv φ he 23 (by omega), tv φ he 0 (by omega),
    tv φ he _ (by split_ifs <;> omega)] at hq
  have : val φ σ q = η ^ prime (if i < 9 then 0 else 1) := by
    refine mul_right_cancel₀ (pow_ne_zero (2 ^ if i < 9 then 13 else 17) h0) ?_
    rw [hq, ← pow_add, ← pow_add, prime_add i]
  rwa [this] at hl

theorem spec_nibble (rb : Pt R) (e0 : Lc R) (bits : ℕ) (l : List (Lc R)) (i : ℕ) :
    Spec X σ (nibble X.O rb e0 bits l i) fun c => ∀ (x : E) (n : ℕ), bits ≤ n →
      TabV φ σ l n (fun k => x ^ 2 ^ k) → val φ σ e0 = ∏ b ∈ range 4, (1 + pv φ σ rb b) →
      val φ σ c = nib (pv φ σ rb) bits x i := by
  refine (bindM (V.eachTab φ 4 _ _ fun b _ => V.mulAdd φ _ _ _) fun f => bindM (V.prod φ f) fun p =>
    pureM _).mono ?_
  rintro _ h1 ⟨f, hf, p, hp, rfl⟩ x n hn hl he
  rw [V.val_add, hp, he, hf.1, nib]
  congr 1
  refine prod_congr rfl fun b hb => ?_
  rw [tv φ hf b (mem_range.1 hb), V.val_one φ h1]
  split_ifs with hc
  · rw [val_ofList, tv φ hl _ (by omega)]; rfl
  · rw [V.val_one φ h1]; rfl

theorem spec_nibbles (rb : Pt R) (e0 : Lc R) (lads : List (List (Lc R))) (bits : ℕ) :
    Spec X σ (nibbles X.O rb e0 lads bits) fun ns => ∀ u < lads.length, ∀ (x : E) (n : ℕ), bits ≤ n →
      TabV φ σ (lads.getD u []) n (fun k => x ^ 2 ^ k) →
      val φ σ e0 = ∏ b ∈ range 4, (1 + pv φ σ rb b) →
      TabV φ σ (ns.getD u []) ((bits + 3) / 4) (nib (pv φ σ rb) bits x) := by
  refine (V.eachAt _ _ lads fun l _ => V.eachRange _ _ _ fun i _ => spec_nibble φ rb e0 bits l i).mono ?_
  rintro ns - ⟨hl, h⟩ u hu x n hn ht he
  have := h u hu (hl ▸ hu)
  rw [List.getD_eq_getElem _ _ hu] at ht
  rw [List.getD_eq_getElem _ _ (hl ▸ hu)]
  exact ⟨this.1, fun i hi => this.2 i hi [] x n hn ht he⟩

variable (σ) in
def zOf (tp rt : Pt R) (b : ℕ) : E := (1 + pv φ σ tp b) * (1 + pv φ σ rt b)
variable (σ) in
def oOf (tp rt : Pt R) (b : ℕ) : E := pv φ σ tp b * pv φ σ rt b

variable (σ) in
def Pairs (tp rt : Pt R) (pair : List (Lc R × Lc R)) : Prop :=
  pair.length = 7 ∧ ∀ j < 7, val φ σ (pair.getD j ([], [])).1 = zOf φ σ tp rt j ∧
    val φ σ (pair.getD j ([], [])).2 = oOf φ σ tp rt j

theorem spec_eq2 (tp rt : Pt R) : Spec X σ (eq2 X.O tp rt) fun r =>
    Pairs φ σ tp rt r.1 ∧ TabV φ σ r.2 128 (tens 7 (zOf φ σ tp rt) (oOf φ σ tp rt)) := by
  have turn (j : ℕ) : Spec X σ (do
      let o ← mul X.O (tp j) (rt j)
      pure (sum X.O [one X.O, tp j, rt j, o], o)) fun x : Lc R × Lc R =>
      val φ σ x.1 = zOf φ σ tp rt j ∧ val φ σ x.2 = oOf φ σ tp rt j := by
    refine (bindM (V.mul φ _ _) fun o => pureM _).mono ?_
    rintro _ h1 ⟨o, ho, rfl⟩
    refine ⟨?_, ho⟩
    simp only [V.val_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, V.val_one φ h1, ho,
      zOf, pv]
    ring
  refine (bindM (V.eachRange 7 _ _ fun j _ => turn j) fun pair => bindM (V.tensor φ _) fun en =>
    bindM (V.tensor φ _) fun ew => bindM (V.eachTab φ 128 _ _ fun p _ => V.mul φ _ _) fun e2 =>
    pureM _).mono ?_
  rintro _ - ⟨pair, ⟨hl, hp⟩, en, hn, ew, hw, e2, h2, rfl⟩
  refine ⟨⟨hl, fun j hj => hp j hj _⟩, h2.1, fun p hp' => ?_⟩
  have l4 : (pair.take 4).length = 4 := by simp [hl]
  have l3 : (pair.drop 4).length = 3 := by simp [hl]
  rw [l4] at hn
  rw [l3] at hw
  have := tens_split (a := 4) (l := p % 16) (by omega) 3 (p / 16) (zOf φ σ tp rt) (oOf φ σ tp rt)
  rw [show 2 ^ 4 * (p / 16) + p % 16 = p by omega] at this
  rw [tv φ h2 p hp', val_ofList, val_ofList, tv φ hn _ (by omega), tv φ hw _ (by omega), this, tens, tens]
  congr 1 <;> refine prod_congr rfl fun k hk => ?_
  · have hk := mem_range.1 hk
    have e : (pair.take 4).getD k ([], []) = pair.getD k ([], []) := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [e]; split_ifs
    · exact (hp k (by omega) _).2
    · exact (hp k (by omega) _).1
  · have hk := mem_range.1 hk
    have e : (pair.drop 4).getD k ([], []) = pair.getD (4 + k) ([], []) := by
      simp [List.getD_eq_getElem?_getD]
    rw [e]; split_ifs
    · exact (hp (4 + k) (by omega) _).2
    · exact (hp (4 + k) (by omega) _).1

theorem dot_lane {e2 ns : List (Lc R)} {W N : ℕ → E} {a k : ℕ} (h2 : TabV φ σ e2 128 W)
    (hn : TabV φ σ ns k N) (ha : a + k ≤ 128) :
    ∑ i ∈ range (Tree.toList k (frm a (ofList e2))).length,
      vals φ σ (Tree.toList k (frm a (ofList e2))) i * vals φ σ ns i = ∑ i ∈ range k, W (a + i) * N i := by
  rw [V.length_toList]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [V.vals_toList φ _ hi, hn.2 i hi, ← h2.2 (a + i) (by omega)]; rfl

variable [Algebra (ZMod 2) K] {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem spec_laneSums (hK : M.KB ≤ 40) (hk : 1 ≤ M.KB) (eta : List (Lc R)) (rb tp rt : Pt R) :
    Spec X σ (laneSums X.O (shapeOf M kw0 kw1) eta rb tp rt) fun r => Pairs φ σ tp rt r.1 ∧
      val φ σ r.2.1 = ∏ b ∈ range 4, (1 + pv φ σ rb b) ∧ ∀ η : ℕ → E, TabV φ σ eta 9 η →
      (∀ t < 9, η t ≠ 0) →
      TabV φ σ r.2.2.1 9 (sB η (pv φ σ rb) (zOf φ σ tp rt) (oOf φ σ tp rt)) ∧
      vals φ σ r.2.2.2 0 = sK M η (pv φ σ rb) (zOf φ σ tp rt) (oOf φ σ tp rt) 0 ∧
      vals φ σ r.2.2.2 1 = sK M η (pv φ σ rb) (zOf φ σ tp rt) (oOf φ σ tp rt) 1 := by
  refine (bindM (V.eachAt _ _ eta fun x _ => spec_ladder φ 23 x) fun e =>
    bindM (V.eachRange 18 _ _ fun i _ => spec_primeLadder φ _ e i) fun q =>
    bindM (spec_eq2 φ tp rt) fun p => bindM (V.prod φ _) fun e0 =>
    bindM (spec_nibbles φ rb e0 _ 23) fun ns => bindM (spec_nibbles φ rb e0 q _) fun nk =>
    bindM (V.eachRange 81 _ _ fun i _ => V.dot φ _ _) fun ln =>
    bindM (V.eachRange 18 _ _ fun i _ => V.dot φ _ _) fun kl => pureM _).mono ?_
  rintro _ h1 ⟨e, ⟨hel, he⟩, q, ⟨hql, hq⟩, p, ⟨hp, h2⟩, e0, h0, ns, hns, nk, hnk, ln, ⟨-, hln⟩, kl,
    ⟨hkl, hk'⟩, rfl⟩
  have he0 : val φ σ e0 = ∏ b ∈ range 4, (1 + pv φ σ rb b) := by
    rw [h0, show (notsOn X.O rb 0 4).length = 4 by simp [notsOn]]
    refine prod_congr rfl fun b hb => ?_
    rw [notsOn, V.vals_map φ _ _ b (by simpa using hb), V.val_compl φ h1]
    simp [pv]
  refine ⟨hp, he0, fun η hη hne => ?_⟩
  have e9 : e.length = 9 := hel.trans hη.1
  have lad (t : ℕ) (ht : t < 9) : TabV φ σ (e.getD t []) 24 fun k => η t ^ 2 ^ k := by
    have := he t (hη.1 ▸ ht) (e9 ▸ ht)
    rwa [← V.vals_getElem φ (hη.1 ▸ ht), hη.2 t ht, ← List.getD_eq_getElem _ []] at this
  have nsU (u : ℕ) (hu : u < 17) : TabV φ σ (ns.getD u []) 6 (nib (pv φ σ rb) 23 (zb η u)) := by
    have hl : u < (e ++ (e.take 8).map List.tail).length := by simp [e9]; omega
    by_cases h9 : u < 9
    · refine hns u hl _ 24 (by norm_num) ?_ he0
      rw [List.getD_append _ _ _ _ (e9 ▸ h9), zb, if_pos h9]; exact lad u h9
    · refine hns u hl _ 23 le_rfl ?_ he0
      have l := lad (u - 9) (by omega)
      have : (e ++ (e.take 8).map List.tail).getD u [] = (e.getD (u - 9) []).drop 1 := by
        rw [List.getD_append_right _ _ _ _ (by omega), e9]
        simp [List.getD_eq_getElem?_getD, show u - 9 < 8 by omega,
          List.getElem?_eq_getElem (show u - 9 < e.length by omega)]
      rw [this, zb, if_neg h9]
      refine ⟨by rw [List.length_drop, l.1], fun k hk => ?_⟩
      rw [V.vals_drop, tv φ l _ (by omega), add_comm, pow_succ', pow_mul]
  have nkI (i : ℕ) (hi : i < 18) : TabV φ σ (nk.getD i []) ((M.KB + 3) / 4)
      (nib (pv φ σ rb) M.KB (η (i % 9) ^ prime (if i < 9 then 0 else 1))) :=
    hnk i (hql ▸ hi) _ (M.KB - 1 + 1) (by show M.KB ≤ _; omega)
      (hq i hi [] _ (hne _ (by omega)) (lad _ (by omega))) he0
  have klI (i : ℕ) (hi : i < 18) : vals φ σ kl i = ∑ j ∈ range ((M.KB + 3) / 4),
      tens 7 (zOf φ σ tp rt) (oOf φ σ tp rt) (10 * (i % 9) + j) *
        nib (pv φ σ rb) M.KB (η (i % 9) ^ prime (if i < 9 then 0 else 1)) j :=
    (hk' i hi []).2.trans (dot_lane φ h2 (nkI i hi) (show 10 * (i % 9) + (M.KB + 3) / 4 ≤ 128 by omega))
  refine ⟨⟨by simp, fun v hv => ?_⟩, ?_, ?_⟩
  · rw [V.vals_map_range, if_pos hv, V.val_sum, V.sum_vals, V.length_toList, sB]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    have := (hln (9 * v + t) (by omega) []).2
    rw [show (9 * v + t) % 9 = t by omega, show (9 * v + t) / 9 = v by omega,
      dot_lane φ h2 (nsU (t + v) (by omega)) (by omega)] at this
    rw [V.vals_toList φ _ ht, ← this]; rfl
  · rw [V.vals_cons_zero, V.val_sum, V.sum_vals, show (kl.take 9).length = 9 by simp [hkl], sK]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [V.vals_take, if_pos ht, klI t (by omega), Nat.mod_eq_of_lt ht, if_pos ht]
  · rw [V.vals_cons_succ, V.vals_cons_zero, V.val_sum, V.sum_vals,
      show (kl.drop 9).length = 9 by simp [hkl], sK]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [V.vals_drop, klI (9 + t) (by omega), show (9 + t) % 9 = t by omega, if_neg (by omega)]

omit [Algebra (ZMod 2) K] in
theorem spec_groupSums (S : Shape) (hlt : S.hb + 1 ≤ S.cut) (tp rt : Pt R) (pair : List (Lc R × Lc R))
    (e0 : Lc R) (sb sk : List (Lc R)) :
    Spec X σ (groupSums X.O S (frm 7 tp) (frm 7 rt) pair e0 sb sk) fun c =>
      Pairs φ σ tp rt pair → ∀ (z o : ℕ → E) (lw : E), zOf φ σ tp rt = z → oOf φ σ tp rt = o →
      (∏ j ∈ range S.hb, (z (7 + j) + o (7 + j))) *
        ∏ j ∈ range (S.cut - (S.hb + 1)), z (7 + (S.hb + 1 + j)) = lw →
      val φ σ c = (z (7 + S.cut) + o (7 + S.cut)) *
        ((∏ j ∈ range 7, (z j + o j)) * (∏ j ∈ range S.cut, (z (7 + j) + o (7 + j))) * val φ σ e0 +
          lw * z (7 + S.hb) * vals φ σ sb 0 + lw * o (7 + S.hb) * vals φ σ sk 0 +
          ∑ v ∈ range 8, tens S.cut (from' 7 z) (from' 7 o) (2 ^ (S.hb + 1) + v) * vals φ σ sb (v + 1)) +
      lw * o (7 + S.hb) * o (7 + S.cut) * (vals φ σ sk 0 + vals φ σ sk 1) := by
  refine (bindM (V.seqTab φ S.cut _ _ fun j _ => V.mul φ _ _) fun ol => bindM (V.prodList φ _) fun total =>
    bindM (V.prodP φ _ _) fun low => bindM (V.prodList φ _) fun a => bindM (V.mul φ _ _) fun w1 =>
    bindM (V.mul φ _ _) fun w2 => bindM (V.seqTab φ 8 _ _ fun v _ => V.prodP φ _ _) fun w =>
    bindM (V.dot φ _ _) fun first => bindM (V.mul φ _ _) fun second => bindM (V.mul φ _ _) fun x =>
    V.dot φ _ _).mono ?_
  rintro c h1 ⟨ol, hol, total, ht, low, hlow, a, ha, w1, hw1, w2, hw2, w, hw, first, ⟨-, hf⟩, second,
    hs, x, hx, -, hc⟩ ⟨hpl, hp⟩ z o lw ez eo el
  have two := V.two φ X
  rw [ez, eo] at hp
  have ho (j : ℕ) (hj : j < S.cut) : val φ σ (ofList ol j) = o (7 + j) := eo ▸ hol.2 j hj
  have hF (j : ℕ) : val φ σ (sum X.O [one X.O, frm 7 tp j, frm 7 rt j]) = z (7 + j) + o (7 + j) := by
    subst ez eo
    simp only [V.val_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, V.val_one φ h1,
      zOf, oOf, pv, frm]
    linear_combination (-(val φ σ (tp (7 + j)) * val φ σ (rt (7 + j)))) * two
  have hZ (j : ℕ) (hj : j < S.cut) : val φ σ (add X.O (sum X.O [one X.O, frm 7 tp j, frm 7 rt j])
      (ofList ol j)) = z (7 + j) := by
    rw [V.val_add, hF, ho j hj]; linear_combination (o (7 + j)) * two
  have eT : val φ σ total = (∏ j ∈ range 7, (z j + o j)) * ∏ j ∈ range S.cut, (z (7 + j) + o (7 + j)) := by
    rw [ht, List.map_append, List.prod_append, V.prod_vals, V.prod_vals, V.length_toList, List.length_map, hpl]
    refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) (prod_congr rfl fun j hj => ?_)
    · have hj := mem_range.1 hj
      have hj' : j < pair.length := by omega
      have := hp j hj
      rw [List.getD_eq_getElem _ _ hj'] at this
      rw [V.vals_map φ _ _ j hj', V.val_add, this.1, this.2]
    · exact (V.vals_toList φ _ (mem_range.1 hj)).trans (hF j)
  have eA : val φ σ a = lw := by
    rw [ha, List.map_cons, List.prod_cons, hlow, V.prod_vals, V.length_toList, ← el]
    refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => hF j) (prod_congr rfl fun j hj => ?_)
    have hj := mem_range.1 hj
    exact (V.vals_toList φ _ hj).trans (hZ (S.hb + 1 + j) (by omega))
  have e1 : val φ σ w1 = lw * z (7 + S.hb) := by rw [hw1, eA, hZ _ hlt]
  have e2 : val φ σ w2 = lw * o (7 + S.hb) := by rw [hw2, eA, ho _ hlt]
  have eW (v : ℕ) (hv : v < 8) :
      vals φ σ w v = tens S.cut (from' 7 z) (from' 7 o) (2 ^ (S.hb + 1) + v) := by
    rw [tv φ hw v hv, tens]
    refine prod_congr rfl fun j hj => ?_
    show val φ σ (if (2 ^ (S.hb + 1) + v).testBit j then _ else _) = _
    split_ifs
    · exact ho j (mem_range.1 hj)
    · exact hZ j (mem_range.1 hj)
  have eF : val φ σ first = val φ σ total * val φ σ e0 + val φ σ w1 * vals φ σ sb 0 +
      val φ σ w2 * vals φ σ sk 0 + ∑ v ∈ range 8, vals φ σ w v * vals φ σ sb (v + 1) := by
    rw [hf, List.length_cons, List.length_cons, List.length_cons, hw.1, sum_range_succ', sum_range_succ',
      sum_range_succ', ← List.drop_one]
    simp only [V.vals_cons_zero, V.vals_cons_succ, V.vals_drop, val_ofList, add_comm 1]
    ring
  have eE : val φ σ (eq1 X.O (frm 7 tp S.cut) (frm 7 rt S.cut)) = z (7 + S.cut) + o (7 + S.cut) := by
    rw [← hF, V.val_eq1 φ h1]
    simp [V.val_one φ h1, add_assoc]
  have eS : val φ σ second = o (7 + S.cut) := eo ▸ hs
  have eC : val φ σ c = val φ σ (eq1 X.O (frm 7 tp S.cut) (frm 7 rt S.cut)) * val φ σ first +
      val φ σ x * val φ σ (add X.O (ofList sk 0) (ofList sk 1)) := by
    rw [hc, List.length_cons, List.length_singleton, sum_range_succ, sum_range_one]; rfl
  rw [eC, eE, V.val_add, val_ofList, val_ofList, hx, eS, eF, eT, e1, e2,
    sum_congr rfl fun v hv => by rw [eW v (mem_range.1 hv)]]

theorem _root_.Aggregate.Iop.Fidelity.Rows.table_ok (hM : M.Ok) (hk : 1 ≤ M.KB) : TableOk X φ σ M kw0 kw1 := by
  intro eta o
  have hK : M.KB ≤ 40 := hM.sizes.2.2.2.2.2.2.2.2.1
  have hlt : M.hb + 1 ≤ M.cut := by
    have := cut_le M
    by_contra h
    have : 2 ^ M.cut ≤ 2 ^ (M.hb + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine (bindM (spec_scope (bindM (spec_laneSums φ hK hk eta o.rb o.tp o.rt) fun l =>
    spec_groupSums φ (shapeOf M kw0 kw1) hlt o.tp o.rt l.1 l.2.1 l.2.2.1 l.2.2.2)) fun tv =>
    V.assertEq φ tv o.dv).mono ?_
  rintro - - ⟨c, ⟨l, ⟨hp, he, hl⟩, hg⟩, hv⟩ η b hη hne hrb htp hrt hdv
  have := V.charP φ X
  obtain ⟨hB, h0, h1⟩ := hl η hη hne
  have g := hg hp _ _ (lowWeight M (zOf φ σ o.tp o.rt) (oOf φ σ o.tp o.rt)) rfl rfl rfl
  rw [he, h0, h1, tv φ hB 0 (by norm_num), sum_congr rfl fun v hv => by
    rw [tv φ hB (v + 1) (by have := mem_range.1 hv; omega)]] at g
  rw [Trees.BotOut.TableHolds, hdv, ← hv, g.trans (table_sum M η _ _ _ hK).symm]
  refine sum_congr rfl fun x _ => ?_
  rw [V.eqv_congr (p := b.tp) (q := pv φ σ o.tp) htp, V.eqv_congr (p := b.rt) (q := pv φ σ o.rt) hrt,
    eqv_mul_eqv, prod_congr rfl fun i hi => by rw [hrb i (mem_range.1 hi)]]
  rfl

end Aggregate.Iop.Fidelity.Rows.Table
