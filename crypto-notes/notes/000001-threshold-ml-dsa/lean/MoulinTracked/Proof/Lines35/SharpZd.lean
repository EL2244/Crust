import MoulinTracked.Proof.Lines35.SharpCls
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped BigOperators Classical

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab

section generic
variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma zd_le_pairs {G : PLines ι Pt XS} {D : ℕ} (hG : Geo8 G D) (ρ : ℝ) {z : ℝ} (hz : 0 ≤ z) (K : ℕ)
    {W : ι → Finset (Fin XS) → ℝ} (hW0 : ∀ a, W a ∅ = 1) (hWn : ∀ a T, 0 ≤ W a T)
    (hW : ∀ a T, T.card = 2 → ∑ k ∈ range (K - 2), lc G ρ a T k ^ 2 * z ^ k ≤ W a T) {L : ℕ} (hL : L ≤ 6) :
    Zd G ρ (2 * L) K * z ^ K ≤ ZW G W L := by
  let W' : ι → Finset (Fin XS) → ℝ := fun a T =>
    if T.card = 0 ∨ T.card = 2 then W a T else ∑ k ∈ range (K - T.card), lc G ρ a T k ^ 2 * z ^ k
  refine (zd_le hG ρ hz K (W := W') (fun a => by simp [W', hW0]) (fun a T hT => ?_) L).trans (sum_le_sum fun S hS => ?_)
  · simp only [W']
    split_ifs with h
    · have h2 : T.card = 2 := h.resolve_left (card_pos.2 hT).ne'
      rw [h2]; exact hW a T h2
    · exact le_rfl
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hS
    by_cases ho : ∀ a, Even (S a).card
    · refine le_of_eq (prod_congr rfl fun a _ => if_pos ?_)
      by_cases ha : a ∈ lns S
      · have := (edges_ge hG h1 (fun a _ => ho a) ha).2
        obtain ⟨j, hj⟩ := ho a
        omega
      · left; rw [S_empty ha, card_empty]
    · obtain ⟨a, ha⟩ := not_forall.1 ho
      have hodd := Nat.not_even_iff_odd.1 ha
      rw [prod_eq_zero (mem_univ a)]
      · exact prod_nonneg fun a _ => hWn a _
      · simp only [W']
        rw [if_neg (by obtain ⟨j, hj⟩ := hodd; omega)]
        exact sum_eq_zero fun k _ => by rw [lc_odd G ρ a hodd]; simp

lemma sum_four {a b c d : ι} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (K : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) (h0 : ∀ i j k l, 0 ≤ F i j k l) :
    ∑ m ∈ piAntidiag {a, b, c, d} K, F (m a) (m b) (m c) (m d) ≤
      ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1), if i + j + k ≤ K then F i j k (K - (i + j + k)) else 0 := by
  have hs : ∀ m ∈ piAntidiag {a, b, c, d} K, m a + m b + m c + m d = K := fun m hm => by
    have := (mem_piAntidiag.1 hm).1
    rw [sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]), sum_pair cd] at this
    omega
  have h := sum_le_of_inj (piAntidiag {a, b, c, d} K) (range (K + 1) ×ˢ range (K + 1) ×ˢ range (K + 1))
    (fun m => (m a, m b, m c)) (fun m hm m' hm' e => ?_) (fun m hm => ?_)
    (fun p => if p.1 + p.2.1 + p.2.2 ≤ K then F p.1 p.2.1 p.2.2 (K - (p.1 + p.2.1 + p.2.2)) else 0)
    fun p => by split_ifs; exacts [h0 _ _ _ _, le_rfl]
  · simp only [sum_product] at h
    refine le_trans (le_of_eq (sum_congr rfl fun m hm => ?_)) h
    have := hs m hm
    rw [if_pos (by omega), show K - (m a + m b + m c) = m d by omega]
  · simp only [Prod.mk.injEq] at e
    have h1 := hs m hm; have h2 := hs m' hm'
    funext u
    by_cases hu : u ∈ ({a, b, c, d} : Finset ι)
    · simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    · rw [by_contra fun h => hu ((mem_piAntidiag.1 hm).2 u h), by_contra fun h => hu ((mem_piAntidiag.1 hm').2 u h)]
  · have := hs m hm
    simp only [mem_product, mem_range]
    omega

end generic

def nl (s t : Bool) : ℕ := s.toNat + t.toNat
def m2 (s t : Bool) (k : ℕ) : ℚ := mu (nl s t) (2 - nl s t) k

lemma mu0 (i j k : ℕ) : 0 ≤ mu i j k := by
  unfold mu; split_ifs
  exacts [dy0 _, le_rfl]

lemma lc_pair {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) (a : Fin PRO.H) {x y : Fin 93} (h : x ≠ y) {k : ℕ} (hk : k ≤ 50) :
    lc PRO.lines ρ a {x, y} k ^ 2 ≤ oL PRO.lines a x * oL PRO.lines a y * (m2 (cs x) (cs y) k : ℝ) := by
  have e1 : cL {x, y} = nl (cs x) (cs y) := by
    unfold cL nl cs
    by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4 <;> simp [filter_insert, filter_singleton, hx, hy, h]
  have e2 := cL_cH {x, y}
  rw [card_pair h] at e2
  have := lc_mu hρ a {x, y} (k := k) (by omega) (by omega) (by omega)
  rwa [prod_pair h, show cH {x, y} = 2 - nl (cs x) (cs y) by omega, e1] at this

noncomputable def o8 (t : Cyc (Fin PRO.H) 93) : ℝ :=
  oL PRO.lines t.1.1 t.2.1 * oL PRO.lines t.1.1 t.2.2.1 * (oL PRO.lines t.1.2.1 t.2.2.1 * oL PRO.lines t.1.2.1 t.2.2.2.1) *
  (oL PRO.lines t.1.2.2.1 t.2.2.2.1 * oL PRO.lines t.1.2.2.1 t.2.2.2.2) *
  (oL PRO.lines t.1.2.2.2 t.2.2.2.2 * oL PRO.lines t.1.2.2.2 t.2.1)

lemma o8_le (t : Cyc (Fin PRO.H) 93) :
    o8 t ≤ th (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) (dirs dir t) t.2 / 6422 ^ 8 := by
  have n := oL_nonneg PRO.lines
  have e : ∀ (l l' : Fin PRO.H) (x : Fin 93), oL PRO.lines l x * oL PRO.lines l' x ≤
      (fw (cs x) (cat (dir l)) (cat (dir l')) x : ℝ) / 6422 ^ 2 := fun l l' x => by
    rw [fw, if_pos (show decide (x.val < 4) = cs x from rfl)]
    refine (mul_le_mul (oL_ew l x) (oL_ew l' x) (n _ _) ((n _ _).trans (oL_ew l x))).trans (le_of_eq ?_)
    push_cast; ring
  have e0 : ∀ (l l' : Fin PRO.H) (x : Fin 93), 0 ≤ oL PRO.lines l x * oL PRO.lines l' x := fun _ _ _ => mul_nonneg (n _ _) (n _ _)
  have h := mul_le_mul (mul_le_mul (mul_le_mul (e t.1.2.2.2 t.1.1 t.2.1) (e t.1.1 t.1.2.1 t.2.2.1) (e0 _ _ _)
    ((e0 _ _ _).trans (e _ _ _))) (e t.1.2.1 t.1.2.2.1 t.2.2.2.1) (e0 _ _ _)
    (mul_nonneg ((e0 _ _ _).trans (e _ _ _)) ((e0 _ _ _).trans (e _ _ _)))) (e t.1.2.2.1 t.1.2.2.2 t.2.2.2.2) (e0 _ _ _)
    (mul_nonneg (mul_nonneg ((e0 _ _ _).trans (e _ _ _)) ((e0 _ _ _).trans (e _ _ _))) ((e0 _ _ _).trans (e _ _ _)))
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · unfold o8; ring
  · unfold th dirs; ring

def cyc (c : Bool → Bool → Bool → Bool → ℚ) : ℚ :=
  19321 / 8 / 6422 ^ 8 * ∑ s0, ∑ s1, ∑ s2, ∑ s3, if c s0 s1 s2 s3 = 0 then 0 else c s0 s1 s2 s3 * Ncyc s0 s1 s2 s3

theorem cyc_sum (Φ : Names.Sub (Fin PRO.H) 93 → ℝ) (hodd : ∀ S, (∃ a, Odd (S a).card) → Φ S = 0)
    (c : Bool → Bool → Bool → Bool → ℚ) (c0 : ∀ s0 s1 s2 s3, 0 ≤ c s0 s1 s2 s3)
    (h : ∀ t S, Reads PRO.lines t S → Φ S ≤ (c (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) : ℝ) * o8 t) :
    ∑ S ∈ univ.filter (fun S : Names.Sub (Fin PRO.H) 93 => EvenS PRO.lines S ∧ (inc S).card = 8), Φ S ≤ cyc c := by
  have c0' : ∀ s0 s1 s2 s3, (0 : ℝ) ≤ c s0 s1 s2 s3 := fun _ _ _ _ => by exact_mod_cast c0 _ _ _ _
  let f : Cyc (Fin PRO.H) 93 → Bool × Bool × Bool × Bool → ℝ := fun t s =>
    c s.1 s.2.1 s.2.2.1 s.2.2.2 / 6422 ^ 8 * th s.1 s.2.1 s.2.2.1 s.2.2.2 (dirs dir t) t.2
  have f0 : ∀ t s, 0 ≤ f t s := fun t s => mul_nonneg (div_nonneg (c0' _ _ _ _) (by positivity)) (th_nn _ _ _ _ _ _)
  have h1 := sum_cycles (geo8 PRO_good) Φ (fun t => ∑ s, f t s) (fun t => sum_nonneg fun s _ => f0 t s) hodd
    fun t S hr => (h t S hr).trans ((mul_le_mul_of_nonneg_left (o8_le t) (c0' _ _ _ _)).trans
      (le_trans (le_of_eq (by simp only [f]; ring)) (single_le_sum (fun s _ => f0 t s)
        (mem_univ (cs t.2.1, cs t.2.2.1, cs t.2.2.2.1, cs t.2.2.2.2)))))
  rw [sum_comm] at h1
  have h2 := h1.trans (sum_le_sum fun s _ => (mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left (class_le s.1 s.2.1 s.2.2.1 s.2.2.2) (div_nonneg (c0' _ _ _ _) (by positivity))))
  have e : ((cyc c : ℚ) : ℝ) * 8 = ∑ s : Bool × Bool × Bool × Bool,
      (c s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ) / 6422 ^ 8 * (19321 * (Ncyc s.1 s.2.1 s.2.2.1 s.2.2.2 : ℝ)) := by
    have : ∀ x y : ℚ, (if x = 0 then 0 else x * y) = x * y := fun x y => by split_ifs with h <;> simp [h]
    simp only [cyc, this, Fintype.sum_prod_type, mul_sum]
    push_cast
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith

def c4 (K : ℕ) (s0 s1 s2 s3 : Bool) : ℚ := ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1),
  if i + j + k ≤ K then m2 s0 s1 i * m2 s1 s2 j * m2 s2 s3 k * m2 s3 s0 (K - (i + j + k)) else 0

lemma m20 (s t : Bool) (k : ℕ) : 0 ≤ m2 s t k := mu0 _ _ _

lemma c40 (K : ℕ) (s0 s1 s2 s3 : Bool) : 0 ≤ c4 K s0 s1 s2 s3 :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    exacts [mul_nonneg (mul_nonneg (mul_nonneg (m20 _ _ _) (m20 _ _ _)) (m20 _ _ _)) (m20 _ _ _), le_rfl]

lemma wS_reads {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) {K : ℕ} (hK : K ≤ 50) {t : Cyc (Fin PRO.H) 93} {S : Names.Sub (Fin PRO.H) 93}
    (r : Reads PRO.lines t S) :
    wS PRO.lines ρ S K ≤ (c4 K (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) : ℝ) * o8 t := by
  have hc := r.closed
  rw [wS, r.lns]
  simp only [prod_insert (show t.1.1 ∉ ({t.1.2.1, t.1.2.2.1, t.1.2.2.2} : Finset _) by simp [hc.2.1, r.ac, hc.1.symm]),
    prod_insert (show t.1.2.1 ∉ ({t.1.2.2.1, t.1.2.2.2} : Finset _) by simp [hc.2.2.1, r.bd]), prod_pair hc.2.2.2.1,
    r.sa, r.sb, r.sc, r.sd]
  refine (sum_four hc.2.1 r.ac hc.1.symm hc.2.2.1 r.bd hc.2.2.2.1 K (fun i j k l =>
    lc PRO.lines ρ t.1.1 {t.2.1, t.2.2.1} i ^ 2 * (lc PRO.lines ρ t.1.2.1 {t.2.2.1, t.2.2.2.1} j ^ 2 *
      (lc PRO.lines ρ t.1.2.2.1 {t.2.2.2.1, t.2.2.2.2} k ^ 2 * lc PRO.lines ρ t.1.2.2.2 {t.2.2.2.2, t.2.1} l ^ 2)))
    fun _ _ _ _ => by positivity).trans ?_
  rw [c4]
  push_cast
  simp only [sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  split_ifs with h
  · have p1 := lc_pair hρ t.1.1 r.wx (k := i) (by omega)
    have p2 := lc_pair hρ t.1.2.1 r.xy (k := j) (by omega)
    have p3 := lc_pair hρ t.1.2.2.1 r.yz (k := k) (by omega)
    have p4 := lc_pair hρ t.1.2.2.2 r.zw (k := K - (i + j + k)) (by omega)
    refine (mul_le_mul p1 (mul_le_mul p2 (mul_le_mul p3 p4 (sq_nonneg _) ((sq_nonneg _).trans p3)) (by positivity)
      ((sq_nonneg _).trans p2)) (by positivity) ((sq_nonneg _).trans p1)).trans (le_of_eq ?_)
    unfold o8; push_cast; ring
  · simp

lemma wS_odd (ρ : ℝ) (K : ℕ) {S : Names.Sub (Fin PRO.H) 93} (h : ∃ a, Odd (S a).card) : wS PRO.lines ρ S K = 0 :=
  let ⟨a, ha⟩ := h
  sum_eq_zero fun m _ => prod_eq_zero (mem_filter.2 ⟨mem_univ a, card_pos.1 ha.pos⟩) (by rw [lc_odd _ ρ a ha]; simp)

end MoulinTracked.Proof.Lines35.Sharp
