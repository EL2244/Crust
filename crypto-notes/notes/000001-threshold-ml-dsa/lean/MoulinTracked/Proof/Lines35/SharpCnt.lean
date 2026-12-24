import MoulinTracked.Proof.Lines35.LibNamesGeo
import MoulinTracked.Proof.Lines35.SharpCyc
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped BigOperators Classical

set_option maxRecDepth 4000

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma cs2 {P Q : Type} [Fintype P] (T : Finset Q) (u v : Q → P) (hu : Set.InjOn u T) (hv : Set.InjOn v T)
    (F G : P → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∑ p, F p ^ 2 ≤ a ^ 2) (hG : ∑ p, G p ^ 2 ≤ b ^ 2) :
    ∑ q ∈ T, F (u q) * G (v q) ≤ a * b := by
  have k : ∀ (u : Q → P) (F : P → ℝ), Set.InjOn u T → ∑ q ∈ T, F (u q) ^ 2 ≤ ∑ p, F p ^ 2 := fun u F h => by
    rw [← sum_image (f := fun p => F p ^ 2) h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  refine (Real.sum_mul_le_sqrt_mul_sqrt T _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) ha)
  · exact Real.sqrt_le_iff.2 ⟨ha, (k u F hu).trans hF⟩
  · exact Real.sqrt_le_iff.2 ⟨hb, (k v G hv).trans hG⟩

lemma sum_le_of_inj {α β : Type} (s : Finset α) (t : Finset β) (k : α → β) (hk : Set.InjOn k s)
    (hm : ∀ a ∈ s, k a ∈ t) (f : β → ℝ) (h0 : ∀ b, 0 ≤ f b) : ∑ a ∈ s, f (k a) ≤ ∑ b ∈ t, f b := by
  rw [← sum_image hk]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hm) fun b _ _ => h0 b

lemma of_mem {α : Type} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α}
    (h : x ∈ ((univ.filter p : Finset α) : Set α)) : p x := (mem_filter.1 (mem_coe.1 h)).2

instance : Fact (Nat.Prime 139) := ⟨by norm_num⟩

lemma two_det {p q r u v : ZMod 139} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) (e1 : (p - q) * u + (q - r) * v = 0)
    (e2 : (p * p - q * q) * u + (q * q - r * r) * v = 0) : u = 0 ∧ v = 0 := by
  have k : (p - q) * ((p - r) * u) = 0 := by linear_combination e2 - (q + r) * e1
  have hu : u = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 h1))).resolve_left (sub_ne_zero.2 h3))
  rw [hu, mul_zero, zero_add] at e1
  exact ⟨hu, (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 h2)⟩

def cz (x : Fin 93) : ZMod 139 := (x : ℕ)

lemma cz_inj {x y : Fin 93} (h : cz x - cz y = 0) : x = y :=
  Fin.ext (Names.cast_inj PRO_good (x.2.trans (by decide)) (y.2.trans (by decide)) h)

abbrev Pos := Fin 93 × Fin 93 × Fin 93 × Fin 93

def Sol (a b c d : ZMod 139) (p : Pos) : Prop :=
  (d - a) * cz p.1 + (a - b) * cz p.2.1 + (b - c) * cz p.2.2.1 + (c - d) * cz p.2.2.2 = 0 ∧
  (d * d - a * a) * cz p.1 + (a * a - b * b) * cz p.2.1 + (b * b - c * c) * cz p.2.2.1 + (c * c - d * d) * cz p.2.2.2 = 0

lemma sq_pair {f g : Fin 93 → ℝ} {a b : ℝ} (hf : ∑ x, f x ^ 2 ≤ a ^ 2) (hg : ∑ x, g x ^ 2 ≤ b ^ 2) :
    ∑ p : Fin 93 × Fin 93, (f p.1 * g p.2) ^ 2 ≤ (a * b) ^ 2 := by
  simp only [mul_pow, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  exact mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma sol_le {a b c d : ZMod 139} (da : d ≠ a) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (f0 f1 f2 f3 : Fin 93 → ℝ)
    (n0 : ∀ x, 0 ≤ f0 x) (n1 : ∀ x, 0 ≤ f1 x) {A0 A1 B0 B1 B2 B3 : ℝ} (b0 : 0 ≤ B0) (b1 : 0 ≤ B1) (b2 : 0 ≤ B2)
    (b3 : 0 ≤ B3) (a0 : ∑ x, f0 x ≤ A0) (a1 : ∑ x, f1 x ≤ A1) (h0 : ∑ x, f0 x ^ 2 ≤ B0 ^ 2)
    (h1 : ∑ x, f1 x ^ 2 ≤ B1 ^ 2) (h2 : ∑ x, f2 x ^ 2 ≤ B2 ^ 2) (h3 : ∑ x, f3 x ^ 2 ≤ B3 ^ 2) :
    ∑ p ∈ univ.filter (Sol a b c d), f0 p.1 * f1 p.2.1 * f2 p.2.2.1 * f3 p.2.2.2 ≤
      if a = c ∧ b = d then A0 * A1 * B2 * B3 else B0 * B1 * B2 * B3 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have k : ∀ w x : Fin 93, ∑ q ∈ univ.filter (fun q : Fin 93 × Fin 93 => Sol a b a b (w, x, q)), f2 q.1 * f3 q.2 ≤ B2 * B3 := by
      intro w x
      refine cs2 _ Prod.fst Prod.snd (fun q hq q' hq' e => ?_) (fun q hq q' hq' e => ?_) f2 f3 b2 b3 h2 h3
      all_goals
        have e1 := (of_mem hq).1
        have e2 := (of_mem hq').1
        dsimp only at e1 e2
        rw [e] at e1
      · have : (a - b) * (cz q.2 - cz q'.2) = 0 := by linear_combination e1 - e2
        exact Prod.ext e (cz_inj ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ab)))
      · have : (b - a) * (cz q.1 - cz q'.1) = 0 := by linear_combination e1 - e2
        exact Prod.ext (cz_inj ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 bc))) e
    calc _ = ∑ w, ∑ x, f0 w * f1 x *
          ∑ q ∈ univ.filter (fun q : Fin 93 × Fin 93 => Sol a b a b (w, x, q)), f2 q.1 * f3 q.2 := by
          rw [sum_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun q _ => by split_ifs <;> ring
      _ ≤ ∑ w, ∑ x, f0 w * f1 x * (B2 * B3) :=
          sum_le_sum fun w _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (k w x) (mul_nonneg (n0 w) (n1 x))
      _ = (∑ w, f0 w) * (∑ x, f1 x) * (B2 * B3) := by rw [sum_mul_sum, sum_mul]; simp only [sum_mul]
      _ ≤ A0 * A1 * (B2 * B3) := mul_le_mul_of_nonneg_right
          (mul_le_mul a0 a1 (sum_nonneg fun x _ => n1 x) ((sum_nonneg fun x _ => n0 x).trans a0)) (mul_nonneg b2 b3)
      _ = _ := by ring
  · by_cases ac : a = c
    · have bd : b ≠ d := fun e => h ⟨ac, e⟩
      refine le_trans (le_of_eq (sum_congr rfl fun p _ => by ring)) ((cs2 _ (fun p : Pos => (p.1, p.2.1))
        (fun p => (p.2.2.1, p.2.2.2)) (fun p hp q hq e => ?_) (fun p hp q hq e => ?_) _ _ (mul_nonneg b0 b1)
        (mul_nonneg b2 b3) (sq_pair h0 h1) (sq_pair h2 h3)).trans (le_of_eq (by ring)))
      all_goals
        obtain ⟨p1, p2⟩ := (of_mem hp)
        obtain ⟨q1, q2⟩ := (of_mem hq)
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [e1, e2] at p1 p2
      · obtain ⟨u, v⟩ := two_det (u := cz p.2.2.1 - cz q.2.2.1) (v := cz p.2.2.2 - cz q.2.2.2) bc cd bd
          (by linear_combination p1 - q1) (by linear_combination p2 - q2)
        exact Prod.ext e1 (Prod.ext e2 (Prod.ext (cz_inj u) (cz_inj v)))
      · obtain ⟨u, v⟩ := two_det (u := cz p.1 - cz q.1) (v := cz p.2.1 - cz q.2.1) da ab bd.symm
          (by linear_combination p1 - q1) (by linear_combination p2 - q2)
        exact Prod.ext (cz_inj u) (Prod.ext (cz_inj v) (Prod.ext e1 e2))
    · refine le_trans (le_of_eq (sum_congr rfl fun p _ => by ring)) ((cs2 _ (fun p : Pos => (p.2.1, p.2.2.1))
        (fun p => (p.2.2.2, p.1)) (fun p hp q hq e => ?_) (fun p hp q hq e => ?_) _ _ (mul_nonneg b1 b2)
        (mul_nonneg b3 b0) (sq_pair h1 h2) (sq_pair h3 h0)).trans (le_of_eq (by ring)))
      all_goals
        obtain ⟨p1, p2⟩ := (of_mem hp)
        obtain ⟨q1, q2⟩ := (of_mem hq)
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [e1, e2] at p1 p2
      · obtain ⟨u, v⟩ := two_det (u := cz p.2.2.2 - cz q.2.2.2) (v := cz p.1 - cz q.1) cd da (Ne.symm ac)
          (by linear_combination p1 - q1) (by linear_combination p2 - q2)
        exact Prod.ext (cz_inj v) (Prod.ext e1 (Prod.ext e2 (cz_inj u)))
      · obtain ⟨u, v⟩ := two_det (u := cz p.2.1 - cz q.2.1) (v := cz p.2.2.1 - cz q.2.2.1) ab bc ac
          (by linear_combination p1 - q1) (by linear_combination p2 - q2)
        exact Prod.ext e2 (Prod.ext (cz_inj u) (Prod.ext (cz_inj v) e1))

def dir (l : Fin PRO.H) : Fin 35 := ⟨(PRO.dirOf l).1, dir_lt PRO_good l⟩

def dz (a : Fin 35) : ZMod 139 := (a : ℕ)

lemma dz_inj {a b : Fin 35} (h : dz a = dz b) : a = b :=
  Fin.ext (Names.cast_inj PRO_good (a.2.trans (by decide)) (b.2.trans (by decide)) (sub_eq_zero.2 h))

abbrev Dirs := Fin 35 × Fin 35 × Fin 35 × Fin 35

def Turns (a : Dirs) : Prop := a.2.2.2 ≠ a.1 ∧ a.1 ≠ a.2.1 ∧ a.2.1 ≠ a.2.2.1 ∧ a.2.2.1 ≠ a.2.2.2

def dirs {ι : Type} (dr : ι → Fin 35) (t : Cyc ι 93) : Dirs := (dr t.1.1, dr t.1.2.1, dr t.1.2.2.1, dr t.1.2.2.2)

lemma sum_closed_gen {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] (G : PLines ι Pt 93)
    (dr : ι → Fin 35) (ix : ι → ℕ) (hix : ∀ l, ix l < 19321) (hinj : ∀ l l', dr l = dr l' → ix l = ix l' → l = l')
    (sd : ∀ {n m : ι} {x : Fin 93}, G.pt n x = G.pt m x → dr n = dr m → n = m)
    (eqs : ∀ t, Closed G t → Sol (dz (dr t.1.1)) (dz (dr t.1.2.1)) (dz (dr t.1.2.2.1)) (dz (dr t.1.2.2.2)) t.2)
    (Θ : Dirs → Pos → ℝ) (h0 : ∀ a p, 0 ≤ Θ a p) :
    ∑ t ∈ univ.filter (Closed G), Θ (dirs dr t) t.2 ≤ 19321 * ∑ a ∈ univ.filter Turns,
      ∑ p ∈ univ.filter (Sol (dz a.1) (dz a.2.1) (dz a.2.2.1) (dz a.2.2.2)), Θ a p := by
  let key : Cyc ι 93 → ℕ × (Σ _ : Dirs, Pos) := fun t => (ix t.1.1, ⟨dirs dr t, t.2⟩)
  have inj : Set.InjOn key (univ.filter (Closed G) : Finset _) := by
    rintro ⟨⟨a, b, c, d⟩, w, x, y, z⟩ ht ⟨⟨a', b', c', d'⟩, p⟩ ht' e
    obtain ⟨-, -, -, -, -, p2, p3, p4⟩ := of_mem ht
    obtain ⟨-, -, -, -, -, q2, q3, q4⟩ := of_mem ht'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := Sigma.mk.inj_iff.1 e2
    obtain rfl : (w, x, y, z) = p := eq_of_heq e4
    simp only [dirs, Prod.mk.injEq] at e3
    obtain rfl : a = a' := hinj _ _ e3.1 e1
    obtain rfl : b = b' := sd (p2.symm.trans q2) e3.2.1
    obtain rfl : c = c' := sd (p3.symm.trans q3) e3.2.2.1
    obtain rfl : d = d' := sd (p4.symm.trans q4) e3.2.2.2
    rfl
  have e : (19321 : ℝ) * ∑ a ∈ univ.filter Turns, ∑ p ∈ univ.filter (Sol (dz a.1) (dz a.2.1) (dz a.2.2.1) (dz a.2.2.2)),
      Θ a p = ∑ k ∈ range 19321 ×ˢ (univ.filter Turns).sigma
        (fun a => univ.filter (Sol (dz a.1) (dz a.2.1) (dz a.2.2.1) (dz a.2.2.2))), Θ k.2.1 k.2.2 := by
    rw [sum_product]
    simp only [sum_sigma, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  refine le_of_le_of_eq (sum_le_of_inj _ _ key inj (fun t ht => ?_) (fun k => Θ k.2.1 k.2.2) fun k => h0 _ _) e.symm
  have hc : Closed G t := of_mem (mem_coe.2 ht)
  have ht : Turns (dirs dr t) := ⟨fun e => hc.1 (sd hc.2.2.2.2.1 e), fun e => hc.2.1 (sd hc.2.2.2.2.2.1 e),
    fun e => hc.2.2.1 (sd hc.2.2.2.2.2.2.1 e), fun e => hc.2.2.2.1 (sd hc.2.2.2.2.2.2.2 e)⟩
  rw [mem_product, mem_range, mem_sigma, mem_filter, mem_filter]
  exact ⟨hix _, ⟨mem_univ _, ht⟩, mem_univ _, eqs t hc⟩

def ob (l : Fin PRO.H) : ZMod 139 := ((PRO.dirOf l).2 / 139 : ℕ)
def oc (l : Fin PRO.H) : ZMod 139 := ((PRO.dirOf l).2 % 139 : ℕ)

lemma meet {n m : Fin PRO.H} {x : Fin 93} (h : PRO.pt n x = PRO.pt m x) :
    ob n + dz (dir n) * cz x = ob m + dz (dir m) * cz x ∧
    oc n + dz (dir n) * dz (dir n) * cz x = oc m + dz (dir m) * dz (dir m) * cz x := by
  have e1 : ((PRO.dirOf n).2 / 139 + (dir n).val * x.val) % 139 = ((PRO.dirOf m).2 / 139 + (dir m).val * x.val) % 139 :=
    congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).1
  have e2 : ((PRO.dirOf n).2 % 139 + (dir n).val * (dir n).val * x.val) % 139 =
      ((PRO.dirOf m).2 % 139 + (dir m).val * (dir m).val * x.val) % 139 :=
    congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).2
  have c1 := (ZMod.natCast_eq_natCast_iff' _ _ 139).2 e1
  have c2 := (ZMod.natCast_eq_natCast_iff' _ _ 139).2 e2
  simp only [Nat.cast_add, Nat.cast_mul] at c1 c2
  exact ⟨c1, c2⟩

lemma closure {a b c d : Fin PRO.H} {w x y z : Fin 93} (p1 : PRO.pt d w = PRO.pt a w) (p2 : PRO.pt a x = PRO.pt b x)
    (p3 : PRO.pt b y = PRO.pt c y) (p4 : PRO.pt c z = PRO.pt d z) :
    Sol (dz (dir a)) (dz (dir b)) (dz (dir c)) (dz (dir d)) (w, x, y, z) :=
  ⟨by linear_combination (meet p1).1 + (meet p2).1 + (meet p3).1 + (meet p4).1,
   by linear_combination (meet p1).2 + (meet p2).2 + (meet p3).2 + (meet p4).2⟩

theorem sum_closed (Θ : Dirs → Pos → ℝ) (h0 : ∀ a p, 0 ≤ Θ a p) :
    ∑ t ∈ univ.filter (Closed PRO.lines), Θ (dirs dir t) t.2 ≤ 19321 * ∑ a ∈ univ.filter Turns,
      ∑ p ∈ univ.filter (Sol (dz a.1) (dz a.2.1) (dz a.2.2.1) (dz a.2.2.2)), Θ a p :=
  sum_closed_gen PRO.lines dir (fun l => (PRO.dirOf l).2) (fun l => (dirOf_bd PRO_good l).2)
    (fun _ _ e1 e2 => Fin.ext (dirOf_inj PRO_good (Prod.ext (congrArg Fin.val e1) e2)))
    (fun h e => same_dir PRO_good h (congrArg Fin.val e))
    (fun _ h => closure h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2) Θ h0

end MoulinTracked.Proof.Lines35.Sharp
