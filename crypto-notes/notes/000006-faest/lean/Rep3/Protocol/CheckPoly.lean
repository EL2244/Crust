import Rep3.Protocol.Defs
import Potluck.Threshold.Lagrange
import Faest.Proof.GFIrred
/-! Interpolation on a grid and the Schwartz–Zippel lemma. -/
namespace Faest.Rep3.Three.Chk
open List (range)
open Thr.Shamir UPoly
variable {ι : Type} {p : Plan} {ps : List Product}

theorem total_filter (l : List ι) (q : ι → Bool) (f : ι → K) : total (l.filter q) f = total l fun i => if q i then f i else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : q a <;> simp [h, ih]
theorem total_perm {l l' : List ι} (h : l.Perm l') (f : ι → K) : total l f = total l' f :=
  h.foldr_eq' (fun _ _ _ _ _ => by grind) _
theorem total_single {l : List ι} (hl : l.Nodup) {a} (ha : a ∈ l) {f : ι → K} (h : ∀ i ∈ l, i ≠ a → f i = 0) : total l f = f a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    rw [total_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [total_eq_zero fun i hi => h i (by simp [hi]) (by rintro rfl; exact h1 hi), K.add_zero]
    · rw [ih h2 ha fun i hi => h i (by simp [hi]), h b (by simp) (by rintro rfl; exact h1 ha), K.zero_add]
theorem total_extend {n N} (hn : n ≤ N) {f : Nat → K} (h : ∀ i, n ≤ i → f i = 0) : total (range N) f = total (range n) f := by
  induction hn with
  | refl => rfl
  | step hn ih => rw [total_range_succ, ih, h _ hn, K.add_zero]

theorem prod_congr {l : List ι} {f g : ι → K} (h : ∀ i ∈ l, f i = g i) : productOf l f = productOf l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a * productOf l f = g a * productOf l g
    rw [h a (by simp), ih fun i hi => h i (by simp [hi])]
theorem prod_succ (n) (f : Nat → K) : productOf (range (n + 1)) f = f n * productOf (range n) f := by
  rw [List.range_succ]; exact prodL_perm (List.perm_append_singleton _ _) f

theorem deg_total {n} {l : List ι} {f : ι → K → K} (h : ∀ i ∈ l, Deg n (f i)) : Deg n fun x => total l (f · x) := by
  induction l with
  | nil => exact Deg.zero
  | cons a l ih => exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem deg_mul {f g : K → K} (hf : Deg 8 f) (hg : Deg 8 g) : Deg 15 fun x => f x * g x := by
  obtain ⟨p, hp, ef⟩ := hf
  obtain ⟨q, hq, eg⟩ := hg
  by_cases h : p = [] ∨ q = []
  · exact Deg.zero.congr fun x => by rcases h with rfl | rfl <;> simp [ef, eg]
  · have := length_mulCoeffs (p := p) (q := q) (by grind) (by grind)
    exact ⟨mulCoeffs p q, by omega, fun x => by rw [evalLow_mulCoeffs, ← ef, ← eg]⟩

theorem mem_grid {n} {a : Nat × Nat} : a ∈ square (range n) ↔ a.1 < n ∧ a.2 < n := by
  cases a; simp [square]
theorem nodup_square {l : List Nat} (h : l.Nodup) : (square l).Nodup :=
  nodup_flatMap_of h (fun _ => nodup_map_of_inj h fun _ _ h => (Prod.mk.inj h).2) (by grind)

/-! ## Interpolation -/

/-- Fewer than `n` coefficients in each variable. -/
def Deg2 (n : Nat) (f : K → K → K) : Prop := (∀ y, Deg n (f · y)) ∧ ∀ x, Deg n (f x)

def interp (p : Plan) (n : Nat) (v : Nat × Nat → K) (x y : K) : K :=
  total (square (range n)) fun ab => p.basis n ab.1 x * p.basis n ab.2 y * v ab

theorem deg_basis {n i} (h : i < n) : Deg n (p.basis n i) := by
  have := Deg.prod' (l := range n) (fun o => if o = i then 1 else p.point o * (p.point i + p.point o).inverse)
    (fun o => if o = i then 0 else (p.point i + p.point o).inverse) (List.mem_range.2 h) (ite_eq_left rfl)
  rw [List.length_range] at this
  exact this.congr fun x => prod_congr fun o _ => by split <;> grind

theorem basis_point (hp : p.Valid ps) {n i j} (hn : n ≤ 15) (hi : i < n) (hj : j < n) :
    p.basis n i (p.point j) = if i = j then 1 else 0 := by
  split
  · subst j
    refine (prod_congr (g := fun _ => 1) fun o ho => ?_).trans (prodL_one fun _ => rfl)
    have := List.mem_range.1 ho
    split; rfl
    exact GF.mul_inverse fun e => by have := hp.points i o (by omega) (by omega) (GF.add_eq_zero_iff.1 e); omega
  · exact prodL_zero (List.mem_range.2 hj) (by rw [ite_eq_right (by omega), GF.add_self, GF.zero_mul])

theorem deg_interp (n v) : Deg2 n (interp p n v) :=
  ⟨fun y => deg_total fun ab h => ((deg_basis (p := p) (mem_grid.1 h).1).smul (p.basis n ab.2 y * v ab)).congr fun _ => by grind,
   fun x => deg_total fun ab h => ((deg_basis (p := p) (mem_grid.1 h).2).smul (p.basis n ab.1 x * v ab)).congr fun _ => by grind⟩

theorem interp_point (hp : p.Valid ps) {n a b} (hn : n ≤ 15) (ha : a < n) (hb : b < n) (v) :
    interp p n v (p.point a) (p.point b) = v (a, b) := by
  rw [interp, total_single (nodup_square List.nodup_range) (a := (a, b)) (mem_grid.2 ⟨ha, hb⟩)]
  · simp [basis_point hp hn ha ha, basis_point hp hn hb hb]
  · rintro ⟨i, j⟩ h ne
    rw [basis_point hp hn (mem_grid.1 h).1 ha, basis_point hp hn (mem_grid.1 h).2 hb]
    split <;> split <;> simp_all

theorem interp_eq (hp : p.Valid ps) {f : K → K → K} (h : Deg2 15 f) (x y) :
    f x y = interp p 15 (fun ab => f (p.point ab.1) (p.point ab.2)) x y := by
  have one {g g' : K → K} (a : Deg 15 g) (b : Deg 15 g') (e : ∀ i, i < 15 → g (p.point i) = g' (p.point i)) (x) : g x = g' x :=
    GF.add_eq_zero_iff.1 ((a.add b).vanish (pt := fun i => p.point i) (fun i j e => Fin.ext (hp.points _ _ i.2 j.2 e))
      (fun i => GF.add_eq_zero_iff.2 (e i i.2)) x)
  refine one (h.1 y) ((deg_interp 15 _).1 y) (fun a ha => one (h.2 _) ((deg_interp 15 _).2 _) (fun b hb => ?_) y) x
  rw [interp_point hp (Nat.le_refl _) ha hb]

/-! ## Roots -/

theorem two_nn : (0 : Rat) ≤ 2 ^ 128 := Rat.pow_nonneg (by decide)
theorem frac_nn (d : Nat) : (0 : Rat) ≤ d / 2 ^ 128 := by
  rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)

theorem roots_avg {p : List K} {d : Nat} (hl : p.length ≤ d + 1) (hp : ∃ a ∈ p, a ≠ 0) :
    avg (fun x => ind (evalLow p x = 0)) ≤ (d : Rat) / 2 ^ 128 := by
  have h := GF.roots_lt hp (l := Enum.elems.filter fun x => evalLow p x = 0) (Enum.nodup.filter _) (by simp)
  refine Rat.le_trans (avg_ind_le_length (Enum.elems.filter fun x => evalLow p x = 0) (by simp [Enum.complete])) ?_
  rw [card_gf, Rat.natCast_pow]
  exact div_le_div_right' two_nn (Rat.natCast_le_natCast.2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hl)))

theorem roots_of_value {d : Nat} {f : K → K} (h : Deg (d + 1) f) {x} (hx : f x ≠ 0) :
    avg (fun x => ind (f x = 0)) ≤ (d : Rat) / 2 ^ 128 := by
  obtain ⟨p, hp, e⟩ := h
  simp only [e] at hx ⊢
  exact roots_avg hp (Classical.byContradiction fun h => hx (evalLow_of_all_zero (by simpa using h) x))

theorem roots_of_leading {d : Nat} {f : K → K} (h : Deg d f) {a : K} (ha : a ≠ 0) :
    avg (fun x => ind (f x + a * x ^ d = 0)) ≤ (d : Rat) / 2 ^ 128 := by
  obtain ⟨p, hp, e⟩ := h
  have len : (p ++ List.replicate (d - p.length) 0).length = d := by simp; omega
  have this (x : K) : f x + a * x ^ d = evalLow (p ++ List.replicate (d - p.length) 0 ++ [a]) x := by
    rw [evalLow_append, len, evalLow_append, evalLow_replicate_zero, e, evalLow_cons, evalLow_nil]
    simp only [GF.mul_zero, GF.add_zero, GF.mul_comm a]
  simp only [this]
  exact roots_avg (by rw [List.length_append, len]; exact Nat.le_refl _) ⟨a, by simp, ha⟩

/-! ## Rare events of a toss -/

/-- For a toss of `n` elements, the event has probability at most `d / |K|`. -/
def Rare (n d : Nat) (E : (Nat → K) → Prop) : Prop :=
  avg (fun v : BitVec (128 * n) => ind (E (element (toBits v)))) ≤ (d : Rat) / 2 ^ 128

theorem Rare.mono {n d} {E E' : (Nat → K) → Prop} (h : Rare n d E) (hE : ∀ t, E' t → E t) : Rare n d E' :=
  Rat.le_trans (avg_mono fun _ => ind_mono (hE _)) h
theorem rare_never {n d} {E : (Nat → K) → Prop} (h : ∀ t, ¬ E t) : Rare n d E := by
  unfold Rare; rw [avg_congr fun _ => ind_false (h _), avg_zero]; exact frac_nn d

def coinAt {n} (t : Fin n → K) (i : Nat) : K := if h : i < n then t ⟨i, h⟩ else 0

theorem coinAt_upd {n} (t : Fin n → K) (j : Fin n) (x i) : coinAt (upd t j x) i = if i = j then x else coinAt t i := by
  unfold coinAt upd; have := j.2; grind

theorem avg_toss {n} (f : (Nat → K) → Rat) :
    avg (fun v : BitVec (128 * n) => f (element (toBits v))) = avg fun t : Fin n → K => f (coinAt t) := by
  have r : Reg fun (v : BitVec (128 * n)) (i : Fin n) => (⟨v.extractLsb' (i * 128) 128⟩ : K) :=
    (Reg.funMap fun _ : Fin n => Reg.gf_mk (n := 128)).comp (Reg.fst.comp (Reg.chunks (m := 128 * n) n 128 0 (by omega)))
  have e (v : BitVec (128 * n)) : element (toBits v) = coinAt fun i : Fin n => (⟨v.extractLsb' (i * 128) 128⟩ : K) := by
    funext i
    have b (k) : ((toBits v).drop (128 * i)).getD k false = v.getLsbD (i * 128 + k) := by
      rw [← toBits_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.mul_comm i]; rfl
    unfold coinAt element; split
    · exact congrArg GF.mk (bv_ext fun k _ => by rw [getLsbD_ofBits, b, BitVec.getLsbD_extractLsb'])
    · exact congrArg GF.mk (bv_ext fun k _ => by rw [getLsbD_ofBits, b, BitVec.getLsbD_of_ge _ _ (by omega)]; simp)
  simp only [e]
  exact r fun t => f (coinAt t)

/-- Draw entry `j` last. -/
theorem Rare.step {n a d : Nat} {A E : (Nat → K) → Prop} (h : Rare n a A) {j} (hj : j < n)
    (hE : ∀ t, ¬ A t → avg (fun x => ind (E fun i => if i = j then x else t i)) ≤ (d : Rat) / 2 ^ 128) : Rare n (a + d) E := by
  unfold Rare at *
  rw [avg_toss fun t => ind (A t)] at h
  rw [avg_toss fun t => ind (E t), avg_upd ⟨j, hj⟩]
  refine Rat.le_trans (avg_mono (g := fun t => ind (A (coinAt t)) + (d : Rat) / 2 ^ 128) fun t => ?_) ?_
  · by_cases e : A (coinAt t)
    · refine avg_le fun x => Rat.le_trans (ind_le_one _) ?_
      rw [ind_true e]; have := frac_nn d; generalize (d : Rat) / 2 ^ 128 = z at *; clear hE h; grind
    · rw [ind_false e, Rat.zero_add]
      simpa only [funext (coinAt_upd t ⟨j, hj⟩ _)] using hE _ e
  · rw [avg_add, avg_const, Rat.natCast_add, Rat.div_def (_ + _), Rat.add_mul]
    exact Rat.add_le_add_right.2 h

theorem exists_max (f : ι → Nat) (Q : ι → Prop) (l : List ι) (h : ∃ a ∈ l, Q a) : ∃ a ∈ l, Q a ∧ ∀ b ∈ l, Q b → f b ≤ f a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : ∃ a ∈ l, Q a
    · obtain ⟨a, h1, h2, h3⟩ := ih e
      by_cases c : Q x ∧ f a ≤ f x
      · exact ⟨x, by simp, c.1, by grind⟩
      · exact ⟨a, by simp [h1], h2, by grind⟩
    · exact ⟨x, by simp, by grind, by grind⟩

def mono (n : Nat) (t : Nat → K) (e : Monomial) : K := productOf (range n) fun i => t i ^ e i

theorem schwartzZippel_le (c : ι → K) (e : ι → Monomial) {N} (n) (hn : n ≤ N) (l : List ι) (D)
    (hD : ∀ a ∈ l, ((range n).map (e a)).sum ≤ D) (hd : l.Pairwise fun a b => ∃ i, i < n ∧ e a i ≠ e b i)
    (h0 : ∃ a ∈ l, c a ≠ 0) : Rare N D fun t => total l (fun a => mono n t (e a) * c a) = 0 := by
  induction n generalizing l D with
  | zero =>
    match l, hd, h0 with
    | [a], _, h0 => exact rare_never fun t => by simpa [mono, productOf] using h0
    | a :: b :: l, hd, _ => simpa using (List.pairwise_cons.1 hd).1 b (by simp)
  | succ n ih =>
    obtain ⟨a, ha, ca, mx⟩ := exists_max (e · n) (c · ≠ 0) l h0
    replace hD (b) (hb : b ∈ l) : ((range n).map (e b)).sum + e b n ≤ D := by simpa [List.range_succ] using hD b hb
    have h := ih (by omega) (l.filter fun b => e b n = e a n) (D - e a n)
      (fun b hb => by simp only [List.mem_filter, decide_eq_true_eq] at hb; have := hD b hb.1; omega)
      (List.pairwise_filter.2 (hd.imp fun {x y} ⟨i, hi, ne⟩ hx hy => ⟨i, by
        have : i ≠ n := by rintro rfl; simp only [decide_eq_true_eq] at hx hy; omega
        omega, ne⟩)) ⟨a, by simp [ha], ca⟩
    rw [show D = D - e a n + e a n by have := hD a ha; omega]
    refine h.step hn fun t ht => Rat.le_trans (avg_mono fun x => ind_mono fun hx => ?_)
      (roots_of_leading (d := e a n) (f := fun x => total l fun b => if e b n < e a n then mono n t (e b) * c b * x ^ e b n else 0)
        (deg_total fun b _ => ?_) ht)
    · refine Eq.trans ?_ hx
      rw [total_filter, total_mul, ← total_add]
      refine total_congr fun b hb => ?_
      have : mono (n + 1) (fun i => if i = n then x else t i) (e b) = x ^ e b n * mono n t (e b) := by
        rw [mono, prod_succ, ite_eq_left rfl, prod_congr fun i hi => by rw [ite_eq_right (Nat.ne_of_lt (List.mem_range.1 hi))]]; rfl
      rw [this]
      by_cases z : c b = 0
      · simp [z]
      rcases Nat.lt_or_eq_of_le (mx b hb z) with lt | eq
      · simp only [lt, Nat.ne_of_lt lt, ite_true, decide_false, Bool.false_eq_true, ite_false, GF.zero_mul, GF.add_zero]
        rw [GF.mul_comm, GF.mul_assoc]
      · simp only [eq, Nat.lt_irrefl, ite_true, decide_true, ite_false, GF.zero_add]
        rw [GF.mul_comm, GF.mul_assoc]
    · split
      · exact ((Deg.pow _).smul _).mono ‹_›
      · exact Deg.zero

theorem schwartzZippel (c : ι → K) (e : ι → Monomial) (n) (l : List ι) (D) (hD : ∀ a ∈ l, ((range n).map (e a)).sum ≤ D)
    (hd : l.Pairwise fun a b => ∃ i, i < n ∧ e a i ≠ e b i) (h0 : ∃ a ∈ l, c a ≠ 0) :
    Rare n D fun t => total l (fun a => mono n t (e a) * c a) = 0 :=
  schwartzZippel_le c e n (Nat.le_refl _) l D hD hd h0

theorem rare_two {f : K → K → K} (h : Deg2 15 f) {x y} (h0 : f x y ≠ 0) : Rare 2 28 fun t => f (t 0) (t 1) = 0 := by
  refine Rare.step (a := 0 + 14) (d := 14) (A := fun t => f (t 0) y = 0)
    (Rare.step (rare_never fun _ => id) (j := 0) (by decide) fun t _ => ?_) (j := 1) (by decide) fun t ht => ?_
  · simpa using roots_of_value (h.1 y) h0
  · simpa using roots_of_value (h.2 _) ht

end Faest.Rep3.Three.Chk
