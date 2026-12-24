import SigningProofs.RoundErrors
/-! Round-by-round soundness as nested predicates: a verifier piece maps 'the rest is doomed' to 'this state is doomed'.
    Messages are ∀, checks are →, a coin (Coin g) leaves the doomed set with chance <= 2^g / 2^128. -/
namespace EitherOrderSigning.RoundByRound
open DecisionTreeGames Round Polynomial Finset Function
abbrev Wo := Fin (2 ^ 128)
def Coin {Ω : Type} [Fintype Ω] (g : ℕ) (k : Ω → Prop) : Prop := Pr (fun c => ¬ k c) ≤ 2 ^ g / 2 ^ 128
theorem Coin.of {Ω : Type} [Fintype Ω] {g} {B k : Ω → Prop} (hB : Pr B ≤ 2 ^ g / 2 ^ 128) (h : ∀ c, ¬ B c → k c) : Coin g k :=
  (Pr_mono fun c n => Classical.byContradiction fun b => n (h c b)).trans hB
theorem Coin.all {Ω : Type} [Fintype Ω] {g} {k : Ω → Prop} (h : ∀ c, k c) : Coin g k :=
  Coin.of (B := fun _ => False) (by simp [Pr, avg, ind]; positivity) fun c _ => h c
theorem Hit.mono {C F} [Fintype C] {φ : C → F} {d ε ε'} (h : Hit φ d ε) (l : ε ≤ ε') : Hit φ d ε' := fun S c => (h S c).trans l
variable {V F M : Type} [DecidableEq V] [CommRing F]
/-- degree at most d in variable i -/
def At (i : V) (d : ℕ) (f : (V → F) → F) : Prop := ∀ x, ∃ g : F[X], g.natDegree ≤ d ∧ ∀ t, f (update x i t) = g.eval t
section
variable {i : V} {d d' : ℕ} {f f' : (V → F) → F}
theorem At.mono (h : At i d f) (l : d ≤ d') : At i d' f := fun x => let ⟨g, a, b⟩ := h x; ⟨g, a.trans l, b⟩
theorem At.const (c : F) : At i 0 fun _ => c := fun _ => ⟨C c, by simp, by simp⟩
theorem At.add (h : At i d f) (h' : At i d f') : At i d fun x => f x + f' x := fun x =>
  let ⟨g, a, b⟩ := h x; let ⟨g', a', b'⟩ := h' x; ⟨g + g', natDegree_add_le_of_degree_le a a', fun t => by simp [b, b']⟩
theorem At.mul (h : At i d f) (h' : At i d' f') : At i (d + d') fun x => f x * f' x := fun x =>
  let ⟨g, a, b⟩ := h x; let ⟨g', a', b'⟩ := h' x; ⟨g * g', natDegree_mul_le.trans (add_le_add a a'), fun t => by simp [b, b']⟩
theorem At.sum {ι} (s : Finset ι) {f : ι → (V → F) → F} (h : ∀ a, At i d (f a)) : At i d fun x => ∑ a ∈ s, f a x := fun x => by
  choose g a b using fun a => h a x
  exact ⟨∑ a ∈ s, g a, natDegree_sum_le_of_forall_le _ _ fun k _ => a k, fun t => by simp [b, eval_finset_sum]⟩
end
/-- eq(r, i), low bit first -/
def eqL : List F → ℕ → F
  | [], _ => 1 | x :: l, i => (if i % 2 = 1 then x else 1 - x) * eqL l (i / 2)
def ml (l : List F) (T : ℕ → F) : F := ∑ i ∈ range (2 ^ l.length), eqL l i * T i
theorem sum_two (n) (f : ℕ → F) : ∑ i ∈ range (n * 2), f i = ∑ i ∈ range n, f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ, mul_comm n]; ring
theorem ml_cons (x : F) (l T) : ml (x :: l) T = (1 - x) * ml l (fun i => T (2 * i)) + x * ml l fun i => T (2 * i + 1) := by
  simp only [ml, List.length_cons, pow_succ, sum_two, mul_sum, eqL, mul_assoc, show ∀ i, (2 * i + 1) / 2 = i by omega,
    show ∀ i, (2 * i + 1) % 2 = 1 by omega, show ∀ i, 2 * i / 2 = i by omega, show ∀ i, ¬ 2 * i % 2 = 1 by omega, if_true, if_false]
theorem ml_const (l : List F) (c : F) : ml l (fun _ => c) = c := by
  induction l with
  | nil => simp [ml, eqL]
  | cons x l ih => rw [ml_cons, ih]; ring
theorem ml_bool (l : List F) (h : ∀ x ∈ l, x = 0 ∨ x = 1) : ∃ j, ∀ T, ml l T = T j := by
  induction l with
  | nil => exact ⟨0, by simp [ml, eqL]⟩
  | cons x l ih =>
    obtain ⟨j, e⟩ := ih fun y m => h y (.tail _ m)
    rcases h x (.head _) with rfl | rfl
    · exact ⟨2 * j, by simp [ml_cons, e]⟩
    · exact ⟨2 * j + 1, by simp [ml_cons, e]⟩
theorem ml_append (a b : List F) : ∀ T, ml (a ++ b) T = ml b fun j => ml a fun s => T (2 ^ a.length * j + s) := by
  induction a with
  | nil => simp [ml, eqL]
  | cons x a ih =>
    intro T
    simp only [List.cons_append, ml_cons, ih, List.length_cons, pow_succ', mul_add, mul_assoc, add_assoc]
    simp only [ml.eq_1 b, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
theorem At.eqL (i : V) (vs : List V) : ∀ j, At i (vs.count i) fun x : V → F => eqL (vs.map x) j := by
  induction vs with
  | nil => exact fun _ => .const 1
  | cons a vs ih =>
    intro j
    rw [List.count_cons, add_comm]
    refine At.mul (fun x => ?_) (ih _)
    by_cases e : a = i
    · exact ⟨if j % 2 = 1 then X else 1 - X, by simp only [e, beq_self_eq_true, if_true]; split <;> compute_degree, fun t => by split <;> simp [e]⟩
    · exact ⟨C _, by simp, fun t => by rw [update_of_ne e, eval_C]⟩
theorem At.ml {i : V} {d} (vs : List V) {T : ℕ → (V → F) → F} (h : ∀ j, At i d (T j)) : At i (vs.count i + d) fun x => ml (vs.map x) (T · x) := by
  simp only [RoundByRound.ml, List.length_map]; exact .sum _ fun j => (At.eqL i vs j).mul (h j)
theorem At.tab {vs : List V} (n : vs.Nodup) (T : ℕ → F) (i) : At i 1 fun x => RoundByRound.ml (vs.map x) T :=
  (At.ml vs fun j => .const (T j)).mono (List.nodup_iff_count.1 n i)
/-- the true claim before rounds on the variables l; w c = weights of the bits at a variable whose coin is c -/
def op (w : F → F × F) (f : (V → F) → F) : List V → (V → F) → F
  | [], x => f x | i :: l, x => (w (x i)).1 * op w f l (update x i 0) + (w (x i)).2 * op w f l (update x i 1)
def pl : F → F × F := fun _ => (1, 1)
def cr : F → F × F := fun c => (1 - c, c)
variable {w : F → F × F} {f f' : (V → F) → F} {d : ℕ}
theorem At.op {i} (h : At i d f) (l) (n : i ∉ l) : At i d (op w f l) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    intro x
    have e : a ≠ i := fun e => n (e ▸ .head _)
    obtain ⟨g, p, q⟩ := ih (fun m => n (.tail _ m)) (update x a 0); obtain ⟨g', p', q'⟩ := ih (fun m => n (.tail _ m)) (update x a 1)
    exact ⟨C (w (x a)).1 * g + C (w (x a)).2 * g', natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans p) ((natDegree_C_mul_le ..).trans p'),
      fun t => by simp [RoundByRound.op, update_of_ne e, update_comm e.symm, q, q']⟩
theorem op_congr (l) : ∀ x, (∀ y, (∀ i ∉ l, y i = x i) → (∀ i ∈ l, y i = 0 ∨ y i = 1) → f y = f' y) → op w f l x = op w f' l x := by
  induction l with
  | nil => exact fun x h => h x (fun _ _ => rfl) nofun
  | cons a l ih =>
    intro x h
    have k : ∀ t, t = 0 ∨ t = 1 → op w f l (update x a t) = op w f' l (update x a t) := fun t e => ih _ fun y p q =>
      h y (fun i n => by rw [p i fun m => n (.tail _ m), update_of_ne fun r : i = a => n (r ▸ .head _)]) fun i m => by
        by_cases r : i ∈ l
        · exact q i r
        · rwa [p i r, (List.mem_cons.1 m).resolve_right r, update_self]
    rw [op, op, k 0 (.inl rfl), k 1 (.inr rfl)]
theorem op_cr (h : ∀ i, At i 1 f) (l) : ∀ x, op cr f l x = f x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    intro x
    obtain ⟨g, p, q⟩ := h a x
    rw [op, ih, ih, q, q, ← update_eq_self a x, q, update_eq_self, eq_X_add_C_of_natDegree_le_one p]; simp [cr]; ring
theorem op_perm {l l' : List V} (p : l.Perm l') : ∀ x, op pl f l x = op pl f l' x := by
  induction p with
  | nil => exact fun _ => rfl
  | cons _ _ ih => intro x; simp only [op, ih]
  | swap a b l => intro x; by_cases e : a = b; rw [e]; simp only [op, pl, update_comm e]; ring
  | trans _ _ a b => exact fun x => (a x).trans (b x)
theorem op_pl (l : List V) (n : l.Nodup) : ∀ (Φ : ((ℕ → F) → F) → F) x, op pl (fun y => Φ (ml (l.map y))) l x = ∑ i ∈ range (2 ^ l.length), Φ (· i) := by
  induction l with
  | nil => intro Φ x; simp only [op, List.length_nil, pow_zero, range_one, sum_singleton]; congr 1; funext T; simp [ml, eqL]
  | cons a l ih =>
    intro Φ x
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    rw [op, List.length_cons, pow_succ, sum_two, ← ih n (fun m => Φ fun T => m fun i => T (2 * i)) (update x a 0),
      ← ih n (fun m => Φ fun T => m fun i => T (2 * i + 1)) (update x a 1)]
    simp only [pl, one_mul]
    congr 1 <;> refine op_congr l _ fun y p _ => congrArg Φ (funext fun T => ?_) <;> simp [ml_cons, p a na]
/-- the verifier's update up v c m x is a polynomial of degree d that carries the claim v -/
def Form (w : F → F × F) (d : ℕ) (up : F → F → M → F → F) : Prop :=
  ∀ v c m, ∃ q : F[X], q.natDegree ≤ d ∧ (∀ x, up v c m x = q.eval x) ∧ (w c).1 * up v c m 0 + (w c).2 * up v c m 1 = v
def lrd2 (v _c : F) (m : F × F) (x : F) : F := m.1 + (v - 2 * m.1 - m.2) * x + m.2 * x ^ 2
def lrd3 (v _c : F) (m : F × F × F) (x : F) : F := m.1 + (v - 2 * m.1 - m.2.1 - m.2.2) * x + m.2.1 * x ^ 2 + m.2.2 * x ^ 3
def crd (v c : F) (m : F × F) (x : F) : F := v + (c * (m.1 + m.2) + x * m.1 + x ^ 2 * m.2)
def quad (v _c : F) (m : F × F) (x : F) : F := m.1 + x * (v + m.2) + x ^ 2 * m.2
def cub (v _c : F) (m : F × F × F) (x : F) : F := m.1 + x * (v + m.2.1 + m.2.2) + x ^ 2 * m.2.1 + x ^ 3 * m.2.2
theorem lrd2_form : Form pl 2 (lrd2 (F := F)) := fun v _ m => ⟨C m.1 + C (v - 2 * m.1 - m.2) * X + C m.2 * X ^ 2, by compute_degree,
  fun x => by simp only [lrd2, eval_add, eval_mul, eval_C, eval_X, eval_pow], by simp [pl, lrd2]; ring⟩
theorem lrd3_form : Form pl 3 (lrd3 (F := F)) := fun v _ m => ⟨C m.1 + C (v - 2 * m.1 - m.2.1 - m.2.2) * X + C m.2.1 * X ^ 2 + C m.2.2 * X ^ 3,
  by compute_degree, fun x => by simp only [lrd3, eval_add, eval_mul, eval_C, eval_X, eval_pow], by simp [pl, lrd3]; ring⟩
section
variable [CharP F 2]
theorem crd_form : Form cr 2 (crd (F := F)) := fun v c m => ⟨C v + (C (c * (m.1 + m.2)) + X * C m.1 + X ^ 2 * C m.2), by compute_degree,
  fun x => by simp only [crd, eval_add, eval_mul, eval_C, eval_X, eval_pow], by
    simp only [cr, crd]; linear_combination (c * (m.1 + m.2)) * CharTwo.two_eq_zero (R := F)⟩
theorem quad_form : Form pl 2 (quad (F := F)) := fun v _ m => ⟨C m.1 + X * C (v + m.2) + X ^ 2 * C m.2, by compute_degree,
  fun x => by simp only [quad, eval_add, eval_mul, eval_C, eval_X, eval_pow], by
    simp only [pl, quad]; linear_combination (m.1 + m.2) * CharTwo.two_eq_zero (R := F)⟩
theorem cub_form : Form pl 3 (cub (F := F)) := fun v _ m => ⟨C m.1 + X * C (v + m.2.1 + m.2.2) + X ^ 2 * C m.2.1 + X ^ 3 * C m.2.2,
  by compute_degree, fun x => by simp only [cub, eval_add, eval_mul, eval_C, eval_X, eval_pow], by
    simp only [pl, cub]; linear_combination (m.1 + m.2.1 + m.2.2) * CharTwo.two_eq_zero (R := F)⟩
end
variable (φ : Wo → F)
def rounds (g : ℕ) (up : F → F → M → F → F) (k : (V → F) → F → Prop) : List V → (V → F) → F → Prop
  | [], x, v => k x v
  | i :: l, x, v => ∀ m, Coin g fun c => rounds g up k l (update x i (φ c)) (up v (x i) m (φ c))
/-- the closing check v = e a b, then one coin on the line -/
def fin (e v : F) (k : F → F → Prop) : Prop := ∀ a b, v = e * a * b → Coin 1 fun c => k (φ c) (a + φ c * (a + b))
/-- product layers k, k + 1, ..: crd on ord k, then fin 1 into the new variable p k -/
def layers (ord : ℕ → List V) (p : ℕ → V) (K : (V → F) → F → Prop) : ℕ → ℕ → (V → F) → F → Prop
  | 0, _, x, v => K x v
  | h + 1, k, x, v => rounds φ 2 crd (fun y v => fin φ 1 v fun t v => layers ord p K h (k + 1) (update y (p k) t) v) (ord k) x v
def pts (p : ℕ → V) : ℕ → List V
  | 0 => [] | k + 1 => p k :: pts p k
def tr (leaf : ℕ → F) : ℕ → ℕ → F
  | 0, J => leaf J | h + 1, J => tr leaf h (2 * J) * tr leaf h (2 * J + 1)
theorem tr_prod (leaf : ℕ → F) (h) : ∀ J, tr leaf h J = ∏ i ∈ range (2 ^ h), leaf (2 ^ h * J + i) := by
  induction h with
  | zero => simp [tr]
  | succ h ih => intro J; rw [tr, ih, ih, pow_succ, mul_two (2 ^ h), prod_range_add]; congr 1 <;> exact prod_congr rfl fun _ _ => by ring_nf
omit [DecidableEq V] in
theorem pts_len (p : ℕ → V) (k) : (pts p k).length = k := by induction k <;> simp [pts, *]
omit [DecidableEq V] in
theorem mem_pts {p : ℕ → V} {k v} : v ∈ pts p k ↔ ∃ i < k, p i = v := by
  induction k with
  | zero => simp [pts]
  | succ k ih => rw [pts, List.mem_cons, ih, Nat.exists_lt_succ_right, or_comm, eq_comm]
omit [DecidableEq V] in
theorem pts_nodup {p : ℕ → V} (h : Injective p) (k) : (pts p k).Nodup := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact List.nodup_cons.2 ⟨fun m => let ⟨_, a, b⟩ := mem_pts.1 m; a.ne (h b), ih⟩
variable {φ} {g : ℕ} {up : F → F → M → F → F} {k : (V → F) → F → Prop}
omit [CommRing F] in
theorem rounds_any (l) (h : ∀ y v, k y v) : ∀ x v, rounds φ g up k l x v := by
  induction l with
  | nil => exact h
  | cons i l ih => exact fun _ _ _ => .all fun _ => ih ..
variable [IsDomain F]
/-- SUMCHECK, round by round, variables in any order -/
theorem rounds_ok (hit : Hit φ d (2 ^ g / 2 ^ 128)) (fm : Form w d up) (h : ∀ i, At i d f) (hk : ∀ y v, v ≠ f y → k y v) (l) (n : l.Nodup) :
    ∀ x v, v ≠ op w f l x → rounds φ g up k l x v := by
  induction l with
  | nil => exact hk
  | cons i l ih =>
    intro x v ne m
    obtain ⟨ni, n⟩ := List.nodup_cons.1 n
    obtain ⟨q, a, b, c⟩ := fm v (x i) m
    obtain ⟨p, a', b'⟩ := (h i).op (w := w) l ni x
    exact .of (root_le hit (fun e => ne (by rw [op, b', b', ← e, ← b, ← b, c])) a a') fun c e => ih n _ _ (by rwa [b, b'])
variable [CharP F 2]
theorem fin_ok (hit : Hit φ 1 (2 ^ 1 / 2 ^ 128)) {e v a b} {k : F → F → Prop} (ne : v ≠ e * a * b)
    (hk : ∀ t v, v ≠ (1 - t) * a + t * b → k t v) : fin φ e v k := fun a' b' c =>
  .of (line hit (a := a') (b := b') (a' := a) (b' := b) fun q => ne (by cases q; exact c)) fun t q => hk _ _ fun r => q (by
    rw [← r]; linear_combination (-φ t * a') * CharTwo.two_eq_zero (R := F))
def node (us : List V) (p : ℕ → V) (leaf : ℕ → ℕ → F) (h k : ℕ) (x : V → F) : F := ml (us.map x) fun u => ml ((pts p k).map x) (tr (leaf u) h)
/-- PRODUCT LAYERS: a false claim on the nodes of level j leaves a false claim on the leaves -/
theorem layers_ok (h1 : Hit φ 1 (2 ^ 1 / 2 ^ 128)) (h2 : Hit φ 2 (2 ^ 2 / 2 ^ 128)) {us ord p leaf} (n : ∀ j, (us ++ pts p j).Nodup)
    (o : ∀ j, (ord j).Perm (us ++ pts p j)) (h) : ∀ j x v, (∀ y v, v ≠ node us p leaf 0 (j + h) y → k y v) → v ≠ node us p leaf h j x →
    layers φ ord p k h j x v := by
  induction h with
  | zero => exact fun j x v hk => hk x v
  | succ h ih =>
    intro j x v hk ne
    have one : ∀ (T : ℕ → ℕ → F) i, At i 1 fun x => ml (us.map x) fun u => ml ((pts p j).map x) (T u) := fun T i =>
      (At.ml us fun u => At.ml (pts p j) fun a => .const (T u a)).mono (by simpa using List.nodup_iff_count.1 (n j) i)
    refine rounds_ok h2 crd_form (fun i => (one (fun u a => tr (leaf u) h (2 * a)) i).mul (one (fun u a => tr (leaf u) h (2 * a + 1)) i))
      (fun y v ne => fin_ok h1 (by rwa [one_mul]) fun t v ne => ih _ _ _ (by rwa [add_right_comm]) ?_) _ ((o j).nodup_iff.2 (n j)) x v ?_
    · have q := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 (n (j + 1)))).1
      have m : ∀ l : List V, l ⊆ us ++ pts p j → l.map (update y (p j) t) = l.map y := fun l s =>
        List.map_congr_left fun a b => update_of_ne (fun e : a = p j => q (e ▸ s b)) ..
      simp only [node, pts, List.map_cons, update_self, m _ (List.subset_append_left ..), m _ (List.subset_append_right ..), ml_cons]
      simpa only [ml.eq_1 (us.map y), mul_sum, ← sum_add_distrib, mul_add, mul_left_comm] using ne
    · rwa [op_congr (f' := node us p leaf (h + 1) j) _ x fun y _ b => ?_, op_cr (f := node us p leaf (h + 1) j) (one _)]
      have c : ∀ l : List V, l ⊆ us ++ pts p j → ∃ a, ∀ T, ml (l.map y) T = T a := fun l s => ml_bool _ fun t m =>
        let ⟨a, q, e⟩ := List.mem_map.1 m; e ▸ b a ((o j).symm.subset (s q))
      obtain ⟨_, e⟩ := c _ (List.subset_append_left ..); obtain ⟨_, e'⟩ := c _ (List.subset_append_right ..)
      simp only [node, e, e', tr]
omit [CharP F 2] in
/-- n coins in one draw: two tables that differ keep different extensions but for n roots -/
theorem ml_sep {ε} (h : Hit φ 1 ε) (e0 : 0 ≤ ε) (n) : ∀ T T' : ℕ → F, (∃ i < 2 ^ n, T i ≠ T' i) →
    Pr (fun c : Fin n → Wo => ml (List.ofFn fun t => φ (c t)) T = ml (List.ofFn fun t => φ (c t)) T') ≤ n * ε := by
  have key : ∀ n (x : Fin n → F) T, ml (List.ofFn x) T = mle n (fun b => T (Nat.ofBits b)) x := fun n => by
    induction n with
    | zero => simp [ml, eqL, mle]
    | succ n ih =>
      intro x T
      simp only [List.ofFn_succ, ml_cons, ih, mle, mle_eq, mul_sum, ← sum_add_distrib, Nat.ofBits_succ, Function.comp_def, Fin.cons_succ, Fin.cons_zero]
      exact sum_congr rfl fun _ _ => by simp [Fin.tail]; ring
  rintro T T' ⟨i, l, ne⟩
  refine (Pr_mono fun c e => ?_).trans (eqsum h e0 n (fun b => T (Nat.ofBits b) - T' (Nat.ofBits b)) fun z => ne ?_)
  · simpa only [key, mle_eq, mul_sub, sum_sub_distrib, sub_eq_zero] using e
  · simpa [Nat.ofBits_testBit, Nat.mod_eq_of_lt l, sub_eq_zero] using congrFun z fun t => i.testBit t
end EitherOrderSigning.RoundByRound
#print axioms EitherOrderSigning.RoundByRound.rounds_ok
#print axioms EitherOrderSigning.RoundByRound.layers_ok
#print axioms EitherOrderSigning.RoundByRound.op_pl
#print axioms EitherOrderSigning.RoundByRound.ml_sep
