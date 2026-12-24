import Sylvanite.Proof.Impl.NizkStmtDefs
import Sylvanite.Proof.Math.Ntt
/-! Matrices of ring elements as matrices on coefficients. -/
open Aeneas Aeneas.Std sylvanite_core Finset Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
variable {q N : ℕ} [NeZero N]

/-- The matrix on coefficients of a matrix of ring elements. -/
noncomputable def flatM (M : ℕ → ℕ → Neg (ZMod q) N) (a i : ℕ) : ZMod q :=
  ext0 (Neg.coeff (M (a / N) (i / N) * Neg.x _ N ^ (i % N))) (a % N)

/-- All copies of the matrix, indexed by places among the derived and the committed elements. -/
noncomputable def ringM (s : nizk_stmt.Shape) (M : ℕ → ℕ → Neg (ZMod q) N) (x0 x1 : Neg (ZMod q) N)
    (E W : ℕ) : Neg (ZMod q) N :=
  ∑ g ∈ range s.copies.val, ∑ i ∈ range (s.n.val + s.m.val + s.nx.val), ∑ j ∈ range (s.n.val + s.nb.val),
    if Shape.epos s g i = E ∧ Shape.wpos s g j = W then Shape.full s M x0 x1 i j else 0

theorem sum_blocks_fin {A : Type} [AddCommMonoid A] (a n : ℕ) (φ : ℕ → A) :
    ∑ i ∈ range (a * n), φ i = ∑ W ∈ range a, ∑ v : Fin n, φ (W * n + v) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Fin.sum_univ_eq_sum_range (fun v => φ (a * n + v))]

theorem blk_div {n : ℕ} (W : ℕ) {v : ℕ} (h : v < n) : (W * n + v) / n = W := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem blk_mod {n : ℕ} (W : ℕ) {v : ℕ} (h : v < n) : (W * n + v) % n = v := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem ext0_coe {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (i : Fin n) : ext0 f i = f i := by
  simp [ext0]

theorem ext0_of_lt {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) : ext0 f i = f ⟨i, h⟩ := by
  simp [ext0, h]

theorem ext0_ge {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : n ≤ i) : ext0 f i = 0 := by
  simp [ext0, h.not_gt]

theorem coefF_eq (a : ℕ → Neg (ZMod q) N) (j : ℕ) :
    coefF a j = Neg.coeff (a (j / N)) ⟨j % N, Nat.mod_lt _ (NeZero.pos N)⟩ := ext0_of_lt _ _

theorem coefF_blk (a : ℕ → Neg (ZMod q) N) (W : ℕ) (v : Fin N) : coefF a (W * N + v) = Neg.coeff (a W) v := by
  unfold coefF; rw [blk_div _ v.2, blk_mod _ v.2, ext0_coe]

theorem coefF_ringF (f : ℕ → ZMod q) : coefF (ringF N f) = f := by
  funext j; rw [coefF_eq, ringF, Neg.coeff_ofCoeff]; simp only [Nat.div_add_mod']

theorem ringF_coefF (a : ℕ → Neg (ZMod q) N) : ringF N (coefF a) = a := by
  funext W; simp only [ringF, coefF_blk]; exact Neg.ofCoeff_coeff _

theorem coefF_neg (a : ℕ → Neg (ZMod q) N) (j : ℕ) : coefF (fun i => -a i) j = -coefF a j := by
  simp [coefF_eq]

theorem coefF_sub (a b : ℕ → Neg (ZMod q) N) (j : ℕ) : coefF (fun i => a i - b i) j = coefF a j - coefF b j := by
  simp [coefF_eq]

theorem coefF_zero : coefF (fun _ => (0 : Neg (ZMod q) N)) = 0 := by
  funext j; simp [coefF_eq]

theorem flatM_mul (M : ℕ → ℕ → Neg (ZMod q) N) (n : ℕ) (f : ℕ → ZMod q) (a : ℕ) :
    ∑ i ∈ range (n * N), flatM M a i * f i = coefF (fun E => ∑ W ∈ range n, M E W * ringF N f W) a := by
  rw [sum_blocks_fin, coefF_eq, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun W _ => ?_
  have e : ringF N f W = ∑ v : Fin N, f (W * N + v) • Neg.x _ N ^ (v : ℕ) := rfl
  rw [e, mul_sum, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [flatM, blk_div _ v.2, blk_mod _ v.2, ext0_of_lt _ (Nat.mod_lt _ (NeZero.pos N)), mul_smul_comm, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem flatM_adj (M : ℕ → ℕ → Neg (ZMod q) N) (n : ℕ) (f : ℕ → ZMod q) (i : ℕ) :
    ∑ j ∈ range (n * N), f j * flatM M j i =
      coefF (fun W => Neg.conj (∑ E ∈ range n, M E W * Neg.conj (ringF N f E))) i := by
  rw [sum_blocks_fin, coefF_eq, map_sum, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun E _ => ?_
  obtain ⟨k, hk⟩ : ∃ k : Fin N, k = ⟨i % N, Nat.mod_lt _ (NeZero.pos N)⟩ := ⟨_, rfl⟩
  have hk' : i % N = k := by rw [hk]
  have h := Neg.dot_mul (M E (i / N)) (Neg.x _ N ^ (k : ℕ)) (ringF N f E)
  rw [map_mul, Neg.conj_conj, ← hk]
  simp only [dotProduct, Neg.coeff_x_pow, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h
  rw [← h]
  refine sum_congr rfl fun v _ => ?_
  rw [flatM, blk_div _ v.2, blk_mod _ v.2, ext0_coe, ringF, Neg.coeff_ofCoeff, mul_comm, hk']

theorem blk_inj {n g g' j j' : ℕ} (h : j < n) (h' : j' < n) (e : g * n + j = g' * n + j') : g = g' ∧ j = j' :=
  ⟨by rw [← blk_div g h, e, blk_div _ h'], by rw [← blk_mod g h, e, blk_mod _ h']⟩

theorem blk_lt {n g G j : ℕ} (hg : g < G) (h : j < n) : g * n + j < G * n := by nlinarith

theorem blk_ex {G n x : ℕ} (h : x < G * n) : ∃ g < G, ∃ j < n, x = g * n + j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact ⟨x / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), x % n, Nat.mod_lt _ hn, (Nat.div_add_mod' _ _).symm⟩

variable {s : nizk_stmt.Shape}

theorem wpos_lt {g j} (hg : g < s.copies.val) (hj : j < s.n.val + s.nb.val) :
    Shape.wpos s g j < s.copies.val * (s.n.val + s.nb.val) := by
  unfold Shape.wpos; rw [mul_add]; split_ifs with h
  · have := blk_lt hg h; omega
  · have := blk_lt hg (show j - s.n.val < s.nb.val by omega); omega

theorem epos_lt {g i} (hg : g < s.copies.val) (hi : i < s.n.val + s.m.val + s.nx.val) :
    Shape.epos s g i < s.copies.val * (s.n.val + s.m.val + s.nx.val) := by
  unfold Shape.epos; rw [mul_add, mul_add]; split_ifs with h h'
  · have := blk_lt hg h; omega
  · have := blk_lt hg (show i - s.n.val < s.m.val by omega); omega
  · have := blk_lt hg (show i - s.n.val - s.m.val < s.nx.val by omega); omega

theorem wpos_inj {g j g' j'} (hg : g < s.copies.val) (hj : j < s.n.val + s.nb.val) (hg' : g' < s.copies.val)
    (hj' : j' < s.n.val + s.nb.val) (e : Shape.wpos s g j = Shape.wpos s g' j') : g = g' ∧ j = j' := by
  unfold Shape.wpos at e; split_ifs at e with h h' h'
  · exact blk_inj h h' e
  · have := blk_lt hg h; omega
  · have := blk_lt hg' h'; omega
  · have := blk_inj (g := g) (g' := g') (show j - s.n.val < s.nb.val by omega)
      (show j' - s.n.val < s.nb.val by omega) (by omega)
    omega

theorem epos_inj {g i g' i'} (hg : g < s.copies.val) (hi : i < s.n.val + s.m.val + s.nx.val)
    (hg' : g' < s.copies.val) (hi' : i' < s.n.val + s.m.val + s.nx.val)
    (e : Shape.epos s g i = Shape.epos s g' i') : g = g' ∧ i = i' := by
  unfold Shape.epos at e; split_ifs at e with a b c d b c b c
  · exact blk_inj a b e
  · have := blk_lt hg a; omega
  · have := blk_lt hg a; omega
  · have := blk_lt hg' b; omega
  · have := blk_inj (g := g) (g' := g') (show i - s.n.val < s.m.val by omega)
      (show i' - s.n.val < s.m.val by omega) (by omega)
    omega
  · have := blk_lt hg (show i - s.n.val < s.m.val by omega); omega
  · have := blk_lt hg' b; omega
  · have := blk_lt hg' (show i' - s.n.val < s.m.val by omega); omega
  · have := blk_inj (g := g) (g' := g') (show i - s.n.val - s.m.val < s.nx.val by omega)
      (show i' - s.n.val - s.m.val < s.nx.val by omega) (by omega)
    omega

theorem wpos_surj {W} (h : W < s.copies.val * (s.n.val + s.nb.val)) :
    ∃ g < s.copies.val, ∃ j < s.n.val + s.nb.val, W = Shape.wpos s g j := by
  rw [mul_add] at h
  by_cases a : W < s.copies.val * s.n.val
  · obtain ⟨g, hg, j, hj, e⟩ := blk_ex a
    exact ⟨g, hg, j, by omega, by simp [Shape.wpos, hj, e]⟩
  · obtain ⟨g, hg, j, hj, e⟩ := blk_ex (show W - s.copies.val * s.n.val < s.copies.val * s.nb.val by omega)
    refine ⟨g, hg, s.n.val + j, by omega, ?_⟩
    unfold Shape.wpos; rw [if_neg (by omega)]; omega

theorem epos_surj {E} (h : E < s.copies.val * (s.n.val + s.m.val + s.nx.val)) :
    ∃ g < s.copies.val, ∃ i < s.n.val + s.m.val + s.nx.val, E = Shape.epos s g i := by
  rw [mul_add, mul_add] at h
  by_cases a : E < s.copies.val * s.n.val
  · obtain ⟨g, hg, j, hj, e⟩ := blk_ex a
    exact ⟨g, hg, j, by omega, by simp [Shape.epos, hj, e]⟩
  by_cases b : E < s.copies.val * s.n.val + s.copies.val * s.m.val
  · obtain ⟨g, hg, j, hj, e⟩ := blk_ex (show E - s.copies.val * s.n.val < s.copies.val * s.m.val by omega)
    refine ⟨g, hg, s.n.val + j, by omega, ?_⟩
    unfold Shape.epos; rw [if_neg (by omega), if_pos (by omega)]; omega
  · obtain ⟨g, hg, j, hj, e⟩ := blk_ex
      (show E - s.copies.val * s.n.val - s.copies.val * s.m.val < s.copies.val * s.nx.val by omega)
    refine ⟨g, hg, s.n.val + s.m.val + j, by omega, ?_⟩
    unfold Shape.epos; rw [if_neg (by omega), if_neg (by omega)]; omega

variable {M : ℕ → ℕ → Neg (ZMod q) N} {x0 x1 : Neg (ZMod q) N}

omit [NeZero N] in
theorem ringM_pos {g i g' j} (hg : g < s.copies.val) (hi : i < s.n.val + s.m.val + s.nx.val)
    (hg' : g' < s.copies.val) (hj : j < s.n.val + s.nb.val) :
    ringM s M x0 x1 (Shape.epos s g i) (Shape.wpos s g' j) = if g = g' then Shape.full s M x0 x1 i j else 0 := by
  unfold ringM
  rw [sum_eq_single_of_mem g (mem_range.2 hg), sum_eq_single_of_mem i (mem_range.2 hi),
    sum_eq_single_of_mem j (mem_range.2 hj)]
  · refine if_congr ⟨fun h => (wpos_inj hg hj hg' hj h.2).1, ?_⟩ rfl rfl
    rintro rfl; exact ⟨rfl, rfl⟩
  · exact fun b hb ne => if_neg fun h => ne (wpos_inj hg (mem_range.1 hb) hg' hj h.2).2
  · exact fun b hb ne => sum_eq_zero fun c _ => if_neg fun h => ne (epos_inj hg (mem_range.1 hb) hg hi h.1).2
  · exact fun b hb ne => sum_eq_zero fun c hc => sum_eq_zero fun _ _ =>
      if_neg fun h => ne (epos_inj (mem_range.1 hb) (mem_range.1 hc) hg hi h.1).1

theorem sum_pos {A : Type} [AddCommMonoid A] {G n : ℕ} (pos : ℕ → ℕ → ℕ) (lt : ∀ g < G, ∀ j < n, pos g j < G * n)
    (inj : ∀ g < G, ∀ j < n, ∀ g' < G, ∀ j' < n, pos g j = pos g' j' → g = g' ∧ j = j')
    (surj : ∀ W < G * n, ∃ g < G, ∃ j < n, W = pos g j) (φ : ℕ → A) :
    ∑ W ∈ range (G * n), φ W = ∑ g ∈ range G, ∑ j ∈ range n, φ (pos g j) := by
  rw [← sum_product' (f := fun g j => φ (pos g j))]
  symm
  refine sum_nbij (fun x => pos x.1 x.2) ?_ ?_ ?_ fun _ _ => rfl
  · simp only [mem_product, mem_range]; exact fun a h => lt _ h.1 _ h.2
  · simp only [Set.InjOn, coe_product, Set.mem_prod, mem_coe, mem_range]
    exact fun a h b h' e => Prod.ext_iff.2 (inj _ h.1 _ h.2 _ h'.1 _ h'.2 e)
  · intro W hW
    obtain ⟨g, hg, j, hj, e⟩ := surj W (by simpa using hW)
    exact ⟨(g, j), by simp [hg, hj], e.symm⟩

omit [NeZero N] in
theorem ringM_row {g i} (hg : g < s.copies.val) (hi : i < s.n.val + s.m.val + s.nx.val) (a : ℕ → Neg (ZMod q) N) :
    ∑ W ∈ range (s.copies.val * (s.n.val + s.nb.val)), ringM s M x0 x1 (Shape.epos s g i) W * a W =
      ∑ j ∈ range (s.n.val + s.nb.val), Shape.full s M x0 x1 i j * a (Shape.wpos s g j) := by
  rw [sum_pos (Shape.wpos s) (fun _ a _ b => wpos_lt a b) (fun _ a _ b _ c _ d => wpos_inj a b c d)
    fun _ => wpos_surj, sum_eq_single_of_mem g (mem_range.2 hg)]
  · exact sum_congr rfl fun j hj => by rw [ringM_pos hg hi hg (mem_range.1 hj), if_pos rfl]
  · exact fun b hb ne => sum_eq_zero fun j hj => by
      rw [ringM_pos hg hi (mem_range.1 hb) (mem_range.1 hj), if_neg ne.symm, zero_mul]

omit [NeZero N] in
theorem ringM_col {g j} (hg : g < s.copies.val) (hj : j < s.n.val + s.nb.val) (b : ℕ → Neg (ZMod q) N) :
    ∑ E ∈ range (s.copies.val * (s.n.val + s.m.val + s.nx.val)), ringM s M x0 x1 E (Shape.wpos s g j) * b E =
      ∑ i ∈ range (s.n.val + s.m.val + s.nx.val), Shape.full s M x0 x1 i j * b (Shape.epos s g i) := by
  rw [sum_pos (Shape.epos s) (fun _ a _ b => epos_lt a b) (fun _ a _ b _ c _ d => epos_inj a b c d)
    fun _ => epos_surj, sum_eq_single_of_mem g (mem_range.2 hg)]
  · exact sum_congr rfl fun i hi => by rw [ringM_pos hg (mem_range.1 hi) hg hj, if_pos rfl]
  · exact fun c hc ne => sum_eq_zero fun i hi => by
      rw [ringM_pos (mem_range.1 hc) (mem_range.1 hi) hg hj, if_neg ne, zero_mul]

end Sylvanite.Impl
