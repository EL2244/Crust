import Sylvanite.Proof.Impl.ProtoDefs
/-! linalg.rs, and the ring lemmas restated for arbitrary index types. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash

theorem flatten_len {α : Type} {a n : ℕ} (l : Fin a → List α) (h : ∀ i, (l i).length = n) :
    (List.ofFn l).flatten.length = a * n := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.ofFn_succ, List.flatten_cons, List.length_append, h, ih _ fun _ => h _]; ring

theorem flatten_get {α : Type} [Inhabited α] {a n : ℕ} (l : Fin a → List α)
    (h : ∀ i, (l i).length = n) (i : Fin a) {c : ℕ} (hc : c < n) :
    (List.ofFn l).flatten[i * n + c]! = (l i)[c]! := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · have := h 0
      simp only [Fin.val_zero, zero_mul, zero_add]; simp_lists
    · rw [← ih (fun j => l j.succ) (fun _ => h _) j, Fin.val_succ,
        show (j.val + 1) * n + c = (l 0).length + (j * n + c) by rw [h]; ring]
      simp_lists

theorem fin_prod_val {a b : ℕ} (u : Fin (a * b)) :
    (finProdFinEquiv.symm u).1.val * b + (finProdFinEquiv.symm u).2.val = u := by
  simp [Fin.divNat, Fin.modNat, Nat.div_add_mod']

theorem fin_prod_val' {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i, j)).val = i * b + j := by simp [mul_comm, add_comm]

theorem idx2 {a b N : ℕ} (i : Fin a) (j : Fin b) (c : Fin N) :
    j * N + c < b * N ∧ i * (b * N) + (j * N + c) = (i * b + j) * N + c ∧
      (i + 1) * (b * N) ≤ a * b * N := by
  refine ⟨idx_lt j c, by ring, ?_⟩
  rw [mul_assoc]; exact Nat.mul_le_mul_right _ i.2

theorem row_le {a b N : ℕ} (i : Fin a) : (i + 1) * (b * N) ≤ a * b * N := by
  rw [mul_assoc]; exact Nat.mul_le_mul_right _ i.2

theorem row_len {α : Type} {a b N : ℕ} {l : List α} (hl : l.length = a * b * N) (i : Fin a) :
    (l.slice (i * (b * N)) ((i + 1) * (b * N))).length = b * N := by
  have := row_le (b := b) (N := N) i
  rw [List.slice_length, hl]; rw [add_mul] at this ⊢; omega

theorem row_get {α : Type} [Inhabited α] {a b N : ℕ} {l : List α} (hl : l.length = a * b * N)
    (i : Fin a) (j : Fin b) (c : Fin N) :
    (l.slice (i * (b * N)) ((i + 1) * (b * N)))[j * N + c]! = l[(i * b + j) * N + c]! := by
  obtain ⟨h1, h2, h3⟩ := idx2 i j c
  rw [List.getElem!_slice _ _ _ _ ⟨hl ▸ h3, by rw [add_mul]; omega⟩, h2]

theorem Bd_iff' {B : ℕ} {l : List U64} : Bd B l ↔ ∀ x ∈ l, x.val < B := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h.get hi
  · intro h i hi; rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem _)

theorem sum_map_fin {α : Type} [Inhabited α] (f : α → ℤ) {l : List α} {n : ℕ} (hl : l.length = n) :
    (l.map f).sum = ∑ i : Fin n, f l[i.val]! := by
  subst hl
  rw [← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl fun i _ => by rw [getElem!_pos l i.val i.2]

theorem to_vec_spec (a : Slice U64) :
    alloc.slice.Slice.to_vec core.clone.CloneU64 a ⦃ r => r.val = a.val ⦄ := by
  step as ⟨r, h⟩
  rw [h]; rfl

section
variable {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q}

theorem matvec_spec' (h : Ring.WF r q N logn ψ) (m x : Slice U64) (rows cols : Usize) {a b : ℕ}
    {M : Matrix (Fin a) (Fin b) (Neg (ZMod q) N)} {v : Fin b → Neg (ZMod q) N}
    (ha : rows.val = a) (hb : cols.val = b) (hm : MatVals h m.val M) (hx : Vals h x.val v)
    (hk : b ≤ 2 ^ 15) (ho : a * N ≤ Usize.max) :
    r.matvec m rows cols x ⦃ o => Vals h o.val (M *ᵥ v) ⦄ := by
  subst ha hb; exact matvec_spec h m x rows cols hm hx hk ho

theorem matvec_t_spec' (h : Ring.WF r q N logn ψ) (m x : Slice U64) (rows cols : Usize) {a b : ℕ}
    {M : Matrix (Fin a) (Fin b) (Neg (ZMod q) N)} {v : Fin a → Neg (ZMod q) N}
    (ha : rows.val = a) (hb : cols.val = b) (hm : MatVals h m.val M) (hx : Vals h x.val v)
    (hk : a ≤ 2 ^ 15) (ho : b * N ≤ Usize.max) :
    r.matvec_t m rows cols x ⦃ o => Vals h o.val (Mᵀ *ᵥ v) ⦄ := by
  subst ha hb; exact matvec_t_spec h m x rows cols hm hx hk ho

/-- A matrix is the list of its entries. -/
theorem matVals_iff {h : Ring.WF r q N logn ψ} {a b : ℕ} {l : List U64}
    {M : Matrix (Fin a) (Fin b) (Neg (ZMod q) N)} : MatVals h l M ↔
    Vals h l fun u : Fin (a * b) => M (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
  constructor
  · intro m; exact ⟨m.len, m.red, fun u => by rw [← m.eq, fin_prod_val]⟩
  · intro m; exact ⟨m.len, m.red, fun i j => by
      have := m.eq (finProdFinEquiv (i, j)); rwa [fin_prod_val', Equiv.symm_apply_apply] at this⟩

theorem coefs2_iff {a b : ℕ} {l : List U64} {v : Fin a → Fin b → Neg (ZMod q) N} : Coefs2 q N l v ↔
    Coefs q N l fun u : Fin (a * b) => v (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
  constructor
  · intro m; exact ⟨m.len, m.red, fun u => by rw [← m.eq, fin_prod_val]⟩
  · intro m; exact ⟨m.len, m.red, fun i j => by
      have := m.eq (finProdFinEquiv (i, j)); rwa [fin_prod_val', Equiv.symm_apply_apply] at this⟩

theorem icoefs2_iff {a b : ℕ} {l : List I64} {v : Fin a → Fin b → Neg ℤ N} : ICoefs2 N l v ↔
    ICoefs N l fun u : Fin (a * b) => v (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
  constructor
  · intro m; exact ⟨m.len, fun u => by rw [← m.eq, fin_prod_val]; rfl⟩
  · intro m; exact ⟨m.len, fun i j => by
      have := m.eq (finProdFinEquiv (i, j)); rwa [fin_prod_val', Equiv.symm_apply_apply] at this⟩

/-- Row `i` of a matrix. -/
theorem MatVals.row {h : Ring.WF r q N logn ψ} {a b : ℕ} {l : List U64}
    {M : Matrix (Fin a) (Fin b) (Neg (ZMod q) N)} (hm : MatVals h l M) (i : Fin a) :
    Vals h (l.slice (i * (b * N)) ((i + 1) * (b * N))) (M i) := 
  ⟨row_len hm.len i, hm.red.slice (hm.len ▸ row_le i), fun j => by
    rw [← hm.eq]; funext c; unfold blk vw; rw [row_get hm.len]⟩

theorem Coefs2.row {a b : ℕ} {l : List U64} {v : Fin a → Fin b → Neg (ZMod q) N}
    (hm : Coefs2 q N l v) (i : Fin a) :
    Coefs q N (l.slice (i * (b * N)) ((i + 1) * (b * N))) (v i) := 
  ⟨row_len hm.len i, hm.red.slice (hm.len ▸ row_le i), fun j => by
    rw [← hm.eq, cf, cf]; congr 1; funext c; unfold blk vw; rw [row_get hm.len]⟩

theorem ICoefs2.row {a b : ℕ} {l : List I64} {v : Fin a → Fin b → Neg ℤ N}
    (hm : ICoefs2 N l v) (i : Fin a) :
    ICoefs N (l.slice (i * (b * N)) ((i + 1) * (b * N))) (v i) := 
  ⟨row_len hm.len i, fun j => by
    rw [← hm.eq]; congr 1; funext c; unfold gi; rw [row_get hm.len]⟩

theorem ICoefs2.of_rows {a b : ℕ} (l : Fin a → List I64) {v : Fin a → Fin b → Neg ℤ N}
    (hl : ∀ i, ICoefs N (l i) (v i)) : ICoefs2 N (List.ofFn l).flatten v := by
  refine ⟨by rw [flatten_len l fun i => (hl i).len, mul_assoc], fun i j => ?_⟩
  rw [← (hl i).eq]; congr 1; funext c
  obtain ⟨h1, h2, -⟩ := idx2 i j c
  unfold gi; rw [← h2, flatten_get l (fun i => (hl i).len) i h1]

theorem to_ntt_spec (h : Ring.WF r q N logn ψ) {k : ℕ} (a : Slice I64) {v : Fin k → Neg ℤ N}
    (ha : ICoefs N a.val v) :
    linalg.to_ntt r a ⦃ o => Vals h o.val fun i => Neg.cast (ZMod q) (v i) ⦄ := by
  unfold linalg.to_ntt
  step with vfrom_i64_spec h.zq as ⟨x, h1, h2, h3⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have := ntt_vec_spec h x.slice (ha.cast h1 h2 h3)
  step with this as ⟨o, ho⟩
  exact ho

theorem ntt_of_spec (h : Ring.WF r q N logn ψ) {k : ℕ} (a : Slice U64)
    {v : Fin k → Neg (ZMod q) N} (ha : Coefs q N a.val v) :
    linalg.ntt_of r a ⦃ o => Vals h o.val v ⦄ := by
  unfold linalg.ntt_of
  step with to_vec_spec as ⟨x, h1⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have := ntt_vec_spec h x.slice (show Coefs q N x.val v from h1 ▸ ha)
  step with this as ⟨o, ho⟩
  exact ho

theorem push_column_spec (deg : Usize) (x : Slice U64) (rows cols j : Usize) (out : alloc.vec.Vec U64)
    (g : ℕ → ℕ → ZMod q) (hn : 0 < deg.val) (hj : j.val < cols.val) (hx : Bd q x.val)
    (hl : x.val.length = rows.val * cols.val * deg.val)
    (ho : Blocks q deg.val (j.val * rows.val) out.val g)
    (hg : ∀ i < rows.val, ∀ c < deg.val,
      g (j.val * rows.val + i) c = vw q x.val ((i * cols.val + j.val) * deg.val + c)) :
    linalg.push_column deg x rows cols j out ⦃ o =>
      Blocks q deg.val ((j.val + 1) * rows.val) o.val g ⦄ := by
  unfold linalg.push_column linalg.push_column_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => rows.val - p.2.val)
    (fun p => p.2.val ≤ rows.val ∧ Blocks q deg.val (j.val * rows.val + p.2.val) p.1.val g)
  · rintro ⟨y, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold linalg.push_column_loop.body
    split
    · have hi : i.val < rows.val := by scalar_tac
      have b1 := blk_le (N := cols.val) hi
      have b2 : i.val * cols.val + j.val < rows.val * cols.val := by omega
      have b3 := blk_le (N := deg.val) b2
      have b4 : rows.val * cols.val ≤ rows.val * cols.val * deg.val := Nat.le_mul_of_pos_right _ hn
      have b5 : j.val * rows.val + i.val < rows.val * cols.val := by
        have := blk_le (N := rows.val) hj; rw [mul_comm cols.val] at this; omega
      have b6 := blk_le (N := deg.val) b5
      have := x.property
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have e2' : i2.val = i.val * cols.val + j.val := by omega
      step as ⟨o, e3⟩
      rw [e2'] at e3
      step as ⟨i3, e4⟩
      step as ⟨s, s1, s2⟩
      have s3 : s.val.length = deg.val := by rw [show s.val.length = _ from s2]; omega
      have := extend_slice_spec y s (by rw [h2.len, s3]; omega)
      step with this as ⟨z, hz⟩
      step as ⟨i4, e5⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hz, e5, ← add_assoc]
      exact h2.append s3 (s1 ▸ hx.slice (by omega)) fun c hc => by
        rw [s1, vw_slice q (by omega) (by omega), hg _ hi c hc, e3]
    · have : i.val = rows.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [add_mul, one_mul]; exact this ▸ h2
  · exact ⟨by simp, by simpa using ho⟩

theorem transpose_spec (h : Ring.WF r q N logn ψ) (deg : Usize) (x : Slice U64) (rows cols : Usize)
    {a b : ℕ} {M : Matrix (Fin a) (Fin b) (Neg (ZMod q) N)} (hd : deg.val = N) (ha : rows.val = a)
    (hb : cols.val = b) (hm : MatVals h x.val M) :
    linalg.transpose deg x rows cols ⦃ o => MatVals h o.val Mᵀ ⦄ := by
  subst ha hb hd
  have hn : 0 < deg.val := by rw [h.hN]; positivity
  unfold linalg.transpose linalg.transpose_loop
  let g : ℕ → ℕ → ZMod q := fun t c =>
    vw q x.val ((t % rows.val * cols.val + t / rows.val) * deg.val + c)
  have hg : ∀ j, ∀ i < rows.val, ∀ c, g (j * rows.val + i) c =
      vw q x.val ((i * cols.val + j) * deg.val + c) := fun j i hi c => by
    have h0 : 0 < rows.val := by omega
    simp only [g]
    rw [mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div h0, Nat.div_eq_of_lt hi,
      add_zero]
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => cols.val - p.2.val)
    (fun p => p.2.val ≤ cols.val ∧ Blocks q deg.val (p.2.val * rows.val) p.1.val g)
  · rintro ⟨y, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold linalg.transpose_loop.body
    split
    · have hj : j.val < cols.val := by scalar_tac
      have := push_column_spec deg x rows cols j y g hn hj hm.red hm.len h2 fun i hi c _ => hg _ i hi c
      step with this as ⟨z, hz⟩
      step as ⟨j1, e⟩
      exact ⟨by omega, e ▸ hz, by omega⟩
    · have e : j.val = cols.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [e] at h2
      refine ⟨h2.len, h2.red, fun i k => ?_⟩
      rw [transpose_apply, ← hm.eq]; funext c
      have := blk_le (N := rows.val) i.2
      have := k.2
      unfold blk
      rw [h2.eq _ (by omega) _ c.2, hg _ _ k.2]
  · exact ⟨by simp, by simpa using Blocks.nil _ _ _⟩

theorem matmul_spec (h : Ring.WF r q N logn ψ) (x y : Slice U64) (ua uk ub : Usize) {a k b : ℕ}
    {X : Matrix (Fin a) (Fin k) (Neg (ZMod q) N)} {Y : Matrix (Fin k) (Fin b) (Neg (ZMod q) N)}
    (ha : ua.val = a) (hk : uk.val = k) (hb : ub.val = b) (hx : MatVals h x.val X)
    (hy : MatVals h y.val Y) (h1 : k ≤ 2 ^ 10) (h2 : N ≤ 2 ^ 10) (h3 : a ≤ 2 ^ 10) (h4 : b ≤ 2 ^ 10) :
    linalg.matmul r x ua uk y ub ⦃ o => MatVals h o.val (X * Y) ⦄ := by
  have hN := h.n_eq
  have m1 : k * N ≤ 2 ^ 20 := (Nat.mul_le_mul h1 h2).trans (by norm_num)
  have m2 : b * N ≤ 2 ^ 20 := (Nat.mul_le_mul h4 h2).trans (by norm_num)
  have m3 : a * (b * N) ≤ 2 ^ 30 := (Nat.mul_le_mul h3 m2).trans (by norm_num)
  have um : 2 ^ 30 ≤ Usize.max := by scalar_tac
  unfold linalg.matmul
  step as ⟨len, hlen⟩
  rw [hk, hN] at hlen
  unfold linalg.matmul_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => ua.val - p.2.val)
    (fun p => p.2.val ≤ a ∧ p.1.val.length = p.2.val * (b * N) ∧ Bd q p.1.val ∧
      ∀ i : Fin a, i.val < p.2.val → ∀ j : Fin b,
        blk q N p.1.val (i * b + j) = Neg.ntt logn ψ h.root ((X * Y) i j))
  · rintro ⟨o, i⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold linalg.matmul_loop.body
    split
    · have hi : i.val < a := by scalar_tac
      have b1 := row_le (b := k) (N := N) (⟨i.val, hi⟩ : Fin a)
      have b2 := blk_le (N := b * N) hi
      have b3 := hx.len
      have := x.property
      dsimp only at b1
      rw [add_mul] at b1
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have : i3.val * len.val ≤ Usize.max := by rw [e3, hlen, add_mul]; omega
      step as ⟨i4, e4⟩
      rw [e3, hlen] at e4; rw [hlen] at e2
      have : i2.val ≤ i4.val ∧ i4.val ≤ x.length := by rw [e2, e4, add_mul]; scalar_tac
      step as ⟨s, s1, s2⟩
      have := matvec_t_spec' h y s uk ub (v := X ⟨i.val, hi⟩) hk hb hy
        (by rw [s1, e2, e4]; exact hx.row ⟨i.val, hi⟩) (by omega) (by omega)
      step with this as ⟨row, hr⟩
      have := extend_spec o row (by rw [a2, hr.len]; omega)
      step with this as ⟨z, hz⟩
      rw [hz, e3]
      refine ⟨by omega, by rw [List.length_append, a2, hr.len]; ring, a3.append hr.red,
        fun u hu j => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h5 | h5
      · rw [← a4 u h5 j]; funext c
        obtain ⟨c1, c2, -⟩ := idx2 u j c
        have := blk_le (N := b * N) h5
        unfold blk vw; congr 2; simp_lists
      · rw [h5, blk_append_right (k := i.val * b) _ (by rw [a2, mul_assoc]), hr.eq]
        obtain rfl : u = ⟨i.val, hi⟩ := Fin.ext h5
        congr 1
        simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    · have e : i.val = a := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by rw [a2, e, mul_assoc], a3, fun u j => a4 u (e ▸ u.2) j⟩
  · exact ⟨by simp, by simp, fun i hi => by simp at hi, fun i hi => by simp at hi⟩

theorem norm_sq_spec (a : Slice I64) (hl : a.length ≤ 2 ^ 20) (ha : ∀ x ∈ a.val, |x.val| ≤ 2 ^ 47) :
    linalg.norm_sq a ⦃ s => (s.val : ℤ) = (a.val.map fun x => x.val ^ 2).sum ⦄ := by
  unfold linalg.norm_sq linalg.norm_sq_loop
  apply loop.spec_decr_nat (fun p : U128 × Usize => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ p.1.val ≤ p.2.val * 2 ^ 94 ∧
      (p.1.val : ℤ) = ((a.val.take p.2.val).map fun x => x.val ^ 2).sum)
  · rintro ⟨s, i⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold linalg.norm_sq_loop.body
    dsimp only
    split
    · have hi : i.val < a.length := by scalar_tac
      step as ⟨y, hy⟩
      have b := ha y (hy ▸ List.getElem_mem _)
      have b2 : y.val * y.val ≤ 2 ^ 94 := by
        have := abs_mul_abs_self y.val; nlinarith [abs_nonneg y.val]
      have b3 : 0 ≤ y.val * y.val := mul_self_nonneg _
      step as ⟨x, hx⟩
      have ex : x.val = y.val := by rw [hx]; simp
      have : I128.min ≤ x.val * x.val ∧ x.val * x.val ≤ I128.max := by rw [ex]; scalar_tac
      step as ⟨i3, e3⟩
      rw [ex] at e3
      step as ⟨i4, e4⟩
      have e5 : (i4.val : ℤ) = y.val * y.val := by
        rw [e4, IScalar.hcast_val_eq, e3, Int.emod_eq_of_lt b3 (by simp; omega), Int.toNat_of_nonneg b3]
      step as ⟨s1, e6⟩
      step as ⟨i5, e7⟩
      refine ⟨by omega, by rw [e7]; omega, ?_, by omega⟩
      rw [e7, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, ← a3, e6, ← hy]
      push_cast; rw [e5]; simp [sq]
    · have e : i.val = a.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [a3, e]; simp
  · simp

/-- The squared norm of a run of `k` centred ring elements. -/
theorem norm_sq_q_spec [NeZero N] {z : zq.Zq} (h : Zq.WF z q) (a : Slice U64) (lo hi : Usize) {k : ℕ}
    {v : Fin k → Neg (ZMod q) N} (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ a.length)
    (hv : Coefs q N (a.val.slice lo.val hi.val) v) (hk : k * N ≤ 2 ^ 20) :
    linalg.norm_sq_q z a lo hi ⦃ s => (s.val : ℤ) = Neg.nsqV (fun i => Neg.lift (v i)) ∧
      s.val ≤ 2 ^ 114 ⦄ := by
  unfold linalg.norm_sq_q
  step as ⟨s, s1, s2⟩
  rw [← s1] at hv
  step with vcentre_spec h s hv.red as ⟨c, c1, c2⟩
  have hl : c.val.length = k * N := c1.trans hv.len
  have hq : q < 2 ^ 48 := by rcases h.ok with h | h <;> omega
  have q0 : NeZero q := ⟨by have := h.gt; omega⟩
  have hb : ∀ x ∈ c.val, |x.val| ≤ 2 ^ 47 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := c2 i (by rw [← c1]; exact hi)
    rw [getElem!_pos c.val i hi] at this
    have h3 := ZMod.natAbs_valMinAbs_le (vw q s.val i)
    rw [this, ← Int.natCast_natAbs]; omega
  have := norm_sq_spec c.deref (by simp only [Slice.length, deref_val]; omega)
    (fun x hx => (hb x (by simpa [deref_val] using hx)).trans (by norm_num))
  apply WP.spec_mono this
  intro r hr
  rw [deref_val] at hr
  have hi := hv.lift c1 c2
  constructor
  · rw [hr, Neg.nsqV, sum_map_fin _ hl]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hi.eq, Neg.nsq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Neg.coeff_ofCoeff, fin_prod_val']
  · have : (c.val.map fun x => x.val ^ 2).sum ≤ (c.val.map fun x => x.val ^ 2).length • (2 ^ 94 : ℤ) :=
      List.sum_le_card_nsmul _ _ fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        have := hb x hx
        rw [← sq_abs]; nlinarith [abs_nonneg x.val]
    rw [List.length_map, hl, nsmul_eq_mul, ← hr] at this
    have : ((k * N : ℕ) : ℤ) ≤ 2 ^ 20 := by exact_mod_cast hk
    omega
end

theorem pscatter_spec (a : Slice I64) (off stride : Usize) (out : Slice I64) (hs : 0 < stride.val)
    (hb : ∀ c < a.length, off.val + stride.val * c < out.length) :
    linalg.scatter a off stride out ⦃ r => r.length = out.length ∧
      (∀ c < a.length, gi r.val (off.val + stride.val * c) = gi a.val c) ∧
      ∀ t, (∀ c < a.length, t ≠ off.val + stride.val * c) → gi r.val t = gi out.val t ⦄ := by
  unfold linalg.scatter linalg.scatter_loop
  apply loop.spec_decr_nat (fun p : Slice I64 × Usize => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ p.1.length = out.length ∧
      (∀ c < p.2.val, gi p.1.val (off.val + stride.val * c) = gi a.val c) ∧
      ∀ t, (∀ c < p.2.val, t ≠ off.val + stride.val * c) → gi p.1.val t = gi out.val t)
  · rintro ⟨o, c⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold linalg.scatter_loop.body
    dsimp only
    split
    · have hc : c.val < a.length := by scalar_tac
      have b := hb _ hc
      have := out.property
      step as ⟨x, hx⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with upd_spec as ⟨o1, ho⟩
      step as ⟨c1, e4⟩
      have hi : i3.val < o.val.length := by scalar_tac
      rw [e2] at e3
      refine ⟨by omega, by simp only [Slice.length, ho, List.length_set]; exact a2, fun u hu => ?_,
        fun t ht => ?_, by omega⟩
      · rw [ho, gi_set _ _ hi]
        split_ifs with e
        · have : u = c.val := Nat.eq_of_mul_eq_mul_left hs (by omega)
          rw [this, hx, gi_get]
        · exact a3 u (by by_contra h; exact e (by rw [e3, show u = c.val by omega]))
      · rw [ho, gi_set _ _ hi, if_neg (by rw [e3]; exact ht _ (by omega))]
        exact a4 t fun u hu => ht u (by omega)
    · have e : c.val = a.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨a2, e ▸ a3, e ▸ a4⟩
  · simp

theorem base_inj {s d j j' u u' : ℕ} (hs : 0 < s) (hu : u < d) (hu' : u' < d)
    (e : j / s * (s * d) + j % s + s * u = j' / s * (s * d) + j' % s + s * u') : j = j' := by
  have h1 : ∀ j u, j / s * (s * d) + j % s + s * u = j % s + s * (j / s * d + u) := fun j u => by ring
  rw [h1, h1] at e
  have m := congrArg (· % s) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at m
  have e2 : j / s * d + u = j' / s * d + u' := Nat.eq_of_mul_eq_mul_left hs (by omega)
  have d2 := congrArg (· / d) e2
  simp only [mul_comm _ d, Nat.mul_add_div (show 0 < d by omega), Nat.div_eq_of_lt hu,
    Nat.div_eq_of_lt hu', add_zero] at d2
  rw [← Nat.div_add_mod j s, ← Nat.div_add_mod j' s, m, d2]

theorem base_lt {s d j k u : ℕ} (hj : j < k * s) (hu : u < d) :
    j / s * (s * d) + j % s + s * u < k * (s * d) := by
  have hs : 0 < s := by rcases s with _ | s <;> simp_all
  have h1 := blk_le (N := s * d) (Nat.div_lt_of_lt_mul (mul_comm k s ▸ hj))
  have h2 := Nat.mod_lt j hs
  have h3 := blk_le (N := s) hu
  rw [mul_comm u, mul_comm d] at h3
  omega

theorem slot_base_spec (deg s j : Usize) (hs : 0 < s.val)
    (h : j.val / s.val * deg.val + j.val % s.val ≤ Usize.max) :
    linalg.slot_base deg s j ⦃ r => r.val = j.val / s.val * deg.val + j.val % s.val ⦄ := by
  unfold linalg.slot_base
  step as ⟨i, e1⟩
  have : i.val * deg.val ≤ Usize.max := by rw [e1]; omega
  step as ⟨i1, e2⟩
  step as ⟨i2, e3⟩
  rw [e1] at e2
  step as ⟨r, e4⟩
  omega

theorem from_slots_spec (P : Params) (deg s d : Usize) (a : Slice I64) {k : ℕ} (hN : deg.val = P.N)
    (hs : s.val = P.s) (hd : d.val = P.d) (hl : a.length = k * P.N) :
    linalg.from_slots deg s d a ⦃ o => ICoefs P.N o.val fun c : Fin k => Neg.ofSlots P.hN fun i =>
      Neg.ofCoeff fun u : Fin P.d => gi a.val ((c * P.s + i) * P.d + u) ⦄ := by
  have d0 : 0 < P.d := Nat.pos_of_ne_zero (NeZero.ne _)
  have s0 : 0 < P.s := Neg.s_pos P.hN
  have hM := a.property
  have hl' : a.val.length = k * P.s * P.d := by rw [mul_assoc, ← P.hN]; exact hl
  unfold linalg.from_slots
  step as ⟨z, z1, z2⟩
  step as ⟨n, hn⟩
  have en : n.val = k * P.s := by
    rw [hn, hd]; simp only [Slice.len_val, Slice.length, hl']; exact Nat.mul_div_cancel _ d0
  unfold linalg.from_slots_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec I64 × Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val.length = k * P.N ∧ ∀ j < p.2.val, ∀ u < P.d,
      gi p.1.val (j / P.s * (P.s * P.d) + j % P.s + P.s * u) = gi a.val (j * P.d + u))
  · rintro ⟨o, j⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold linalg.from_slots_loop.body
    split
    · have hj : j.val < k * P.s := by scalar_tac
      have b1 := blk_le (N := P.d) hj
      have b0 := base_lt hj d0
      have b9 : k * (P.s * P.d) = k * P.s * P.d := (mul_assoc _ _ _).symm
      have : j.val * d.val ≤ Usize.max := by rw [hd]; omega
      step as ⟨i, e1⟩
      step as ⟨i1, e2⟩
      have : i1.val * d.val ≤ Usize.max := by rw [hd, e2, add_mul]; omega
      step as ⟨i2, e3⟩
      rw [hd] at e1; rw [hd, e2, add_mul, one_mul] at e3
      have : i.val ≤ i2.val ∧ i2.val ≤ a.length := by scalar_tac
      step as ⟨s1, s2, s3⟩
      have s4 : s1.length = P.d := by omega
      have := slot_base_spec deg s j (by omega) (by rw [hs, hN, P.hN]; omega)
      step with this as ⟨b, hb⟩
      rw [hs, hN, P.hN] at hb
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      have := pscatter_spec s1 b s o.slice (by omega) fun c hc => by
        have := base_lt hj (s4 ▸ hc)
        rw [hb, hs, show o.slice.length = _ from a2, P.hN]; exact this
      step with this as ⟨o1, c1, c2, c3⟩
      rw [hb, hs, s4] at c2 c3
      refine ⟨by omega, c1.trans a2, fun t ht u hu => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (e2 ▸ ht) with h5 | rfl
      · refine (c3 _ fun c hc e => ?_).trans (a3 t h5 u hu)
        exact absurd (base_inj s0 hu hc e) (by omega)
      · refine (c2 u hu).trans ?_
        unfold gi
        rw [s2, List.getElem!_slice _ _ _ _ ⟨by scalar_tac, by omega⟩, e1]
    · have e : j.val = k * P.s := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨a2, fun c => Neg.ext_slot P.hN fun i => ?_⟩
      rw [Neg.slot_ofSlots]
      ext u
      have h1 := blk_le (N := P.s) c.2
      have := a3 (c * P.s + i) (by have := i.2; omega) u u.2
      rw [mul_comm c.val P.s, Nat.mul_add_div s0, Nat.mul_add_mod, Nat.div_eq_of_lt i.2,
        Nat.mod_eq_of_lt i.2, add_zero, ← P.hN, add_assoc, mul_comm P.s c.val] at this
      rw [Neg.coeff_slot, Neg.coeff_ofCoeff, Neg.coeff_ofCoeff, ← this]; rfl
  · exact ⟨by simp, by rw [z1]; simpa using hl, by simp⟩

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem pcut_spec (h : Ctx.WF cx C) (x : Slice U64) (n len : Usize) {k : ℕ} {v : Fin k → P.Rq}
    (hn : n.val = k) (hl : len.val = P.N) (hx : Vals h.rg x.val v) :
    nizk_vec.cut x 0#usize n len ⦃ o => Rows h o.val v ⦄ := by
  have hM := x.property
  have hx1 := hx.len
  have N0 : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
  unfold nizk_vec.cut nizk_vec.cut_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec (alloc.vec.Vec U64) × Usize × Usize => n.val - p.2.2.val)
    (fun p => p.2.2.val ≤ k ∧ p.2.1.val = p.2.2.val * P.N ∧ p.1.val.length = p.2.2.val ∧
      ∀ (i : Fin k) (hi : i.val < p.1.val.length), Vals h.rg p.1.val[i.val].val fun _ : Fin 1 => v i)
  · rintro ⟨o, p, i⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    unfold nizk_vec.cut_loop.body
    split
    · have hi : i.val < k := by scalar_tac
      have b1 := blk_le (N := P.N) hi
      have b2 : k ≤ k * P.N := Nat.le_mul_of_pos_right _ N0
      step as ⟨i1, e1⟩
      have : p.val ≤ i1.val ∧ i1.val ≤ x.length := by scalar_tac
      step as ⟨s, s1, s2⟩
      step with to_vec_spec as ⟨y, hy⟩
      step as ⟨o1, ho⟩
      step as ⟨i2, e2⟩
      refine ⟨by omega, by rw [e1, e2, a2, hl]; ring, by simp [ho, a3, e2], fun u hu => ?_, by omega⟩
      simp only [ho, List.length_append, List.length_singleton] at hu
      simp only [ho]
      by_cases c : u.val < o.val.length
      · rw [List.getElem_append_left c]; exact a4 u c
      · have e : u.val = i.val := by omega
        rw [List.getElem_append_right (by omega), List.getElem_singleton, hy, s1, e1, a2, hl]
        have := hx.slice (s := i.val) (m := 1) (by omega)
        rw [add_mul, one_mul] at this
        convert this using 3 with j
        exact Fin.ext (by simp [e])
    · have e : i.val = k := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨a3.trans e, a4⟩
  · exact ⟨by simp, by simp, by simp [alloc.vec.Vec.with_capacity], fun i hi => by
      simp [alloc.vec.Vec.with_capacity] at hi⟩

end Sylvanite.Impl
