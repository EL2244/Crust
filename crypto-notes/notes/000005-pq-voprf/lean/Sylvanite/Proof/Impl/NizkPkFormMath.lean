import Sylvanite.Proof.Impl.NizkPkDefs
/-! The batched constraints 2-4 and 6 of the key proof (SPEC 8.2), indexed by numbers. -/
open Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout

theorem sum_range_mul {M : Type} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ u ∈ range (a * b), f u = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem div_pair {b j : ℕ} (i : ℕ) (hj : j < b) : (i * b + j) / b = i ∧ (i * b + j) % b = j := by
  have hb : 0 < b := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem flatMap_range_mul {α : Type} (a b : ℕ) (f : ℕ → List α) :
    (List.range (a * b)).flatMap f =
      (List.finRange a).flatMap fun i => (List.finRange b).flatMap fun j => f (i.val * b + j.val) := by
  have e : ∀ n (g : ℕ → List α), (List.finRange n).flatMap (fun i => g i.val) = (List.range n).flatMap g :=
    fun n g => by rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  rw [e a fun i => (List.finRange b).flatMap fun j => f (i * b + j.val)]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_map, List.flatMap_singleton, e b fun j => f (a * b + j)]

section
variable {F : Type} [Field F]

theorem batch_grid (a n : ℕ) (f : ℕ → ℕ → Nizk.Con F) (x : ℕ → F) :
    ((List.range a).flatMap fun e => (List.range n).map (f e)).length = a * n ∧
    (batch ((List.range a).flatMap fun e => (List.range n).map (f e)) x).lin =
      ∑ e ∈ range a, ∑ c ∈ range n, x (e * n + c) • (f e c).lin ∧
    (batch ((List.range a).flatMap fun e => (List.range n).map (f e)) x).quad =
      ∑ e ∈ range a, ∑ c ∈ range n, x (e * n + c) • (f e c).quad ∧
    (batch ((List.range a).flatMap fun e => (List.range n).map (f e)) x).rhs =
      ∑ e ∈ range a, ∑ c ∈ range n, x (e * n + c) * (f e c).rhs := by
  induction a with
  | zero => simp [batch]
  | succ a ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨a1, a2, a3⟩ := batch_append ((List.range a).flatMap fun e => (List.range n).map (f e))
      ((List.range n).map (f a)) x
    obtain ⟨b1, b2, b3⟩ := batch_range n (f a) fun u => x (a * n + u)
    rw [h0] at a1 a2 a3
    refine ⟨by simp [h0, Nat.succ_mul], ?_, ?_, ?_⟩
    · rw [a1, h1, b1, sum_range_succ]
    · rw [a2, h2, b2, sum_range_succ]
    · rw [a3, h3, b3, sum_range_succ]

/-- The number of `i < j` that `s` does not divide. -/
def offCount (s j : ℕ) : ℕ := ((List.range j).filter fun i => ¬ s ∣ i).length

theorem offCount_succ (s j : ℕ) : offCount s (j + 1) = offCount s j + if s ∣ j then 0 else 1 := by
  unfold offCount
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : s ∣ j <;> simp [h]

theorem offCount_mono (s : ℕ) {i j : ℕ} (h : i ≤ j) : offCount s i ≤ offCount s j := by
  induction h with
  | refl => rfl
  | step _ ih => rw [offCount_succ]; omega

theorem offCount_mul {s : ℕ} (hs : 0 < s) (a : ℕ) : offCount s (a * s) + a = a * s := by
  have key : ∀ a j, 1 ≤ j → j ≤ s → offCount s (a * s + j) + 1 = offCount s (a * s) + j := by
    intro a j h1 h2
    induction j, h1 using Nat.le_induction with
    | base => rw [offCount_succ, if_pos (Dvd.intro_left a rfl)]
    | succ j hj ih =>
      rw [← add_assoc, offCount_succ, if_neg]
      · have := ih (by omega); omega
      · intro hd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (Dvd.intro_left a rfl)).1 hd)
        omega
  induction a with
  | zero => simp [offCount]
  | succ a ih => have := key a s hs le_rfl; rw [Nat.succ_mul]; omega

theorem batch_filter (s n : ℕ) (f : ℕ → (ℕ → F) →ₗ[F] F) (x : ℕ → F) :
    (batch (((List.range n).filter fun i => ¬ s ∣ i).map fun j => ⟨f j, 0, 0⟩) x).lin =
      ∑ j ∈ range n, (if s ∣ j then 0 else x (offCount s j)) • f j ∧
    (batch (((List.range n).filter fun i => ¬ s ∣ i).map fun j => ⟨f j, 0, 0⟩) x).quad = 0 ∧
    (batch (((List.range n).filter fun i => ¬ s ∣ i).map fun j => ⟨f j, 0, 0⟩) x).rhs = 0 := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.range_succ, List.filter_append, List.map_append]
    obtain ⟨a1, a2, a3⟩ := batch_append (((List.range n).filter fun i => ¬ s ∣ i).map fun j => (⟨f j, 0, 0⟩ : Nizk.Con F))
      ((([n]).filter fun i => ¬ s ∣ i).map fun j => ⟨f j, 0, 0⟩) x
    rw [a1, a2, a3, h1, h2, h3, sum_range_succ, List.length_map]
    by_cases h : s ∣ n <;> simp [h, batch, offCount]

end

variable {P : Params} {L : KeyLayout P}

/-- Columns of `U` and `V`. -/
abbrev nT (P : Params) : ℕ := (P.e + 1) * P.m

theorem eIx_r (a : Fin P.n) (j : P.Col) : (eIx P (.inl (.inl (a, j)))).val = a * nT P + (j.1 * P.m + j.2) := by
  simp [eIx, matIx, finProdFinEquiv]; ring
theorem eIx_u (a : Fin P.n) (j : P.Col) :
    (eIx P (.inl (.inr (a, j)))).val = P.n * nT P + (a * nT P + (j.1 * P.m + j.2)) := by
  simp [eIx, matIx, finProdFinEquiv]; ring
theorem eIx_v (a : Fin P.m) (j : P.Col) :
    (eIx P (.inr (.inl (a, j)))).val = first₁ P + (a * nT P + (j.1 * P.m + j.2)) := by
  simp [eIx, matIx, finProdFinEquiv]; ring
theorem eIx_k (b : P.Blk) : (eIx P (.inr (.inr b))).val = first₂ P + b := by
  simp [eIx, matIx, finProdFinEquiv]; ring

theorem col_lt (b : P.Blk) (j : Fin P.m) : b.val * P.m + j.val < nT P := by
  have := b.2; have := j.2
  calc _ < b.val * P.m + P.m := by omega
    _ = (b.val + 1) * P.m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem consSub_eq : L.consSub = ((List.range ((P.e + 1) * P.N)).filter fun i => ¬ P.s ∣ i).map
    fun j => ⟨L.coef (first₂ P + j / P.N) (j % P.N), 0, 0⟩ := by
  have e := flatMap_range_mul (P.e + 1) P.N fun u => [u]
  rw [List.flatMap_singleton'] at e
  rw [e, List.filter_flatMap, List.map_flatMap, consSub]
  congr 1; funext b
  rw [← List.map_eq_flatMap, ← List.map_coe_finRange_eq_range, List.filter_map, List.filter_map, List.map_map,
    List.map_map]
  have hd : P.s ∣ b.val * P.N := Dvd.dvd.mul_left ⟨_, P.hN⟩ _
  rw [List.filter_congr (q := (fun i => decide ¬ P.s ∣ i) ∘ fun j : Fin P.N => b.val * P.N + j.val)
    fun j _ => by simp [Nat.dvd_add_right hd]]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, (div_pair b.val j.2).1, (div_pair b.val j.2).2, eIx_k]

variable {K : P.FullKey} {Af Bf Uf Vf : ℕ → ℕ → ZMod P.q} {tf : ℕ → ZMod P.q}

theorem consU_eq (hA : ∀ (a i : Fin P.n), ∀ c < P.N, Af (a * P.n + i) c = L.hat c (K.A a i))
    (hU : ∀ (i : Fin P.n) (j : P.Col), ∀ c < P.N, Uf (i * nT P + (j.1 * P.m + j.2)) c = L.hat c (K.U i j)) :
    L.consU K = (List.range (P.n * nT P)).flatMap fun e => (List.range P.N).map fun c =>
      ⟨∑ a ∈ range P.n, Af (a * P.n + e / nT P) c • ent (posE P (a * nT P + e % nT P) c)
        + ent (posE P (P.n * nT P + e) c), 0, Uf e c⟩ := by
  rw [flatMap_range_mul, consU]
  congr 1; funext i
  have e := flatMap_range_mul (α := Nizk.Con (ZMod P.q)) (P.e + 1) P.m
  rw [← List.map_coe_finRange_eq_range] at e
  simp only [List.flatMap_map] at e
  rw [e fun j => (List.range P.N).map fun c =>
      (⟨∑ a ∈ range P.n, Af (a * P.n + (i * nT P + j) / nT P) c • ent (posE P (a * nT P + (i * nT P + j) % nT P) c)
        + ent (posE P (P.n * nT P + (i * nT P + j)) c), 0, Uf (i * nT P + j) c⟩ : Nizk.Con (ZMod P.q)),
    cols, List.flatMap_assoc]
  congr 1; funext b
  rw [List.flatMap_map]
  congr 1; funext j
  apply List.map_congr_left
  intro c hc
  have hc := List.mem_range.1 hc
  rw [(div_pair i.val (col_lt b j)).1, (div_pair i.val (col_lt b j)).2, hU i (b, j) c hc, sum_range]
  simp only [KeyLayout.val, eIx_r, eIx_u, hA _ i c hc]

theorem consV_eq (hB : ∀ (a : Fin P.n) (i : Fin P.m), ∀ c < P.N, Bf (a * P.m + i) c = L.hat c (K.B a i))
    (hV : ∀ (i : Fin P.m) (j : P.Col), ∀ c < P.N, Vf (i * nT P + (j.1 * P.m + j.2)) c = L.hat c (K.V i j))
    (ht : ∀ c < P.N, tf c = L.hat c P.tinv) :
    L.consV K = (List.range (P.m * nT P)).flatMap fun e => (List.range P.N).map fun c =>
      ⟨∑ a ∈ range P.n, Bf (a * P.m + e / nT P) c • ent (posE P (a * nT P + e % nT P) c)
        + ent (posE P (first₁ P + e) c) + (if e % nT P % P.m = e / nT P then
          tf c • ent (posE P (first₂ P + e % nT P / P.m) c) else 0), 0, Vf e c⟩ := by
  rw [flatMap_range_mul, consV]
  congr 1; funext i
  have e := flatMap_range_mul (α := Nizk.Con (ZMod P.q)) (P.e + 1) P.m
  rw [← List.map_coe_finRange_eq_range] at e
  simp only [List.flatMap_map] at e
  rw [e fun j => (List.range P.N).map fun c =>
      (⟨∑ a ∈ range P.n, Bf (a * P.m + (i * nT P + j) / nT P) c • ent (posE P (a * nT P + (i * nT P + j) % nT P) c)
        + ent (posE P (first₁ P + (i * nT P + j)) c) + (if (i * nT P + j) % nT P % P.m = (i * nT P + j) / nT P then
          tf c • ent (posE P (first₂ P + (i * nT P + j) % nT P / P.m) c) else 0), 0, Vf (i * nT P + j) c⟩ :
          Nizk.Con (ZMod P.q)),
    cols, List.flatMap_assoc]
  congr 1; funext b
  rw [List.flatMap_map]
  congr 1; funext j
  apply List.map_congr_left
  intro c hc
  have hc := List.mem_range.1 hc
  rw [(div_pair i.val (col_lt b j)).1, (div_pair i.val (col_lt b j)).2, (div_pair b.val j.2).1,
    (div_pair b.val j.2).2, hV i (b, j) c hc, sum_range, ht c hc]
  simp only [KeyLayout.val, eIx_r, eIx_v, eIx_k, hB _ i c hc, Fin.ext_iff]

theorem consBit_eq : L.consBit = (List.range (L.nr * L.k - L.bo₀)).map
    fun u => ⟨-ent (L.bo₀ + u), ent (L.bo₀ + u), 0⟩ := by
  rw [consBit, List.range'_eq_map_range, List.map_map]; rfl

/-- The weight of the `U` and `V` equations on slot `c` of element `e`. -/
def linkF (P : Params) (Af Bf xu xv : ℕ → ℕ → ZMod P.q) (tf : ℕ → ZMod P.q) (e c : ℕ) : ZMod P.q :=
  if e < P.n * nT P then
    ∑ i ∈ range P.n, Af (e / nT P * P.n + i) c * xu (i * nT P + e % nT P) c +
    ∑ i ∈ range P.m, Bf (e / nT P * P.m + i) c * xv (i * nT P + e % nT P) c
  else if e < first₁ P then xu (e - P.n * nT P) c
  else if e < first₂ P then xv (e - first₁ P) c
  else ∑ i ∈ range P.m, tf c * xv (i * nT P + (e - first₂ P) * P.m + i) c

theorem link_sum (xu xv W : ℕ → ℕ → ZMod P.q) (c : ℕ) :
    ∑ e ∈ range (ne P), linkF P Af Bf xu xv tf e c * W e c =
      ∑ e ∈ range (P.n * nT P), xu e c * (∑ a ∈ range P.n, Af (a * P.n + e / nT P) c * W (a * nT P + e % nT P) c
        + W (P.n * nT P + e) c) +
      ∑ e ∈ range (P.m * nT P), xv e c * (∑ a ∈ range P.n, Bf (a * P.m + e / nT P) c * W (a * nT P + e % nT P) c
        + W (first₁ P + e) c + if e % nT P % P.m = e / nT P then tf c * W (first₂ P + e % nT P / P.m) c else 0) := by
  have sw : ∀ (r : ℕ) (M x : ℕ → ℕ → ZMod P.q),
      ∑ e ∈ range (P.n * nT P), (∑ i ∈ range r, M (e / nT P * r + i) c * x (i * nT P + e % nT P) c) * W e c =
      ∑ e ∈ range (r * nT P), x e c * ∑ a ∈ range P.n, M (a * r + e / nT P) c * W (a * nT P + e % nT P) c := by
    intro r M x
    rw [sum_range_mul, sum_range_mul]
    calc _ = ∑ a ∈ range P.n, ∑ j ∈ range (nT P), ∑ i ∈ range r,
          x (i * nT P + j) c * (M (a * r + i) c * W (a * nT P + j) c) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun j hj => ?_
          rw [(div_pair a (mem_range.1 hj)).1, (div_pair a (mem_range.1 hj)).2, sum_mul]
          exact sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ range r, ∑ j ∈ range (nT P), ∑ a ∈ range P.n,
          x (i * nT P + j) c * (M (a * r + i) c * W (a * nT P + j) c) := by
          rw [sum_comm]
          conv_rhs => rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
          rw [(div_pair i (mem_range.1 hj)).1, (div_pair i (mem_range.1 hj)).2, mul_sum]
  have kk : ∑ b ∈ range (P.e + 1), (∑ i ∈ range P.m, tf c * xv (i * nT P + b * P.m + i) c) * W (first₂ P + b) c =
      ∑ e ∈ range (P.m * nT P), xv e c *
        if e % nT P % P.m = e / nT P then tf c * W (first₂ P + e % nT P / P.m) c else 0 := by
    rw [sum_range_mul]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    symm
    rw [sum_congr rfl fun j hj => by
      rw [(div_pair i (mem_range.1 hj)).1, (div_pair i (mem_range.1 hj)).2], sum_range_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl fun j hj => by
      rw [(div_pair b (mem_range.1 hj)).1, (div_pair b (mem_range.1 hj)).2]]
    simp only [mul_ite, mul_zero, sum_ite_eq', hi, if_true, add_assoc]
    ring
  rw [sum_range_add, sum_range_add, sum_range_add]
  rw [sum_congr rfl (s₁ := range (P.n * nT P)) fun e he => by rw [linkF, if_pos (mem_range.1 he), add_mul],
    sum_add_distrib, sw, sw]
  rw [sum_congr rfl (s₁ := range (P.n * nT P)) (f := fun e => linkF P Af Bf xu xv tf (P.n * nT P + e) c * _)
    fun e he => by
      have := mem_range.1 he
      rw [linkF, if_neg (by omega), if_pos (by simp only [first₁, nT] at *; omega), Nat.add_sub_cancel_left]]
  rw [sum_congr rfl (s₁ := range (P.m * nT P)) (f := fun e => linkF P Af Bf xu xv tf (first₁ P + e) c * _)
    fun e he => by
      have := mem_range.1 he
      rw [linkF, if_neg (by simp only [first₁, nT]; omega), if_neg (by omega),
        if_pos (by simp only [first₂, nT] at *; omega), Nat.add_sub_cancel_left]]
  rw [sum_congr rfl (s₁ := range (P.e + 1))
    (g := fun b => (∑ i ∈ range P.m, tf c * xv (i * nT P + b * P.m + i) c) * W (first₂ P + b) c)
    fun b _ => by
      rw [← add_assoc, linkF, if_neg (by simp only [nT]; omega), if_neg (by simp only [first₁]; omega),
        if_neg (by simp only [first₂, first₁]; omega), Nat.add_sub_cancel_left], kk]
  simp only [mul_add, sum_add_distrib]
  ring

end Sylvanite.Impl
