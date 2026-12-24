import Refine.SeedEngineFirm.Proof.Sweep.AddResidues
/-! # Stretches of rows of residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Read)
variable {J : Job} {t : ℕ}

/-- Whether the job reads short strings, the words of a row of n strings, of all rows from t on, and of a row of the sums. -/
def isShort (J : Job) : Bool := decide (J.«class» = 2#usize)
def wordsIn (J : Job) (n : ℕ) : ℕ := (J.«at».val % each (isShort J) + n + (each (isShort J) - 1)) / each (isShort J)
def wordsFrom (J : Job) (t : ℕ) : List ℕ := (lensFrom J t).map (wordsIn J)
def sumLen (J : Job) : ℕ := wordsIn J (len0 J)
theorem short_iff : isShort J = true ↔ J.«class».val = 2 := by simp [isShort]; scalar_tac
theorem wordsIn_long (h : J.«class».val ≠ 2) (n : ℕ) : wordsIn J n = n := by
  simp [wordsIn, each, Bool.eq_false_iff.2 (mt short_iff.1 h), Nat.mod_one]
theorem wordsIn_short (h : J.«class».val = 2) (n : ℕ) : wordsIn J n = (J.«at».val % 3 + n + 2) / 3 := by simp [wordsIn, each, short_iff.2 h]
theorem words_get {d : ℕ} (h : t + d < rows J) : (wordsFrom J t)[d]! = wordsIn J (lensFrom J t)[d]! := by
  have : d < (lensFrom J t).length := by rw [lens_length]; omega
  rw [wordsFrom, getElem!_pos _ d (by simpa using this), List.getElem_map, getElem!_pos _ d this]
theorem words_past {d : ℕ} (h : rows J ≤ t + d) : (wordsFrom J t)[d]! = 0 := getElem!_neg _ _ (by simp [wordsFrom, lens_length]; omega)
theorem Sized.words_le (h : Sized J) (t d : ℕ) : (wordsFrom J t)[d]! ≤ sumLen J := by
  by_cases c : t + d < rows J
  · rw [words_get c]; exact Nat.div_le_div_right (by have := h.le t d; omega)
  · rw [words_past (by omega)]; omega
theorem Sized.sumLen_lt (h : Sized J) : 0 < sumLen J ∧ sumLen J ≤ len0 J + 1 ∧ rows J * sumLen J ≤ 32 * sumLen J := by
  have := h.len
  refine ⟨?_, ?_, Nat.mul_le_mul_right _ h.count.2⟩ <;> unfold sumLen <;> by_cases c : J.«class».val = 2 <;> simp only [wordsIn_short, wordsIn_long, c, ne_eq,
    not_false_eq_true] <;> omega
theorem stretch_spec (W : Words64) (h : Sized J) (len t d : Usize) (hl : len.val = sumLen J) (hd : d.val + t.val < rows J) : firm.sweep.stretch J len t d
    ⦃ n next => d.val < next.val ∧ next.val + t.val ≤ rows J ∧ pre (wordsFrom J t.val) next.val = pre (wordsFrom J t.val) d.val + n.val ∧
      ∀ e, d.val ≤ e → e < next.val → pre (wordsFrom J t.val) e = pre (wordsFrom J t.val) d.val + (e - d.val) * len.val ⦄ := by
  have := umax W
  have := h.sumLen_lt
  have := h.len
  have := h.count
  have := h.place
  have : d.val * len.val ≤ 32 * len.val := Nat.mul_le_mul_right _ (by omega)
  unfold firm.sweep.stretch firm.sweep.stretch_loop
  step as ⟨first, ef⟩
  refine loop.spec_decr_nat (fun y => rows J - y.1.val) (fun y => d.val ≤ y.1.val ∧ y.1.val + t.val ≤ rows J ∧
    pre (wordsFrom J t.val) y.1.val = pre (wordsFrom J t.val) d.val + y.2.val ∧
      ∀ e, d.val ≤ e → e < y.1.val → pre (wordsFrom J t.val) e = pre (wordsFrom J t.val) d.val + (e - d.val) * len.val) _ _ _ ?_
    ⟨le_rfl, hd.le, rfl, fun _ _ _ => by dsimp only at *; omega⟩
  rintro ⟨a, n⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at *
  unfold firm.sweep.stretch_loop.body
  step as ⟨i1, e1⟩
  have er : J.lens.len.val = rows J := rfl
  split <;> rename_i c
  · have c : a.val + t.val < rows J := by scalar_tac
    have : a.val * len.val ≤ 32 * len.val := Nat.mul_le_mul_right _ (by omega)
    have : d.val * len.val ≤ a.val * len.val := Nat.mul_le_mul_right _ h1
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e5 : i4.val = (a.val - d.val) * len.val := by rw [Nat.sub_mul]; omega
    split <;> rename_i c'
    · have lt := h.le t.val a.val
      refine spec_bind (Pₘ := fun r : Usize => r.val = (wordsFrom J t.val)[a.val]!) ?_ fun r hr => ?_
      · rw [words_get (by omega), lens_get, add_comm t.val] at *
        split <;> rename_i s
        · step as ⟨i6, e6⟩
          step as ⟨i7, e7⟩
          refine spec_bind (cell_spec J.lens i7 (by unfold rows at c; omega)) fun i8 e8 => ?_
          rw [e7] at e8
          rw [← e8] at lt
          step as ⟨i9, e9⟩
          step as ⟨r, hr⟩
          rw [hr, wordsIn_short (short_iff.1 s), e9, e6, e8]; rfl
        · step as ⟨i6, e6⟩
          exact spec_mono (cell_spec J.lens i6 (by unfold rows at c; omega)) fun r hr => by rw [hr, e6, wordsIn_long (mt short_iff.2 s)]
      have := h.words_le t.val a.val
      subst c'
      step as ⟨n1, en⟩
      step as ⟨d1, ed⟩
      refine ⟨by omega, by omega, by rw [ed, pre_succ]; omega, fun e h5 h6 => ?_, by omega⟩
      by_cases f : e = a.val
      · rw [f, h3, e5]
      · exact h4 e h5 (by omega)
    · refine (spec_ok _).2 ⟨lt_of_le_of_ne h1 fun f => c' (UScalar.eq_of_val_eq ?_), h2, h3, h4⟩
      rw [← f] at h3 e5; simp at e5; omega
  · exact (spec_ok _).2 ⟨show d.val < a.val by scalar_tac, h2, h3, h4⟩
theorem in_stretch {l : List ℕ} {len d next n e j : ℕ} (hl : ∀ e : ℕ, l[e]! ≤ len) (hd : d < next) (h1 : pre l next = pre l d + n)
    (h2 : ∀ e, d ≤ e → e < next → pre l e = pre l d + (e - d) * len) (hj : j < len) :
    ((d * len ≤ e * len + j ∧ e * len + j < d * len + n) ↔ d ≤ e ∧ e < next ∧ j < l[e]!) ∧ n ≤ (next - d) * len ∧
      (d ≤ e → e < next → pre l d + (e * len + j - d * len) = pre l e + j) := by
  obtain ⟨a, rfl⟩ : ∃ a, next = d + a + 1 := ⟨next - d - 1, by omega⟩
  have e1 := h2 (d + a) (by omega) (by omega)
  have := hl (d + a)
  rw [pre_succ, e1, Nat.add_sub_cancel_left] at h1
  refine ⟨⟨fun h => ?_, fun ⟨p, q, r⟩ => ?_⟩, by rw [show d + a + 1 - d = a + 1 by omega, Nat.succ_mul]; omega, fun p q => ?_⟩
  · have p : d ≤ e := by by_contra c; have := row_le (n := len) (show e < d by omega); omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.add_mul] at h
    have q : b ≤ a := by by_contra c; have := row_le (n := len) (show a < b by omega); omega
    refine ⟨p, by omega, ?_⟩
    by_cases c : b = a
    · subst c; omega
    · have := h2 (d + b + 1) (by omega) (by omega)
      rw [pre_succ, h2 (d + b) (by omega) (by omega), show d + b + 1 - d = b + 1 by omega, Nat.succ_mul, Nat.add_sub_cancel_left] at this
      omega
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.add_mul]
    by_cases c : b = a
    · subst c; omega
    · have := row_le (n := len) (show b < a by omega); omega
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le p
    rw [h2 _ p q, Nat.add_mul, Nat.add_sub_cancel_left]; omega

/-- String k of word i of the sums of residues, the bits of a sum, and the lengths of these sums. -/
def cellOf (J : Job) (S : Sums) (k i : ℕ) : ℕ :=
  if isShort J then (S.short.val.val[k * (rows J * sumLen J) + i]!).val else (S.words.val.val[i]!).val
def cellBits (J : Job) : ℕ := if isShort J then 32 else 64
def CellsFit (J : Job) (S : Sums) : Prop := S.len.val = sumLen J ∧
  if isShort J then S.short.val.val.length = 3 * (rows J * sumLen J) else S.words.val.val.length = rows J * sumLen J
/-- S' differs from S in the sums of residues alone. -/
def Beside (J : Job) (S S' : Sums) : Prop := S'.by_weight = S.by_weight ∧ S'.big = S.big ∧ CellsFit J S' ∧
  if isShort J then S'.words = S.words else S'.short = S.short
theorem rows_spec (W : Words64) (h : Sized J) (S : Sums) (hS : CellsFit J S) (x : Slice U32) (t : Usize) (ht : t.val < rows J)
    (hx : (wordsFrom J t.val).sum ≤ x.val.length) (w : U32) (hw : isShort J = true → w.val < 2 ^ 10) : firm.sweep.add_rows J S x t w ⦃ S' =>
      Beside J S S' ∧ S'.plain = S.plain ∧ ∀ k < each (isShort J), ∀ e < rows J, ∀ j < sumLen J, cellOf J S' k (e * sumLen J + j) =
        if j < (wordsFrom J t.val)[e]! then (cellOf J S k (e * sumLen J + j) + w.val * field (isShort J) (x.val[pre (wordsFrom J t.val) e + j]!).val k) %
          2 ^ cellBits J else cellOf J S k (e * sumLen J + j) ⦄ := by
  have := umax W
  have := h.sumLen_lt
  have := h.len
  have := h.count
  have := x.property
  unfold firm.sweep.add_rows firm.sweep.add_rows_loop
  refine loop.spec_decr_nat (fun y => rows J - y.2.2.val) (fun y => y.2.2.val + t.val ≤ rows J ∧ y.2.1.val = pre (wordsFrom J t.val) y.2.2.val ∧
    Beside J S y.1 ∧ y.1.plain = S.plain ∧ ∀ k < each (isShort J), ∀ e < rows J, ∀ j < sumLen J, cellOf J y.1 k (e * sumLen J + j) =
      if e < y.2.2.val ∧ j < (wordsFrom J t.val)[e]! then (cellOf J S k (e * sumLen J + j) +
        w.val * field (isShort J) (x.val[pre (wordsFrom J t.val) e + j]!).val k) % 2 ^ cellBits J else cellOf J S k (e * sumLen J + j)) _ _ _ ?_
    ⟨by simp; omega, rfl, ⟨rfl, rfl, hS, by simp⟩, rfl, by simp⟩
  rintro ⟨y, a, d⟩ ⟨h1, h2, ⟨b1, b2, ⟨b3, b4⟩, b5⟩, h4, h5⟩
  dsimp only at *
  unfold firm.sweep.add_rows_loop.body
  step as ⟨i, ei⟩
  have er : J.lens.len.val = rows J := rfl
  split <;> rename_i c
  · have c : d.val + t.val < rows J := by scalar_tac
    have : d.val * y.len.val ≤ 32 * y.len.val := Nat.mul_le_mul_right _ (by omega)
    step as ⟨first, ef⟩
    refine spec_bind (stretch_spec W h y.len t d b3 c) fun ⟨n, next⟩ ⟨s1, s2, s3, s4⟩ => ?_
    rw [b3] at s4 ef
    have key (e j) (hj : j < sumLen J) := in_stretch (e := e) (h.words_le t.val) s1 s3 s4 hj
    have le : first.val + n.val ≤ rows J * sumLen J := by
      have := (key 0 0 (by omega)).2.1
      have := Nat.mul_le_mul_right (sumLen J) (show d.val + (next.val - d.val) ≤ rows J by omega)
      rw [Nat.add_mul] at this; omega
    have := pre_le (wordsFrom J t.val) next.val
    refine spec_bind (Pₘ := fun z : zeroize.Zeroizing (alloc.vec.Vec U64) × zeroize.Zeroizing (alloc.vec.Vec U32) =>
      Beside J y { y with words := z.1, short := z.2 } ∧ ∀ k < each (isShort J), ∀ i < rows J * sumLen J, cellOf J { y with words := z.1, short := z.2 } k i =
        if first.val ≤ i ∧ i < first.val + n.val then (cellOf J y k i + w.val * field (isShort J) (x.val[a.val + (i - first.val)]!).val k) % 2 ^ cellBits J
        else cellOf J y k i) ?_ ?_
    · split <;> rename_i s
      · have s : isShort J = true := by simpa [isShort] using s
        simp only [z_lend, bind_tc_ok, uncurry_apply_pair, Beside, CellsFit, cellOf, cellBits, s, if_true, each] at *
        refine spec_bind (Polys.lend_vec _) fun ⟨u, back⟩ ⟨gu, gb⟩ => ?_
        step as ⟨i2, e2⟩
        refine spec_bind (range_slice x a i2 (by omega) (by omega)) fun v ⟨gv, lv⟩ => spec_bind (short_spec u (gu ▸ b4) first v (by omega) w (hw trivial))
          fun u' ⟨l', g'⟩ => (spec_ok _).2 ⟨b3, by simp [gb, l', gu, b4], rfl, fun k hk i hi => ?_⟩
        rw [gb, g' k hk i hi, gu, lv, show i2.val - a.val = n.val by omega]
        split
        · rw [gv, get_part _ _ (by omega)]
        · rfl
      · have s : isShort J = false := by simpa [isShort] using s
        simp only [z_lend, bind_tc_ok, uncurry_apply_pair, Beside, CellsFit, cellOf, cellBits, s, Bool.false_eq_true, if_false, each] at *
        refine part_mut y.words.val first n (by omega) fun u p1 p0 lu gu hb => ?_
        step as ⟨i2, e2⟩
        refine spec_bind (range_slice x a i2 (by omega) (by omega)) fun v ⟨gv, lv⟩ => spec_bind (long_spec u v w (by omega)) fun u' ⟨l', g'⟩ => ?_
        obtain ⟨l3, g3⟩ := hb u' (l'.trans lu)
        refine (spec_ok _).2 ⟨b3, l3.trans b4, rfl, fun k hk i hi => ?_⟩
        rw [g3, show k = 0 by omega]
        split
        · rw [g' _ (by omega), gu _ (by omega), gv, get_part _ _ (by omega), show first.val + (i - first.val) = i by omega]
        · rfl
    rintro ⟨z, z1⟩ ⟨⟨c1, c2, c3, c4⟩, g⟩
    step as ⟨a', ea⟩
    refine ⟨s2, by omega, ⟨b1, b2, c3, by cases s : isShort J <;> simp only [s, Bool.false_eq_true, if_false, if_true] at c4 b5 ⊢ <;> exact c4.trans b5⟩, h4, fun k hk e he j hj => ?_, by omega⟩
    obtain ⟨k1, -, k2⟩ := key e j hj
    rw [g k hk _ (by have := row_le (n := sumLen J) he; omega), h5 k hk e he j hj, ef]
    by_cases f : d.val ≤ e ∧ e < next.val ∧ j < (wordsFrom J t.val)[e]!
    · rw [if_pos (k1.2 f), if_neg (by omega), if_pos f.2, h2, k2 f.1 f.2.1]
    · rw [if_neg (mt k1.1 f)]; exact if_congr (by omega) rfl rfl
  · have c : rows J ≤ d.val + t.val := by scalar_tac
    refine (spec_ok _).2 ⟨⟨b1, b2, ⟨b3, b4⟩, b5⟩, h4, fun k hk e he j hj => (h5 k hk e he j hj).trans (if_congr ⟨(·.2), fun f => ⟨?_, f⟩⟩ rfl rfl)⟩
    by_contra f'
    rw [words_past (by omega)] at f; omega
theorem residues_spec (W : Words64) (h : Sized J) (S : Sums) (hS : CellsFit J S) (hp : S.plain.val.val.length = J.own.toNat * (each (isShort J) * sumLen J))
    (r : Read) (t : Usize) (ht : t.val < rows J) (hx : (wordsFrom J t.val).sum ≤ r.x.val.val.length) (hr : r.count.val = (wordsFrom J t.val).sum)
    (w : U32) (hw : isShort J = true → w.val < 2 ^ 10) : firm.sweep.add_residues J S r t w ⦃ S' => Beside J S S' ∧
      S'.plain.val.val.length = S.plain.val.val.length ∧ (∀ k < each (isShort J), ∀ e < rows J, ∀ j < sumLen J, cellOf J S' k (e * sumLen J + j) =
        if j < (wordsFrom J t.val)[e]! then (cellOf J S k (e * sumLen J + j) + w.val * field (isShort J) (r.x.val.val[pre (wordsFrom J t.val) e + j]!).val k) %
          2 ^ cellBits J else cellOf J S k (e * sumLen J + j)) ∧ (J.own = true → ∀ j < sumLen J, ∀ k < each (isShort J),
        (S'.plain.val.val[each (isShort J) * j + k]!).val =
          ((S.plain.val.val[each (isShort J) * j + k]!).val + field (isShort J) (r.x.val.val[j]!).val k) % 2 ^ 64) ⦄ := by
  unfold firm.sweep.add_residues
  simp only [z_read, z_lend, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (rows_spec W h S hS r.x.val.deref t ht (by simpa using hx) w hw) fun S1 ⟨h1, h2, h3⟩ => spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨gs, gb⟩ => ?_
  rw [uncurry_apply_pair]
  rw [deref_val] at h3
  split <;> rename_i o
  · have r1 := h.single.resolve_right (by simp [o])
    have : (wordsFrom J t.val).sum = sumLen J := by
      rw [← pre_all (d := 1) (by simp [wordsFrom, lens_length]; omega), pre_succ, pre_zero, zero_add, words_get (by omega), show t.val = 0 by omega,
        (single_units r1).2, sumLen]
    simp only [o, Bool.toNat_true, one_mul] at hp
    refine spec_bind (owns_spec s r.x.val.deref r.count (isShort J) (by rw [gs, h2, hp, hr, this]) (by simpa [hr] using hx)) fun s3 ⟨l, g⟩ =>
      (spec_ok _).2 ⟨h1, by simp [gb, l, gs, h2], h3, fun _ j hj k hk => ?_⟩
    dsimp only
    rw [gb, g j (by omega) k hk, gs, h2, deref_val]
  · exact spec_bind (owns_spec s _ 0#usize (isShort J) (by simp) (by simp)) fun s3 ⟨l, g⟩ =>
      (spec_ok _).2 ⟨h1, by simp [gb, l, gs, h2], h3, fun c => absurd c o⟩

end Refine.SeedEngineFirm.Proof.Pass
