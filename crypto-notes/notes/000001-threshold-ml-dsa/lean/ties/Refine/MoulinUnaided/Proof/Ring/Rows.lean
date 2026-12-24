import Refine.MoulinUnaided.Proof.Ring.Evals
import Refine.MoulinUnaided.Proof.Ring.Modulus
/-! # src/ring/residues.rs: rows, and loops over rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open ring.residues ring.prime

/-- r holds, for prime number first m + g, the row f g. Callers fill rows one by one. -/
structure RowsAre (r : ring.residues.Residues) (m : Modulus) (n : ℕ) (f : ℕ → ℕ → ℤ) : Prop where
  modulus : r.modulus = m
  len : r.len.val = n
  rows : r.rows.val.length = count m * n
  holds : ∀ g < count m, ∀ i < n, ((r.rows.val[n * g + i]!).val : ℤ) = f g i
theorem residues_iff {r m n x} : Residues r m n x ↔ RowsAre r m n fun g i => x i % prime (first m + g) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
theorem value_dvd {m : Modulus} {g : ℕ} (hg : g < count m) : (prime (first m + g) : ℤ) ∣ value m := by
  exact_mod_cast dvd_prod_of_mem (fun g => prime (first m + g)) (mem_range.2 hg)
theorem Residues.congr {r m n x y} (h : Residues r m n x) (e : ∀ i < n, x i ≡ y i [ZMOD value m]) : Residues r m n y :=
  ⟨h.1, h.2, h.3, fun g hg i hi => (h.4 g hg i hi).trans ((e i hi).of_dvd (value_dvd hg))⟩
theorem RowsAre.residues {r m n f x} (h : RowsAre r m n f) (e : ∀ g < count m, ∀ i < n, f g i = x i % prime (first m + g)) :
    Residues r m n x := ⟨h.1, h.2, h.3, fun g hg i hi => (h.4 g hg i hi).trans (e g hg i hi)⟩
/-- Rows of residues hold some integers. -/
theorem RowsAre.exists {r m n f} (h : RowsAre r m n f) (lt : ∀ g < count m, ∀ i < n, f g i < prime (first m + g)) :
    ∃ x, Residues r m n x := by
  have le := end_le m
  let c i := Nat.chineseRemainderOfFinset (fun g => (r.rows.val[n * g + i]!).val) (fun g => prime (first m + g)) (range (count m))
    (fun g _ => by have := @prime_range (first m + g); omega) fun a ha b hb ne => by
      have := mem_range.1 (mem_coe.1 ha); have := mem_range.1 (mem_coe.1 hb)
      exact prime_coprime (by omega) (by omega) (by omega)
  refine ⟨fun i => ((c i).1 : ℕ), h.1, h.2, h.3, fun g hg i hi => ?_⟩
  have := lt g hg i hi; rw [← h.4 g hg i hi] at this
  rw [← Int.natCast_mod, (c i).2 g (mem_range.2 hg), Nat.mod_eq_of_lt (by exact_mod_cast this)]
/-- The words l are the n numbers x. -/
def Words (l : List U64) (n : ℕ) (x : ℕ → ℤ) : Prop := l.length = n ∧ ∀ i < n, ((l[i]!).val : ℤ) = x i
theorem prime_pos (g : ℕ) : (0 : ℤ) < prime g := by have := @prime_range g; exact_mod_cast (by omega)
theorem word_lt {w : U64} {x : ℤ} {g : ℕ} (h : (w.val : ℤ) = x % prime g) : w.val < prime g := by
  exact_mod_cast h ▸ Int.emod_lt_of_pos x (prime_pos g)

variable [X : Ext] {r : ring.residues.Residues} {m : Modulus} {n : ℕ}
theorem row_ends {β : Type} {f} (h : RowsAre r m n f) (g : Usize) (hg : first m ≤ g.val ∧ g.val < first m + count m)
    {k : Usize → Usize → Result β} {post : β → Prop}
    (hk : ∀ a b : Usize, a.val = n * (g.val - first m) → b.val = a.val + n → b.val ≤ r.rows.val.length → k a b ⦃ post ⦄) :
    (do let i ← Modulus.first r.modulus; let t ← g - i; let a ← r.len * t; let j ← t + 1#usize; let b ← r.len * j; k a b) ⦃ post ⦄ := by
  have big := usize_big; have le := end_le m; have top : r.rows.val.length ≤ Usize.max := r.rows.property
  have fit : n * (g.val - first m) + n ≤ r.rows.val.length := by
    rw [h.rows, ← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right n (by omega)
  refine spec_bind (first_spec _) fun i hi => ?_
  rw [h.modulus] at hi
  refine spec_bind (Usize.sub_spec (by omega)) fun t ht => ?_
  have ht : t.val = g.val - first m := by omega
  refine spec_bind (Usize.mul_spec (by rw [h.len, ht]; omega)) fun a ha => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun j hj => ?_
  have hj : j.val = g.val - first m + 1 := by simpa [ht] using hj
  rw [h.len, ht] at ha
  refine spec_bind (Usize.mul_spec (by rw [h.len, hj, Nat.mul_succ]; omega)) fun b hb => ?_
  rw [h.len, hj, Nat.mul_succ] at hb
  exact hk a b ha (by omega) (by omega)
theorem row_spec {f} (h : RowsAre r m n f) (g : Usize) (hg : first m ≤ g.val ∧ g.val < first m + count m) :
    Residues.row r g ⦃ l => Words l.val n (f (g - first m)) ⦄ := by
  unfold Residues.row
  simp only [secret_deref, bind_tc_ok]
  refine row_ends h g hg fun a b ha hb top => spec_mono (At.part r.rows.slice (by omega) top) fun l hl =>
    ⟨by omega, fun i hi => ?_⟩
  rw [hl.2.1 i (by omega), ha]; exact h.holds _ (by omega) i hi
theorem row_mut_spec {f} (h : RowsAre r m n f) (g : Usize) (hg : first m ≤ g.val ∧ g.val < first m + count m) :
    Residues.row_mut r g ⦃ p => Words p.1.val n (f (g - first m)) ∧
      ∀ (l : Slice U64) z, Words l.val n z → RowsAre (p.2 l) m n (Function.update f (g - first m) z) ⦄ := by
  unfold Residues.row_mut
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  refine row_ends h g hg fun a b ha hb top => ?_
  refine spec_bind (alloc.vec.Vec.index_mut_Range_spec r.rows ⟨a, b⟩ (by scalar_tac) top) ?_
  rintro ⟨s, back⟩ ⟨c1, c2, c3⟩
  dsimp only at c1 c2 c3
  refine spec.ret ⟨⟨by scalar_tac, fun i hi => ?_⟩, fun l z hl => ⟨h.modulus, h.len, ?_, fun j hj i hi => ?_⟩⟩
  · rw [← h.holds _ (by omega) i hi, ← ha]; dsimp only
    rw [c1, getElem!_pos (List.slice _ _ _) i (by simp [List.slice]; omega), getElem!_pos r.rows.val _ (by omega)]
    simp [List.slice]
  · dsimp only; rw [c3, At.vec_setSlice]; simpa using h.rows
  · dsimp only; rw [c3, At.vec_setSlice, ha]
    rcases Nat.lt_trichotomy j (g.val - first m) with c | rfl | c
    · have : n * (j + 1) ≤ n * (g.val - first m) := Nat.mul_le_mul_left n c
      rw [Nat.mul_succ] at this
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), Function.update_of_ne c.ne]; exact h.holds j hj i hi
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hl.1]; omega, by omega⟩, Nat.add_sub_cancel_left,
        Function.update_self]
      exact hl.2 i hi
    · have : n * (g.val - first m + 1) ≤ n * j := Nat.mul_le_mul_left n c
      rw [Nat.mul_succ] at this
      rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [hl.1]; omega), Function.update_of_ne c.ne']; exact h.holds j hj i hi

/-- A loop over the primes of m that writes row g with values that meet P g. -/
theorem rows_loop (P : ℕ → (ℕ → ℤ) → Prop) (body : Span × _ → Result (ControlFlow (Span × _) _)) {f} (h : RowsAre r m n f)
    {a b : Usize} (ha : a.val = first m) (hb : b.val = first m + count m)
    (hs : ∀ (g : Usize) it it' s F, first m ≤ g.val ∧ g.val < first m + count m → nextOf it = ok (some g, it') → RowsAre s m n F →
      F (g - first m) = f (g - first m) → body (it, s) ⦃ t => ∃ s' z, t = .cont (it', s') ∧
        RowsAre s' m n (Function.update F (g - first m) z) ∧ P (g - first m) z ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨a, b⟩, r) ⦃ s => ∃ F, RowsAre s m n F ∧ ∀ g < count m, P g (F g) ⦄ := by
  refine index_loop body (fun k s => first m ≤ k ∧ ∃ F, RowsAre s m n F ∧ (∀ g < k - first m, P g (F g)) ∧
    ∀ g, k - first m ≤ g → F g = f g) _ a b r (by omega) ⟨ha.ge, f, h, by simp [ha], fun _ _ => rfl⟩ ?_ ?_
  · rintro g it it' s hg e ⟨ge, F, h1, h2, h3⟩
    refine spec_mono (hs g it it' s F ⟨ge, by omega⟩ e h1 (h3 _ le_rfl)) ?_
    rintro _ ⟨s', z, rfl, k1, k2⟩
    refine ⟨s', rfl, by omega, _, k1, fun j hj => ?_, fun j hj => by rw [Function.update_of_ne (by omega), h3 j (by omega)]⟩
    by_cases c : j = g.val - first m
    · rwa [c, Function.update_self]
    · rw [Function.update_of_ne c]; exact h2 j (by omega)
  · rintro it it' s e ⟨-, F, h1, h2, -⟩
    rw [hd it it' s e]
    exact spec.ret ⟨s, rfl, F, h1, fun g hg => h2 g (by omega)⟩
/-- A loop that writes place i of a row at turn i. -/
theorem map_loop (z : ℕ → ℤ) (body : Span × Slice U64 → Result (ControlFlow (Span × Slice U64) (Slice U64))) {row : Slice U64} {u}
    (h : Words row.val n u) {b : Usize} (hb : b.val = n)
    (hs : ∀ (i : Usize) it it' (s : Slice U64), i.val < n → nextOf it = ok (some i, it') → s.val.length = n →
      ((s.val[i.val]!).val : ℤ) = u i → body (it, s) ⦃ t => ∃ s' w, t = .cont (it', s') ∧ s'.val = s.val.set i w ∧
        (w.val : ℤ) = z i ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, b⟩, row) ⦃ s => Words s.val n z ⦄ := by
  refine index_loop body (fun k s => Words s.val n fun i => if i < k then z i else u i) _ _ b row (by simp)
    (by simpa using h) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' s (by omega) e h1 (by simpa using h2 i (by omega))) ?_
    rintro _ ⟨s', w, rfl, k1, k2⟩
    refine ⟨s', rfl, by simp [k1, h1], fun j hj => ?_⟩
    rw [k1, At.get_set]
    split
    · rename_i c; rw [← c.1]; simpa using k2
    · rw [h2 j hj]; have : j ≠ i.val := by omega
      by_cases j < i.val <;> simp [*] <;> omega
  · rintro it it' s e ⟨h1, h2⟩
    rw [hd it it' s e]
    exact spec.ret ⟨s, rfl, h1, fun i hi => by simpa [hb, hi] using h2 i hi⟩
end Refine.MoulinUnaided.Ring
