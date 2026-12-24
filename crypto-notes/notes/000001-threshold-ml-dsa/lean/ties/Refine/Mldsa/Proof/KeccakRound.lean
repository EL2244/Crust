import Refine.Mldsa.Abs
import Rust.Std.Spec
import Fips204.Proof.Keccak
/-! # The permutation Keccak-p

A round computes the column parities c and the sums d of theta, then each row of a second state: theta, rho and pi
into b, then chi. The rounds go in pairs, after one single round if their number is odd. -/
namespace Refine.Mldsa.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

theorem lane_ext {A B : State} (h : ∀ l < 25, lane A l = lane B l) : A = B :=
  Vector.ext fun l hl => by simpa [lane, hl] using h l hl
theorem lane_set (A : State) (i l : ℕ) (v : Lane) :
    lane (A.setIfInBounds i v) l = if i = l ∧ l < 25 then v else lane A l := by
  unfold lane
  rw [Vector.getElem?_setIfInBounds]
  by_cases h : i = l
  · subst h; by_cases h' : i < 25 <;> simp [h']
  · simp [h]
theorem lane_cells (f : ℕ → ℕ → Lane) (l : ℕ) (h : l < 25) : lane (cells f) l = f (l % 5) (l / 5) := by simp [lane, cells, h]
theorem lane_st (s : Array U64 25#usize) (l : ℕ) (h : l < 25) : lane (st s) l = (s.val[l]!).bv := by simp [lane, st, h]
theorem lane_st' (s : Array U64 25#usize) (l : ℕ) (h : l < s.val.length) : (s.val[l]).bv = lane (st s) l := by
  rw [lane_st s l (by simpa using h), getElem!_pos s.val l h]
theorem st_set (s : Array U64 25#usize) (i : Usize) (v : U64) : st (s.set i v) = (st s).setIfInBounds i.val v.bv := by
  refine lane_ext fun l hl => ?_
  have hs : s.val.length = 25 := by simp
  rw [lane_set, lane_st _ _ hl, lane_st _ _ hl, Array.set_val_eq]
  by_cases h : i.val = l
  · subst h; rw [if_pos ⟨rfl, hl⟩, getElem!_pos _ _ (by simpa using hl)]; simp
  · rw [if_neg (fun x => h x.1)]; simp [List.getElem!_eq_getElem?_getD, h]

/-- The five lanes of the code's array c. -/
def lanes5 (c : Array U64 5#usize) (x : ℕ) : Lane := UScalar.bv (c.val[x]!)
theorem lanes5_set (c : Array U64 5#usize) (i : Usize) (v : U64) (x : ℕ) (hx : x < 5) :
    lanes5 (c.set i v) x = if x = i.val then UScalar.bv v else lanes5 c x := by
  have hs : c.val.length = 5 := by simp
  unfold lanes5
  rw [Array.set_val_eq]
  by_cases h : x = i.val
  · subst h; rw [if_pos rfl, getElem!_pos _ _ (by simpa using hx)]; simp
  · rw [if_neg h]; simp [List.getElem!_eq_getElem?_getD, Ne.symm h]
theorem lanes5_index (c : Array U64 5#usize) (i : ℕ) (hi : i < c.val.length) : UScalar.bv (c.val[i]) = lanes5 c i := by
  rw [lanes5, getElem!_pos c.val i hi]
theorem lane_st_index (a : Array U64 25#usize) (i : ℕ) (hi : i < a.val.length) : UScalar.bv (a.val[i]) = lane (st a) i :=
  lane_st' a i hi
theorem lane_st_set (s : Array U64 25#usize) (i : Usize) (v : U64) (l : ℕ) (hl : l < 25) :
    lane (st (s.set i v)) l = if l = i.val then UScalar.bv v else lane (st s) l := by
  rw [st_set, lane_set]
  by_cases h : l = i.val
  · rw [if_pos ⟨h.symm, hl⟩, if_pos h]
  · rw [if_neg (fun x => h x.1.symm), if_neg h]
theorem cell_lt (A : State) (x y : ℕ) (hx : x < 5) (hy : y < 5) : cell A x y = lane A (x + 5 * y) := by
  simp [cell, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem parity_mod (A : State) (x : ℕ) : parity A x = parity A (x % 5) := by simp [parity, cell]
theorem parity_lt (A : State) (x : ℕ) (hx : x < 5) :
    parity A x = lane A x ^^^ lane A (x + 5) ^^^ lane A (x + 10) ^^^ lane A (x + 15) ^^^ lane A (x + 20) := by
  simp only [parity, cell_lt A x 0 hx (by omega), cell_lt A x 1 hx (by omega), cell_lt A x 2 hx (by omega),
    cell_lt A x 3 hx (by omega), cell_lt A x 4 hx (by omega), Nat.mul_zero, Nat.add_zero]
theorem cell_cells (f : ℕ → ℕ → Lane) (x y : ℕ) (hx : x < 5) (hy : y < 5) : cell (cells f) x y = f x y := by
  rw [cell_lt _ _ _ hx hy, lane_cells _ _ (by omega), show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]

/-- The code's d for the column x. -/
def dcol (A : State) (x : ℕ) : Lane := parity A ((x + 4) % 5) ^^^ (parity A ((x + 1) % 5)).rotateLeft 1
theorem cell_mod (A : State) (x y : ℕ) : cell A x y = cell A (x % 5) (y % 5) := by simp [cell]
/-- theta, rho and pi at the column x of the row y, where pi brings the lane of the column f and the row x. -/
theorem prt_at (A : State) (x y f : ℕ) (hx : x < 5) (hy : y < 5) (hf : f = (x + 3 * y) % 5) :
    lane (pi (rho (theta A))) (x + 5 * y) = (lane A (f + 5 * x) ^^^ dcol A f).rotateLeft (offset f x) := by
  have h : f < 5 := by omega
  rw [pi, lane_cells _ _ (by omega), show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega, cell_mod, ← hf,
    Nat.mod_eq_of_lt hx, rho, cell_cells _ _ _ h hx, theta, cell_cells _ _ _ h hx, cell_lt _ _ _ h hx, dcol,
    parity_mod A (f + 4), parity_mod A (f + 1)]
theorem chi_at (B : State) (x y : ℕ) (hx : x < 5) (hy : y < 5) :
    lane (chi B) (x + 5 * y) = lane B (x + 5 * y) ^^^ (~~~lane B ((x + 1) % 5 + 5 * y) &&& lane B ((x + 2) % 5 + 5 * y)) := by
  rw [chi, lane_cells _ _ (by omega), show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega,
    cell_lt _ _ _ hx hy]
  simp [cell, Nat.mod_eq_of_lt hy]

theorem loop0_spec (a : Array U64 25#usize) (it : core.ops.range.Range Usize) (c : Array U64 5#usize)
    (h1 : it.«end».val = 5) (h2 : it.start.val ≤ 5) (h3 : ∀ x < it.start.val, lanes5 c x = parity (st a) x) :
    keccak.keccak_round_loop0 it a c ⦃ c' => ∀ x < 5, lanes5 c' x = parity (st a) x ⦄ := by
  unfold keccak.keccak_round_loop0
  apply loop.spec_decr_nat (fun q => q.1.«end».val - q.1.start.val)
    (fun q => q.1.«end».val = 5 ∧ q.1.start.val ≤ 5 ∧ ∀ x < q.1.start.val, lanes5 q.2 x = parity (st a) x)
  · rintro ⟨it', c1⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold keccak.keccak_round_loop0.body
    by_cases hlt : it'.start.val < it'.«end».val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨o, iter1, ho, hs1, he1⟩
      subst ho
      simp only
      step*
      refine ⟨by rw [he1]; exact h1, by omega, fun x hx => ?_, by rw [he1]; omega⟩
      rw [a1_post, lanes5_set _ _ _ _ (by omega)]
      split_ifs with hxx
      · subst hxx
        rw [i12_post1, i9_post1, i6_post1, i3_post1, i_post, i2_post, i5_post, i8_post, i11_post,
          lane_st_index a _ (by simp; omega), lane_st_index a i1.val (by simp; omega),
          lane_st_index a i4.val (by simp; omega), lane_st_index a i7.val (by simp; omega),
          lane_st_index a i10.val (by simp; omega), i1_post, i4_post, i7_post, i10_post, parity_lt _ _ (by omega)]
      · exact h3 x (by omega)
    · step*
  · exact ⟨h1, h2, h3⟩

theorem rho_get (i : ℕ) (hi : i < 25) (p : i < keccak.RHO.val.length) :
    ((keccak.RHO.val)[i]'p).val = offset (i % 5) (i / 5) % 64 := by
  have h : ∀ i < 25, (keccak.RHO.val.getD i 0#u32).val = offset (i % 5) (i / 5) % 64 := by
    unfold keccak.RHO; decide +kernel
  rw [← h i hi, List.getD_eq_getElem _ _ p]
theorem rotl_bv (x : U64) (n : U32) : UScalar.bv (core.num.U64.rotate_left x n) = (UScalar.bv x).rotateLeft n.val := rfl
theorem rotateLeft_mod (x : Lane) (n : ℕ) : x.rotateLeft (n % 64) = x.rotateLeft n := by
  simp [BitVec.rotateLeft]

theorem loop1_spec (A : State) (c d : Array U64 5#usize) (hc : ∀ k < 5, lanes5 c k = parity A k) :
    keccak.keccak_round_loop1 { start := 0#usize, «end» := 5#usize } c d ⦃ r => ∀ x < 5, lanes5 r x = dcol A x ⦄ := by
  unfold keccak.keccak_round_loop1
  refine spec_mono (fill_loop _ (fun j (v : U64) => UScalar.bv v = dcol A j) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro x it it' d1 _ hx e _ _
    simp only [keccak.keccak_round_loop1.body, e, bind_tc_ok]
    have hx' : x.val < 5 := by simpa using hx
    step*
    refine ⟨i7, ?_, by rw [a_post]⟩
    rw [i7_post1, i6_post, rotl_bv, i2_post, i5_post, lanes5_index c i1.val (by simp; omega),
      lanes5_index c i4.val (by simp; omega), hc _ (by omega), hc _ (by omega),
      show i1.val = (x.val + 4) % 5 by omega, show i4.val = (x.val + 1) % 5 by omega, dcol]
    rfl
  · intro it it' x e
    simp [keccak.keccak_round_loop1.body, e]
  · exact fun r h x hx => h.1 x (Nat.zero_le _) (by simpa using hx)

theorem row0_spec (a : Array U64 25#usize) (d b : Array U64 5#usize) (y : Usize) (hy : y.val < 5)
    (hd : ∀ k < 5, lanes5 d k = dcol (st a) k) :
    keccak.keccak_row_loop0 { start := 0#usize, «end» := 5#usize } a d y b ⦃ r =>
      ∀ x < 5, lanes5 r x = lane (pi (rho (theta (st a)))) (x + 5 * y.val) ⦄ := by
  unfold keccak.keccak_row_loop0
  refine spec_mono (fill_loop _ (fun j (v : U64) => UScalar.bv v = lane (pi (rho (theta (st a)))) (j + 5 * y.val)) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro x it it' b1 _ hx e _ _
    simp only [keccak.keccak_row_loop0.body, e, bind_tc_ok]
    have hx' : x.val < 5 := by simpa using hx
    step*
    refine ⟨i10, ?_, by rw [a1_post]⟩
    rw [prt_at _ _ _ «from».val hx' hy (by omega), i10_post, rotl_bv, i6_post1, i4_post, i5_post,
      lane_st_index a i3.val (by simp; omega), lanes5_index d «from».val (by simp; omega), hd _ (by omega), i9_post,
      rho_get i8.val (by omega), show i3.val = «from».val + 5 * x.val by omega, show i8.val % 5 = «from».val by omega,
      show i8.val / 5 = x.val by omega, rotateLeft_mod]
  · intro it it' x e
    simp [keccak.keccak_row_loop0.body, e]
  · exact fun r h x hx => h.1 x (Nat.zero_le _) (by simpa using hx)

theorem row1_spec (B : State) (out : Array U64 25#usize) (b : Array U64 5#usize) (y : Usize) (hy : y.val < 5)
    (hb : ∀ x < 5, lanes5 b x = lane B (x + 5 * y.val)) (h : ∀ m < 5 * y.val, lane (st out) m = lane (chi B) m) :
    keccak.keccak_row_loop1 { start := 0#usize, «end» := 5#usize } y out b ⦃ r =>
      ∀ m < 5 * y.val + 5, lane (st r) m = lane (chi B) m ⦄ := by
  unfold keccak.keccak_row_loop1
  refine index_loop _ (fun k s => ∀ m < 5 * y.val + k, lane (st s) m = lane (chi B) m) _ _ _ _ (by simp) h ?_ ?_
  · intro x it it' s hx e hs
    simp only [keccak.keccak_row_loop1.body, e, bind_tc_ok]
    have hx' : x.val < 5 := by simpa using hx
    step*
    refine ⟨a, rfl, fun m hm => ?_⟩
    rw [a_post, lane_st_set _ _ _ _ (by omega)]
    split_ifs with hmm
    · rw [hmm, show i10.val = x.val + 5 * y.val by omega, chi_at _ _ _ hx' hy, i11_post1, i8_post1, i4_post,
        show UScalar.bv (~~~i3) = ~~~ UScalar.bv i3 by simp, i_post, i3_post, i7_post,
        lanes5_index b x.val (by simp; omega), lanes5_index b i2.val (by simp; omega), lanes5_index b i6.val (by simp; omega),
        hb _ hx', hb _ (by omega), hb _ (by omega), show i2.val = (x.val + 1) % 5 by omega,
        show i6.val = (x.val + 2) % 5 by omega]
    · exact hs m (by omega)
  · intro it it' s e hs
    simp only [keccak.keccak_row_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs⟩

/-- A call writes the row y, and keeps the rows before it. -/
theorem row_spec (a out : Array U64 25#usize) (d : Array U64 5#usize) (y : Usize) (hy : y.val < 5)
    (hd : ∀ k < 5, lanes5 d k = dcol (st a) k)
    (h : ∀ m < 5 * y.val, lane (st out) m = lane (chi (pi (rho (theta (st a))))) m) :
    keccak.keccak_row a d y out ⦃ r => ∀ m < 5 * y.val + 5, lane (st r) m = lane (chi (pi (rho (theta (st a))))) m ⦄ := by
  unfold keccak.keccak_row
  step with row0_spec a d (Std.Array.repeat 5#usize 0#u64) y hy hd as ⟨b, hb⟩
  exact row1_spec _ out b y hy hb h

theorem round_spec (a out : Array U64 25#usize) (c : U64) :
    keccak.keccak_round a c out ⦃ a' => st a' = Keccak.round (st a) c.bv ⦄ := by
  unfold keccak.keccak_round
  step with loop0_spec a { start := 0#usize, «end» := 5#usize } (Std.Array.repeat 5#usize 0#u64) (by simp) (by simp)
    (fun x hx => by simp at hx) as ⟨c1, hc1⟩
  step with loop1_spec (st a) c1 (Std.Array.repeat 5#usize 0#u64) hc1 as ⟨d, hd⟩
  refine spec_bind (row_spec a out d 0#usize (by simp) hd (by simp)) fun r0 h0 => ?_
  refine spec_bind (row_spec a r0 d 1#usize (by simp) hd h0) fun r1 h1 => ?_
  refine spec_bind (row_spec a r1 d 2#usize (by simp) hd h1) fun r2 h2 => ?_
  refine spec_bind (row_spec a r2 d 3#usize (by simp) hd h2) fun r3 h3 => ?_
  refine spec_bind (row_spec a r3 d 4#usize (by simp) hd h3) fun r4 h4 => ?_
  step*
  have ha : st r4 = chi (pi (rho (theta (st a)))) := lane_ext h4
  have h0 : U64.bv i = (st r4)[0] := by
    rw [i_post]; exact (lane_st_index r4 0 (by simp)).trans (by simp [lane])
  rw [a'_post, st_set, Keccak.round, ← ha, iota, ← h0, show U64.bv i1 = U64.bv i ^^^ U64.bv c from i1_post1]
  exact Vector.ext fun l hl => by simp [Vector.getElem_setIfInBounds, Vector.getElem_set]

theorem RC_bv : keccak.RC.val.map U64.bv = (List.range 24).map constant := by
  unfold keccak.RC; decide +kernel
theorem rc_get (i : ℕ) (p : i < keccak.RC.val.length) : U64.bv (keccak.RC.val[i]'p) = constant i := by
  have h := List.getElem_of_eq RC_bv (i := i) (by simpa using p)
  rwa [List.getElem_map, List.getElem_map, List.getElem_range] at h
/-- The k rounds from the round s on. -/
def rounds (s k : ℕ) (A : State) : State := ((List.range k).map fun i => constant (s + i)).foldl Keccak.round A
theorem rounds_succ (s k : ℕ) (A : State) : rounds s (k + 1) A = Keccak.round (rounds s k A) (constant (s + k)) := by
  rw [rounds, List.range_succ, List.map_append, List.foldl_append]; rfl

theorem pairs_spec (A : State) (s : ℕ) (a e : Array U64 25#usize) (j : Usize) (hj : j.val ≤ 12) (hs : s ≤ 2 * j.val)
    (h : st a = rounds s (2 * j.val - s) A) :
    keccak.keccak_p_loop { start := j, «end» := 12#usize } a e ⦃ r => st r = rounds s (24 - s) A ⦄ := by
  unfold keccak.keccak_p_loop
  have hl : keccak.RC.val.length = 24 := by simp
  refine index_loop _ (fun k (q : Array U64 25#usize × Array U64 25#usize) => s ≤ 2 * k ∧ st q.1 = rounds s (2 * k - s) A)
    _ _ _ _ (by simpa using hj) ⟨hs, h⟩ ?_ ?_
  · rintro i it it' ⟨a1, e1⟩ hi e ⟨h1, h2⟩
    simp only [keccak.keccak_p_loop.body, e, bind_tc_ok]
    have hi' : i.val < 12 := by simpa using hi
    step as ⟨i1, hi1⟩
    step as ⟨c, hc⟩
    step with round_spec a1 e1 c as ⟨e2, he2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨c', hc'⟩
    step with round_spec e2 a1 c' as ⟨a2, ha2⟩
    refine ⟨(a2, e2), rfl, by omega, ?_⟩
    rw [show 2 * (i.val + 1) - s = 2 * i.val - s + 1 + 1 by omega, rounds_succ, rounds_succ, ← h2, ha2, he2, hc, hc',
      rc_get, rc_get, show s + (2 * i.val - s) = i1.val by omega, show s + (2 * i.val - s + 1) = i4.val by omega]
  · rintro it it' ⟨a1, e1⟩ e ⟨_, h2⟩
    simp only [keccak.keccak_p_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨a1, rfl, h2⟩

end Refine.Mldsa.Round

namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Round

/-- The code runs the last n rounds. -/
theorem keccak_p_run (a : Array U64 25#usize) (n : Usize) (h : n.val ≤ 24) :
    keccak.keccak_p a n ⦃ r => st r = keccakP n.val (st a) ⦄ := by
  unfold keccak.keccak_p
  have hl : keccak.RC.val.length = 24 := by simp
  step as ⟨i, hi⟩
  apply WP.spec_bind (Pₘ := fun (q : Array U64 25#usize × Array U64 25#usize) =>
    st q.1 = rounds (24 - n.val) (n.val % 2) (st a))
  · split
    · rename_i hodd
      step as ⟨s, hs⟩
      step as ⟨c, hc⟩
      step with round_spec a (Std.Array.repeat 25#usize 0#u64) c as ⟨e, he⟩
      rw [he, hc, rc_get, show n.val % 2 = 0 + 1 by rw [← hi, hodd]; rfl, rounds_succ, hs]
      rfl
    · rw [spec_ok, show n.val % 2 = 0 by scalar_tac]
      rfl
  · rintro ⟨a1, e1⟩ h1
    step as ⟨k, hk⟩
    step as ⟨j, hj⟩
    refine spec_mono (pairs_spec (st a) (24 - n.val) a1 e1 j (by omega) (by omega)
      (by rwa [show 2 * j.val - (24 - n.val) = n.val % 2 by omega])) fun r hr => ?_
    rw [hr, show 24 - (24 - n.val) = n.val by omega, keccakP_form h]
    rfl

end Refine.Mldsa
