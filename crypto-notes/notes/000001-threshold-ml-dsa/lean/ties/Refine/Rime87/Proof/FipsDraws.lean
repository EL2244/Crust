import Refine.Rime87.Proof.Fips
import Rime.Mldsa87.Masked.Proof.Box.Ring
/-! # fips.rs: ExpandA and SampleInBall on the output of the hashes -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Rust.Scalar Function
open Common hiding fixed
open Refine.Mldsa (rq)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

theorem first_length (o : Encoding.Stream) (n : ℕ) : (first o n).length = n := List.length_ofFn
theorem blank_length (N : Usize) : (Array.repeat N 0#u8).to_slice.length = N.val := by simp
theorem fixed_get {n : ℕ} (l : List U8) (h : l.length = n) (i : Fin n) : (fixed n l i).val = (l[i.val]!).val := by
  have hi : i.val < l.length := h ▸ i.isLt
  rw [fixed, fix, bytes_getD hi, getElem!_pos l i.val hi]
/-- A buffer of n bytes that a hash has filled holds the first n bytes of its stream. -/
theorem fixed_first {n : ℕ} {l : List U8} {o : Encoding.Stream} (h : bytes l = first o n) : fixed n l = o.cut 0 n := by
  rw [fixed, h]; exact fix_ofFn _

/-! ## RejNTTPoly -/
/-- The value of triple t, and the values under q among the first n triples. -/
def tripleAt (b : List U8) (t : ℕ) : ℕ := (b[3 * t]!).val + 256 * (b[3 * t + 1]!).val + 65536 * ((b[3 * t + 2]!).val % 128)
def takenTo (b : List U8) (n : ℕ) : List ℕ := ((List.range n).map (tripleAt b)).filter (· < q)
theorem takenTo_succ (b n) : takenTo b (n + 1) = takenTo b n ++ if tripleAt b n < q then [tripleAt b n] else [] := by
  simp only [takenTo, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons]
  split_ifs <;> simp_all
theorem takenTo_zero (b) : takenTo b 0 = [] := rfl
theorem takenTo_lt (b n j) : (takenTo b n).getD j 0 < q := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (takenTo b n)[j]? with
  | none => simp [q]
  | some x => simpa using (List.mem_filter.1 (List.mem_of_getElem? h)).2
theorem rej_eq (b : List U8) (h : b.length = 1344) (k : Fin 256) : Wide.rej (fixed 1344 b) k = ((takenTo b 448).getD k 0 : ℕ) := by
  have e : (Wide.taken (fixed 1344 b)).map (Wide.triple (fixed 1344 b)) = takenTo b 448 := by
    have t (j : Fin 448) : Wide.triple (fixed 1344 b) j = tripleAt b j := by
      simp only [Wide.triple, Wide.byte, fixed_get b h, tripleAt]; rfl
    rw [takenTo, ← List.map_coe_finRange_eq_range, List.map_map, List.filter_map, Wide.taken]
    simp only [funext t]; rfl
  rw [Wide.rej_form, ← List.getElem?_map, e, List.getD_eq_getElem?_getD]
attribute [local irreducible] takenTo
theorem triples_spec (b : Array U8 1344#usize) : fips.triples b ⦃ a => ∀ k < 256, (a.val[k]!).val = (takenTo b.val 448).getD k 0 ⦄ := by
  unfold fips.triples fips.triples_loop
  refine index_loop _ (fun t (s : Array U32 256#usize × Usize) => s.2.val = min (takenTo b.val t).length 256 ∧
    ∀ k < 256, (s.1.val[k]!).val = (takenTo b.val t).getD k 0) _ _ _ _ (by simp)
    ⟨by show 0 = min (takenTo _ 0).length 256; rw [takenTo_zero]; rfl, fun k hk => by
      show _ = (takenTo _ 0).getD k 0; rw [Refine.Gauss.repeat_at _ _ _ (by simpa using hk), takenTo_zero]; rfl⟩ ?_ ?_
  · rintro t it it' ⟨a, j⟩ ht e ⟨h1, h2⟩
    dsimp only at h1 h2
    have ht : t.val < 448 := by simpa using ht
    have wide (x : U8) : (UScalar.cast .U32 x).val = x.val ∧ x.val < 256 := by scalar_tac
    unfold fips.triples_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok, lift]
    step as ⟨i0, e0⟩
    refine spec_bind (array_index b i0 (by simp; omega)) fun x0 f0 => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (array_index b i2 (by simp; omega)) fun x1 f1 => ?_
    have w0 := wide x0; have w1 := wide x1
    step as ⟨p1, g1⟩
    step as ⟨s1, k1⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (array_index b i4 (by simp; omega)) fun x2 f2 => ?_
    step as ⟨y2, r2⟩
    have w2 := wide y2
    step as ⟨p2, g2⟩
    step as ⟨v, hv⟩
    have hv : v.val = tripleAt b.val t.val := by
      rw [tripleAt, ← e0, show i0.val + 1 = i2.val by omega, show i0.val + 2 = i4.val by omega, ← f0, ← f1, ← f2]; omega
    have hq : v < mldsa.ring.Q ↔ tripleAt b.val t.val < q := by
      rw [← hv]; show v.val < mldsa.ring.Q.val ↔ _; unfold mldsa.ring.Q; rfl
    rw [takenTo_succ]
    generalize takenTo b.val t.val = L at h1 h2
    split
    · rename_i c
      rw [if_pos (hq.1 c)]
      split
      · rename_i c'
        have c' : j.val < 256 := c'
        step as ⟨a', ea⟩
        step as ⟨j', ej⟩
        refine ⟨_, rfl, by simp only [List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
        simp only [ea, Array.set_val_eq, get_set _ _ _ _ (show j.val < a.val.length by simpa using c')]
        split_ifs with d
        · rw [d, List.getD_append_right _ _ _ _ (by omega), show j.val - L.length = 0 by omega, hv]; rfl
        · rw [h2 k hk]
          by_cases d' : k < L.length
          · rw [List.getD_append _ _ _ _ d']
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
      · rename_i c'
        have c' : ¬ j.val < 256 := c'
        exact (spec_ok _).2 ⟨_, rfl, by simp only [List.length_append, List.length_singleton]; omega,
          fun k hk => by rw [List.getD_append _ _ _ _ (by omega)]; exact h2 k hk⟩
    · rename_i c
      rw [if_neg (hq.not.1 c), List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  · rintro it it' ⟨a, j⟩ e ⟨-, h⟩
    unfold fips.triples_loop.body; simp only [nextOf] at e; simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
variable [X : rime.Ext]
/-- The entry of the matrix in the transform, as the model reads it from SHAKE128. -/
def entryAt (O : Oracles φ κ) (rho : Key) (r : Fin 8) (s : Fin 7) : Wide.Poly := Wide.rej ((O.shake128 (spotBytes (rho, r, s))).cut 0 1344)
theorem uniform_spec (hX : Computes φ O) (rho : Array U8 32#usize) (r s : Usize) (hr : r.val < 8) (hs : s.val < 7) :
    fips.uniform rho r s ⦃ a => Refine.Mldsa.Red a ∧ rq a = Vector.ofFn (entryAt O (key rho) ⟨r, hr⟩ ⟨s, hs⟩) ⦄ := by
  have big := usize_big
  unfold fips.uniform
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨v0, e0⟩
  have l0 : v0.val.length = 32 := by rw [e0]; simp
  step as ⟨v1, e1⟩
  have l1 : v1.val.length = 33 := by rw [e1]; simp [l0]
  step as ⟨v2, e2⟩
  refine spec_bind (hX.shake128 _ _) fun out ho => ?_
  have small (x : Usize) (h : x.val < 8) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (by
    rw [byte_val, UScalar.cast_val_eq]; rfl)
  have inp : bytes (alloc.vec.Vec.deref v2).val = spotBytes (key rho, ⟨r, hr⟩, ⟨s, hs⟩) := by
    rw [deref_val, e2, e1, e0, bytes_append, bytes_append, List.append_assoc, spotBytes, Array.val_to_slice,
      ← ofFn_fixed 32 rho.val (by simp)]
    simp only [bytes_cons, bytes_nil, small r hr, small s (by omega)]; rfl
  rw [inp, show (Array.repeat 1344#usize 0#u8).to_slice.length = 1344 from blank_length _] at ho
  have lo : out.val.length = 1344 := by rw [← Rust.bytes_length, ho, first_length]
  have fv : ((Array.repeat 1344#usize 0#u8).from_slice out).val = out.val := Array.from_slice_val _ _ (by rw [lo]; rfl)
  refine spec_mono (triples_spec _) fun a ha => ⟨fun k hk => by rw [ha k hk]; exact takenTo_lt .., ?_⟩
  refine congrArg Vector.ofFn (funext fun k => ?_)
  rw [ha k k.isLt, fv, entryAt, ← fixed_first ho, rej_eq _ lo]
theorem expand_row_spec (hX : Computes φ O) (rho : Array U8 32#usize) (r l : Usize) (hr : r.val < 8) (hl : l.val = 7) :
    fips.expand_row rho r l ⦃ row => ∀ s : Fin 7, Refine.Mldsa.Red row.val[s.val]! ∧
      rq row.val[s.val]! = Vector.ofFn (entryAt O (key rho) ⟨r, hr⟩ s) ⦄ := by
  unfold fips.expand_row fips.expand_row_loop
  refine spec_mono (fill_loop _ (fun s (u : Array U32 256#usize) => ∀ h : s < 7, Refine.Mldsa.Red u ∧
    rq u = Vector.ofFn (entryAt O (key rho) ⟨r, hr⟩ ⟨s, h⟩)) _ _ _ (by simp) (by simp [hl]) ?_ ?_)
    fun x hx s => hx.1 s (Nat.zero_le _) (by have := s.isLt; omega) s.isLt
  · rintro i it it' x - hi e - -
    unfold fips.expand_row_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    refine spec_bind (uniform_spec hX rho r i hr (by omega)) fun a ha => ?_
    step as ⟨y, ey⟩
    exact ⟨a, fun _ => ha, by rw [ey]⟩
  · intro it it' x e; unfold fips.expand_row_loop.body; simp only [nextOf] at e; simp [e]
@[step] theorem expand_a_spec (hX : Computes φ O) {l : params.Level} (hl : Is87 l) (rho : Array U8 32#usize) :
    fips.expand_a l rho ⦃ a => IsMat a (O.matrix (key rho)) ⦄ := by
  have e5 := hl.l'; have e6 := hl.k
  unfold fips.expand_a fips.expand_rows fips.expand_rows_loop
  refine spec_bind (fill_loop _ (fun r (u : Array (Array U32 256#usize) 7#usize) => ∀ h : r < 8, ∀ s : Fin 7, Refine.Mldsa.Red u.val[s.val]! ∧
    rq u.val[s.val]! = Vector.ofFn (entryAt O (key rho) ⟨r, h⟩ s)) _ _ _ (by simp) (by simp [e6]) ?_ ?_) fun x hx => ?_
  · rintro i it it' x - hi e - -
    unfold fips.expand_rows_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    refine spec_bind (expand_row_spec hX rho i l.l (by omega) e5) fun a ha => ?_
    step as ⟨y, ey⟩
    exact ⟨a, fun _ => ha, by rw [ey]⟩
  · intro it it' x e; unfold fips.expand_rows_loop.body; simp only [nextOf] at e; simp [e]
  · refine (spec_ok _).2 ⟨e6, e5, by omega, by omega, fun r => ?_⟩
    have h := hx.1 r (Nat.zero_le _) (by have := r.isLt; omega) r.isLt
    refine ⟨⟨by simp, fun s hs => (h ⟨s, hs⟩).1⟩, ?_⟩
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    refine congrArg Vector.ofFn (funext fun s => ?_)
    rw [(h s).2]; exact (Transform.ntt_intt _).symm

/-! ## SampleInBall -/
omit X in
theorem sampleInBall_abs (o : Out) (k : Fin 256) : |sampleInBall o k| ≤ 1 := by
  have step (s : (ℕ → ℤ) × ℕ) (j : Fin 256) (hs : ∀ k, |s.1 k| ≤ 1) (k : ℕ) : |(Ring.turn o s j).1 k| ≤ 1 := by
    obtain ⟨c, i⟩ := s
    simp only [Ring.turn]
    split
    · simp only [Function.update_apply]
      split_ifs <;> first | exact hs _ | simp
    · exact hs k
  have h : ∀ k, |(Ring.ball o).1 k| ≤ 1 := by
    unfold Ring.ball
    generalize (List.ofFn o).drop 8 = l
    exact Negacyclic.foldl_inv (fun s : (ℕ → ℤ) × ℕ => ∀ k, |s.1 k| ≤ 1) (Ring.turn o) step l _ fun _ => by simp
  rw [Ring.ball_eq]; exact h k
omit X in
theorem sampleInBall_count (o : Out) : (Finset.univ.filter fun k => sampleInBall o k ≠ 0).card ≤ 60 := by
  have h : ((Finset.univ.filter fun k => sampleInBall o k ≠ 0).card : ℤ) ≤ ∑ k : Fin 256, |sampleInBall o k| := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    exacts [Int.one_le_abs hk, abs_nonneg _]
  have := h.trans (Ring.ball_sum o)
  omega
omit X in
theorem ball_spec (b : Array U8 256#usize) (tau : Usize) (h : tau.val = 60) :
    fips.ball b tau ⦃ c => pz c = sampleInBall (fixed 256 b.val) ⦄ := by
  have get := fixed_get b.val (n := 256) (by simp)
  generalize fixed 256 b.val = o at get
  let st (t : ℕ) := (((List.ofFn o).take t).drop 8).foldl (Ring.turn o) (fun _ => 0, 196)
  have next (t : Fin 256) (ht : 8 ≤ t.val) : st (t + 1) = Ring.turn o (st t) (o t) := by
    simp only [st]
    rw [List.take_add_one, List.getElem?_ofFn, dif_pos t.isLt, Option.toList_some, List.drop_append_of_le_length (by
      rw [List.length_take, List.length_ofFn]; have := t.isLt; omega), List.foldl_append]
    rfl
  have start : st (8#usize).val = (fun _ => 0, 196) := by
    show st 8 = _; simp only [st]; rw [List.drop_eq_nil_of_le (List.length_take_le _ _)]; rfl
  unfold fips.ball fips.ball_loop
  step as ⟨i0, e0⟩
  refine index_loop _ (fun t (s : Poly × Usize × Usize) => 8 ≤ t ∧ (∀ k < 256, co1 s.1 k = (st t).1 k) ∧ s.2.1.val = (st t).2 ∧
    s.2.1.val = 196 + s.2.2.val ∧ s.2.1.val ≤ 256) _ _ _ _ (by simp) ⟨le_rfl, fun k hk => ?_, ?_, by simp; omega, by simp; omega⟩ ?_ ?_
  · rw [start, co1, Refine.Gauss.repeat_at _ _ _ (by simpa using hk)]; rfl
  · rw [start]; show i0.val = 196; omega
  · rintro t it it' ⟨c, i, n⟩ ht e ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have ht : t.val < 256 := by simpa using ht
    rw [next ⟨t, ht⟩ h0]
    generalize st t.val = s at h1 h2
    obtain ⟨f, i'⟩ := s
    dsimp only at h1 h2
    subst h2
    unfold fips.ball_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok, lift, Ring.turn]
    refine spec_bind (array_index b t (by simpa using ht)) fun x ex => ?_
    have hj : (UScalar.cast .Usize x).val = (o ⟨t, ht⟩).val := by rw [get, ← ex]; scalar_tac
    generalize UScalar.cast .Usize x = j at hj
    split
    · rename_i c1
      have c1 : i.val < 256 := c1
      split
      · rename_i c2
        have c2 : j.val ≤ i.val := c2
        rw [if_pos ⟨c1, hj ▸ c2⟩]
        refine spec_bind (array_index c j (by simp; omega)) fun y ey => ?_
        step as ⟨c', ec⟩
        step as ⟨m, em⟩
        refine spec_bind (array_index b m (by simp; omega)) fun z ez => ?_
        step as ⟨r, er⟩
        step as ⟨w, ew, _⟩
        have bit : (UScalar.hcast .I32 (w &&& 1#u8)).val = if (o (.ofNat _ ((i.val - 196) / 8))).val.testBit ((i.val - 196) % 8) then 1 else 0 := by
          have e1 : (w &&& 1#u8).val = w.val % 2 ^ 1 := and_low rfl
          have e2 : (Fin.ofNat 256 ((i.val - 196) / 8)).val = m.val := by rw [Fin.val_ofNat]; omega
          rw [UScalar.hcast_val_eq, e1, get, e2, ← ez, ew, show (i.val - 196) % 8 = r.val by omega, Nat.testBit_eq_decide_div_mod_eq,
            Nat.shiftRight_eq_div_pow]
          generalize z.val / 2 ^ r.val = u
          rcases Nat.mod_two_eq_zero_or_one u with d | d <;> simp [d] <;> rfl
        generalize UScalar.hcast .I32 (w &&& 1#u8) = g at bit
        have gb : 0 ≤ g.val ∧ g.val ≤ 1 := by rw [bit]; split_ifs <;> omega
        step as ⟨g2, eg2⟩
        step as ⟨g1, eg1⟩
        step as ⟨c'', ec'⟩
        step as ⟨i1, ei⟩
        step as ⟨n1, en⟩
        refine ⟨_, rfl, by omega, fun k hk => ?_, ei, by dsimp only; omega, by dsimp only; omega⟩
        have lc : c.val.length = 256 := by simp
        simp only [co1, ec', ec, Array.set_val_eq, get_set _ _ _ _ (show j.val < (c.val.set i.val y).length by simp; omega),
          get_set _ _ _ _ (show i.val < c.val.length by omega), ← hj, update_apply]
        split_ifs with d1 d2 d3
        · rw [eg1, eg2, bit, if_pos d2]; rfl
        · rw [eg1, eg2, bit, if_neg d2]; rfl
        · rw [ey]; exact h1 _ (by omega)
        · exact h1 k hk
      · rename_i c2
        have c2 : ¬ j.val ≤ i.val := c2
        rw [if_neg fun a => c2 (hj ▸ a.2)]
        exact (spec_ok _).2 ⟨_, rfl, by omega, h1, rfl, h3, h4⟩
    · rename_i c1
      have c1 : ¬ i.val < 256 := c1
      rw [if_neg fun a => c1 a.1]
      exact (spec_ok _).2 ⟨_, rfl, by omega, h1, rfl, h3, h4⟩
  · rintro it it' ⟨c, i, n⟩ e ⟨-, h1, -⟩
    unfold fips.ball_loop.body; simp only [nextOf] at e; simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, funext fun k => ?_⟩
    rw [Ring.ball_eq, pz, h1 k k.isLt, Ring.ball]
    simp only [st]
    rw [List.take_of_length_le (by rw [List.length_ofFn]; rfl)]
/-- SampleInBall on the first 256 bytes of SHAKE256 of the seed. -/
@[step] theorem sample_in_ball_spec (hX : Computes φ O) (seed : Slice U8) (tau : Usize) (h : tau.val = 60) :
    fips.sample_in_ball seed tau ⦃ r => pz r = sampleInBall ((O.shake256 (bytes seed.val)).cut 0 256) ∧ Chal 60 r ⦄ := by
  unfold fips.sample_in_ball
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (hX.shake256 _ _) fun out ho => ?_
  rw [show (Array.repeat 256#usize 0#u8).to_slice.length = 256 from blank_length _] at ho
  have lo : out.val.length = 256 := by rw [← Rust.bytes_length, ho, first_length]
  have fv : ((Array.repeat 256#usize 0#u8).from_slice out).val = out.val := Array.from_slice_val _ _ (by rw [lo]; rfl)
  refine spec_mono (ball_spec _ tau h) fun r hr => ?_
  rw [fv, fixed_first ho] at hr
  exact ⟨hr, fun k => by rw [hr]; exact sampleInBall_abs _ k, by rw [terms, hr]; exact sampleInBall_count _⟩
end Rime.Mldsa87.MaskedForm.Tie
