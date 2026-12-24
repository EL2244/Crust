import Refine.RimeEarned.Proof.Groups.Run.State
/-! # Round 4 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
variable {x : groups.run.KeyGen} {u : Run}
omit [rime_earned.Ext] in section
theorem width_three {d : Description} (h3 : Three d.ρ) (j i : ℕ) :
    d.width 3 j i = if j = i then 0 else if (i + d.ρ.N - j) % d.ρ.N < d.ρ.T then 32 else 4512 := by
  simp [Description.width, Derives, h3.nums.2.1]
theorem widths_three {d : Description} (h3 : Three d.ρ) {i : ℕ} (hi : i < d.ρ.N) :
    ∑ j ∈ range d.ρ.N, d.width 3 j i = 32 * (d.ρ.N - 1) + 4480 * (d.ρ.N - d.ρ.T) := by
  have : ∀ ρ ∈ rows, ρ.kind = .groups → ∀ i < ρ.N, ∑ j ∈ range ρ.N, (if j = i then 0 else if (i + ρ.N - j) % ρ.N < ρ.T then 32 else 4512) =
    32 * (ρ.N - 1) + 4480 * (ρ.N - ρ.T) := by decide +kernel
  simp only [width_three h3]
  exact this _ h3.mem h3.kind i hi
/-- The point that j sent, and the tests on it. -/
def point (u : Run) (b : Bytes) (j : ℕ) : Bytes := (u.piece b j).take (u.d.width 3 j u.k.i - 32)
def Agrees (u : Run) (b : Bytes) (j : ℕ) : Prop := (u.piece b j).drop (point u b j).length = u.agree j u.k.i j (point u b j) ∧
  (¬ Derives u.d.ρ j u.k.i → ∀ p < 256 * u.d.ρ.l, unpacked 20 (point u b j) p < prime)
end
theorem take_point_call (h : Paired x u) (hs : Sums x u) (hr : u.round = 3) {S} (hS : Residues 7 x.share.val S) (r : groups.public.Reader)
    (b : Slice U8) (a : Usize) (ha : a.val < u.d.ρ.N - 1) (hb : b.val.length = 64 * u.d.ρ.N + ∑ l ∈ range u.d.ρ.N, u.d.width 3 l u.k.i)
    (at' : r.at.val = 64 * u.d.ρ.N + ∑ l ∈ range (other u.k.i a.val), u.d.width 3 l u.k.i) :
    groups.run.KeyGen.take_point x r b a ⦃ y => y.2.2.at.val = r.at.val + u.d.width 3 (other u.k.i a.val) u.k.i ∧
      (y.1 = true ↔ Agrees u (bytes b.val) (other u.k.i a.val)) ∧ ∃ v, y.2.1 = { x with share := v } ∧
      Residues 7 v.val fun p => S p + if y.1 = true ∧ ¬ Derives u.d.ρ (other u.k.i a.val) u.k.i then
        (unpacked 20 (point u (bytes b.val) (other u.k.i a.val)) p - u.point (other u.k.i a.val) u.k.i (other u.k.i a.val) p : ZMod prime)
        else 0 ⦄ := by
  have h3 := h.desc.cls.three
  obtain ⟨nums, l7, -⟩ := h3.nums
  obtain ⟨lt, ne⟩ := other_lt (i := u.k.i) ha
  have up : ∑ l ∈ range (other u.k.i a.val + 1), u.d.width 3 l u.k.i ≤ ∑ l ∈ range u.d.ρ.N, u.d.width 3 l u.k.i :=
    sum_le_sum_of_subset (range_subset_range.2 lt)
  rw [sum_range_succ] at up
  unfold groups.run.KeyGen.take_point
  refine spec_bind (other_call x a (by omega)) fun j hj => ?_
  rw [h.party.1] at hj
  rw [← hj] at lt ne up at' ⊢
  refine spec_bind (sent_len_call h.desc j x.i lt (h.party.1 ▸ h.party.2)) fun n hn => ?_
  rw [h.party.1] at hn
  have w : u.d.width 3 j.val u.k.i = n.val + 32 := by
    rw [hn, Description.width, if_neg (by omega), if_neg (by omega), l7]
    by_cases c : Derives u.d.ρ j.val u.k.i <;> simp [c]
  refine spec_bind (take_call r b n (by omega)) fun ⟨s, r1⟩ ⟨s1, s2⟩ => spec_bind (take_call r1 b 32#usize (by
    have : r1.at.val = _ := s2; show r1.at.val + 32 ≤ _; omega)) fun ⟨t, r2⟩ ⟨t1, t2⟩ => ?_
  simp only [Std.uncurry_apply_pair] at s1 s2 t1 t2 ⊢
  have ls : s.val.length = n.val := by rw [s1, part_len (by omega)]
  have es : bytes s.val = point u (bytes b.val) j.val := by
    rw [s1, bytes_part, point, Run.piece, hr, ← at', w, Nat.add_sub_cancel, part, part, List.take_take, min_eq_left (by omega)]
  have et : bytes t.val = (u.piece (bytes b.val) j.val).drop (point u (bytes b.val) j.val).length := by
    rw [← es, bytes_length, ls, t1, bytes_part, Run.piece, hr, ← at', w, s2, part, part, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    rfl
  refine spec_bind (unpacked_call s (if Derives u.d.ρ j.val u.k.i then 0 else 7) (by split_ifs <;> omega)
    (by rw [ls, hn]; split_ifs <;> rfl)) fun ⟨vals, below⟩ ⟨v1, v2⟩ => spec_bind (agree_call h hs j x.i a ha (.inr ⟨hj, h.party.1⟩) s) fun g hg => ?_
  simp only [Std.uncurry_apply_pair, whole_index, bind_tc_ok, lift, alloc.vec.Vec.deref_mut] at v1 v2 ⊢
  rw [← hj, h.party.1, es] at hg
  rw [es] at v1 v2
  refine spec_bind (same_spec _ _) fun b1 hb1 => spec_bind (Pₘ := fun f : Bool => f = true ↔ Agrees u (bytes b.val) j.val) ?_ fun f hf => ?_
  · rw [Array.val_to_slice, ← bytes_inj, hg, et, eq_comm (a := u.agree _ _ _ _)] at hb1
    rw [Agrees, ← hb1, l7]
    split_ifs with c
    · refine (spec_ok _).2 ?_
      rw [v2]
      by_cases z : Derives u.d.ρ j.val u.k.i <;> simp [z, c]
    · exact (spec_ok _).2 (by simp [c])
  have at2 : r2.at.val = r.at.val + u.d.width 3 j.val u.k.i := by rw [t2, s2, w]; rfl
  split_ifs with c
  swap
  · exact (spec_ok _).2 ⟨at2, by simpa [c] using hf, x.share, rfl, by simpa using hS⟩
  step as ⟨b2, e2⟩
  split_ifs with z
  · have : Derives u.d.ρ j.val u.k.i := by
      by_contra q
      rw [if_neg q] at hn
      simp [e2, Slice.length, ls, hn] at z
    exact (spec_ok _).2 ⟨at2, by simpa [c] using hf, x.share, rfl, by simpa [this] using hS⟩
  have nd : ¬ Derives u.d.ρ j.val u.k.i := fun q => by
    rw [if_pos q] at hn
    simp [e2, Slice.length, ls, hn] at z
  rw [if_neg nd] at v1
  refine spec_bind (derived_call h j x.i a ha (.inr ⟨hj, h.party.1⟩)) fun cov ⟨c1, _⟩ =>
    spec_bind (add_times_call _ _ 1#u32 hS (by rwa [deref_val])) fun s3 h3' => spec_bind prime_val fun P hP => ?_
  have : prime = 1048573 := rfl
  step as ⟨i2, h2⟩
  refine spec_bind (add_times_call _ _ i2 h3' (by rwa [deref_val])) fun s6 h6 => (spec_ok _).2 ⟨at2, by simpa [c] using hf, ⟨s6⟩, rfl, ?_⟩
  have m1 : (i2.val : ZMod prime) = -1 := by rw [h2, hP, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  simp only [m1, ← hj, h.party.1] at h6
  simpa [nd, sub_eq_add_neg, add_assoc] using h6
theorem open_call (h : After3 x u) (hr : u.round = 3) (b : Slice U8) :
    groups.run.KeyGen.open x b ⦃ r x' => Steps After4 x (u.open (bytes b.val)) r x' ⦄ := by
  have := @usize_big
  have h3 := h.desc.cls.three
  obtain ⟨nums, l7, -⟩ := h3.nums
  have pi := h.party.2
  have ws := widths_three h3 pi
  have w0 : u.d.width 3 u.k.i u.k.i = 0 := by simp [Description.width]
  unfold groups.run.KeyGen.open Steps Run.open Run.list Run.sized groups.points.SHORT
  refine spec_bind (n_call h.desc) fun n ⟨hn, _, _⟩ => spec_bind (class_l h.desc.cls) fun l hl => ?_
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3'⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
  refine spec_bind (class_t h.desc.cls) fun t ht => ?_
  have : t.val ≤ n.val := by omega
  step as ⟨i7, h7⟩
  have h5 : i5.val = 4480 := by simpa [hl] using h5
  have : i5.val * i7.val ≤ 4480 * 25 := by rw [h5]; omega
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  rw [h5] at h8
  rw [hr, bytes_length]
  split_ifs with c
  · rw [need_neg fun e => by simp [UScalar.eq_equiv] at c; omega]; exact (spec_ok _).2 rfl
  have lb : b.val.length = 64 * u.d.ρ.N + ∑ l ∈ range u.d.ρ.N, u.d.width 3 l u.k.i := by simp [UScalar.eq_equiv] at c; omega
  rw [need_pos lb]
  refine spec_bind (list_call h.desc h.party h.mine b (by omega)) fun ⟨r, x1⟩ ⟨⟨v, e1, hv⟩, g⟩ => ?_
  simp only [Std.uncurry_apply_pair] at e1 g ⊢
  subst e1
  rcases cases_of g with ⟨_, _, rfl, e, -⟩ | ⟨_, rfl, e⟩ <;> simp only [e, ok_bind, err_bind, branch_ok, branch_err, leave, bind_tc_ok, pure_bind]
  swap
  · exact (spec_ok _).2 rfl
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  let add (k : ℕ) (p : ℕ) : ZMod prime := u.share p + ((((List.range k).map (other u.k.i)).filter (¬ Derives u.d.ρ · u.k.i)).map fun j =>
    (unpacked 20 (point u (bytes b.val) j) p - u.point j u.k.i j p : ZMod prime)).sum
  refine spec_bind (Pₘ := fun y : groups.run.KeyGen × Bool => (y.2 = true ↔ ∀ j ∈ u.others, Agrees u (bytes b.val) j) ∧
    ∃ s, y.1 = { x with listed := v, share := s } ∧ (y.2 = true → Residues 7 s.val (add (u.d.ρ.N - 1)))) ?_ ?_
  · unfold groups.run.KeyGen.open_loop
    refine index_loop _ (fun k (y : groups.run.KeyGen × groups.public.Reader × Bool) =>
      y.2.1.at.val = 64 * u.d.ρ.N + ∑ l ∈ range (other u.k.i k), u.d.width 3 l u.k.i ∧
      (y.2.2 = true ↔ ∀ a < k, Agrees u (bytes b.val) (other u.k.i a)) ∧ ∃ s, y.1 = { x with listed := v, share := s } ∧
      ∃ S, Residues 7 s.val S ∧ (y.2.2 = true → S = add k)) _ _ _ _ (by simp)
      ⟨by rw [show (0#usize).val = 0 from rfl, other_zero (fun l => u.d.width 3 l u.k.i) w0]; dsimp only; omega, by simp, x.share, rfl, _, h.share, fun _ => by funext p; simp [add]⟩ ?_ ?_
    · rintro a it it' ⟨_, r, f⟩ ha e ⟨a1, a2, s, rfl, S, a3, a4⟩
      dsimp only at a1 a2 a4
      unfold groups.run.KeyGen.open_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (take_point_call (x := { x with listed := v, share := s }) (u := u) ⟨h.desc, h.party, h.salt, h.roots, h.ends⟩ h.sums hr a3 r b a (by omega) lb a1)
        fun ⟨f1, x2, r2⟩ ⟨b1, b2, s', b3, b4⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, s', b3, _, b4, fun z => ?_⟩
      · dsimp only at b1 ⊢; rw [b1, a1, other_sum (fun l => u.d.width 3 l u.k.i) w0, add_assoc]
      · dsimp only at b2 ⊢; rw [Bool.and_eq_true, a2, b2, Nat.forall_lt_succ_right (n := a.val)]
      · dsimp only at z
        rw [Bool.and_eq_true] at z
        funext p
        simp only [a4 z.1, add, z.2, List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.sum_append, true_and,
          List.filter_singleton, add_assoc]
        by_cases q : Derives u.d.ρ (other u.k.i a.val) u.k.i <;> simp [q]
    · rintro it it' ⟨_, r, f⟩ e ⟨-, a2, s, rfl, S, a3, a4⟩
      unfold groups.run.KeyGen.open_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      have : i11.val = u.d.ρ.N - 1 := by omega
      refine (spec_ok _).2 ⟨_, rfl, ?_, s, rfl, fun z => by rw [← this, ← a4 z]; exact a3⟩
      rw [Run.others, others_eq pi, List.forall_mem_map, ← this]; simpa using a2
  rintro ⟨_, f⟩ ⟨f1, s, rfl, f2⟩
  simp only [Std.uncurry_apply_pair, wipe.Wiped.new, bind_tc_ok, Agrees, point, show ∀ {α : Type} (a : α), Except.pure a = (.ok a : Except Why α)
    from fun _ => rfl, ok_bind] at f1 f2 ⊢
  split_ifs with z
  swap
  · rw [need_neg fun q => z (f1.2 q)]; exact (spec_ok _).2 rfl
  rw [need_pos (f1.1 z)]
  refine spec_bind (waiting_call _ (by show s.val.length ≤ 15; rw [(f2 z).1]; norm_num)) fun w2 hw2 => ?_
  refine spec_bind (to_vec_spec _) fun o ho => (spec_ok _).2 ?_
  refine ⟨by rw [Same, ho, deref_val]; exact h.opening, ⟨⟨⟨h.desc, h.row, h.party, h.identity, h.hedge, h.held, h.dealers, h.own, h.shared⟩,
    h.sid, h.salt, h.rho, h.drawn, ?_, h.roots, hw2⟩, hv, 
    by show List.length (List.take _ _) = 64 * u.d.ρ.N; rw [List.length_take, bytes_length]; omega⟩, rfl⟩
  have := f2 z
  simp only [add, ← others_eq pi] at this
  exact this
end Rn
end Refine.RimeEarned.Groups
