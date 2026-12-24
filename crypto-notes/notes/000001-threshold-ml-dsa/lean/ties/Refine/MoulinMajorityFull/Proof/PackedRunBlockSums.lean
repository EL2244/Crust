import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.CircuitBlock
import Refine.MoulinMajorityFull.Proof.PackedRunBlockVec
open Moulin
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open moulin_majority_full.program (Program)
open Classical
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} {n : ℕ}

def signAt (X Y : ℕ → Fp) (n b p : ℕ) (w : Fp) (r : ℕ) : Fp × Fp := (w * X (n * (22 * b + r) + p), Y (n * (22 * b + r) + p))
def halfSigns (X Y : ℕ → Fp) (n b p : ℕ) (w : Fin 14 → ℤ) : List (Fp × Fp) :=
  (List.range 14).map fun r => signAt X Y n b p ((w (.ofNat 14 r) : Fp) * 2⁻¹) r
def sumLow (X Y : ℕ → Fp) (n b e p : ℕ) (M : Fp) : Low :=
  if e = 0 then (halfSigns X Y n b p Nonce.V, 0 - M)
  else if e = 1 then ((List.range 7).map fun r => signAt X Y n b p 2⁻¹ (14 + r), 7 * 2⁻¹ * 1 - M)
  else ([signAt X Y n b p 1 21], 0 - M)

def RunsAt (m : Prog) (x : Std.Array program.Wires 22#usize) (X : ℕ → Fp) (n b : ℕ) : Prop :=
  ∀ j (hj : j < x.val.length), Circ.Holds m x.val[j] n fun _ => after (n * (22 * b + j)) X
theorem RunsAt.wired {x X b} (h : RunsAt m x X n b) {c' m' k} (g : Went pts c m c' m' k) {s : List program.Wires} (a : ℕ)
    (hs : ∀ i (hi : i < s.length), ∃ h' : a + i < x.val.length, s[i] = x.val[a + i]) :
    AllWired c' m' s n fun i => after (n * (22 * b + (a + i))) X := fun i hi => by
  obtain ⟨h', e⟩ := hs i hi
  rw [e]; exact .of_holds ((h _ h').grows g.grows) _
theorem pair_at {e p r : ℕ} (hr : r < e) : (e * p + r) % e = r ∧ (e * p + r) / e = p :=
  ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr], by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]⟩
theorem head_runs (x : Std.Array program.Wires 22#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice program.Wires)) x { «end» := SIGNS } ⦃ s => s.val.length = 14 ∧
      ∀ i (hi : i < s.val.length), ∃ h' : 0 + i < x.val.length, s.val[i] = x.val[0 + i] ⦄ := by
  unfold SIGNS
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], fun i hi => ⟨by simp [hs] at hi ⊢; omega, by simp [hs]⟩⟩
theorem half_row (a : Std.Array I64 14#usize) (w : Fin 14 → ℤ) (h : ∀ i < 14, (a.val[i]!).val = w (.ofNat 14 i)) :
    packed.prepare.halves (Std.Array.to_slice a) ⦃ v => Fps (alloc.vec.Vec.deref v).val 14 fun r => (w (.ofNat 14 r) : Fp) * 2⁻¹ ⦄ := by
  refine spec_mono (halves_spec _) fun v hv => ?_
  have e : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have l : (Std.Array.to_slice a).val.length = 14 := by simp [Std.Array.to_slice]
  rw [e]; rw [l] at hv
  exact hv.congr fun i hi => by rw [show (Std.Array.to_slice a).val = a.val by simp [Std.Array.to_slice], h i hi]
theorem deref_wired {v : alloc.vec.Vec program.Wires} {f} (h : AllWired c m v.val n f) : AllWired c m (alloc.vec.Vec.deref v).val n f := by
  have e : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  rwa [e]

theorem block_sums_spec (h : Is c m) (f : m.Fine pts) {x y : Std.Array program.Wires 22#usize} {X Y : ℕ → Fp} {b : ℕ}
    (hx : RunsAt m x X n b) (hy : RunsAt m y Y n b) (n0 : 0 < n) (t : m.PreTake false (3 * n)) (sp : Space m (92 * n)) :
    packed.prepare.block_sums c x y ⦃ r => ∃ m', Did pts c m r.2 m' (92 * n)
      ((List.range 3).flatMap fun e => (List.range n).map fun p => sumLow X Y n b e p (pts false (m.taken false + n * e + p))) (3 * n) 0 ∧
      m'.kept = m.kept ∧ ∀ e (he : e < r.1.val.length), (wv r.1.val[e].values).listed = 0 ∧
        m'.Has (wv r.1.val[e].values) n fun ys i => pts false (m.taken false + n * e + i) + ys (m.count + n * e + i) ⦄ := by
  have t' : m.taken false + 3 * n ≤ m.dealt false := t
  have s1 := sp.1.1
  have d0 := Did.refl h f 0
  unfold packed.prepare.block_sums
  step as ⟨w, hw⟩
  have H0 := hx 0 (by simp)
  step with Wires.len_spec (c := c) (hw ▸ H0.isW c) as ⟨len, hlen⟩
  obtain rfl : n = len.val := (hlen.trans (hw ▸ H0.has.len)).symm
  refine spec_bind (head_runs x) fun s hs => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (half_row _ _ dist_rows.2) fun v hv => ?_
  refine spec_bind (scaled_spec h f s _ (hx.wired d0.went 0 hs.2) (by rw [hs.1]; exact hv) (sp.mono (by rw [hs.1]; omega))) ?_
  rintro ⟨v1, c1⟩ ⟨m1, d1, k1, l1, w1⟩
  rw [hs.1] at d1 l1
  refine spec_bind (by_value_spec d1.went.is d1.went.fine _ (by simpa [alloc.vec.Vec.deref] using l1) (by omega) (deref_wired w1)
    (sp.rest d1 (by omega))) ?_
  rintro ⟨x1, c2⟩ ⟨m2, d2, k2, w2⟩
  have D2 := d1.trans d2
  refine spec_bind (head_runs y) fun s4 hs4 => ?_
  refine spec_bind (by_value_spec D2.went.is D2.went.fine _ hs4.1 (by omega) (hy.wired D2.went 0 hs4.2) (sp.rest D2 (by omega))) ?_
  rintro ⟨y1, c3⟩ ⟨m3, d3, k3, w3⟩
  have D3 := D2.trans d3
  have p3 : m3.PreTake false len.val := by
    show _ ≤ _; rw [D3.taken.1, D3.went.grows.same.2.2.1]; omega
  refine spec_bind (mask_spec D3.went.is D3.went.fine .Plain len (w2.went d3.went) w3 none rfl n0 p3 (sp.rest D3 (by omega))) ?_
  rintro ⟨lb, c4⟩ ⟨m4, d4, k4, r4, h4⟩
  have D4 := D3.trans d4
  unfold SIGNS BITS
  step as ⟨i, hi⟩
  step as ⟨s5, hs5⟩
  have hs5' : s5.val.length = 7 ∧ ∀ j (hj : j < s5.val.length), ∃ h' : 14 + j < x.val.length, s5.val[j] = x.val[14 + j] := by
    refine ⟨by simp [hs5, hi, List.slice], fun j hj => ⟨by simp [hs5, hi, List.slice] at hj ⊢; omega, by simp [hs5, hi, List.slice]⟩⟩
  step with half_const_spec as ⟨hf, hhf⟩
  refine spec_bind (scaled_spec D4.went.is D4.went.fine s5 _ (hx.wired D4.went 14 hs5'.2) (a := fun _ => 2⁻¹)
    (by rw [hs5'.1]; refine ⟨rfl, fun j hj => ?_⟩; interval_cases j <;> exact hhf) (sp.rest D4 (by rw [hs5'.1]; omega))) ?_
  rintro ⟨v5, c5⟩ ⟨m5, d5, k5, l5, w5⟩
  rw [hs5'.1] at d5 l5
  have D5 := D4.trans d5
  refine spec_bind (by_value_spec D5.went.is D5.went.fine _ (by simpa [alloc.vec.Vec.deref] using l5) (by omega) (deref_wired w5)
    (sp.rest D5 (by omega))) ?_
  rintro ⟨x6, c6⟩ ⟨m6, d6, k6, w6⟩
  have D6 := D5.trans d6
  step as ⟨i1, hi1⟩
  step as ⟨s8, hs8⟩
  have hs8' : s8.val.length = 7 ∧ ∀ j (hj : j < s8.val.length), ∃ h' : 14 + j < y.val.length, s8.val[j] = y.val[14 + j] := by
    refine ⟨by simp [hs8, hi1, List.slice], fun j hj => ⟨by simp [hs8, hi1, List.slice] at hj ⊢; omega, by simp [hs8, hi1, List.slice]⟩⟩
  refine spec_bind (by_value_spec D6.went.is D6.went.fine _ hs8'.1 (by omega) (hy.wired D6.went 14 hs8'.2) (sp.rest D6 (by omega))) ?_
  rintro ⟨y7, c7⟩ ⟨m7, d7, k7, w7⟩
  have D7 := D6.trans d7
  step with one_spec D7.went.is as ⟨o, ho⟩
  step with Wires.repeat_spec c7 o len (by omega) as ⟨rep, hrep⟩
  have wr : Wired c7 m7 rep len.val fun _ => 1 := by
    have e : wv rep = Wv.rep m7.one len.val := ho ▸ hrep.1.symm
    refine ⟨hrep.1 ▸ hrep, e ▸ has_rep D7.went.fine.val_one _, e ▸ fun ⟨j, _, hj⟩ => ?_⟩
    simp [Wv.get, Wv.rep, (D7.went.fine.dealt _ le_rfl).1] at hj
  step with from_i64_spec as ⟨f1, hf1⟩
  step with half_const_spec as ⟨f2, hf2⟩
  step with mul_spec f1 f2 _ _ hf1 hf2 as ⟨f3, hf3⟩
  refine spec_bind (number_spec f3 _ hf3) fun by7 hby => ?_
  refine spec_bind (lane_spec D7.went.is D7.went.fine wr hby (sp.rest D7 (k' := len.val) (by omega)).1 _ rfl) ?_
  rintro ⟨sev, c8⟩ ⟨m8, d8, k8, w8⟩
  have D8 := D7.trans d8
  have p8 : m8.PreTake false len.val := by
    show _ ≤ _; rw [D8.taken.1, D8.went.grows.same.2.2.1]; simp [dealtKind]; omega
  refine spec_bind (mask_spec D8.went.is D8.went.fine .Plain len ((w6.went d7.went).went d8.went) (w7.went d8.went) (some sev)
    (Wired.of_holds w8 c8) n0 p8 (sp.rest D8 (by omega))) ?_
  rintro ⟨lc, c9⟩ ⟨m9, d9, k9, r9, h9⟩
  have D9 := D8.trans d9
  step with runs_const as ⟨i3, h3⟩
  step as ⟨i4, hi4⟩
  step as ⟨w3', hw3⟩
  step with runs_const as ⟨i5, h5⟩
  step as ⟨i6, hi6⟩
  step as ⟨w4', hw4⟩
  have e4 : i4.val = 21 := by omega
  have e6 : i6.val = 21 := by omega
  have p9 : m9.PreTake false len.val := by
    show _ ≤ _; rw [D9.taken.1, D9.went.grows.same.2.2.1]; simp [dealtKind]; omega
  have X21 : Wired c9 m9 w3' (1 * len.val) (after (len.val * (22 * b + 21)) X) := by
    rw [one_mul, hw3]; simp only [e4]; exact .of_holds ((hx 21 (by simp)).grows D9.went.grows) _
  have Y21 : Wired c9 m9 w4' (1 * len.val) (after (len.val * (22 * b + 21)) Y) := by
    rw [one_mul, hw4]; simp only [e6]; exact .of_holds ((hy 21 (by simp)).grows D9.went.grows) _
  refine spec_bind (mask_spec D9.went.is D9.went.fine .Plain len X21 Y21 none rfl n0 p9 (sp.rest D9 (by omega))) ?_
  rintro ⟨sg, c10⟩ ⟨m10, d10, k10, r10, h10⟩
  have T3 := D3.taken.1; have T8 := D8.taken.1; have T9 := D9.taken.1
  have C3 := D3.count.1; have C8 := D8.count.1; have C9 := D9.count.1
  simp only [dealtKind, Bool.false_eq_true, if_false, Nat.add_zero, Nat.zero_add, List.append_nil, List.nil_append, List.length_nil,
    List.length_append, List.length_map, List.length_range] at T3 T8 T9 C3 C8 C9 h4 h9 h10
  refine (spec_ok _).2 ⟨m10, (D9.trans d10).cast (by omega) ?_ (by simp [dealtKind]; omega) (by simp [dealtKind]), by
    rw [k10, k9, k8, k7, k6, k5, k4, k3, k2, k1], fun e he => ?_⟩
  · simp only [dealtKind, List.append_nil, List.nil_append, T3, T8, T9, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.append_assoc, sumLow, halfSigns, signAt, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, after, Pi.zero_apply, Nat.mul_zero, Nat.add_zero, Nat.mul_one, one_mul, List.range_one, List.map_cons,
      List.map_nil, Nat.zero_add, Nat.mul_two]
    congr 1
    · refine List.map_congr_left fun p _ => congrArg (·, _) (List.map_congr_left fun r hr => ?_)
      rw [(pair_at (List.mem_range.1 hr)).1, (pair_at (List.mem_range.1 hr)).2]
    congr 1
    refine List.map_congr_left fun p _ => congrArg₂ Prod.mk (List.map_congr_left fun r hr => ?_) ?_
    · rw [(pair_at (List.mem_range.1 hr)).1, (pair_at (List.mem_range.1 hr)).2]
    · rw [show (UScalar.hcast .I64 7#usize).val = 7 from Audit.hcast_small 7#usize (by simp)]; rfl
  · have he : e < 3 := by simpa using he
    obtain ⟨B4, r4⟩ := r4; obtain ⟨B9, r9⟩ := r9; obtain ⟨B10, r10⟩ := r10
    interval_cases e
    · refine ⟨congrArg Wv.listed r4, ?_⟩
      have := (h4.grows (((d5.trans d6).trans d7).trans d8 |>.trans d9 |>.trans d10).went.grows)
      show m10.Has (wv lb.values) _ _
      simpa only [T3, C3, Nat.mul_zero, Nat.add_zero] using this
    · exact ⟨congrArg Wv.listed r9, by show m10.Has (wv lc.values) _ _; simpa only [T8, C8, Nat.mul_one] using h9.grows d10.went.grows⟩
    · exact ⟨congrArg Wv.listed r10, by show m10.Has (wv sg.values) _ _; simpa only [T9, C9, Nat.mul_two, Nat.add_assoc] using h10⟩
end Refine.MoulinMajorityFull.PackedRun
