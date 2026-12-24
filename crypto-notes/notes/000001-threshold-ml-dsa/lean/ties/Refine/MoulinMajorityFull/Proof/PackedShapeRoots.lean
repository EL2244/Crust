import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.PortBytes
import Rust.MoulinMajorityFull.Funs.PackedRoots
import MoulinMajority.Proof.Packed.SizeForms
open Moulin Moulin.Proof
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
open Classical

def Rooted (x : Fp) : Prop := x ≠ 0 ∧ IsSquare x
def rootOr (x : Fp) : Fp := if Rooted x then sqrtLow x else 1
def invRootOr (x : Fp) : Fp := if Rooted x then (sqrtLow x)⁻¹ else 1
def firstBad (l : List Fp) : Option ℕ := l.findIdx? fun x => !decide (Rooted x)

def RootsAt (sq : List field.Fp) (n p : ℕ) (r : Slice field.Fp × Slice field.Fp × Usize) : Prop :=
  r.1.val.length = n ∧ r.2.1.val.length = n ∧
  (∀ i (h : i < p) (h1 : i < r.1.val.length) (h2 : i < r.2.1.val.length) (h3 : i < sq.length),
    FpOk r.1.val[i] ∧ FpOk r.2.1.val[i] ∧ fpOf r.1.val[i] = rootOr (fpOf sq[i]) ∧ fpOf r.2.1.val[i] = invRootOr (fpOf sq[i])) ∧
  r.2.2.val = ((firstBad ((sq.take p).map fpOf)).getD n)

theorem firstBad_succ (l : List Fp) {i : ℕ} (hi : i < l.length) :
    firstBad (l.take (i + 1)) = (firstBad (l.take i)).or (if Rooted l[i] then none else some i) := by
  unfold firstBad
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.findIdx?_append]
  have hl : (l.take i).length = i := by simp; omega
  by_cases h : Rooted l[i] <;> simp [h, List.findIdx?_cons, hl]

theorem firstBad_lt {l : List Fp} {j : ℕ} (h : firstBad l = some j) : j < l.length :=
  (List.findIdx?_eq_some_iff_findIdx_eq.1 h).1

theorem fp_eq_zero {f : field.Fp} (hf : FpOk f) : f = field.Fp.ZERO ↔ fpOf f = 0 := by
  unfold FpOk at hf; unfold fpOf field.Fp.ZERO
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · rintro rfl; simp
  · intro h
    have : f.val = 0 := Nat.eq_zero_of_dvd_of_lt h hf
    exact (UScalar.eq_equiv _ _).2 (by simpa using this)

theorem pk_inv_root_ne_zero {x : Fp} (h0 : x ≠ 0) (hs : IsSquare x) : (sqrtLow x)⁻¹ ≠ 0 := by
  obtain ⟨y, rfl⟩ := hs
  have hy0 : y ≠ 0 := by rintro rfl; simp at h0
  have ex : ∃ s : Fp, 2 * s.val < P ∧ s * s = y * y := by
    by_cases hy : 2 * y.val < P
    · exact ⟨y, hy, rfl⟩
    · refine ⟨-y, ?_, by ring⟩
      rw [ZMod.neg_val, if_neg hy0]; have := ZMod.val_lt y; simp only [P] at *; omega
  have hr := Classical.epsilon_spec ex
  change 2 * (sqrtLow (y * y)).val < P ∧ sqrtLow (y * y) * sqrtLow (y * y) = y * y at hr
  refine inv_ne_zero fun e => h0 ?_
  rw [← hr.2, e, mul_zero]

theorem over_zero {x : Fp} : (invRootOf x).getD 0 = 0 ↔ ¬ Rooted x := by
  unfold invRootOf Rooted
  split_ifs with h
  · simp only [Option.getD_some]
    exact ⟨fun e => absurd e (pk_inv_root_ne_zero h.1 h.2), fun e => absurd h e⟩
  · simp [h]

theorem rootsAt_step {sq : List field.Fp} {n : ℕ} (hn : sq.length = n) {i : Usize} (hi : i.val < n)
    {r v : Slice field.Fp} {fi : Usize} (I : RootsAt sq n i.val (r, v, fi)) {a b : field.Fp} (ha : FpOk a) (hb : FpOk b)
    (hra : fpOf a = rootOr (fpOf sq[i.val])) (hrb : fpOf b = invRootOr (fpOf sq[i.val])) {fi' : Usize}
    (hf : fi'.val = (firstBad ((sq.take (i.val + 1)).map fpOf)).getD n) :
    RootsAt sq n (i.val + 1) (r.set i a, v.set i b, fi') := by
  obtain ⟨hr, hv, hset, -⟩ := I
  refine ⟨by simp [hr], by simp [hv], ?_, hf⟩
  intro j hj h1 h2 h3
  by_cases e : j = i.val
  · subst e; simp [ha, hb, hra, hrb]
  · have hj' : j < i.val := by omega
    simp only [Slice.set_val_eq, List.getElem_set, if_neg (Ne.symm e)]
    exact hset j hj' (by simpa using h1) (by simpa using h2) h3

theorem roots_loop_spec (sq rt inv : Slice field.Fp) (ov : alloc.vec.Vec field.Fp) (first : Usize)
    (hok : ∀ x ∈ sq.val, FpOk x) (hov : ov.val.map fpOf = sq.val.map (fun x => (invRootOf (fpOf x)).getD 0))
    (hovk : ∀ u ∈ ov.val, FpOk u) (h0 : RootsAt sq.val sq.val.length 0 (rt, inv, first)) :
    packed.roots.roots_loop ⟨0#usize, Slice.len sq⟩ sq rt inv ov first ⦃ y => RootsAt sq.val sq.val.length sq.val.length y ⦄ := by
  have hlo : ov.val.length = sq.val.length := by simpa using congrArg List.length hov
  unfold packed.roots.roots_loop
  refine span_loop _ (fun p y => RootsAt sq.val sq.val.length p y) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro i it it' ⟨r, v, fi⟩ hi e I
    have hi' : i.val < sq.val.length := by simpa using hi
    obtain ⟨hr, hv, hset, hfi⟩ := I
    simp only [packed.roots.roots_loop.body, e, bind_tc_ok]
    have hoi : i.val < ov.val.length := by omega
    have hgo : FpOk ov.val[i.val] := hovk _ (List.getElem_mem _)
    have hgs : FpOk sq.val[i.val] := hok _ (List.getElem_mem _)
    have hvo : fpOf ov.val[i.val] = (invRootOf (fpOf sq.val[i.val])).getD 0 := by
      have := congrArg (·[i.val]?) hov
      simp [List.getElem?_eq_getElem hoi, List.getElem?_eq_getElem hi'] at this; exact this
    have fb := firstBad_succ (sq.val.map fpOf) (i := i.val) (by simpa using hi')
    rw [← List.map_take, ← List.map_take] at fb
    simp only [List.getElem_map] at fb
    have hlt : ∀ j, firstBad ((sq.val.take i.val).map fpOf) = some j → j < i.val := fun j h => by
      have := firstBad_lt h; simp at this; omega
    step as ⟨f, hf1⟩
    simp only [field.Fp.Insts.CoreCmpPartialEqFp.eq, bind_tc_ok]
    have hfo : FpOk f := hf1 ▸ hgo
    split
    · rename_i hz
      have hz' : fpOf f = 0 := (fp_eq_zero hfo).1 (by simpa using hz)
      have hbad : ¬ Rooted (fpOf sq.val[i.val]) := over_zero.1 (by rw [← hvo, ← hf1]; exact hz')
      have h1 : fpOf field.Fp.ONE = rootOr (fpOf sq.val[i.val]) := by rw [fp_one_val, rootOr, if_neg hbad]
      have h2 : fpOf field.Fp.ONE = invRootOr (fpOf sq.val[i.val]) := by rw [fp_one_val, invRootOr, if_neg hbad]
      rw [if_neg hbad] at fb
      step as ⟨x1, back1, _, hb1⟩
      step as ⟨x2, back2, _, hb2⟩
      subst hb1 hb2
      split
      · rename_i he
        refine ⟨_, rfl, rootsAt_step rfl hi' ⟨hr, hv, hset, hfi⟩ fp_one_ok fp_one_ok h1 h2 ?_⟩
        · rw [fb]
          have : firstBad ((sq.val.take i.val).map fpOf) = none := by
            cases hc : firstBad ((sq.val.take i.val).map fpOf) with
            | none => rfl
            | some j =>
              exfalso
              have hj := hlt j hc
              have h3 : fi.val = j := by rw [show fi.val = _ from hfi, hc]; rfl
              have h4 : fi.val = sq.val.length := by rw [he]; simp
              omega
          rw [this]; rfl
      · rename_i he
        refine ⟨_, rfl, rootsAt_step rfl hi' ⟨hr, hv, hset, hfi⟩ fp_one_ok fp_one_ok h1 h2 ?_⟩
        · rw [fb]
          cases hc : firstBad ((sq.val.take i.val).map fpOf) with
          | none =>
            rw [hc] at hfi; simp only [Option.getD_none] at hfi
            exact absurd ((UScalar.eq_equiv _ _).2 (by rw [hfi, Slice.len_val])) he
          | some j => rw [hc] at hfi; simpa using hfi
    · rename_i hz
      have hz' : fpOf f ≠ 0 := fun e => hz (by simpa using (fp_eq_zero hfo).2 e)
      have hgood : Rooted (fpOf sq.val[i.val]) := by
        by_contra hb; exact hz' (by rw [hf1, hvo]; exact over_zero.2 hb)
      rw [if_pos hgood] at fb
      step as ⟨f1, hf1'⟩
      step as ⟨f2, hf2⟩
      subst hf1' hf2
      step as ⟨f3, hf3ok, hf3⟩
      step as ⟨s, hs⟩
      step as ⟨f4, hf4⟩
      step as ⟨s1, hs1⟩
      subst hs hs1 hf4
      refine ⟨_, rfl, rootsAt_step rfl hi' ⟨hr, hv, hset, hfi⟩ hf3ok hgo ?_ ?_ ?_⟩
      · have hg' : fpOf sq.val[i.val] ≠ 0 ∧ IsSquare (fpOf sq.val[i.val]) := hgood
        rw [hf3, hvo]; unfold rootOr invRootOf Rooted
        rw [if_pos hg', if_pos hg', Option.getD_some, mul_comm]
        exact Exec.root_of hg'
      · have hg' : fpOf sq.val[i.val] ≠ 0 ∧ IsSquare (fpOf sq.val[i.val]) := hgood
        rw [hvo]; unfold invRootOr invRootOf Rooted
        rw [if_pos hg', if_pos hg', Option.getD_some]
      · rw [fb, Option.or_none]; exact hfi
  · rintro it it' y e h
    simp only [packed.roots.roots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

@[step] theorem roots_spec (sq rt inv : Slice field.Fp) (h1 : rt.val.length = sq.val.length)
    (h2 : inv.val.length = sq.val.length) (hok : ∀ x ∈ sq.val, FpOk x) :
    packed.roots.roots sq rt inv ⦃ y =>
      y.2.1.val.length = sq.val.length ∧ y.2.2.val.length = sq.val.length ∧
      (∀ i (h1 : i < y.2.1.val.length) (h2 : i < y.2.2.val.length) (h3 : i < sq.val.length),
        FpOk y.2.1.val[i] ∧ FpOk y.2.2.val[i] ∧ fpOf y.2.1.val[i] = rootOr (fpOf sq.val[i]) ∧
          fpOf y.2.2.val[i] = invRootOr (fpOf sq.val[i])) ∧
      (y.1 = .Ok () ↔ firstBad (sq.val.map fpOf) = none) ∧
      ∀ e, y.1 = .Err e → firstBad (sq.val.map fpOf) = some e.val ⦄ := by
  have e1 : Slice.len rt = Slice.len sq := (UScalar.eq_equiv _ _).2 (by simp [h1])
  have e2 : Slice.len inv = Slice.len sq := (UScalar.eq_equiv _ _).2 (by simp [h2])
  unfold packed.roots.roots
  simp only [e1, e2, massert, if_true, bind_tc_ok]
  step with inverse_roots_spec sq hok as ⟨ov, hov, hovk⟩
  step with roots_loop_spec sq rt inv ov (Slice.len sq) hok hov hovk ⟨h1, h2, by simp, by simp [firstBad]⟩ as ⟨r, v, fi, hy⟩
  unfold RootsAt at hy
  obtain ⟨hr, hv, hset, hfi⟩ := hy
  simp only at hr hv hset hfi
  rw [List.take_of_length_le (le_refl _)] at hfi
  have hvals : ∀ i (h1 : i < r.val.length) (h2 : i < v.val.length) (h3 : i < sq.val.length),
      FpOk r.val[i] ∧ FpOk v.val[i] ∧ fpOf r.val[i] = rootOr (fpOf sq.val[i]) ∧ fpOf v.val[i] = invRootOr (fpOf sq.val[i]) :=
    fun i h1 h2 h3 => hset i h3 h1 h2 h3
  have hlen : (Slice.len sq).val = sq.val.length := by simp
  split
  · rename_i hlt
    have hlt' : fi.val < sq.val.length := by rw [← hlen]; exact hlt
    have hs : firstBad (sq.val.map fpOf) = some fi.val := by
      cases hc : firstBad (sq.val.map fpOf) with
      | none => rw [hc] at hfi; simp at hfi; omega
      | some j => rw [hc] at hfi; simp at hfi; rw [hfi]
    refine (spec_ok _).2 ⟨hr, hv, hvals, Iff.intro (fun e => by cases e) (fun e => by rw [hs] at e; cases e), fun e he => ?_⟩
    cases he; exact hs
  · rename_i hge
    have hge' : ¬ fi.val < sq.val.length := by rw [← hlen]; exact hge
    have hs : firstBad (sq.val.map fpOf) = none := by
      cases hc : firstBad (sq.val.map fpOf) with
      | none => rfl
      | some j =>
        have := firstBad_lt hc; rw [hc] at hfi; simp at hfi this; omega
    exact (spec_ok _).2 ⟨hr, hv, hvals, Iff.intro (fun _ => hs) (fun _ => rfl), fun e he => by cases he⟩
end Refine.MoulinMajorityFull.Packed
