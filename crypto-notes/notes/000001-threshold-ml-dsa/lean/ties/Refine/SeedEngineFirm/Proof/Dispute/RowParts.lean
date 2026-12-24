import Refine.SeedEngineFirm.Proof.Dispute.Reads
/-! # The parts of a row by slot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem unwrap_val (s : Option Usize) : (core.option.Option.unwrap_or s 0#usize).val = s.elim 0 (·.val) := by cases s <;> rfl
section Values
variable {P : Plan} (A : Algebra C P)
include A
theorem pt_zero {a : Array U64 8#usize} : C.IsPt a 0 ↔ nats a.val = List.replicate 8 0 := by
  have e : List.replicate C.parts 0 ++ List.replicate (8 - C.parts) 0 = List.replicate 8 0 := by
    rw [List.replicate_append_replicate, Nat.add_sub_cancel' A.shape.2.1]
  refine ⟨fun ⟨l, h, h'⟩ => ?_, fun h => ⟨_, A.zero.1, h.trans e.symm⟩⟩
  rw [h', ← A.coords l 0 h, A.coords _ 0 A.zero.1, e]
theorem isValue_iff {w : Prop} {a y} : IsValue C w a y ↔ C.Is a.whole y ∧ C.IsPt a.small (if w then 0 else y) := by
  unfold IsValue
  split <;> simp [pt_zero A]
end Values
/-- The default value is zero in both forms. -/
theorem value_default {P : Plan} (L : Laws C P I) : ∃ z, sums.Value.Insts.CoreDefaultDefault.default
    I.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst = ok z ∧ ∀ w, IsValue C w z 0 := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  refine ⟨⟨Array.repeat 8#usize 0#u64, z⟩, by simp [sums.Value.Insts.CoreDefaultDefault.default, hz, core.default.DefaultArray.default]; rfl, fun w => ?_⟩
  rw [isValue_iff L.toAlgebra, ite_self, pt_zero L.toAlgebra]
  exact ⟨zero, by simp [nats]⟩
theorem value_clone {P : Plan} (L : Laws C P I) (a : sums.Value T) :
    sums.Value.Insts.CoreCloneClone.clone I.checkBigInst.WholeInst.coremarkerCopyInst.cloneInst a = ok a := by
  have : core.array.CloneArray.clone core.clone.CloneU64 a.small = ok a.small := by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a.small fun _ _ => rfl); exact e
  simp [sums.Value.Insts.CoreCloneClone.clone, this, L.whole.clone]

/-- n values that read g. -/
def Vals (C : Dead R T) (w : Prop) (l : List (sums.Value T)) (n : ℕ) (g : ℕ → R) : Prop :=
  l.length = n ∧ ∀ i (h : i < l.length), IsValue C w l[i] (g i)
theorem Vals.set {w l n g g'} (h : Vals C w l n g) {s a} (ha : IsValue C w a (g' s)) (e : ∀ i, i ≠ s → g' i = g i) : Vals C w (l.set s a) n g' := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.getElem_set]
  split
  · next k => exact k ▸ ha
  · next k => rw [e i (Ne.symm k)]; exact h.2 i _
theorem Vals.rel {w l n g} (h : Vals C w l n g) : List.Forall₂ (IsValue C w) l ((List.range n).map g) :=
  List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 _ => by simpa using h.2 i h1⟩
theorem Vals.of {w l n g} (h : List.Forall₂ (IsValue C w) l ((List.range n).map g)) : Vals C w l n g :=
  ⟨by simpa using h.length_eq, fun i hi => by
    simpa using (List.forall₂_iff_get.1 h).2 i hi (by rw [← h.length_eq]; exact hi)⟩
theorem value_at {w} {l : List (sums.Value T)} {y} (h : List.Forall₂ (IsValue C w) l y) {i} (hi : i < l.length) : IsValue C w l[i] (y.getD i 0) := by
  have h2 : i < y.length := h.length_eq ▸ hi
  rw [List.getD_eq_getElem _ _ h2]
  exact (List.forall₂_iff_get.1 h).2 i hi h2

theorem linear_slot {P : Plan} (hP : Framed P) {L : Line} (h : Slots.LineOk P L) (i : ℕ) : ∀ a ∈ (linear P L i).map (·.2), a.2 < P.terms.slots.val := by
  obtain ⟨-, -, s3, s4, -⟩ := line_sizes hP h
  intro a ha
  rw [(linear_eq P L i).2] at ha
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList, List.mem_range] at ha
  rcases ha with (⟨w, hw, k, hk, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · have g := (s4 w hw).2.2
    split at hk
    · next e => rw [if_pos e] at g; simp [e]; omega
    · dsimp only; omega
  · exact (h.2.2.1 w hw).2.1
  · exact s3

theorem parts_on {P : Plan} (W : Words64) (A : Laws C P I) (hP : Framed P) {L : Line} (ok : Slots.LineOk P L) {i r} (hd : IsReads P L i r) {w}
    {c : Slice (sums.Value T)} {y} (hc : List.Forall₂ (IsValue C w) c.val y) (hl : y.length = (reads P L i).length) :
    rows.parts I P.terms L r c ⦃ x => Vals C w x.val P.terms.slots.val (partOf P L i y) ⦄ := by
  have big := umax W
  obtain ⟨z, hz, zero⟩ := value_default A
  have pl := pairs_le hP ok i
  have ll := linear_le hP ok i
  have s3 := (line_sizes hP ok).2.2.1
  have len : c.val.length = 2 * r.pairs.val + r.linear.val.length := by
    rw [hc.length_eq, hl, reads, List.length_append, both_length, hd.2.1, ← List.length_map (f := fun a : Bool × Usize => (a.1, a.2.val)), hd.2.2]; simp
  have ln : r.linear.val.length = (linear P L i).length := by simpa using congrArg List.length hd.2.2
  rw [← hd.2.1] at pl
  unfold rows.parts
  simp only [A.rings.1, hz, lift, bind_tc_ok]
  refine spec_bind (A.base hP.terms _ rfl) fun base hb => ?_
  have S := A.smalls hP.terms base hb
  have val {a y} := isValue_iff A.toAlgebra (w := w) (a := a) (y := y)
  generalize es : core.option.Option.unwrap_or L.slot 0#usize = s
  have es : s.val = L.slot.elim 0 (·.val) := es ▸ unwrap_val _
  refine spec_bind (fromElem_spec _ z (value_clone A z) _) fun o ho => ?_
  refine spec_bind (index_loop _ (fun k x => Vals C w x.val P.terms.slots.val fun t =>
    if s.val = t then ∑ k ∈ range k, y.getD (2 * k) 0 * y.getD (2 * k + 1) 0 else 0) (fun x => Vals C w x.val P.terms.slots.val fun t =>
    if s.val = t then ∑ k ∈ range r.pairs.val, y.getD (2 * k) 0 * y.getD (2 * k + 1) 0 else 0) _ _ o (by simp)
    ⟨by simp [ho], fun i hi => by simp [ho, zero]⟩ ?_ ?_) fun o1 h1 => ?_
  · intro k it it' x hk e hx
    have := hx.1
    simp only [rows.parts_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨p, hp⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨q, hq⟩
    step as ⟨v, hv⟩
    have vp := val.1 (hp ▸ value_at hc (i := a.val) (by omega))
    have vq := val.1 (hq ▸ value_at hc (i := a2.val) (by omega))
    have vv := val.1 (hv ▸ hx.2 s.val (by omega))
    simp only [if_true] at vv
    rw [ha] at vp
    rw [ha2, ha1] at vq
    refine spec_bind (S.mul _ _ _ _ (S.near _ _ vp.2) (S.near _ _ vq.2)) fun m hm => ?_
    refine spec_bind (S.add _ _ _ _ (S.near _ _ vv.2) (S.near _ _ hm)) fun n hn => ?_
    step as ⟨v1, bk, hv1, hbk⟩
    subst hbk
    step as ⟨v2, hv2⟩
    refine spec_bind (A.whole.times' vp.1 vq.1) fun t1 g1 => ?_
    have e2 : v2 = { v with small := n } := by simp [hv2, hv1, hv]
    refine spec_bind (A.whole.plus' (a := v2.whole) (by rw [e2]; exact vv.1) g1) fun t2 g2 => ?_
    step as ⟨v3, bk, hv3, hbk⟩
    subst hbk
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.set_set]
    refine hx.set (val.2 ⟨by simpa [sum_range_succ, Field.Is, Is] using g2, ?_⟩) fun i k => by simp [Ne.symm k]
    have : v3.small = n := by simp [hv3]
    dsimp only
    rw [this]
    by_cases k : w <;> simpa [k, sum_range_succ] using hn
  · intro it it' x e hx
    simp only [rows.parts_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
  refine index_loop _ (fun k x => Vals C w x.val P.terms.slots.val fun t =>
    (if s.val = t then ∑ k ∈ range r.pairs.val, y.getD (2 * k) 0 * y.getD (2 * k + 1) 0 else 0) + (((linear P L i).take k).mapIdx fun k a =>
      if a.2.2 = t then (if a.2.1 then -1 else 1) * y.getD (2 * r.pairs.val + k) 0 else 0).sum) _ _ _ o1 (by simp) (by simpa using h1) ?_ ?_
  · intro k it it' x hk e hx
    have := hx.1
    have hk : k.val < r.linear.val.length := by simpa using hk
    have hk' : k.val < (linear P L i).length := ln ▸ hk
    simp only [rows.parts_loop1.body, e, bind_tc_ok]
    step as ⟨lt, hp⟩
    obtain ⟨less, t⟩ := lt
    have ek : (less, t.val) = (linear P L i)[k.val].2 := by
      have := congrArg (·[k.val]?) hd.2.2
      simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', ← hp] using this
    have : t.val < P.terms.slots.val := linear_slot hP ok i (less, t.val) (ek ▸ List.mem_map_of_mem (List.getElem_mem hk'))
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨q, hq⟩
    have vq := hq ▸ value_at hc (i := a1.val) (by omega)
    rw [ha1, ha] at vq
    refine spec_bind (Pₘ := fun x1 => IsValue C w x1 (-((if less then -1 else 1) * y.getD (2 * r.pairs.val + k.val) 0))) ?_ fun x1 g1 => ?_
    · cases less
      · simp only [hz, bind_tc_ok, Bool.false_eq_true, if_false]
        exact spec_mono (value_minus A hP.terms hb (zero w) vq) fun _ g => by simpa using g
      · simpa using vq
    step as ⟨v, hv⟩
    refine spec_bind (value_minus A hP.terms hb (hv ▸ hx.2 t.val (by omega)) g1) fun v2 g2 => ?_
    step as ⟨v3, bk, hv3, hbk⟩
    subst hbk
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem hk', List.mapIdx_concat, List.sum_append, ← ek]
    refine hx.set ?_ fun i k => by simp [Ne.symm k]
    simpa [Nat.min_eq_left hk'.le, add_assoc] using g2
  · intro it it' x e hx
    simp only [rows.parts_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ln, List.take_length, hd.2.1, es] at hx
    exact hx
theorem parts_spec (h : On C I u b) {k : ℕ} (hk : k < b.P.lines.val.length) (_ : classOf (line b.P k).ring = C.cls) {i r}
    (_ : i < (line b.P k).count.val) (hd : IsReads b.P (line b.P k) i r) {c : Slice (sums.Value T)} {y}
    (hc : List.Forall₂ (IsValue C (IsWhole (line b.P k).ring)) c.val y) (hl : y.length = (reads b.P (line b.P k) i).length) :
    rows.parts I b.P.terms (line b.P k) r c ⦃ x => List.Forall₂ (IsValue C (IsWhole (line b.P k).ring)) x.val
      ((List.range b.P.terms.slots.val).map (partOf b.P (line b.P k) i y)) ⦄ :=
  spec_mono (parts_on h.words h.laws h.facts.plan.1.toFramed (h.facts.lines k hk).1 hd hc hl) fun _ => Vals.rel

end Refine.SeedEngineFirm.Dispute
