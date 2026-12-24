import Refine.SeedEngine.Proof.Check.BatchSmall
import Refine.SeedEngine.Proof.Check.BatchWeights
/-! # A small line with a dot or parts -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds} {x : Mem} {w : List R} {B : check.Big T} {s : store.Store}

theorem dot_lengths (now : ℕ → Vec) (l : Line × List R) : (dotLefts C now l).length = l.1.dot.elim 0 (fun d => d.inner.val * d.outer.val) ∧
    (dotRights C now l).length = l.1.dot.elim 0 fun d => d.inner.val * d.outer.val := by
  unfold dotLefts dotRights
  cases l.1.dot <;> simp [joinedLeft, joinedRight, read_facts]
/-- The weighted linear parts of the lanes of a dot. -/
def dotPlain (C : Checks R) (x : Mem) (l : Line × List R) : R := l.1.dot.elim 0 fun d => overLanes C.basis d C.pack l.2 (plain C x l.1)
/-- What add_small adds in the slot of the line. With levels a dot waits. -/
def own (C : Checks R) (x : Mem) (folded : Bool) (l : Line × List R) : R := if l.1.dot = none then rowSum C x (!folded) l else
  if folded then 0 else dotPlain C x l + dot (dotLefts C x.points l) (dotRights C x.points l)
/-- The dot and the parts of a small line are there. -/
structure More (C : Checks R) (P : Plan) (x : Mem) (n : ℕ) (L : Line) : Prop where
  dot : ∀ d ∈ L.dot, All.DotFits C P L d ∧ (x.points d.left.wire.val).There ∧ (x.points d.right.wire.val).There
  parts : ∀ a ∈ L.parts.val, IsWire P a.val C.small L.count.val ∧ (node P a.val).slot.val < n ∧ (x.points a.val).There

theorem parts_spec (h : BigLaws C good el B) (hP : All.Base P) (hs : Stands P s x) (L : Line) {n} (hL : Small C P x L) (hm : More C P x n L)
    (w sums : Slice T) {wl g} (hw : Are good el w.val wl) (hc : L.parts.val ≠ [] → upto L.count.val C.pack ≤ w.val.length)
    (hg : Tally good el sums.val n g) : check.add_small_loop B ⟨0#usize, L.parts.len⟩ P s L.ring L.count L.parts w sums ⦃ r =>
      Tally good el r.val n fun a => g a + partsIn C P x a (L, wl) ⦄ := by
  unfold check.add_small_loop
  refine index_loop _ (fun k (r : Slice T) => Tally good el r.val n fun a => g a + ((L.parts.val.take k).map fun b =>
    if (node P b.val).slot.val = a then ∑ i ∈ range L.count.val, rowWeight C (L, wl) i * entry C L (x.points b.val) i else 0).sum)
    _ _ _ _ (by simp) (by simpa using hg) ?_ ?_
  · intro k it it' y hk e hy
    have hk : k.val < L.parts.val.length := by simpa using hk
    obtain ⟨p1, p2, p3⟩ := hm.parts _ (List.getElem_mem hk)
    simp only [check.add_small_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k hk) fun a ea => spec_bind (linear_spec a) fun F ⟨f1, f2, f3⟩ => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k hk) fun a' ea' => ?_
    subst ea ea'
    refine spec_bind (node_at _ p1.1) fun N eN => spec_bind (plainLine_spec ..) fun L' eL => ?_
    subst eN eL
    have one : ∀ b ∈ formWires F, b = (L.parts.val[k.val]).val := fun b m => by simpa [formWires, f1, f2] using m
    refine spec_bind (hy.read _ p2) fun t ht => spec_bind (h.rows P s x hP hs _ w false ⟨hL.ring, hL.count,
      ⟨⟨by simp [f3], by simp [f1, cap], fun b m => one b m ▸ p1⟩, fun b m => one b m ▸ p3⟩, nofun, nofun, by simp [starWires, f3]⟩ hw.1
      (hc (List.ne_nil_of_length_pos (by omega)))) fun u hu => spec_bind (h.whole.plus' ht hu) fun v hv =>
      spec_bind (hy.write _ p2 hv) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.congr fun a _ => ?_⟩
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← add_assoc, hw.2]
    simp [plain, f2, rowWeight, entry]
  · intro it it' y e hy
    simp only [check.add_small_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [partsIn] using hy

theorem add_small_spec (W : Words64) (h : BigLaws C good el B) (hP : All.Base P) (hs : Stands P s x) {i n m} (hL : Small C P x (line P i))
    (fit : All.LineFits C P m (line P i)) (hm : More C P x n (line P i)) (w sums : Slice T) (folded alone : Bool) {wl g} (hw : Are good el w.val wl)
    (hc : takes C P i ≤ w.val.length) (hg : Tally good el sums.val n g) (hn : cellOf alone (line P i) < n) :
    check.add_small B P s (line P i) w (folded, alone) sums ⦃ r => Tally good el r.val n fun a =>
      g a + ((if cellOf alone (line P i) = a then own C x folded (line P i, wl) else 0) + partsIn C P x a (line P i, wl)) ⦄ := by
  have jn := joined_at W fit
  unfold check.add_small
  rw [takes, if_pos hL.ring] at hc
  generalize line P i = L at *
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r : Line × Usize => r.1 = L ∧ r.2.val = cellOf alone L) (by
    unfold cellOf slotOf
    split
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
    · refine (spec_ok _).2 ⟨rfl, ?_⟩
      cases L.slot <;> rfl) ?_
  rintro ⟨L', a⟩ ⟨e', e⟩
  dsimp only at e' e
  subst e'
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r : Slice T => Tally good el r.val n fun b => g b + if cellOf alone L' = b then own C x folded (L', wl) else 0) ?_
    fun r hr => spec_mono (parts_spec h hP hs L' hL hm w r hw (fun k => ?_) hr) fun _ h => h.congr fun _ _ => add_assoc ..
  · cases c : L'.dot with
    | none =>
      rw [c] at hc
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      refine spec_bind (hg.read a (e ▸ hn)) fun t ht => spec_bind (h.rows P s x hP hs L' w _ hL hw.1 hc) fun u hu =>
        spec_bind (h.whole.plus' ht hu) fun v hv => spec_mono (hg.write a (e ▸ hn) hv) fun r hr => ?_
      rw [e, hw.2] at hr
      simpa [rowSum, own, c] using hr
    | some d =>
      rw [c] at hc
      obtain ⟨k, t1, t2⟩ := hm.dot d c
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      cases folded
      · simp only [Bool.false_eq_true, if_false]
        refine spec_bind jn fun i1 _ => spec_bind jn fun i2 _ => ?_
        refine spec_bind (h.joined P s x hP hs L' d w _ _ hL c k t1 t2 hw.1 hc (by simp) (by simp)) ?_
        rintro ⟨u, y, z⟩ ⟨hu, hy, hz⟩
        rw [hw.2] at hu hy hz
        have hy := hy.are (x := []) are_nil
        have hz := hz.are (x := []) are_nil
        refine spec_bind (hg.read a (e ▸ hn)) fun t ht => spec_bind (h.whole.plus' ht hu) fun t1 h1 => ?_
        refine spec_bind (h.whole.dot' (a := y.deref) (b := z.deref) (by rw [deref_val]; exact hy) (by rw [deref_val]; exact hz)
          (by rw [deref_val, deref_val, hy.length, hz.length]; simp [dot_lengths])) fun t2 h2 => spec_bind (h.whole.plus' h1 h2) fun t3 h3 => ?_
        refine spec_bind (h.whole.wipe_vec y) fun _ _ => spec_bind (h.whole.wipe_vec z) fun _ _ => ?_
        rw [add_assoc] at h3
        refine spec_mono (hg.write a (e ▸ hn) h3) fun r hr => ?_
        rw [e] at hr
        simpa [own, dotPlain, c] using hr
      · exact (spec_ok _).2 (hg.congr fun _ _ => by simp [own, c])
  · cases c : L'.dot with
    | none => rwa [c] at hc
    | some d => exact absurd (hm.dot d c).1.alone.2.2.1 k

end Refine.SeedEngine.Batch.Check.Proof
