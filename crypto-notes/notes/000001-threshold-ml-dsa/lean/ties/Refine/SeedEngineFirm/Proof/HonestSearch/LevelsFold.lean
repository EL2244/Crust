import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsRows
import Refine.SeedEngineFirm.Proof.Dispute.Reach
/-! # The claims of a true preparer through the levels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
open Honest.Track (Sited)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

/-- The kept values of level l, and the claim of slot s after l levels. -/
def keptIn (C : Dead R T) (v : View R) (l : ℕ) : List R := C.values (keptAt v.P v.x (nats v.t.levels.val)[l]!)
def stage (C : Dead R T) (v : View R) (s : ℕ) : ℕ → Check.Parts R
  | 0 => slotClaim C v s
  | l + 1 => (stage C v s l).next C.toChecks (Slots.blocks v.t l) (v.t.split && l == 0) (if s = 0 then keptIn C v l else []) (v.z l)
/-- What the preparer has replayed, by stages. -/
theorem replay_stage (h : Faithful C v o log) : let n := v.t.levels.val.length; let w := C.weight v.P.terms v.P.parties.wide.val o.me
    (∀ s < v.P.terms.slots.val, o.replay.first.getD s 0 = (slotClaim C v s).z ∧ o.replay.x.getD s 0 = (stage C v s n).xw.getD 0 0 ∧
      o.replay.y.getD s 0 = (stage C v s n).yw.getD 0 0 ∧ o.replay.rows.getD s 0 = if v.t.lasts.val = [] then (stage C v s n).error C.toChecks else
        ((Slots.lastsIn v.t s).map fun a => Slots.opened C.toField v.P v.x a * ((stage C v s n).laid C.toChecks 1).Y () 0).sum - (stage C v s n).z) ∧
    o.replay.first.length = v.P.terms.slots.val ∧ (∀ l < n, ∀ m < 2 * Slots.blocks v.t l - 2, (o.replay.levels.getD l []).getD m 0 =
      ∑ s ∈ range v.P.terms.slots.val, ((stage C v s l).values C.toChecks (Slots.blocks v.t l)).getD m 0 * (w s * Ring.inverse (w 0))) ∧
    (v.t.lasts.val = [] → v.t.rows.val ≠ [] → o.replay.terms.getD 0 0 =
      Slots.blinded C.toField v.P v.x o.me v.t.rows.val fun s => if s < v.P.terms.slots.val then o.replay.rows.getD s 0 else 0) := by
  obtain ⟨σ, h0, h1, e⟩ := h.replay
  have k : ∀ l ≤ v.t.levels.val.length, (σ l).length = v.P.terms.slots.val ∧ ∀ s < v.P.terms.slots.val, ∃ p, (σ l)[s]? = some p ∧
      p v.x.points = stage C v s l := fun l => by
    induction l with
    | zero => exact fun _ => ⟨by simp [h0], fun s hs => ⟨_, by simp [h0, hs], rfl⟩⟩
    | succ l ih =>
      intro hl
      obtain ⟨a, b⟩ := ih (by omega)
      refine ⟨by simp [h1 l hl, Slots.next, a], fun s hs => ?_⟩
      obtain ⟨p, ep, hp⟩ := b s hs
      exact ⟨_, by rw [h1 l hl, Slots.next, List.getElem?_mapIdx, ep]; rfl, by simp only [ite_self, hp, stage, keptIn]⟩
  have g (f : ℕ → R) {s} (hs : s < v.P.terms.slots.val) : ((List.range v.P.terms.slots.val).map f).getD s 0 = f s := by rw [getD_range_map, if_pos hs]
  rw [e]
  refine ⟨fun s hs => ?_, by simp [Slots.replay], fun l hl m hm => ?_, fun e1 e2 => ?_⟩
  · obtain ⟨p0, e0, k0⟩ := (k 0 (by omega)).2 s hs
    obtain ⟨p, ep, kp⟩ := (k _ le_rfl).2 s hs
    simp only [Slots.replay, g _ hs, Slots.claimed, Slots.rowsAt, Slots.right, e0, ep, Option.elim_some, k0, kp, stage, and_self]
  · simp only [Slots.replay]
    rw [List.getD_eq_getElem ((List.range _).map _) _ (by simpa using hl), List.getElem_map, List.getElem_range, Slots.values, getD_range_map, if_pos hm,
      Honest.Track.sum_mapIdx, (k l hl.le).1]
    exact sum_congr rfl fun s hs => by obtain ⟨p, ep, kp⟩ := (k l hl.le).2 s (mem_range.1 hs); rw [ep, Option.elim_some, kp]
  · simp only [Slots.replay, Slots.terms, e1, List.map_nil, List.nil_append, if_neg e2, List.singleton_append, List.getD_cons_zero]
    congr 1
    funext s
    split
    · rw [g _ ‹_›]
    · rw [Slots.rowsAt, if_pos e1, List.getElem?_eq_none (by rw [(k _ le_rfl).1]; omega)]; rfl

/-! ## X and Y are linear in the first entries -/
/-- The list a is the sum of the lists e k times u k. -/
def Comb (n : ℕ) (u : ℕ → R) (a : List R) (e : ℕ → List R) : Prop :=
  (∀ k, (e k).length = a.length) ∧ ∀ i, a.getD i 0 = ∑ k ∈ range n, (e k).getD i 0 * u k
theorem Comb.blend {n u a e} (h : Comb (R := R) n u a e) (w : List R) (B : ℕ) : Comb n u (blend w B a) fun k => blend w B (e k) := by
  refine ⟨fun k => by simp, fun i => ?_⟩
  by_cases c : i < B
  · simp only [blend_getD _ _ c, h.2, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · have z : ∀ l : List R, (Check.blend w B l).getD i 0 = 0 := fun l => List.getD_eq_default _ _ (by simp; omega)
    simp only [z, zero_mul, sum_const_zero]
theorem Comb.append {n u a b e f} (h : Comb (R := R) n u a e) (k : Comb n u b f) : Comb n u (a ++ b) fun j => e j ++ f j := by
  refine ⟨fun j => by simp [h.1, k.1], fun i => ?_⟩
  by_cases c : i < a.length
  · rw [List.getD_append _ _ _ _ c, h.2]
    exact sum_congr rfl fun j _ => by rw [List.getD_append _ _ _ _ (h.1 j ▸ c)]
  · rw [List.getD_append_right _ _ _ _ (by omega), k.2]
    exact sum_congr rfl fun j _ => by rw [List.getD_append_right _ _ _ _ (by rw [h.1]; omega), h.1]
theorem comb_folded {n u} {p : Check.Parts R} {e : ℕ → Check.Parts R} (h1 : Comb n u p.xs fun k => (e k).xs) (h2 : Comb n u p.xw fun k => (e k).xw) :
    ∀ l, (Comb n u (folded C v p l).xs fun k => (folded C v (e k) l).xs) ∧ Comb n u (folded C v p l).xw fun k => (folded C v (e k) l).xw
  | 0 => ⟨h1, h2⟩
  | l + 1 => by
    obtain ⟨a, b⟩ := comb_folded h1 h2 l
    simp only [folded]
    cases (v.t.split && l == 0)
    · simp only [next_joined, Check.Parts.near, Check.Parts.far, a.1, b.1]
      exact ⟨⟨fun _ => rfl, by simp⟩, (a.blend ..).append (b.blend ..)⟩
    · simp only [next_apart, Check.Parts.near, Check.Parts.far, a.1, b.1]
      exact ⟨a.blend .., b.blend ..⟩
theorem folded_reach (p : Check.Parts R) : (folded C v p v.t.levels.val.length).xw.getD 0 0 =
    ∑ k ∈ range (p.xs.length + p.xw.length), reach C v p.xs.length p.xw.length k * (p.xs ++ p.xw).getD k 0 := by
  have one (a n : ℕ) (l : List R) (hl : l.length = n) (ha : a + n ≤ p.xs.length + p.xw.length) (e : ∀ i < n, (p.xs ++ p.xw).getD (a + i) 0 = l.getD i 0) :
      Comb (p.xs.length + p.xw.length) ((p.xs ++ p.xw).getD · 0) l fun k => (List.range' a n).map fun i => if i = k then (1 : R) else 0 := by
    refine ⟨fun k => by simp [hl], fun i => ?_⟩
    by_cases c : i < n
    · simp only [List.range'_eq_map_range, List.map_map, getD_range_map, if_pos c, Function.comp, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq, if_pos (mem_range.2 (by omega)), e i c]
    · simp only [List.getD_eq_default _ _ (show l.length ≤ i by omega), List.range'_eq_map_range, List.map_map, getD_range_map, if_neg c, zero_mul,
        sum_const_zero]
  exact (comb_folded (e := fun k => ⟨_, _, _, _, 0⟩) (one 0 _ p.xs rfl (by omega) fun i hi => by rw [zero_add, List.getD_append _ _ _ _ hi])
    (one _ _ p.xw rfl le_rfl fun i _ => by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]) _).2.2 0
/-- X and Y change places. -/
def turned (p : Check.Parts R) : Check.Parts R := ⟨p.ys, p.xs, p.yw, p.xw, p.z⟩
theorem stage_folded (s : ℕ) (h1 : (slotClaim C v s).xs.length = (slotClaim C v s).ys.length) (h2 : (slotClaim C v s).xw.length = (slotClaim C v s).yw.length) :
    ∀ l, let p := stage C v s l; let a := folded C v (slotClaim C v s) l; let b := folded C v (turned (slotClaim C v s)) l
      (p.xs = a.xs ∧ p.xw = a.xw) ∧ (p.ys = b.xs ∧ p.yw = b.xw) ∧ p.xs.length = p.ys.length ∧ p.xw.length = p.yw.length
  | 0 => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h1, h2⟩
  | l + 1 => by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := stage_folded s h1 h2 l
    simp only [stage, folded]
    cases (v.t.split && l == 0) <;> simp [next_joined, next_apart, Check.Parts.near, Check.Parts.far, ← a1, ← a2, ← b1, ← b2, c1, c2]

/-! ## Lengths -/
theorem sum_lines (P : Plan) (f : Line → ℕ) (s : ℕ) : ∀ (l : List ℕ) (g : ℕ → List R), (((l.mapIdx fun k i => (line P i, g k)).filter (inSlot s)).map (f ·.1)).sum =
    ((l.filter fun i => (line P i).slot.elim 0 (·.val) = s).map fun i => f (line P i)).sum
  | [], _ => rfl
  | i :: l, g => by
    have := sum_lines P f s l fun k => g (k + 1)
    by_cases c : (line P i).slot.elim 0 (·.val) = s
    · rw [List.mapIdx_cons, List.filter_cons_of_pos (by simpa [inSlot] using c), List.filter_cons_of_pos (by simpa using c)]
      simp only [List.map_cons, List.sum_cons, this]
    · rw [List.mapIdx_cons, List.filter_cons_of_neg (by simpa [inSlot] using c), List.filter_cons_of_neg (by simpa using c), this]
theorem sum_small (f : Line → ℕ) (s : ℕ) : (((smallLines C v).filter (inSlot s)).map (f ·.1)).sum =
    (((nats v.t.small.val).filter fun i => (line v.P i).slot.elim 0 (·.val) = s).map fun i => f (line v.P i)).sum := by
  have : smallLines C v = (nats v.t.small.val).mapIdx fun k i => (line v.P i, v.w.drop (Slots.before C.toField v.P v.t k)) :=
    List.ext_getElem (by simp [Slots.smalls]) fun k h1 h2 => by
      have hk : k < v.t.small.val.length := by simpa using h2
      simp [Slots.smalls, Slots.weighed, Slots.order_small hk, nats]
  rw [this, sum_lines]
theorem sum_whole (f : Line → ℕ) (s : ℕ) : (((wholeLines C v).filter (inSlot s)).map (f ·.1)).sum =
    (((nats v.t.whole.val).filter fun i => (line v.P i).slot.elim 0 (·.val) = s).map fun i => f (line v.P i)).sum := by
  have : wholeLines C v = (nats v.t.whole.val).mapIdx fun k i => (line v.P i, v.w.drop (Slots.before C.toField v.P v.t (v.t.small.val.length + k))) :=
    List.ext_getElem (by simp [Slots.wholes]) fun k h1 h2 => by
      have hk : k < v.t.whole.val.length := by simpa using h2
      simp [Slots.wholes, Slots.weighed, Slots.order_whole hk, nats]
  rw [this, sum_lines]
variable (h : Honestly C I v len o log)
include h
theorem first_lengths (s : ℕ) : (slotClaim C v s).xs.length = (slotClaim C v s).ys.length ∧ (slotClaim C v s).xw.length = (slotClaim C v s).yw.length := by
  rw [(first_whole h s).1, (first_whole h s).2]
  simp only [Slots.claim, List.length_flatMap, List.length_append, lefts_length, rights_length, dot_lengths, List.length_map, and_self]
theorem lasts_in {a} (ha : a ∈ v.t.lasts.val) : Slots.lastsIn v.t a.slot.val = [a] := by
  have p := List.pairwise_map.1 h.ht.lasts.1
  unfold Slots.lastsIn
  generalize v.t.lasts.val = l at ha p
  induction l with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 ha with rfl | m
    · simpa using fun c mc => (p1 c mc).ne'
    · rw [List.filter_cons_of_neg (by simpa using (p1 a m).ne), ih m p2]
/-- The groups and the whole entries after l levels. -/
theorem stage_lengths (s : ℕ) {g n} (e1 : (slotClaim C v s).xs.length = C.pack * g) (e2 : (slotClaim C v s).xw.length = n) : ∀ l ≤ v.t.blocks.val.length,
    let y := ((nats v.t.blocks.val).zipIdx.take l).foldl (fun n b => if v.t.split ∧ b.2 = 0 then (upto n.1 b.1, upto n.2 b.1)
      else (0, C.pack * upto n.1 b.1 + upto n.2 b.1)) (g, n)
    (stage C v s l).xs.length = C.pack * y.1 ∧ (stage C v s l).xw.length = y.2
  | 0, _ => ⟨e1, e2⟩
  | l + 1, hl => by
    obtain ⟨a, b⟩ := stage_lengths s e1 e2 l (by omega)
    have hl' : l < (nats v.t.blocks.val).length := by simpa using hl
    rw [List.take_succ_eq_append_getElem (by simpa using hl), List.foldl_append, List.getElem_zipIdx, zero_add, ← getElem!_pos (nats v.t.blocks.val) l hl']
    simp only [stage, List.foldl_cons, List.foldl_nil]
    by_cases c : v.t.split ∧ l = 0
    · rw [if_pos c, show (v.t.split && l == 0) = true by simpa using c, next_apart]
      simp [Check.Parts.near, Check.Parts.far, a, b, Nat.mul_div_cancel_left _ h.laws.pack.2.1, Slots.blocks]
    · rw [if_neg c, show (v.t.split && l == 0) = false by simpa using c, next_joined]
      simp [Check.Parts.near, Check.Parts.far, a, b, Nat.mul_div_cancel_left _ h.laws.pack.2.1, Slots.blocks]
theorem width_small {a} (m : a ∈ smallLines C v) : width (C.on a.1) a.1 = C.pack * upto a.1.count.val C.pack := if_pos rfl
theorem width_whole {a} (m : a ∈ wholeLines C v) : width C.toChecks a.1 = a.1.count.val := by
  obtain ⟨_, _, S⟩ := h.sited
  obtain ⟨i, -, -, -, r, -⟩ := Honest.Track.whole_facts S h.ht m
  exact if_neg (r ▸ S.ne.symm)
/-- A slot with a place of Open ends on one entry. -/
theorem stage_last {a} (ha : a ∈ v.t.lasts.val) : let p := stage C v a.slot.val v.t.levels.val.length; p.xs = [] ∧ p.xw.length = 1 := by
  have h0 : v.t.blocks.val ≠ [] := fun e => by rw [h.ht.lasts.2.1 e] at ha; cases ha
  have k := stage_lengths h a.slot.val (g := (((smallLines C v).filter (inSlot a.slot.val)).map fun l =>
    upto l.1.count.val C.pack * l.1.form.products.val.length).sum) (by
      simp only [Slots.claim, if_neg h0, List.length_flatMap, lefts_length, ← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun l m => by rw [width_small h (List.mem_filter.1 m).1, mul_assoc])) rfl _ le_rfl
  have e := h.ht.ends a ha
  simp only [Slots.Ends] at e
  rw [List.take_of_length_le (by simp), sum_small (fun L => upto L.count.val C.pack * L.form.products.val.length), (first_whole h _).1] at k
  simp only [List.length_append, List.length_flatMap, lefts_length, dot_lengths, lasts_in h ha, List.map_singleton, List.length_singleton] at k
  rw [List.map_congr_left (l := (wholeLines C v).filter _) (g := fun l => l.1.count.val * l.1.form.products.val.length) fun l m => by
      rw [width_whole h (List.mem_filter.1 m).1], sum_whole (fun L => L.count.val * L.form.products.val.length),
    sum_small (fun L => L.dot.elim 0 fun d => d.inner.val * d.outer.val), List.map_congr_left (g := fun i => starLanes v.P i + Check.joined v.P i)
      (l := (nats v.t.small.val).filter _) (f := fun i => (line v.P i).dot.elim 0 fun d => d.inner.val * d.outer.val) fun i m => by
      rw [starLanes, (h.facts.lines i (h.ht.small i (List.mem_filter.1 m).1).1).2.2.1]; exact (zero_add _).symm, ← add_assoc, add_comm (List.sum _) (List.sum _), e] at k
  rw [h.ht.levels.1]
  exact ⟨List.eq_nil_of_length_eq_zero k.1, k.2⟩
/-- A slot with none has no entry. -/
theorem stage_none (h0 : v.t.blocks.val ≠ []) {s} (hs : Slots.lastsIn v.t s = []) : ∀ l ≤ v.t.levels.val.length,
    (stage C v s l).xs = [] ∧ (stage C v s l).xw = []
  | 0, _ => by
    obtain ⟨_, _, S⟩ := h.sited
    have no : ∀ a : Line × List R, a.1 ∈ (Slots.order v.t).map (line v.P) → inSlot s a → a.1.dot = none ∧ a.1.form.products.val = [] := fun a m c => by
      obtain ⟨i, mi, e⟩ := List.mem_map.1 m
      by_contra k
      exact h.ht.lasts.2.2.1 h0 i mi (by rw [e]; exact (not_and_or.1 k).imp_right .inl) (by rw [e, show a.1.slot.elim 0 (·.val) = s by simpa [inSlot] using c, hs])
    have sm := fun a (m : a ∈ (smallLines C v).filter (inSlot s)) => no a (h.small_line (List.mem_filter.1 m).1).1 (List.mem_filter.1 m).2
    refine ⟨?_, ?_⟩
    · simp only [stage, Slots.claim, if_neg h0]
      exact List.flatMap_eq_nil_iff.2 fun a m => by simp [lefts, (sm a m).2]
    · rw [stage, (first_whole h s).1, hs, List.flatMap_eq_nil_iff.2 fun a m => ?_, List.flatMap_eq_nil_iff.2 fun a m => by simp [dotLefts, (sm a m).1]]
      · rfl
      · obtain ⟨i, -, e, mi, -⟩ := Honest.Track.whole_facts S h.ht (List.mem_filter.1 m).1
        simp [lefts, (no a (List.mem_map.2 ⟨i, mi, e.symm⟩) (List.mem_filter.1 m).2).2]
  | l + 1, hl => by
    obtain ⟨a, b⟩ := stage_none h0 hs l (by omega)
    have hl' : l < (nats v.t.blocks.val).length := by simpa [← h.ht.levels.1] using hl
    have := (h.ht.counts.2.1 _ (List.getElem_mem hl')).1
    have z := upto_zero (b := Slots.blocks v.t l) (by rw [Slots.blocks, getElem!_pos (nats v.t.blocks.val) l hl']; omega)
    simp only [stage]
    cases (v.t.split && l == 0) <;> simp [next_joined, next_apart, Check.Parts.near, Check.Parts.far, a, b, z, blend]

end Refine.SeedEngineFirm.Dispute
