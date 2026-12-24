import Refine.SeedEngine.Statement.CheckWide
import Refine.SeedEngine.Proof.Honest.CheckBase
import Refine.SeedEngine.Proof.Check
import Refine.SeedEngine.Proof.Honest.WideBase
/-! # An honest check passes modulo 2^n, P and the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (Nodes Triple)
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {S s d : ℕ}

theorem steps_in (hn : Nodes C.nodes) (p0 : 0 < C.pack) : StepsIn C pt slot := fun S s d p v h h0 => by
  refine ⟨h0 ▸ on_error h, fun b h1 h8 hd => ⟨on_values h b, fun kept apart z k => ⟨on_next h b apart k.2 z, next_zero hn p0 h1 h8 hd h0 ..⟩⟩,
    fun s1 i => ?_⟩
  simp only [Parts.error, s1, Triple.error, univ_unique, sum_singleton, SeedEngine.inner, sum_range_one] at h0
  cases i
  · exact (((on_Y (C := C) h 1 0).mul_left ((v.laid C 1).X () 0)).sub h.2.2.2.2).congr (fun j _ => by simp [Triple.tested, Parts.laid]) h0
  · exact ((on_X (C := C) h 1 0).sub (OnCurve.const _ _ _ _ _)).congr (fun j _ => by simp [Triple.tested]) (sub_self _)
theorem stepsWide_holds : StepsWide := ⟨fun _ _ h => steps_in (nodes_L h) (by simp [Wide.checkL]), steps_in nodes_Six (by decide),
  steps_in Large.nodes_Six (by decide)⟩
/-- The left factors of a star. -/
theorem on_star {x t : ℕ → List R} {v u : List R} (hx : ListOn pt slot S s d x v) (ht : ListOn pt slot S s d t u) (c : ℕ) (w : ℕ → R)
    (σ : ℕ → ℕ → R) (g : ℕ → ℕ → ℕ → ℕ) : ListOn pt slot S s d
      (fun j => (List.range (t j).length).map fun b => ∑ i ∈ range c, w i * (σ b i * (x j).getD (g (t j).length b i) 0))
      ((List.range u.length).map fun b => ∑ i ∈ range c, w i * (σ b i * v.getD (g u.length b i) 0)) :=
  on_congr (on_map _ fun b _ => OnCurve.sum _ fun i _ => ((hx.2 _).mul_left _).mul_left _) fun j hj => by rw [ht.1 j hj]
theorem in_reads {g : Form} {o : List ℕ} {w : ℕ} (h : w ∈ formWires g) : w ∈ reads g ++ o := List.mem_append_left _ (List.mem_append_left _ h)
theorem in_star {g : Form} {o : List ℕ} {a} (h : a ∈ g.star.toList) : a.1.val ∈ reads g ++ o ∧ a.2.val ∈ reads g ++ o := by
  have : g.star = some a := by simpa using h
  simp [reads, starWires, this]

theorem firstL_holds : FirstL := fun P f n S s d x v w ok h hl => by
  have at' {l} (m : l ∈ (Wide.lines P f w).filter (inSlot s)) : (∀ a ∈ reads l.1.form ++ l.1.wire.toList.map (·.val),
      ListOn (pointZ (deg P) n) (slotZ P.terms n) S s d (fun j => (x j).points a) (v.points a)) ∧
      (∀ u ∈ l.1.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧
      ∀ r < l.1.count.val, 2 ^ (n - Wide.low l.1.ring) * rowL v l.1 r = 0 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1
    have hk : k < (nats f.small.val).length := by simpa using hk
    exact (h _ (getElem!_pos (nats f.small.val) k hk ▸ List.getElem_mem hk)).2 (List.mem_filter.1 m).2
  refine ⟨⟨on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ => (((at' m).1 _ (in_reads (formWires_mem hp).1)).2 i).mul_left _,
    on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ => ((at' m).1 _ (in_reads (formWires_mem hp).2)).2 i,
    on_append (on_flatMap _ fun l m => on_flatMap _ fun a ha => on_star ((at' m).1 _ (in_star ha).1) ((at' m).1 _ (in_star ha).2) _ _
      (fun b i => if b % 256 + i % 256 < 256 then 1 else -1) fun c b i => 256 * (c / 256 * (i / 256) + b / 256) + (b % 256 + i % 256) % 256)
      (on_map _ fun a ha => (hl a (by simpa using ha)).2 0),
    on_append (on_flatMap _ fun l m => on_flatMap _ fun a ha => (at' m).1 _ (in_star ha).2) (on_map _ fun _ _ => OnCurve.zero ..),
    (OnCurve.list_sum _ fun l m => OnCurve.sum _ fun i _ => OnCurve.mul_left (OnCurve.sub (OnCurve.sub ?_ ?_) ?_) _).neg⟩, ?_⟩
  · cases c : l.1.form.linear with
    | none => exact .zero ..
    | some u => exact ((at' m).1 _ (in_reads (by simp [formWires, c]))).2 i
  · cases c : l.1.wire with
    | none => exact .zero ..
    | some u => exact ((at' m).1 _ (List.mem_append_right _ (by simp [c]))).2 i
  · cases c : l.1.public with
    | none => exact .zero ..
    | some u => exact (OnCurve.const _ _ _ _ _).congr (fun j hj => by simp only [Option.elim, (at' m).2.1 u c j hj]) rfl
  · rw [Polys.Ring.weighs_in ok (fun i hi => ⟨fun p hp => (h i hi).1 _ (List.mem_append_left _ (formWires_mem hp).1),
      fun a ha => (h i hi).1 _ (by simpa using (in_star (o := []) (by simpa using ha)).2)⟩) w s]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 hy
    refine sum_eq_zero fun i hi => ?_
    rw [Wide.rowWeight, mul_right_comm _ (2 ^ _), mul_assoc, (at' m).2.2 i (mem_range.1 hi), mul_zero]

/-- A sharing modulo 2^k gives one of the multiples by 2^(n - k). -/
theorem scale_up {t : keys.Terms} (ht : Valid t) {k n : ℕ} (p : 1 ≤ k) (le : k ≤ n) {y : ℕ → Lam n} {v : Lam n}
    (h : OnCurve (pointZ (degreeOf t) k) (slotZ t k s) S d (fun j => down le (y j)) (down le v)) :
    OnCurve (pointZ (degreeOf t) n) (slotZ t n s) S d (fun j => 2 ^ (n - k) * y j) (2 ^ (n - k) * v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have hm := (degree_of ht).1
  obtain ⟨G, e, dg⟩ : ∃ G : Polynomial (Lam n), G.map (down le) = g ∧ G.natDegree = g.natDegree := by
    obtain ⟨G, e, dg⟩ := Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts g).2
      (Polynomial.map_surjective (down le) (fun y => ⟨readAt (genL n) y, by rw [down_readAt, readAt_self]⟩) g))
    exact ⟨G, e, Polynomial.natDegree_eq_of_degree_eq dg⟩
  have pt (j) : down le (pointZ (degreeOf t) n j) = pointZ (degreeOf t) k j := by rw [pointZ, digits_map, down_zeta hm p, pointZ]
  have sl : down le (slotZ t n s) = slotZ t k s := by
    unfold slotZ; split
    exacts [map_zero _, by rw [digits_map, down_zeta hm p]]
  refine ⟨Polynomial.C (2 ^ (n - k)) * G, (Polynomial.natDegree_C_mul_le _ _).trans (dg ▸ h1), ?_, fun j hj => ?_⟩ <;>
    rw [Polynomial.eval_mul, Polynomial.eval_C] <;> refine scaled_eq le ?_
  · rw [← Polynomial.eval_map_apply, e, sl, h2]
  · rw [← Polynomial.eval_map_apply, e, pt, h3 j hj]
theorem row_curve {k n : ℕ} {pt : ℕ → Lam k} {a : Lam k} (φ : Lam n →+* Lam k) {x : ℕ → Wide.Seen (Lam n)} {v : Wide.Seen (Lam n)} {L : Line}
    (hw : ∀ w ∈ reads L.form ++ L.wire.toList.map (·.val), (∀ j ∈ members S, ((x j).points w).length = (v.points w).length) ∧
      ∀ i, OnCurve pt a S d (fun j => φ (((x j).points w).getD i 0)) (φ ((v.points w).getD i 0)))
    (hu : ∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) {i : ℕ} (hi : i < L.count.val) :
    OnCurve pt a S (2 * d) (fun j => φ (rowL (x j) L i)) (φ (rowL v L i)) := by
  have one (w) (m) (i) := ((hw w m).2 i).mono (show d ≤ 2 * d by omega)
  simp only [rowL, Wide.plain, map_add, map_sub, map_list_sum, List.map_map, Function.comp_def, map_mul]
  refine ((OnCurve.list_sum _ fun b hb => ?_).add (((?_ : OnCurve ..).sub ?_).sub ?_)).add ?_
  · exact two_mul d ▸ ((hw _ (in_reads (formWires_mem hb).1)).2 i).mul ((hw _ (in_reads (formWires_mem hb).2)).2 i)
  · cases c : L.form.linear with
    | none => simpa using OnCurve.zero ..
    | some u => exact one _ (in_reads (by simp [formWires, c])) i
  · cases c : L.wire with
    | none => simpa using OnCurve.zero ..
    | some u => exact one _ (List.mem_append_right _ (by simp [c])) i
  · cases c : L.public with
    | none => simpa using OnCurve.zero ..
    | some u => exact (OnCurve.const _ _ _ _ _).congr (fun j hj => by simp only [Option.elim, hu u c j hj]) rfl
  · cases c : L.form.star with
    | none => simpa using OnCurve.zero ..
    | some b =>
      have m := in_star (o := L.wire.toList.map (·.val)) (show b ∈ L.form.star.toList by simp [c])
      simp only [Option.elim, Batch.starOf, Bridge.getD_range _ hi, starAt, map_sum, map_mul]
      refine OnCurve.congr (OnCurve.sum _ fun l _ => OnCurve.sum _ fun e _ => two_mul d ▸ (((hw _ m.1).2 _).mul_left _).mul ((hw _ m.2).2 _))
        (fun j hj => by rw [(hw _ m.2).1 j hj]) rfl
theorem firstOnSlots_holds : FirstOnSlots := fun P f n S s d x v w ht ok h => by
  refine OnCurve.congr ?_ (fun j hj => (Polys.Ring.weighs_in ok (fun i hi => ⟨fun p hp =>
    ((h i hi).1 _ (List.mem_append_left _ (formWires_mem hp).1)).2 j hj,
      fun a ha => ((h i hi).1 _ (by simpa using (in_star (o := []) (by simpa using ha)).2)).2 j hj⟩) w s).symm) rfl
  refine (OnCurve.list_sum _ (e := fun _ => 0) fun l m => (OnCurve.sum _ (e := fun _ => 0) fun i hi => ?_).congr (fun _ _ => rfl) (by simp)).congr
    (fun _ _ => rfl) (by simp)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1
  have hk : k < (nats f.small.val).length := by simpa using hk
  obtain ⟨p, le, a, b, c⟩ := (h _ (getElem!_pos (nats f.small.val) k hk ▸ List.getElem_mem hk)).2 (List.mem_filter.1 m).2
  have := scale_up (s := s) ht p le (row_curve (d := d) (down le) (fun u hu => ⟨fun j hj => by simpa using (a u hu).1 j hj, fun i => ?_⟩) b (mem_range.1 hi))
  · rw [c i (mem_range.1 hi)] at this
    generalize (w.drop _) = ω
    refine (this.mul_left (ω.getD (i / 256) 0 * genL n ^ (i % 256))).congr (fun j _ => ?_) (mul_zero _)
    rw [Wide.rowWeight]; ring
  · have e (l : List (Lam n)) : (l.map (readAt (genL _))).getD i 0 = down le (l.getD i 0) := by
      rw [← map_zero (down le), down_eq, down_eq, List.getD_map]
    simpa only [e, deg] using (a u hu).2 i

theorem firstSix_holds : FirstSix := fun P f S d x v store w hP h1 ok e hs ht h hl => by
  have none : wholes checkSix P f w = [] := by simp [wholes, e]
  have at' {l} (m : l ∈ smalls checkSix P f w) : l.1.ring = .P ∧ l.1.slot = some 0#usize ∧
      (∀ a ∈ reads l.1.form ++ l.1.wire.toList.map (·.val), ListOn (fun j => inSix (pointP j)) (fun _ => 0) S 0 d
        (fun j => checkSix.lanes ((x j).points a)) (checkSix.lanes (v.points a))) ∧
      (∀ u ∈ l.1.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧ ∀ r < l.1.count.val, row checkSix v l.1 r = 0 := by
    obtain ⟨k, hk, e'⟩ := mem_smalls m
    have i : (order f)[k]! ∈ nats f.small.val := by simpa [order, e, nats] using order_mem (f := f) (k := k) (by rw [order_length]; omega)
    have r : (line P (order f)[k]!).ring = .P := of_decide_eq_true (List.mem_filter.1 (ok.small.subset i)).2
    have L := (ok.lines _ (List.mem_append_left _ i)).2.2
    rw [e']
    refine ⟨r, ?_, h _ i⟩
    unfold RowOk at L
    split at L
    · rename_i a c; rw [c, UScalar.eq_of_val_eq (show a.val = (0#usize).val from L.2.1 (.inr (.inl r)))]
    · rw [r] at L; cases L.1
  have bare {l} (m : l ∈ smalls checkSix P f w) : l.1.dot = .none ∧ l.1.parts.val = [] := by
    have r := (at' m).1
    obtain ⟨k, hk, e'⟩ := mem_smalls m
    obtain ⟨a, b, -⟩ := ok.lines _ (order_mem (f := f) (k := k) (by rw [order_length]; omega))
    rw [← e'] at a b
    exact ⟨Option.eq_none_iff_forall_ne_some.2 fun d c => by simpa [r] using (a d c).2.1.1,
      List.eq_nil_iff_forall_not_mem.2 fun a c => by simpa [r, LaneRing] using (b a c).2.1⟩
  have nil (g : (ℕ → Vec) → Line × List Six → List Six) (hg : ∀ y l, l.1.dot = .none → g y l = []) (y) :
      ((smalls checkSix P f w).filter (inSlot 0)).flatMap (g y) = [] :=
    List.flatMap_eq_nil_iff.2 fun l m => hg y l (bare (List.mem_filter.1 m).1).1
  have small (y) : (smalls checkSix P f w).map (smallIn checkSix P y 0) = (smalls checkSix P f w).map (linearIn checkSix y 0) :=
    List.map_congr_left fun l m => by simp [smallIn, partsIn, bare m]
  have ent {l} (m : l ∈ smalls checkSix P f w) (y i) : entry checkSix l.1 y i = (checkSix.lanes y).getD i 0 := by
    rw [entry, if_pos (show l.1.ring = checkSix.small from (at' m).1)]
  have one {l} (m : l ∈ smalls checkSix P f w) {a} (ha : a ∈ reads l.1.form ++ l.1.wire.toList.map (·.val)) (i) :
      OnCurve (fun j => inSix (pointP j)) 0 S d (fun j => entry checkSix l.1 ((x j).points a) i) (entry checkSix l.1 (v.points a) i) := by
    simp only [ent m]; exact ((at' m).2.2.1 a ha).2 i
  have sub {l} (m : l ∈ (smalls checkSix P f w).filter (inSlot 0)) := (List.mem_filter.1 m).1
  refine ⟨?_, ?_⟩
  · simp only [claimIn, none, small, nil (dotLefts checkSix) fun _ _ c => by simp [dotLefts, c],
      nil (dotRights checkSix) fun _ _ c => by simp [dotRights, c], List.map_nil, List.filter_nil, List.flatMap_nil, List.nil_append, List.append_nil]
    refine ⟨on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ => (one (sub m) (in_reads (formWires_mem hp).1) i).mul_left _,
      on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ => one (sub m) (in_reads (formWires_mem hp).2) i,
      on_append (on_flatMap _ fun l m => on_flatMap _ fun a ha => ?_) (on_map _ fun a ha => (hl a (by simpa using ha)).2 0),
      on_append (on_flatMap _ fun l m => on_flatMap _ fun a ha => (at' (sub m)).2.2.1 _ (in_star ha).2) (on_map _ fun _ _ => OnCurve.zero ..),
      (OnCurve.list_sum _ fun l m => ?_).neg⟩
    · simp only [ent (sub m)]
      exact on_star ((at' (sub m)).2.2.1 _ (in_star ha).1) ((at' (sub m)).2.2.1 _ (in_star ha).2) _ _
        (fun b i => if b % 256 + i < 256 then 1 else -1) fun _ b i => b - b % 256 + (b % 256 + i) % 256
    · simp only [linearIn, (at' m).2.1, show (0#usize).val = 0 from rfl, if_true]
      refine OnCurve.sum _ fun i _ => OnCurve.mul_left (OnCurve.sub (OnCurve.sub ?_ ?_) ?_) _
      · cases c : l.1.form.linear with
        | none => exact .zero ..
        | some u => exact one m (in_reads (by simp [formWires, c])) i
      · cases c : l.1.wire with
        | none => exact .zero ..
        | some u => exact one m (List.mem_append_right _ (by simp [c])) i
      · cases c : l.1.public with
        | none => exact .zero ..
        | some u => exact (OnCurve.const _ _ _ _ _).congr (fun j hj => by simp only [Option.elim, (at' m).2.2.2.1 u c j hj]) rfl
  · rw [weighs_in (by decide) ringsSix hP ok h1 hs ht lanesSix w 0, none, List.append_nil]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 hy
    simp only [(at' m).2.1, partsIn, bare m, List.map_nil, List.sum_nil, zero_add]
    exact (if_pos rfl).trans (sum_eq_zero fun i hi => by rw [(at' m).2.2.2.2 i (mem_range.1 hi), mul_zero])

theorem firstLarge_holds : FirstLarge := fun P f S d x v store w ok _ hs ht h hl => by
  have at' {l} (m : l ∈ smalls checkLarge P f w) : l.1.ring = .Large ∧ l.1.slot = some 0#usize ∧
      (∀ a ∈ reads l.1.form ++ l.1.wire.toList.map (·.val), ListOn (fun j => Large.inSix (Large.pointP j)) (fun _ => 0) S 0 d
        (fun j => checkLarge.lanes ((x j).points a)) (checkLarge.lanes (v.points a))) ∧
      (∀ u ∈ l.1.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) ∧ ∀ r < l.1.count.val, row checkLarge v l.1 r = 0 := by
    obtain ⟨k, hk, e'⟩ := mem_smalls m
    have i : (order f)[k]! ∈ nats f.small.val := by rw [order_small hk]; exact List.mem_map_of_mem (List.getElem_mem hk)
    have r : (line P (order f)[k]!).ring = .Large := (small_mem ok i).2
    have L := (ok.lines _ (List.mem_append_left _ i)).2.2
    rw [e']
    refine ⟨r, ?_, h _ i⟩
    unfold RowOk at L
    split at L
    · rename_i a c; rw [c, UScalar.eq_of_val_eq (show a.val = (0#usize).val from L.2.1 (.inr (.inr r)))]
    · rw [r] at L; cases L.1
  have ent {l} (m : l ∈ smalls checkLarge P f w) (y i) : entry checkLarge l.1 y i = (checkLarge.lanes y).getD i 0 := by
    rw [entry, if_pos (show l.1.ring = checkLarge.small from (at' m).1)]
  have one {l} (m : l ∈ smalls checkLarge P f w) {a} (ha : a ∈ reads l.1.form ++ l.1.wire.toList.map (·.val)) (i) :
      OnCurve (fun j => Large.inSix (Large.pointP j)) 0 S d (fun j => entry checkLarge l.1 ((x j).points a) i) (entry checkLarge l.1 (v.points a) i) := by
    simp only [ent m]; exact ((at' m).2.2.1 a ha).2 i
  refine ⟨?_, ?_⟩
  · simp only [wholeClaim]
    refine ⟨on_nil, on_nil,
      on_append (on_flatMap _ fun l m => on_append
        (on_flatMap _ fun p hp => on_map _ fun i _ => (one m (in_reads (formWires_mem hp).1) i).mul_left _) (on_flatMap _ fun a ha => ?_))
        (on_map _ fun a ha => (hl a (by simpa using ha)).2 0),
      on_append (on_flatMap _ fun l m => on_append (on_flatMap _ fun p hp => on_map _ fun i _ => one m (in_reads (formWires_mem hp).2) i)
        (on_flatMap _ fun a ha => (at' m).2.2.1 _ (in_star ha).2)) (on_map _ fun _ _ => OnCurve.zero ..),
      (OnCurve.list_sum _ fun l m => ?_).neg⟩
    · simp only [ent m]
      exact on_star ((at' m).2.2.1 _ (in_star ha).1) ((at' m).2.2.1 _ (in_star ha).2) _ _
        (fun b i => if b % 256 + i < 256 then 1 else -1) fun _ b i => b - b % 256 + (b % 256 + i) % 256
    · simp only [linearIn, (at' m).2.1, show (0#usize).val = 0 from rfl, if_true]
      refine OnCurve.sum _ fun i _ => OnCurve.mul_left (OnCurve.sub (OnCurve.sub ?_ ?_) ?_) _
      · cases c : l.1.form.linear with
        | none => exact .zero ..
        | some u => exact one m (in_reads (by simp [formWires, c])) i
      · cases c : l.1.wire with
        | none => exact .zero ..
        | some u => exact one m (List.mem_append_right _ (by simp [c])) i
      · cases c : l.1.public with
        | none => exact .zero ..
        | some u => exact (OnCurve.const _ _ _ _ _).congr (fun j hj => by simp only [Option.elim, (at' m).2.2.2.1 u c j hj]) rfl
  · rw [Big.weighs_whole ok hs ht w]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 hy
    exact sum_eq_zero fun i hi => by rw [(at' m).2.2.2.2 i (mem_range.1 hi), mul_zero]

theorem _root_.Refine.SeedEngine.Batch.Proof.checksWide_holds : ChecksWide := ⟨stepsWide_holds, firstL_holds, firstOnSlots_holds, firstSix_holds, firstLarge_holds⟩

end Refine.SeedEngine.Batch.Check.Proof
