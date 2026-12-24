import Refine.SeedEngineFirm.Statement.SearchOwner
import Refine.SeedEngineFirm.Proof.HonestSearch.Spared
import Refine.SeedEngineFirm.Proof.HonestSearch.Public
import Refine.SeedEngineFirm.Proof.Fit.Math
import Refine.SeedEngine.Proof.Honest.Curve
/-! # Claims that fit have the values of the honest points -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit (lagr share Apart first_panel lagr_eval lagr_node lagr_congr mem_listed' sum_listed inside_iff members_lt)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own R}
  {log : ℕ → ℕ → Bytes} {setup : Bytes} {W : Walk R} {f U : ℕ}

theorem members_powers : ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ j ∈ l, j < 32) → members (l.map (2 ^ ·)).sum = l.toFinset := fun {l} => by
  induction l using List.reverseRecOn with
  | nil => simp [SeedEngine.members]
  | append_singleton l a ih =>
    intro h h'
    obtain ⟨h1, -, h2⟩ := List.pairwise_append.1 h
    have lt : (l.map (2 ^ ·)).sum < 2 ^ a := powers_lt h1 fun j hj => h2 j hj a (by simp)
    have e := Nat.two_pow_add_eq_or_of_lt lt 1
    rw [mul_one] at e
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm, e, SeedEngineFirm.Proof.Fit.members_or,
      SeedEngineFirm.Proof.Fit.members_pow (h' a (by simp)), ih h1 fun j hj => h' j (by simp [hj])]
    ext j; simp
/-- The first f + 1 members. -/
abbrev panel (f U : ℕ) : Finset ℕ := ((listed U).take (f + 1)).toFinset
theorem through_eq (y : List R) (a : R) : C.through f U y a = lagr C.point (panel f U) a fun j => y.getD ((listed U).idxOf j) 0 := by
  have nd := (listed_nodup U).sublist (List.take_sublist (f + 1) _)
  rw [Dead.through, lagr, List.sum_toFinset _ nd]
  refine congrArg _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.getElem_mapIdx, List.getElem_map, Dead.at', SeedEngine.weight, members_powers ((listed_sorted U).sublist (List.take_sublist ..))
    fun j hj => (mem_listed.1 (List.mem_of_mem_take hj)).1, List.getElem_take, (listed_nodup U).idxOf_getElem]
  rfl
theorem map_at {g : ℕ → R} {j : ℕ} (h : j ∈ members U) : ((listed U).map g).getD ((listed U).idxOf j) 0 = g j := by
  have lt := List.idxOf_lt_length_of_mem (mem_listed'.2 h)
  rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
theorem panel_card (many : f < #(members U)) : #(panel f U) = f + 1 := by
  rw [List.toFinset_card_of_nodup ((listed_nodup U).sublist (List.take_sublist ..)), List.length_take, listed_length]; omega
theorem through_map (g : ℕ → R) (a : R) : C.through f U ((listed U).map g) a = lagr C.point (panel f U) a g :=
  (through_eq ..).trans (lagr_congr a fun _ hl => map_at ((first_panel U f).1 hl))
theorem through_of (ha : Apart C.point (members U)) (many : f < #(members U)) {g a e} (h : Batch.OnCurve C.point a U f g e) :
    C.through f U ((listed U).map g) a = e := by
  obtain ⟨p, h1, h2, h3⟩ := h
  rw [through_map, lagr_eval (ha.mono (first_panel U f).1) (by rw [panel_card many]; omega) fun l hl => h3 l ((first_panel U f).1 hl), h2]
theorem fit_on (ha : Apart C.point (members U)) {y} (h : C.Fit f U y) (a : R) :
    Batch.OnCurve C.point a U f (fun j => y.getD ((listed U).idxOf j) 0) (C.through f U y a) := by
  refine ⟨Interp.through C.point (panel f U) fun j => y.getD ((listed U).idxOf j) 0, (Interp.natDegree_through ..).trans ?_,
    (Interp.eval_through ..).trans (through_eq ..).symm, fun j hj => (Interp.eval_through ..).trans ?_⟩
  · have := (first_panel U f).2.1; unfold panel; omega
  have lt := List.idxOf_lt_length_of_mem (mem_listed'.2 hj)
  by_cases c : (listed U).idxOf j < f + 1
  · exact lagr_node (ha.mono (first_panel U f).1) (List.mem_toFinset.2 ((List.mem_take_iff_idxOf_lt (mem_listed'.2 hj)).2 c))
  · refine (through_eq ..).symm.trans (h (j, (listed U).idxOf j) (List.mem_iff_getElem.2 ⟨(listed U).idxOf j - (f + 1), by simp; omega, ?_⟩))
    simp [show f + 1 + ((listed U).idxOf j - (f + 1)) = (listed U).idxOf j by omega]

/-- The premises on the group. -/
structure Jointly (C : Dead R T) (I : field.Whole T) (v : View R) (len A : ℕ) (x : ℕ → Mem) (o : ℕ → Own R) (log : ℕ → ℕ → Bytes) : Prop where
  words : Words64
  laws : Laws C v.P I
  facts : Facts v.toSeen len
  most : members A ⊆ members (preparers v.P) ∧ v.P.terms.f.val < #(members A)
  each : ∀ j ∈ members A, (x j).publics = v.x.publics ∧ (o j).me = j ∧ Faithful C (v.of x j) (o j) log
theorem of_P (j) : (v.of x j).P = v.P := rfl
theorem of_t (j) : (v.of x j).t = v.t := rfl
theorem naming_cases {U k V} (e : (naming W U k).1 = .named V) : U = 0 ∧ k.1 = .named V ∨ V = U := by
  unfold naming at e
  split at e
  exacts [.inl ⟨‹_›, e⟩, .inr (Next.named.inj e).symm]
theorem of_other {j} (e : (x j).publics = v.x.publics) : v.of x j = other v (x j) := by rw [other, ← e]; rfl
theorem most_of (F : Facts v.toSeen len) (G : A &&& preparers v.P = A ∧ Honest.Most v.P.terms (preparers v.P) A) :
    members A ⊆ members (preparers v.P) ∧ v.P.terms.f.val < #(members A) := by
  have s : members A ⊆ members (preparers v.P) := by rw [← G.1, SeedEngineFirm.Proof.Fit.members_and]; exact inter_subset_right
  have := G.2
  have := F.plan.2.2.1.2.2.2.2
  rw [Honest.Most, card_sdiff_of_subset s] at *
  exact ⟨s, by omega⟩
theorem jointly (M : Words64) (L : Laws C v.P I) (F : Facts v.toSeen len) (G : Group C v A x o log setup) : Jointly C I v len A x o log :=
  ⟨M, L, F, most_of F G.most, fun j hj => ⟨(G.each j hj).1, (G.each j hj).2.1, (G.each j hj).2.2.2⟩⟩
theorem facts_other (F : Facts v.toSeen len) (m : Mem) : Facts (other v m).toSeen len :=
  ⟨F.plan, F.wires, F.lines, F.shown, F.values, by
    have := F.link
    split at this <;> rename_i e <;> simp only [e]
    exacts [this, ⟨⟨this.1.link, this.1.there⟩, this.2⟩], F.ties, F.sums, F.owners, F.numbers, F.parts, F.rings, F.sites, F.reads⟩
variable (h : Jointly C I v len A x o log)
include h
theorem Jointly.apart : Apart C.point (members (preparers v.P)) := fun i hi j hj =>
  h.laws.units i (members_lt h.facts.plan.2.2.1.2.2.2.1 hi) j (members_lt h.facts.plan.2.2.1.2.2.2.1 hj)
theorem Jointly.one (t : TestFacts C v len) {j} (hj : j ∈ members A) : Honestly C I (v.of x j) len (o j) log :=
  ⟨h.words, h.laws, of_other (h.each j hj).1 ▸ facts_other h.facts _, ⟨t.test, t.drawn, t.parts, t.size, t.places⟩, (h.each j hj).2.2⟩
theorem Jointly.place {j} (hj : j ∈ members A) : place (v.of x j) (o j) = (listed (preparers v.P)).idxOf j := by
  have lt := List.idxOf_lt_length_of_mem (mem_listed'.2 (h.most.1 hj))
  rw [Dispute.place, (h.each j hj).2.1]
  exact (congrArg (rank v.P) (List.getElem_idxOf lt)).symm.trans (rank_of_listed v.P lt)
/-- The value at a of points of the members of A. -/
theorem Jointly.value {g a e} (k : Batch.OnCurve C.point a A v.P.terms.f.val g e) : C.through v.P.terms.f.val A ((listed A).map g) a = e :=
  through_of (h.apart.mono h.most.1) h.most.2 k
/-- Claims that fit, and that are g on A. -/
theorem Jointly.fits {y g} (hy : Fits C v y) (e : ∀ j ∈ members A, y.getD ((listed (preparers v.P)).idxOf j) 0 = g j) (a : R) :
    Batch.OnCurve C.point a (preparers v.P) v.P.terms.f.val (fun j => y.getD ((listed (preparers v.P)).idxOf j) 0)
      (C.through v.P.terms.f.val A ((listed A).map g) a) := by
  have k := fit_on h.apart hy a
  rwa [h.value ((k.subset h.most.1).congr e rfl)]
/-- Values are linear in the points. -/
theorem Jointly.linear {α : Type} (l : List α) (c : α → R) (g : α → ℕ → R) (e a : R) :
    C.through v.P.terms.f.val A ((listed A).map fun j => (l.map fun b => c b * g b j).sum + e) a =
      (l.map fun b => c b * C.through v.P.terms.f.val A ((listed A).map (g b)) a).sum + e := by
  have one : lagr C.point (panel v.P.terms.f.val A) a (fun _ => e) = e := (through_map ..).symm.trans (h.value (.const ..))
  simp only [through_map]
  conv_rhs => rw [← one]
  simp only [lagr, mul_add, sum_add_distrib]
  congr 1
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih, mul_sum, mul_left_comm]
theorem Jointly.congr {g g' : ℕ → R} (e : ∀ j ∈ members A, g j = g' j) (a : R) :
    C.through v.P.terms.f.val A ((listed A).map g) a = C.through v.P.terms.f.val A ((listed A).map g') a := by
  rw [List.map_congr_left fun j hj => e j (mem_listed'.1 hj)]

end Refine.SeedEngineFirm.Dispute.Owner
