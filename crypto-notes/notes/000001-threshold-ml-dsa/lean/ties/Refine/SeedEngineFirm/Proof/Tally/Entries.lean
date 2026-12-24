import Refine.SeedEngineFirm.Proof.Tally.Names
import Refine.SeedEngine.Proof.Plan.Decode
import Refine.SeedEngine.Proof.Lam.Calls
/-! # Entries, and whether they cancel -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
namespace Entries

theorem check_ok {r : Ring} (h : CheckRing r) : RingOk r := by
  rcases h with rfl | rfl | ⟨n, rfl, h⟩ | rfl | rfl | rfl <;> simp_all [RingOk, PlainRing, WideRing, ShortRing]
theorem check_bytes {r : Ring} (h : CheckRing r) : ringBytes r 1 ≤ 2 ^ 11 := by
  rcases h with rfl | rfl | ⟨n, rfl, h⟩ | rfl | rfl | rfl <;> simp [ringBytes] <;> omega
theorem eachOf_append (a b : List Ring) (x : Bytes) :
    eachOf (a ++ b) x = (eachOf a x).bind fun u => (eachOf b (x.drop (eachBytes a))).map (u ++ ·) := by
  induction a generalizing x with
  | nil => simp [eachOf, eachBytes]
  | cons r a ih =>
    simp only [List.cons_append, eachOf, ih, eachBytes, List.map_cons, List.sum_cons, List.drop_drop]
    cases decode r 1 (x.take (ringBytes r 1)) <;> simp only [Option.bind_none, Option.bind_some]
    cases eachOf a (x.drop (ringBytes r 1)) <;> simp [Option.map_map, Function.comp_def]
/-- The elements of an entry lie in their rings. -/
theorem has_of_each {rings : List Ring} (h : ∀ r ∈ rings, CheckRing r) {x v} (e : eachOf rings x = some v) : List.Forall₂ (fun r y => Vec.Has r 1 y) rings v := by
  induction rings generalizing x v with
  | nil => cases e; exact .nil
  | cons r l ih =>
    simp only [eachOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨y, e1, u, e2, rfl⟩ := e
    exact .cons (has_of_decode (check_ok (h _ (by simp))) e1) (ih (fun _ k => h _ (by simp [k])) e2)
theorem each_spec (W : Words64) (rings : Slice Ring) (h : ∀ r ∈ rings.val, CheckRing r) (b : Slice U8) (hb : eachBytes rings.val ≤ b.val.length) :
    firm.tally.each rings b ⦃ r => Matches (AreEach rings.val) r (orElse .Malformed (eachOf rings.val (bytes b.val))) ⦄ := by
  unfold firm.tally.each firm.tally.each_loop
  have := b.property
  have := rings.property
  refine span_loop stepsSize _ (fun k (q : alloc.vec.Vec store.Data × Usize) => q.2.val = eachBytes (rings.val.take k) ∧ q.1.val.length = k ∧
    ∃ v, eachOf (rings.val.take k) (bytes b.val) = some v ∧ v.length = k ∧ ∀ i (h : i < q.1.val.length), IsVec 2 1 rings.val[i]! 1 q.1.val[i] v[i]!)
    _ _ _ _ ⟨rfl, rfl, [], rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, a⟩ - hi e ⟨h1, h2, v, h3, h4, h5⟩
    dsimp only at h1 h2 h5
    have hi' : i.val < rings.val.length := by simpa using hi
    have ok := check_ok (h _ (List.getElem_mem hi'))
    have t : rings.val.take (i.val + 1) = rings.val.take i.val ++ [rings.val[i.val]] := by rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have le : a.val + ringBytes rings.val[i.val] 1 ≤ eachBytes rings.val := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) rings.val, t]
      simp only [h1, eachBytes, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
    simp only [firm.tally.each_loop.body, e, bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨r1, hr1⟩
    subst hr hr1
    step with ringBytes_spec W _ 1#usize ok (by simp) as ⟨n, hn⟩
    step as ⟨z, hz⟩
    step as ⟨s, hs, _⟩
    step with decode_spec W 2 _ 1#usize s ok (by simp) as ⟨d, hd⟩
    rw [slice_bytes hs, show z.val - a.val = ringBytes rings.val[i.val] 1 by omega] at hd
    rcases Take.cases hd with ⟨rfl, k⟩ | ⟨x, y, rfl, k, hx⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [← List.take_append_drop i.val rings.val, eachOf_append, h3, List.drop_eq_getElem_cons hi', ← h1]
      simp only [eachOf]; erw [k]; rfl
    step as ⟨o1, ho⟩
    step as ⟨r3, hr3⟩
    subst hr3
    step with ringBytes_spec W _ 1#usize ok (by simp) as ⟨n1, hn1⟩
    have : a.val + n1.val ≤ Usize.max := by omega
    step as ⟨a1, ha⟩
    refine .inl ⟨_, rfl, by
      rw [t, ha, h1, hn1]; simp only [eachBytes, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl, by simp [ho, h2], v ++ [y], ?_, by simp [h4], fun j hj => ?_⟩
    · rw [t, eachOf_append, h3, ← h1]; simp only [eachOf]; erw [k]; rfl
    · simp only [ho, List.length_append, List.length_singleton] at hj ⊢
      by_cases c : j < o.val.length
      · rw [List.getElem_append_left c, getElem!_pos (v ++ [y]) j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v j]; exact h5 j c
      · obtain rfl : j = i.val := by omega
        rw [List.getElem_append_right (by omega), getElem!_pos (v ++ [y]) _ (by simp; omega), List.getElem_append_right (by omega), getElem!_pos rings.val _ hi']
        simpa using hx
  · rintro it it' ⟨o, a⟩ e ⟨-, h2, v, h3, h4, h5⟩
    simp only [firm.tally.each_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h3
    exact ⟨_, rfl, by rw [h3]; exact ⟨by simpa using h2, by simpa using h4, h5⟩⟩
theorem elements_spec' (W : Words64) (rings : Slice Ring) (h : ∀ r ∈ rings.val, CheckRing r) (hl : rings.val.length < cap) (b : Slice U8) :
    firm.tally.elements rings b ⦃ r => Matches (AreEach rings.val) r (orElse .Malformed (entryOf rings.val (bytes b.val))) ⦄ := by
  unfold firm.tally.elements entryOf
  dsimp only
  have hm := Reader.usize_max W
  have : eachBytes rings.val ≤ rings.val.length * 2 ^ 11 := List.sum_le_card_nsmul _ _ (by simpa using fun r k => check_bytes (h r k)) |>.trans (by simp)
  simp only [cap] at hl
  step with elements_spec W rings h (by omega) as ⟨n, hn⟩
  step as ⟨n1, hn1⟩
  split
  · rw [if_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact each_spec W rings h b (by scalar_tac)
/-- The sum of the first values under one reading. -/
def total {R : Type} [AddCommMonoid R] (rd : Vec → List R) (e : List Vec) : R := (e.map fun v => (rd v).getD 0 0).sum
/-- The four sums of the code. -/
def Sums (n : ℕ) (s : firm.tally.Sums) (e : List Vec) : Prop :=
  elK s.k = total Vec.ks e ∧ IsF s.f (total Vec.fs e) ∧ IsP26 s.p (total Vec.ts e) ∧ IsL n s.l (total (Vec.ls n) e)
theorem add_spec {n : Usize} (hn : n.val ≤ 41) {s e r d v} (hs : Sums n.val s e) (hr : r ∈ [program.Ring.K, .F, .P26, .L n]) (h : IsVec 2 1 r 1 d v) (t : v.There) :
    firm.tally.Sums.add s d n ⦃ s' => Sums n.val s' (e ++ [v]) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨a, rfl, rfl, l⟩ := h.k t
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 l
    simp only [firm.tally.Sums.add]
    step*
    simp_all [Sums, total, Vec.ks, Vec.fs, Vec.ts, Vec.ls, elsK]
  · obtain ⟨a, rfl, rfl, l, k⟩ := h.f t
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 l
    simp only [firm.tally.Sums.add]
    step as ⟨y, hy⟩
    step with plusF_spec s.f y h2.1 (k _ (hy ▸ List.getElem_mem _)) as ⟨z, hz⟩
    simp_all [Sums, total, Vec.ks, Vec.fs, Vec.ts, Vec.ls, elsF, IsF]
  · obtain ⟨a, rfl, rfl, l, k⟩ := h.p26 t
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 l
    simp only [firm.tally.Sums.add, store.Data.p, bind_tc_ok]
    have : 0 < a.deref.val.length := by simp [l]
    step as ⟨y, hy⟩
    step with fp.P.plus_spec s.p y h3.1 (k _ (by simp [hy])) as ⟨z, hz⟩
    simp_all [Sums, total, Vec.ks, Vec.fs, Vec.ts, Vec.ls, elsP, IsP26]
  · obtain ⟨a, rfl, rfl, -, l, -⟩ := h.lam t
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 l
    simp only [firm.tally.Sums.add]
    step as ⟨y, hy⟩
    step with Polys.lam_plus s.l y n (by omega) as ⟨z, hz⟩
    simp_all [Sums, total, Vec.ks, Vec.fs, Vec.ts, IsL]
/-- In one ring, the entries cancel exactly if the sum of all their values under its reading is zero. -/
theorem cancel_in {R : Type} [AddCommMonoid R] (rd : Vec → List R) (wrap : List R → Vec) (ring : Ring) {rings : List Ring} (nd : rings.Nodup)
    (zero : Vec.zero ring 1 = wrap [0]) (add : ∀ a v, v.Has ring 1 → (wrap [a]).add v = wrap [a + (rd v).getD 0 0]) (inj : ∀ a, wrap [a] = wrap [0] → a = 0)
    (other : ∀ r ∈ rings, r ≠ ring → ∀ v, Vec.Has r 1 v → rd v = []) {es : List (List Vec)} (h : ∀ e ∈ es, List.Forall₂ (fun r y => Vec.Has r 1 y) rings e) :
    total rd es.flatten = 0 ↔ ∀ i < rings.length, rings[i]! = ring → es.foldl (fun sum e => Vec.add sum e[i]!) (.zero ring 1) = .zero ring 1 := by
  have one : ∀ e, List.Forall₂ (fun r y => Vec.Has r 1 y) rings e → total rd e = ∑ i ∈ Finset.range rings.length with rings[i]! = ring, (rd e[i]!).getD 0 0 := by
    intro e he
    rw [total, map_of_get (g := fun i => (rd e[i]!).getD 0 0) he.length_eq.symm fun _ _ => rfl, Finset.sum_filter, ← Finset.sum_range_list]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have k := (List.forall₂_iff_get.1 he).2 i hi (he.length_eq ▸ hi)
    split
    · rfl
    · rename_i c
      rw [getElem!_pos rings i hi] at c
      rw [getElem!_pos e i (he.length_eq ▸ hi), show rd (e[i]'(he.length_eq ▸ hi)) = [] from other _ (List.getElem_mem hi) c _ k]; rfl
  have fold : ∀ i < rings.length, rings[i]! = ring → ∀ a, es.foldl (fun sum e => Vec.add sum e[i]!) (wrap [a]) =
      wrap [a + (es.map fun e => (rd e[i]!).getD 0 0).sum] := by
    intro i hi c
    induction es with
    | nil => simp
    | cons e es ih =>
      intro a
      have he := h e (by simp)
      have k := (List.forall₂_iff_get.1 he).2 i hi (he.length_eq ▸ hi)
      rw [getElem!_pos rings i hi] at c
      rw [List.foldl_cons, add _ _ (by rw [getElem!_pos e i (he.length_eq ▸ hi), ← c]; exact k), ih fun _ k => h _ (by simp [k])]
      simp [add_assoc]
  have all : total rd es.flatten = ∑ i ∈ Finset.range rings.length with rings[i]! = ring, (es.map fun e => (rd e[i]!).getD 0 0).sum := by
    clear fold
    induction es with
    | nil => simp [total]
    | cons e es ih =>
      have := ih fun _ k => h _ (by simp [k])
      simp only [total, List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at this ⊢
      rw [this, ← one e (h e (by simp)), total]
  rw [all, zero]
  by_cases c : ring ∈ rings
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem c
    have alone : ∀ j < rings.length, rings[j]! = ring ↔ j = i := fun j hj => by rw [getElem!_pos rings j hj, ← e, nd.getElem_inj_iff]
    rw [Finset.sum_eq_single_of_mem i (by simp [hi, e]) fun j hj k => absurd ((alone j (by simp at hj; exact hj.1)).1 (Finset.mem_filter.1 hj).2) k]
    refine ⟨fun k j hj c => by obtain rfl := (alone j hj).1 c; rw [fold _ hj c, k, add_zero], fun k => ?_⟩
    have := k i hi ((alone i hi).2 rfl)
    rw [fold _ hi ((alone i hi).2 rfl), zero_add] at this
    exact inj _ this
  · have : ∀ j < rings.length, rings[j]! ≠ ring := fun j hj k => c (by rw [← k, getElem!_pos rings j hj]; exact List.getElem_mem hj)
    rw [Finset.filter_false_of_mem fun j hj => this j (Finset.mem_range.1 hj)]
    exact ⟨fun _ j hj k => absurd k (this j hj), fun _ => rfl⟩
theorem cancel_iff {n : Usize} {rings : List Ring} (nd : rings.Nodup) (hr : ∀ r ∈ rings, r ∈ [program.Ring.K, .F, .P26, .L n]) {es : List (List Vec)}
    (h : ∀ e ∈ es, List.Forall₂ (fun r y => Vec.Has r 1 y) rings e) : Cancel rings es ↔ total Vec.ks es.flatten = 0 ∧ total Vec.fs es.flatten = 0 ∧
      total Vec.ts es.flatten = 0 ∧ total (Vec.ls n.val) es.flatten = 0 := by
  have single : ∀ {α : Type} [Zero α] {l : List α}, l.length = 1 → l = [l.getD 0 0] := fun h => by obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h; rfl
  have cases' : ∀ r ∈ rings, r = .K ∨ r = .F ∨ r = .P26 ∨ r = .L n := fun r k => by simpa using hr r k
  rw [cancel_in Vec.ks .k .K nd rfl (fun a v k => by rw [k.1, single k.2]; rfl) (by simp) ?_ h,
    cancel_in Vec.fs .f .F nd rfl (fun a v k => by rw [k.1, single k.2]; rfl) (by simp) ?_ h,
    cancel_in Vec.ts .p26 .P26 nd rfl (fun a v k => by rw [k.1, single k.2]; rfl) (by simp) ?_ h,
    cancel_in (Vec.ls n.val) (.two n.val) (.L n) nd rfl (fun a v k => by rw [k.1, single k.2]; simp [Vec.add]) (by simp) ?_ h]
  · refine ⟨fun k => ⟨fun i hi c => c ▸ k i hi, fun i hi c => c ▸ k i hi, fun i hi c => c ▸ k i hi, fun i hi c => c ▸ k i hi⟩, fun ⟨a, b, c, d⟩ i hi => ?_⟩
    rcases cases' rings[i]! (by rw [getElem!_pos rings i hi]; exact List.getElem_mem hi) with e | e | e | e
    exacts [e ▸ a i hi e, e ▸ b i hi e, e ▸ c i hi e, e ▸ d i hi e]
  all_goals
    intro r k c v hv
    rcases cases' r k with rfl | rfl | rfl | rfl <;> first | exact absurd rfl c | (rw [hv.1]; rfl)
theorem width_spec {n : Usize} (rings : Slice Ring) (hr : ∀ r ∈ rings.val, r ∈ [program.Ring.K, .F, .P26, .L n]) :
    firm.tally.width rings ⦃ b => b = n ∨ b = 1#usize ∧ .L n ∉ rings.val ⦄ := by
  unfold firm.tally.width firm.tally.width_loop
  refine index_loop _ (fun k b => b = n ∨ b = 1#usize ∧ .L n ∉ rings.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    have hi' : i.val < rings.val.length := by simpa using hi
    have k := hr _ (List.getElem_mem hi')
    simp only [firm.tally.width_loop.body, e, bind_tc_ok]
    step as ⟨r, e'⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi', ← e']
    rw [← e'] at k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl | rfl <;> simpa using by first | exact h | trivial
  · intro it it' b e h
    simpa [firm.tally.width_loop.body, e] using h
theorem cancels_spec (W : Words64) (rings : Slice Ring) (h : ∀ r ∈ rings.val, CheckRing r) (hl : rings.val.length < cap)
    (entries : Slice (alloc.vec.Vec U8)) (T : TallyRings rings.val) : firm.tally.cancels rings entries ⦃ r =>
      Matches (fun b v => b = true ↔ Cancel rings.val v) r (orElse .Malformed (entries.val.mapM fun e => entryOf rings.val (bytes e.val))) ⦄ := by
  unfold firm.tally.cancels
  obtain ⟨n0, n1, n2, nd, hr⟩ := T
  step with width_spec rings hr as ⟨n, hn⟩
  obtain ⟨n1, n2, hr⟩ : 1 ≤ n.val ∧ n.val ≤ 41 ∧ ∀ r ∈ rings.val, r ∈ [program.Ring.K, .F, .P26, .L n] := by
    rcases hn with rfl | ⟨rfl, k⟩
    · exact ⟨n1, n2, hr⟩
    · exact ⟨by simp, by simp, fun r c => by have := hr r c; simp at this ⊢; rcases this with e | e | e | rfl <;> simp_all⟩
  have entry : ∀ s e (b : Slice U8), Sums n.val s e → firm.tally.Sums.entry s rings b n ⦃ r s' =>
      Matches (fun _ v => Sums n.val s' (e ++ v)) r (orElse .Malformed (entryOf rings.val (bytes b.val))) ⦄ := fun s e b hs => by
    unfold firm.tally.Sums.entry firm.tally.Sums.entry_loop
    step with elements_spec' W rings h hl b as ⟨r, k0⟩
    rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨x, v, rfl, k, k1, k2, k3⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
    · exact (spec_ok _).2 rfl
    have has := has_of_each h (show eachOf rings.val (bytes b.val) = some v by unfold entryOf at k; split at k <;> simp_all)
    refine spec_bind (index_loop _ (fun i s' => Sums n.val s' (e ++ v.take i)) (fun s' => Sums n.val s' (e ++ v)) _ _ _ (by simp) (by simpa) ?_ ?_)
      fun s' hs' => (spec_ok _).2 hs'
    · intro i it it' s1 hi e' h1
      have hi' : i.val < x.val.length := by simpa using hi
      simp only [firm.tally.Sums.entry_loop.body, e', bind_tc_ok]
      step as ⟨d, hd⟩
      have t := ((List.forall₂_iff_get.1 has).2 i.val (by omega) (by omega)).there
      step with add_spec n2 h1 (hr _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)) (hd ▸ k3 _ hi')
        (by rwa [getElem!_pos _ _ (by omega)]) as ⟨s2, h2⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← List.append_assoc]
      exact ⟨_, rfl, by rwa [getElem!_pos _ _ (by omega)] at h2⟩
    · intro it it' s1 e' h1
      simp only [firm.tally.Sums.entry_loop.body, e', bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h1⟩
  have all : firm.tally.Sums.entries ⟨k.K.ZERO, fq.F.ZERO, fp.P.ZERO, lam.Lam.ZERO⟩ rings entries n ⦃ r s => Matches (fun _ v => Sums n.val s v.flatten) r
      (orElse .Malformed (entries.val.mapM fun e => entryOf rings.val (bytes e.val))) ⦄ := by
    unfold firm.tally.Sums.entries firm.tally.Sums.entries_loop
    refine span_loop stepsSize _ (fun j s => ∃ v, (entries.val.take j).mapM (fun e => entryOf rings.val (bytes e.val)) = some v ∧ Sums n.val s v.flatten)
      _ _ _ _ ⟨[], rfl, elK_zero, isF_zero, isP26_zero, Polys.lam_zero _⟩ ?_ ?_
    · rintro j it it' s - hj e ⟨v, h1, h2⟩
      have hj' : j.val < entries.val.length := by simpa using hj
      simp only [firm.tally.Sums.entries_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step with entry s _ u.deref h2 as ⟨r, s1, k0⟩
      rw [deref_val, hu] at k0
      rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨x, y, rfl, k, k1⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, spec_ok]
      · refine .inr ⟨_, rfl, ?_⟩
        rw [← List.take_append_drop j.val entries.val, List.mapM_append, h1, List.drop_eq_getElem_cons hj', List.mapM_cons, k]; rfl
      · refine .inl ⟨_, rfl, v ++ [y], ?_, by simpa using k1⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hj', List.mapM_append, h1, Option.toList_some, List.mapM_cons, k]; rfl
    · rintro it it' s e ⟨v, h1, h2⟩
      simp only [firm.tally.Sums.entries_loop.body, e, bind_tc_ok, spec_ok]
      rw [List.take_of_length_le (by simp)] at h1
      exact ⟨_, rfl, by rw [h1]; exact h2⟩
  step with all as ⟨r, s, k0⟩
  rcases Take.cases k0 with ⟨rfl, k⟩ | ⟨x, v, rfl, k, k1, k2, k3, k4⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
  · exact (spec_ok _).2 rfl
  have has : ∀ e ∈ v, List.Forall₂ (fun r y => Vec.Has r 1 y) rings.val e := fun e he => by
    obtain ⟨b, -, hb⟩ : ∃ b ∈ entries.val, entryOf rings.val (bytes b.val) = some e := by
      exact mapM_mem k e he
    exact has_of_each h (show eachOf rings.val (bytes b.val) = some e by unfold entryOf at hb; split at hb <;> simp_all)
  simp only [orElse, Matches.eq_def]
  have f0 : s.f = fq.F.ZERO ↔ total Vec.fs v.flatten = 0 := ⟨fun c => by rw [← k2.2, c, isF_zero.2], fun c => Rings.elF_inj k2.1 isF_zero.1 (by rw [k2.2, c, isF_zero.2])⟩
  have p0 : s.p = fp.P.ZERO ↔ total Vec.ts v.flatten = 0 :=
    ⟨fun c => by rw [← k3.2, c, isP26_zero.2], fun c => elP_inj k3.1 isP26_zero.1 (by rw [k3.2, c, isP26_zero.2])⟩
  have z := Polys.lam_zero n.val
  rw [show lam.Lam.ZERO = Array.repeat 256#usize 0#u64 by unfold lam.Lam.ZERO; rfl] at z
  have l0 : s.l = Array.repeat 256#usize 0#u64 ↔ total (Vec.ls n.val) v.flatten = 0 :=
    ⟨fun c => by rw [← k4.2, c, z.2], fun c => elL_inj n1 k4.1 z.1 (by rw [k4.2, c, z.2])⟩
  have iff := cancel_iff nd hr has
  step as ⟨b, hb⟩
  rw [k1, elK_zero] at hb
  split
  swap; · simp_all
  step with Residue.eqF_spec s.f fq.F.ZERO as ⟨b1, hb1⟩
  split
  swap; · simp_all
  step with eqP_spec s.p fp.P.ZERO as ⟨b2, hb2⟩
  split
  swap; · simp_all
  exact spec_bind (words_eq _ _) fun b3 hb3 => (spec_ok _).2 (by dsimp only; rw [iff, hb3, l0, ← hb, ← f0, ← p0, ← hb1, ← hb2]; simp [*])
end Entries

theorem entryCalls_holds : EntryCalls := fun W rings h hl =>
  ⟨fun b => ⟨Entries.each_spec W rings h b, Entries.elements_spec' W rings h hl b⟩, Entries.cancels_spec W rings h hl⟩

end Refine.SeedEngineFirm.Proof
