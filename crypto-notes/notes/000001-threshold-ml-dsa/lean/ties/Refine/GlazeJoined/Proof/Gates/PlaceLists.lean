import Refine.MoulinUnaided.Proof.Program.Small
import Refine.GlazeJoined.Proof.Gates.PlaceRuns
/-! # src/place.rs: kinds, and the lists of pairs and runs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc glaze_joined
open _root_.Moulin (Fp)
open Refine.MoulinUnaided.Prog.Pl
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new layout_clone)
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh
namespace Site
variable {r : Request}

/-! ## Kinds -/
theorem kind_facts (w : Bool) : ∀ i < 5, sourcesOf (kindAt i) + twinsOf w (kindAt i) = (kindAt i).width w ∧ (kindAt i).width w ≤ 6 ∧
    ((kindAt i).pairs w).length ≤ 7 ∧ 1 ≤ sourcesOf (kindAt i) ∧ (∀ p < ((kindAt i).pairs w).length, p < sourcesOf (kindAt i) ↔
      ((kindAt i).pairs w)[p]!.1 = ((kindAt i).pairs w)[p]!.2) ∧ let s := sourcesOf (kindAt i)
    (List.range s).map (fun a => (a, a)) ++ (List.range s).flatMap (fun a => (List.range (s - (a + 1))).map fun b => (a, a + 1 + b)) ++
      (List.range (twinsOf w (kindAt i))).map (fun j => (s - 1, s + j)) = (kindAt i).pairs w := by cases w <;> decide
theorem first_add (κ : Kind) (g : ℕ) : r.first κ g = r.first κ 0 + g * κ.width r.w := by simp [Request.first]
/-- The first ciphertext of the kind with number i, or the count of all. -/
def startAt (r : Request) (i : ℕ) : ℕ := r.span (Kind.all.take (i + 1))
theorem start_succ {i} (h : i < 5) :
    startAt r i = r.first (kindAt i) 0 ∧ startAt r (i + 1) = startAt r i + r.groups (kindAt i) * (kindAt i).width r.w := by
  interval_cases i <;> simp [startAt, kindAt, Request.first, Request.span, Kind.all, Nat.add_assoc]
theorem kinds_succ {i} (h : i < 5) : kinds r (i + 2) = kinds r (i + 1) ++ groups r (kindAt i) (r.groups (kindAt i)) := by
  interval_cases i <;> simp [kinds, kindAt, Kind.all]
theorem kinds_one : kinds r 1 = [] := by
  simp only [kinds, Kind.all, List.take, List.flatMap_singleton, groups]
  exact List.flatMap_eq_nil_iff.2 fun _ _ => rfl
abbrev Shape := Std.Array (Std.Array Usize 3#usize) 5#usize
theorem shape_at {a : Shape} {k j : Usize} (hk : k.val < 5) (hj : j.val < 3) {β : Type} {f : Usize → Result β} {Q : β → Prop}
    (h : f a.val[k.val]!.val[j.val]! ⦃ Q ⦄) : (do let x ← Array.index_usize a k; let y ← Array.index_usize x j; f y) ⦃ Q ⦄ :=
  spec_bind (array_at a hk) fun x ex => spec_bind (array_at x hj) fun _ ey => ey ▸ ex ▸ h
variable [X : glaze_joined.Ext]
theorem pairs_of_spec {s t : Usize} (hs : 1 ≤ s.val ∧ s.val ≤ 3) (ht : t.val ≤ 5) : place.pairs_of s t ⦃ v => twos v.val =
    (List.range s.val).map (fun a => (a, a)) ++ (List.range s.val).flatMap (fun a => (List.range (s.val - (a + 1))).map fun b => (a, a + 1 + b)) ++
      (List.range t.val).map fun j => (s.val - 1, s.val + j) ⦄ := by
  have len {l : List (Std.Array Usize 2#usize)} {x} (h : twos l = x) : l.length = x.length := by rw [← h, twos_len]
  unfold place.pairs_of place.pairs_of_loop0 place.pairs_of_loop1 place.pairs_of_loop2
  refine spec_bind (Pₘ := fun v => twos v.val = (List.range s.val).map fun a => (a, a)) ?_ fun u hu => ?_
  · refine index_loop _ (fun i (v : alloc.vec.Vec (Std.Array Usize 2#usize)) => twos v.val = (List.range i).map fun a => (a, a)) _ _ _ _ (by simp) rfl
      (fun i it it' v hi e h => ?_) fun it it' v e h => ?_ <;> simp only [place.pairs_of_loop0.body, e, bind_tc_ok]
    · refine spec_bind (push_is _ _ (by rw [len h]; simp; omega)) fun p hp => (spec_ok _).2 ⟨p, rfl, ?_⟩
      rw [hp, twos_push _ (a := i) (b := i) rfl, h, List.range_succ, List.map_append]; rfl
    · exact (spec_ok _).2 ⟨_, rfl, h⟩
  let F (a : ℕ) := (List.range (s.val - (a + 1))).map fun b => (a, a + 1 + b)
  refine spec_bind (Pₘ := fun v => twos v.val = twos u.val ++ (List.range s.val).flatMap F ∧ v.val.length ≤ 3 + 3 * s.val) ?_ fun v ⟨hv, lv⟩ => ?_
  · refine index_loop _ (fun i (v : alloc.vec.Vec (Std.Array Usize 2#usize)) => twos v.val = twos u.val ++ (List.range i).flatMap F ∧ v.val.length ≤ 3 + 3 * i)
      _ _ _ _ (by simp) ⟨by simp, by rw [len hu]; simp; omega⟩ (fun a it it' v ha e h => ?_) fun it it' v e h => ?_ <;>
      simp only [place.pairs_of_loop1.body, e, bind_tc_ok]
    · obtain ⟨h, l⟩ := h
      refine spec_bind (add_is (n := a.val + 1) rfl (by omega)) fun i hi => ?_
      refine spec_bind (Pₘ := fun x => twos x.val = twos v.val ++ F a.val ∧ x.val.length ≤ v.val.length + 3) ?_ fun x ⟨hx, lx⟩ =>
        (spec_ok _).2 ⟨x, rfl, by rw [hx, h, List.range_succ, List.flatMap_append, List.append_assoc, List.flatMap_singleton], by omega⟩
      unfold place.pairs_of_loop1_loop0
      refine index_loop _ (fun b (x : alloc.vec.Vec (Std.Array Usize 2#usize)) => a.val + 1 ≤ b ∧
        twos x.val = twos v.val ++ (List.range (b - (a.val + 1))).map (fun b => (a.val, a.val + 1 + b)) ∧ x.val.length ≤ v.val.length + b)
        _ _ _ _ (show i.val ≤ s.val by omega) ⟨hi.ge, by simp [hi], by omega⟩ (fun b it it' x hb e h => ?_) fun it it' x e h => ?_ <;>
        simp only [place.pairs_of_loop1_loop0.body, e, bind_tc_ok]
      · obtain ⟨h0, h, l⟩ := h
        refine spec_bind (push_is _ _ (by omega)) fun p hp => (spec_ok _).2 ⟨p, rfl, by omega, ?_, by rw [hp]; simp; omega⟩
        rw [hp, twos_push _ (a := a) (b := b) rfl, h, show b.val + 1 - (a.val + 1) = b.val - (a.val + 1) + 1 by omega, List.range_succ, List.map_append,
          List.append_assoc, List.map_singleton, show a.val + 1 + (b.val - (a.val + 1)) = b.val by omega]
      · exact (spec_ok _).2 ⟨_, rfl, h.2.1, by omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine index_loop _ (fun j (x : alloc.vec.Vec (Std.Array Usize 2#usize)) => twos x.val = twos v.val ++ (List.range j).map (fun j => (s.val - 1, s.val + j)) ∧
    x.val.length ≤ v.val.length + j) _ _ _ _ (by simp) ⟨by simp, by omega⟩ (fun j it it' x hj e h => ?_) fun it it' x e h => ?_ <;>
    simp only [place.pairs_of_loop2.body, e, bind_tc_ok]
  · obtain ⟨h, l⟩ := h
    refine spec_bind (sub_is (n := s.val - 1) (by simp; omega)) fun i hi => spec_bind (add_is (n := s.val + j.val) rfl (by omega)) fun i' hi' => ?_
    refine spec_bind (push_is _ _ (by omega)) fun p hp => (spec_ok _).2 ⟨p, rfl, ?_, by rw [hp]; simp; omega⟩
    rw [hp, twos_push _ (a := i) (b := i') rfl, h, List.range_succ, List.map_append, List.append_assoc, hi, hi']; rfl
  · exact (spec_ok _).2 ⟨_, rfl, by rw [h.1, hv, hu]⟩

/-! ## Pairs and runs -/
abbrev Pairs := alloc.vec.Vec (Std.Array Usize 2#usize) × alloc.vec.Vec (Usize × core.ops.range.Range Usize)
/-- The pairs so far, with the runs of their squares. -/
def Lists (x : Pairs) (T : List Tagged) : Prop := twos x.1.val = T.map (·.1) ∧
  x.2.val.map (fun y => (y.1.val, y.2.start.val, y.2.end.val)) = (runs T).map fun y => (y.1, 0, y.2)
theorem runs_le (T : List Tagged) : (runs T).length ≤ T.length := (List.length_filterMap_le ..).trans_eq List.length_zipIdx
variable {a : Shape} (sh : ShapeIs r a) {k : Usize} (hk : k.val < 5) {list : alloc.vec.Vec (Std.Array Usize 2#usize)}
  (hl : twos list.val = (kindAt k.val).pairs r.w) {all : Usize} (ha : all.val = (kindAt k.val).units r.n r.w * r.A)
section
include sh hk hl ha
theorem group_spec {g base : Usize} (hg : g.val < r.groups (kindAt k.val)) (few : g.val < 2 ^ 10) (hb : base.val < 2 ^ 20) {ps os T} (h : Lists (ps, os) T)
    (few : T.length < 2 ^ 20) : place.Placement.new_loop1_loop0_loop0 ⟨0#usize, list.len⟩ a ps os k all list g base ⦃ x =>
      Lists x (T ++ ((kindAt k.val).pairs r.w).map fun p => ((base.val + p.1, base.val + p.2), used r (kindAt k.val) g.val)) ⦄ := by
  unfold place.Placement.new_loop1_loop0_loop0
  have len : list.val.length = ((kindAt k.val).pairs r.w).length := by rw [← hl, twos_len]
  obtain ⟨-, w1, w2, -, sq, -⟩ := kind_facts r.w _ hk
  generalize hP : (kindAt k.val).pairs r.w = P at *
  generalize hu : used r (kindAt k.val) g.val = U
  refine index_loop _ (fun i (x : Pairs) => Lists x (T ++ (P.take i).map fun p => ((base.val + p.1, base.val + p.2), U)))
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' ⟨ps, os⟩ hi e ⟨h1, h2⟩
    have hi : i.val < list.val.length := by simpa using hi
    have at' : ((list.val[i.val]!).val[0]!.val, (list.val[i.val]!).val[1]!.val) = P[i.val] := by
      rw [getElem!_pos list.val _ hi]; simp only [← hl, twos, List.getElem_map]
    have lt := (kindAt k.val).pairs_lt r.w P[i.val] (by rw [hP]; exact List.getElem_mem _)
    obtain ⟨a0, a1⟩ := Prod.ext_iff.1 at'
    have lp : ps.val.length = T.length + i.val := by
      have := congrArg List.length h1
      simp only [twos_len, List.length_map, List.length_append, List.length_take] at this; omega
    have lo : os.val.length ≤ T.length + i.val := by
      have := congrArg List.length h2
      have := runs_le (T ++ (P.take i).map fun p => ((base.val + p.1, base.val + p.2), U))
      simp only [List.length_map, List.length_append, List.length_take] at *; omega
    have sq := sq i.val (len ▸ hi)
    rw [getElem!_pos P _ (len ▸ hi)] at sq
    dsimp only at a0 a1
    simp only [place.Placement.new_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine shape_at hk (by decide) (spec_bind (Pₘ := fun o => o.val.map (fun y => (y.1.val, y.2.start.val, y.2.end.val)) =
      os.val.map (fun y => (y.1.val, y.2.start.val, y.2.end.val)) ++ if P[i.val].1 = P[i.val].2 then [(ps.val.length, 0, U)] else []) (ite_spec
      (fun c => ?_) fun c => (spec_ok _).2 (by rw [if_neg fun d => c (show i.val < _ from (sh _ hk).1 ▸ sq.2 d), List.append_nil])) fun o ho => ?_)
    · refine spec_bind (mul_is (n := g.val * 16384) (by rw [slots_val]) (by omega)) fun c' hc => ?_
      refine spec_bind (sub_is (n := all.val - g.val * 16384) (by unfold Request.groups at hg; omega)) fun d hd => ?_
      refine spec_bind (Pₘ := fun u : Usize => u.val = U) ?_ fun u eu => spec_mono (push_is _ _ (by omega)) fun o ho => ?_
      · step as ⟨u, eu⟩
        rw [← hu, used, ← ha, ← hd, ← slots_val]; scalar_tac
      · rw [ho, if_pos (sq.1 ((sh _ hk).1 ▸ c)), List.map_append, List.map_singleton, eu]; rfl
    refine spec_bind (vec_at list hi) fun x ex => spec_bind (array_at x (by decide)) fun x' ex' => ?_
    subst ex
    refine spec_bind (add_is (n := base.val + P[i.val].1) (by rw [ex']; exact congrArg _ a0) (by omega)) fun s hs => ?_
    refine spec_bind (vec_at list hi) fun y ey => spec_bind (array_at y (by decide)) fun y' ey' => ?_
    subst ey
    refine spec_bind (add_is (n := base.val + P[i.val].2) (by rw [ey']; exact congrArg _ a1) (by omega)) fun t ht => ?_
    refine spec_bind (push_is _ _ (by omega)) fun p hp => (spec_ok _).2 ⟨(p, o), rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (len ▸ hi), List.map_append, ← List.append_assoc, List.map_singleton]
    refine ⟨by rw [hp, twos_push _ (a := s) (b := t) rfl, h1, List.map_append (l₁ := _ ++ _), hs, ht]; rfl, ?_⟩
    rw [runs_push, ho, List.map_append, h2]
    simp only [add_right_inj]
    split_ifs <;> simp [lp]; omega
  · rintro it it' ⟨ps, os⟩ e h
    simp only [place.Placement.new_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [len])] at h
omit sh hl ha X in
theorem groups_len (n : ℕ) : (groups r (kindAt k.val) n).length ≤ 7 * n := by
  have := (kind_facts r.w _ hk).2.2.1
  simp only [groups, group, List.length_flatMap, List.length_map, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  nlinarith
theorem kind_spec {first : Std.Array Usize 5#usize} {n : Usize} (hf : first.val[k.val]!.val = r.first (kindAt k.val) 0)
    (hn : n.val = r.groups (kindAt k.val)) (top : cts r ≤ 176) {ps os T} (h : Lists (ps, os) T) (few : T.length < 2 ^ 19) :
    place.Placement.new_loop1_loop0 ⟨0#usize, n⟩ a first ps os k all list ⦃ x => Lists x (T ++ groups r (kindAt k.val) n.val) ⦄ := by
  unfold place.Placement.new_loop1_loop0
  refine index_loop _ (fun g (x : Pairs) => Lists x (T ++ groups r (kindAt k.val) g)) _ _ _ _ (by simp) (by simpa [groups] using h) ?_ ?_
  · rintro g it it' ⟨ps, os⟩ hg e h
    rw [hn] at hg
    obtain ⟨w0, w1, -, w3, -⟩ := kind_facts r.w _ hk
    have pos : 0 < (kindAt k.val).width r.w := by omega
    have lt := Request.first_lt hg pos
    have add := first_add (r := r) (kindAt k.val) g.val
    have := Nat.le_mul_of_pos_right g.val pos
    have := groups_len (r := r) hk g.val
    unfold cts at top
    simp only [place.Placement.new_loop1_loop0.body, e, bind_tc_ok]
    refine spec_bind (array_at first hk) fun x ex => shape_at hk (by decide) (shape_at hk (by decide) ?_)
    refine spec_bind (add_is (n := (kindAt k.val).width r.w) (by rw [← w0, ← (sh _ hk).1, ← (sh _ hk).2.1]; rfl) (by omega)) fun w hw => ?_
    refine spec_bind (mul_is (n := g.val * (kindAt k.val).width r.w) (by rw [hw]) (by omega)) fun b hb => ?_
    refine spec_bind (add_is (n := r.first (kindAt k.val) g.val) (by rw [ex, hf, hb, add]) (by omega)) fun base hbase => ?_
    refine spec_bind (group_spec sh hk hl ha hg (by omega) (by omega) h (by rw [List.length_append]; omega)) ?_
    rintro ⟨ps, os⟩ h'
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hbase] at h'
    rwa [groups, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
  · rintro it it' ⟨ps, os⟩ e h
    simp only [place.Placement.new_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end
omit X in
theorem units_le {A n : ℕ} {w : Bool} (h : n * A ≤ 11534336) (hn : 3 ≤ n) (κ : Kind) : κ.units n w * A ≤ 11534336 := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) h
  have := w.toNat_le
  cases κ <;> simp only [Kind.units] <;> omega
theorem five : place.KINDS.val = 5 := by unfold place.KINDS; rfl
variable {A : Usize} (hA : A.val = r.A) (three : 3 ≤ r.n) (most : r.n * r.A ≤ 11534336)
include sh hA three most
theorem counts_spec {x : Usize} (h : x.val = startAt r 0) : place.Placement.new_loop0 ⟨0#usize, place.KINDS⟩ A a (Array.repeat 5#usize 0#usize) x ⦃ x =>
    (∀ i < 5, x.1.val[i]!.val = r.first (kindAt i) 0) ∧ x.2.val = cts r ⦄ := by
  have few (κ : Kind) : r.groups κ ≤ 704 := by have := units_le (w := r.w) most three κ ; unfold Request.groups; omega
  have top (i) (hi : i ≤ 5) : startAt r i ≤ 4224 * (i + 1) := by
    induction i with
    | zero => have := few .plain; simp [startAt, Request.span, Kind.all, Kind.width]; omega
    | succ i ih =>
      have := Nat.mul_le_mul (few (kindAt i)) (kind_facts r.w i hi).2.1
      have := ih (by omega)
      rw [(start_succ (by omega)).2]; omega
  unfold place.Placement.new_loop0
  refine index_loop _ (fun k (x : Std.Array Usize 5#usize × Usize) => (∀ i < k, x.1.val[i]!.val = r.first (kindAt i) 0) ∧ x.2.val = startAt r k)
    _ _ _ _ (by simp) ⟨by simp, h⟩ ?_ ?_
  · rintro k it it' ⟨f, x⟩ hk e ⟨h1, h2⟩
    have hk : k.val < 5 := five ▸ hk
    have := units_le (w := r.w) most three (kindAt k.val)
    have := top (k.val + 1) hk
    obtain ⟨s1, s2⟩ := start_succ (r := r) hk
    obtain ⟨w0, w1, -⟩ := kind_facts r.w _ hk
    dsimp only at h1 h2
    simp only [place.Placement.new_loop0.body, e, bind_tc_ok]
    step as ⟨f', hf⟩
    refine shape_at hk (by decide) (spec_bind (mul_is (n := (kindAt k.val).units r.n r.w * r.A) (by rw [← (sh _ hk).2.2, hA]; rfl) (by omega)) fun b hb => ?_)
    refine spec_bind (ceil_is slots_val (by decide)) fun c hc => shape_at hk (by decide) (shape_at hk (by decide) ?_)
    replace hc : c.val = r.groups (kindAt k.val) := by rw [hc, hb, Request.groups]; omega
    have ef (i) : f'.val[i]! = if i = k.val then x else f.val[i]! := by rw [hf]; split_ifs <;> simp_lists [*]
    refine spec_bind (add_is (n := (kindAt k.val).width r.w) (by rw [← w0, ← (sh _ hk).1, ← (sh _ hk).2.1]; rfl) (by omega)) fun w hw => ?_
    refine spec_bind (mul_is (n := r.groups (kindAt k.val) * (kindAt k.val).width r.w) (by rw [hc, hw]) (by omega)) fun y hy => ?_
    refine spec_bind (add_is (n := startAt r (k.val + 1)) (by omega) (by omega)) fun z hz => (spec_ok _).2 ⟨(f', z), rfl, fun i hi => ?_, hz⟩
    dsimp only
    rw [ef]
    split_ifs with c
    · exact c ▸ h2.trans s1
    · exact h1 i (by omega)
  · rintro it it' ⟨f, x⟩ e h
    simp only [place.Placement.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [five] at h⟩
theorem lists_spec {f : Std.Array Usize 5#usize} (h : ∀ i < 5, f.val[i]!.val = r.first (kindAt i) 0) (top : cts r ≤ 176) {ps os}
    (hl : Lists (ps, os) (kinds r 1)) : place.Placement.new_loop1 ⟨0#usize, place.KINDS⟩ A a f ps os ⦃ x => Lists x (kinds r 6) ⦄ := by
  have len (i) (hi : i ≤ 5) : (kinds r (i + 1)).length ≤ 4928 * i := by
    induction i with
    | zero => rw [kinds_one]; rfl
    | succ i ih =>
      have := units_le (w := r.w) most three (kindAt i)
      have := groups_len (r := r) (k := .ofNatCore i (by cases System.Platform.numBits_eq <;> simp only [UScalarTy.numBits, *] <;> omega)) hi (r.groups (kindAt i))
      have := ih (by omega)
      rw [kinds_succ (by omega), List.length_append]
      unfold Request.groups at *
      change (groups r (kindAt i) _).length ≤ _ at *
      omega
  unfold place.Placement.new_loop1
  refine index_loop _ (fun k (x : Pairs) => Lists x (kinds r (k + 1))) _ _ _ _ (by simp) hl ?_ ?_
  · rintro k it it' ⟨ps, os⟩ hk e hl
    have hk : k.val < 5 := five ▸ hk
    have := units_le (w := r.w) most three (kindAt k.val)
    have := len k.val hk.le
    obtain ⟨w0, w1, -, w3, -, w5⟩ := kind_facts r.w _ hk
    obtain ⟨e0, e1, e2⟩ := sh _ hk
    simp only [place.Placement.new_loop1.body, e, bind_tc_ok]
    refine shape_at hk (by decide) (spec_bind (mul_is (n := (kindAt k.val).units r.n r.w * r.A) (by rw [← e2, hA]; rfl) (by omega)) fun b hb => ?_)
    refine shape_at hk (by decide) (shape_at hk (by decide) (spec_bind (pairs_of_spec (s := a.val[k.val]!.val[0]!) (t := a.val[k.val]!.val[1]!)
      (by rw [e0]; exact ⟨w3, by cases kindAt k.val <;> decide⟩) (by omega)) fun v hv => spec_bind (ceil_is slots_val (by decide)) fun c hc => ?_))
    replace hc : c.val = r.groups (kindAt k.val) := by rw [hc, hb, Request.groups]; omega
    refine spec_bind (kind_spec sh hk (by rw [hv, e0, e1]; exact w5) hb (h _ hk) hc top hl (by omega)) ?_
    rintro ⟨ps, os⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by rwa [kinds_succ hk, ← hc]⟩
  · rintro it it' ⟨ps, os⟩ e h
    simp only [place.Placement.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [five] at h⟩
end Site
end Refine.JoinedGates.Prog
