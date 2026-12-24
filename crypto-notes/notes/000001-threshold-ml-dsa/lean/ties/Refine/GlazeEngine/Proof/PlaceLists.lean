import Refine.GlazeEngine.Proof.PlaceStacks
import Refine.GlazeEngine.Proof.PlaceRuns
/-! # src/place.rs: kinds, and the lists of pairs and runs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc glaze_engine
open _root_.Moulin (Fp)
open Refine.MoulinUnaided.Prog.Pl
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new layout_clone)
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh
namespace Site
variable {r : Request}

/-! ## Kinds -/
def kindOf : place.Kind → Kind | .One => .one | .Pair => .pair | .Base => .base | .Five => .five
def kindAt (i : ℕ) : Kind := [Kind.one, .pair, .base, .five].getD i .five
instance : Inhabited place.Kind := ⟨.One⟩
theorem kinds_at {i : Usize} (h : i.val < 4) : Array.index_usize place.KINDS i ⦃ κ => kindOf κ = kindAt i.val ⦄ := by
  have all (j) (hj : j < 4) : kindOf place.KINDS.val[j]! = kindAt j := by unfold place.KINDS; interval_cases j <;> rfl
  exact spec_mono (array_at _ h) fun κ e => e ▸ all _ h
theorem width_spec (κ : place.Kind) : κ.ciphertexts ⦃ w => w.val = (kindOf κ).width ⦄ := by cases κ <;> exact (spec_ok _).2 rfl
theorem units_spec (κ : place.Kind) {n : Usize} (h : 1 ≤ n.val) : κ.units n ⦃ u => u.val = (kindOf κ).units n.val ⦄ := by
  cases κ
  · exact sub_is (by simp [kindOf, Kind.units]; omega)
  all_goals exact (spec_ok _).2 rfl
theorem index_spec (κ : place.Kind) : place.Placement.kind_index κ ⦃ i => i.val < 4 ∧ kindAt i.val = kindOf κ ⦄ := by
  cases κ <;> exact (spec_ok _).2 ⟨by decide, rfl⟩
theorem list_spec (κ : place.Kind) : κ.pairs ⦃ v => twos v.val = (kindOf κ).pairs ⦄ := by
  cases κ <;> simp only [place.Kind.pairs, Std.lift, bind_tc_ok] <;> exact (spec_ok _).2 rfl
theorem width_le (κ : Kind) : κ.width ≤ 6 ∧ κ.pairs.length ≤ 9 := by cases κ <;> decide
theorem first_add (κ : Kind) (g : ℕ) : r.first κ g = r.first κ 0 + g * κ.width := by simp [Request.first]
/-- The first ciphertext of the kind with number i, or the count of all. -/
def startAt (r : Request) (i : ℕ) : ℕ := r.span (Kind.all.take (i + 1))
theorem start_succ {i} (h : i < 4) : startAt r i = r.first (kindAt i) 0 ∧ startAt r (i + 1) = startAt r i + r.groups (kindAt i) * (kindAt i).width := by
  interval_cases i <;> simp [startAt, kindAt, Request.first, Request.span, Kind.all, Nat.add_assoc]
theorem kinds_succ {i} (h : i < 4) : kinds r (i + 2) = kinds r (i + 1) ++ groups r (kindAt i) (r.groups (kindAt i)) := by
  interval_cases i <;> simp [kinds, kindAt, Kind.all]

/-! ## Pairs and runs -/
abbrev Pairs := alloc.vec.Vec (Std.Array Usize 2#usize) × alloc.vec.Vec (Usize × core.ops.range.Range Usize)
/-- The pairs so far, with the runs of their squares. -/
def Lists (x : Pairs) (T : List Tagged) : Prop := twos x.1.val = T.map (·.1) ∧
  x.2.val.map (fun y => (y.1.val, y.2.start.val, y.2.end.val)) = (runs T).map fun y => (y.1, 0, y.2)
theorem runs_le (T : List Tagged) : (runs T).length ≤ T.length := (List.length_filterMap_le ..).trans_eq List.length_zipIdx
theorem group_spec {κ : place.Kind} {base used : Usize} {ps os T} (h : Lists (ps, os) T) (few : T.length < 2 ^ 20) (hb : base.val < 2 ^ 20) :
    place.group κ base used ps os ⦃ x => Lists x (T ++ (kindOf κ).pairs.map fun p => ((base.val + p.1, base.val + p.2), used.val)) ⦄ := by
  unfold place.group place.group_loop
  refine spec_bind (list_spec κ) fun v hv => ?_
  have len : v.val.length = (kindOf κ).pairs.length := by rw [← hv, twos_len]
  have w := width_le (kindOf κ)
  refine index_loop _ (fun i (x : Pairs) => Lists x (T ++ ((kindOf κ).pairs.take i).map fun p => ((base.val + p.1, base.val + p.2), used.val)))
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' ⟨ps, os⟩ hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    have at' : ((v.val[i.val]!).val[0]!.val, (v.val[i.val]!).val[1]!.val) = (kindOf κ).pairs[i.val] := by
      rw [getElem!_pos v.val _ hi]; simp only [← hv, twos, List.getElem_map]
    have lt := (kindOf κ).pairs_lt _ (List.getElem_mem (len ▸ hi))
    obtain ⟨a0, a1⟩ := Prod.ext_iff.1 at'
    have lp : ps.val.length = T.length + i.val := by
      have := congrArg List.length h1
      simp only [twos_len, List.length_map, List.length_append, List.length_take] at this; omega
    have lo : os.val.length ≤ T.length + i.val := by
      have := congrArg List.length h2
      have := runs_le (T ++ ((kindOf κ).pairs.take i).map fun p => ((base.val + p.1, base.val + p.2), used.val))
      simp only [List.length_map, List.length_append, List.length_take] at *; omega
    dsimp only at a0 a1
    simp only [place.group_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at v hi) fun a ea => spec_bind (array_at a (by decide)) fun x ex => ?_
    refine spec_bind (vec_at v hi) fun a' ea' => spec_bind (array_at a' (by decide)) fun y ey => ?_
    subst ea ea'
    replace ex : x.val = (kindOf κ).pairs[i.val].1 := ex ▸ a0
    replace ey : y.val = (kindOf κ).pairs[i.val].2 := ey ▸ a1
    refine spec_bind (Pₘ := fun o => o.val = os.val ++ if x.val = y.val then [(ps.len, (⟨0#usize, used⟩ : core.ops.range.Range Usize))] else []) (ite_spec
      (fun c => spec_mono (push_is _ _ (by omega)) fun o ho => by rw [ho, if_pos (congrArg _ c)])
      fun c => (spec_ok _).2 (by rw [if_neg fun d => c (UScalar.eq_of_val_eq d), List.append_nil])) fun o ho => ?_
    refine spec_bind (vec_at v hi) fun a ea => spec_bind (array_at a (by decide)) fun x' ex' => ?_
    subst ea
    refine spec_bind (add_is (n := base.val + x.val) (by rw [ex', ex]; exact congrArg _ a0) (by omega)) fun s hs => ?_
    refine spec_bind (vec_at v hi) fun a ea => spec_bind (array_at a (by decide)) fun y' ey' => ?_
    subst ea
    refine spec_bind (add_is (n := base.val + y.val) (by rw [ey', ey]; exact congrArg _ a1) (by omega)) fun t ht => ?_
    refine spec_bind (push_is _ _ (by omega)) fun p hp => (spec_ok _).2 ⟨(p, o), rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (len ▸ hi), List.map_append, ← List.append_assoc, List.map_singleton]
    refine ⟨by rw [hp, twos_push _ (a := s) (b := t) rfl, h1, List.map_append (l₁ := _ ++ _), hs, ht, ex, ey]; rfl, ?_⟩
    rw [runs_push, ho, List.map_append, List.map_append, h2, ← ex, ← ey]
    simp only [add_right_inj]
    split_ifs <;> simp [lp]; omega
  · rintro it it' ⟨ps, os⟩ e h
    simp only [place.group_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [len])] at h
theorem groups_len (κ : Kind) (n : ℕ) : (groups r κ n).length ≤ 9 * n := by
  have := (width_le κ).2
  simp only [groups, group, List.length_flatMap, List.length_map, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  nlinarith
theorem kind_spec {first : Std.Array Usize 4#usize} {k n all : Usize} (hk : k.val < 4) (hf : first.val[k.val]!.val = r.first (kindAt k.val) 0)
    (hn : n.val = r.groups (kindAt k.val)) (ha : all.val = (kindAt k.val).units r.n * r.A) (top : cts r ≤ 176) {ps os T} (h : Lists (ps, os) T)
    (few : T.length < 2 ^ 19) : place.Placement.new_loop1_loop0 ⟨0#usize, n⟩ first ps os k all ⦃ x =>
      Lists x (T ++ groups r (kindAt k.val) n.val) ⦄ := by
  unfold place.Placement.new_loop1_loop0
  refine index_loop _ (fun g (x : Pairs) => Lists x (T ++ groups r (kindAt k.val) g)) _ _ _ _ (by simp) (by simpa [groups] using h) ?_ ?_
  · rintro g it it' ⟨ps, os⟩ hg e h
    rw [hn] at hg
    have pos : 0 < (kindAt k.val).width := by cases kindAt k.val <;> decide
    have lt := Request.first_lt hg pos
    have add := first_add (r := r) (kindAt k.val) g.val
    have := Nat.le_mul_of_pos_right g.val pos
    have := groups_len (r := r) (kindAt k.val) g.val
    unfold cts at top
    simp only [place.Placement.new_loop1_loop0.body, e, bind_tc_ok]
    refine spec_bind (array_at first hk) fun a ea => spec_bind (kinds_at hk) fun κ hκ => spec_bind (width_spec κ) fun w hw => ?_
    refine spec_bind (mul_is (n := g.val * (kindAt k.val).width) (by rw [hw, hκ]) (by omega)) fun b hb => ?_
    refine spec_bind (add_is (n := r.first (kindAt k.val) g.val) (by rw [ea, hf, hb, add]) (by omega)) fun base hbase => ?_
    refine spec_bind (mul_is (n := g.val * 16384) (by rw [slots_val]) (by omega)) fun c hc => ?_
    refine spec_bind (sub_is (n := all.val - g.val * 16384) (by unfold Request.groups at hg; omega)) fun d hd => ?_
    refine spec_bind (Pₘ := fun u : Usize => u.val = used r (kindAt k.val) g.val) ?_ fun u hu => ?_
    · step as ⟨u, hu⟩
      rw [used, ← ha, ← hd, ← slots_val]; scalar_tac
    refine spec_bind (kinds_at hk) fun κ' hκ' => spec_bind (group_spec h (by rw [List.length_append]; omega) (by omega)) ?_
    rintro ⟨ps, os⟩ h'
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hbase, hu, hκ'] at h'
    rwa [groups, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
  · rintro it it' ⟨ps, os⟩ e h
    simp only [place.Placement.new_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem units_le {A n : ℕ} (h : n * A ≤ 2883584) (hn : 3 ≤ n) (κ : Kind) : κ.units n * A ≤ 2883584 := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) h
  cases κ <;> simp only [Kind.units] <;> omega
variable {A n : Usize} (ha : A.val = r.A) (hn : n.val = r.n) (three : 3 ≤ r.n) (most : r.n * r.A ≤ 2883584)
include ha hn three most
theorem counts_spec {a : Usize} (h : a.val = startAt r 0) : place.Placement.new_loop0 ⟨0#usize, 4#usize⟩ A n (Array.repeat 4#usize 0#usize)
    (Array.repeat 4#usize 0#usize) a ⦃ x => (∀ i < 4, x.1.val[i]!.val = r.first (kindAt i) 0 ∧ x.2.1.val[i]!.val = r.groups (kindAt i)) ∧
      x.2.2.val = cts r ⦄ := by
  have few (κ : Kind) : r.groups κ ≤ 176 := by have := units_le most three κ; unfold Request.groups; omega
  have top (i) (hi : i ≤ 4) : startAt r i ≤ 1056 * (i + 1) := by
    induction i with
    | zero => have := few .row; simp [startAt, Request.span, Kind.all, Kind.width]; omega
    | succ i ih =>
      have := Nat.mul_le_mul (few (kindAt i)) (width_le (kindAt i)).1
      have := ih (by omega)
      rw [(start_succ (by omega)).2]; omega
  unfold place.Placement.new_loop0
  refine index_loop _ (fun k (x : Std.Array Usize 4#usize × Std.Array Usize 4#usize × Usize) =>
    (∀ i < k, x.1.val[i]!.val = r.first (kindAt i) 0 ∧ x.2.1.val[i]!.val = r.groups (kindAt i)) ∧ x.2.2.val = startAt r k)
    _ _ _ _ (by simp) ⟨by simp, h⟩ ?_ ?_
  · rintro k it it' ⟨f, g, a⟩ hk e ⟨h1, h2⟩
    have hk : k.val < 4 := hk
    have := units_le most three (kindAt k.val)
    have := top (k.val + 1) hk
    obtain ⟨s1, s2⟩ := start_succ (r := r) hk
    dsimp only at h1 h2
    simp only [place.Placement.new_loop0.body, e, bind_tc_ok]
    step as ⟨f', hf⟩
    refine spec_bind (kinds_at hk) fun κ hκ => spec_bind (units_spec κ (by omega)) fun u hu => ?_
    refine spec_bind (mul_is (n := (kindAt k.val).units r.n * r.A) (by rw [hu, hκ, hn, ha]) (by omega)) fun b hb => ?_
    refine spec_bind (ceil_is slots_val (by decide)) fun c hc => ?_
    replace hc : c.val = r.groups (kindAt k.val) := by rw [hc, hb, Request.groups]; omega
    step as ⟨g', hg⟩
    have eg (i) : g'.val[i]! = if i = k.val then c else g.val[i]! := by rw [hg]; split_ifs <;> simp_lists [*]
    have ef (i) : f'.val[i]! = if i = k.val then a else f.val[i]! := by rw [hf]; split_ifs <;> simp_lists [*]
    refine spec_bind (array_at g' hk) fun d hd => spec_bind (kinds_at hk) fun κ' hκ' => spec_bind (width_spec κ') fun w hw => ?_
    refine spec_bind (mul_is (n := r.groups (kindAt k.val) * (kindAt k.val).width) (by rw [hd, eg, if_pos rfl, hc, hw, hκ']) (by omega)) fun y hy => ?_
    refine spec_bind (add_is (n := startAt r (k.val + 1)) (by omega) (by omega)) fun z hz => (spec_ok _).2 ⟨(f', g', z), rfl, fun i hi => ?_, hz⟩
    dsimp only
    rw [ef, eg]
    split_ifs with c
    · exact c ▸ ⟨h2.trans s1, hc⟩
    · exact h1 i (by omega)
  · rintro it it' ⟨f, g, a⟩ e h
    simp only [place.Placement.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem lists_spec {f g : Std.Array Usize 4#usize} (h : ∀ i < 4, f.val[i]!.val = r.first (kindAt i) 0 ∧ g.val[i]!.val = r.groups (kindAt i))
    (top : cts r ≤ 176) {ps os} (hl : Lists (ps, os) (kinds r 1)) :
    place.Placement.new_loop1 ⟨0#usize, 4#usize⟩ A n f g ps os ⦃ x => Lists x (kinds r 5) ⦄ := by
  have few (κ : Kind) : (groups r κ (r.groups κ)).length ≤ 1584 := by
    have := units_le most three κ; have := groups_len (r := r) κ (r.groups κ); unfold Request.groups at *; omega
  have len (i) (hi : i ≤ 4) : (kinds r (i + 1)).length ≤ 1584 * (i + 1) := by
    induction i with
    | zero => simpa [kinds, Kind.all] using few .row
    | succ i ih => have := few (kindAt i); have := ih (by omega); rw [kinds_succ (by omega), List.length_append]; omega
  unfold place.Placement.new_loop1
  refine index_loop _ (fun k (x : Pairs) => Lists x (kinds r (k + 1))) _ _ _ _ (by simp) hl ?_ ?_
  · rintro k it it' ⟨ps, os⟩ hk e hl
    have hk : k.val < 4 := hk
    have := units_le most three (kindAt k.val)
    have := len k.val hk.le
    simp only [place.Placement.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (kinds_at hk) fun κ hκ => spec_bind (units_spec κ (by omega)) fun u hu => ?_
    refine spec_bind (mul_is (n := (kindAt k.val).units r.n * r.A) (by rw [hu, hκ, hn, ha]) (by omega)) fun b hb => ?_
    refine spec_bind (array_at g hk) fun c hc => ?_
    have hc : c.val = r.groups (kindAt k.val) := hc ▸ (h _ hk).2
    refine spec_bind (kind_spec hk (h _ hk).1 hc hb top hl (by omega)) ?_
    rintro ⟨ps, os⟩ h'
    exact (spec_ok _).2 ⟨_, rfl, by rwa [kinds_succ hk, ← hc]⟩
  · rintro it it' ⟨ps, os⟩ e h
    simp only [place.Placement.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Site
end Refine.GlazeEngine.Prog
