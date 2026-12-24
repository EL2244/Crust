import Refine.LargeEngine.Proof.Weighs.Basis
/-! # The unknowns of a kind -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ σ : Ring} {t : Terms} {κ : Kind}

@[step] theorem slots_spec (κ : Kind) (t : Terms) : supply.Kind.slots κ t ⦃ r => r.val = slotsOf t κ ⦄ := by
  cases κ <;> simp only [supply.Kind.slots, single_eq, slotsOf, bind_tc_ok, decide_eq_true_eq] <;> (try split) <;> simp
theorem slots_ok (κ : Kind) (t : Terms) : ∃ s : Usize, supply.Kind.slots κ t = ok s ∧ s.val = slotsOf t κ := spec_imp_exists (slots_spec κ t)
abbrev IsEntry (ρ : Ring) (x : Usize × Element) (y : ℕ × Pt ρ) : Prop := x.1.val = y.1 ∧ IsElem ρ x.2 y.2
abbrev IsUnknown (ρ : Ring) (a : alloc.vec.Vec (Usize × Element)) (b : Unknown ρ) : Prop := List.Forall₂ (IsEntry ρ) a.val b

theorem each_spec {each : alloc.vec.Vec Element} {e : List (Pt σ)} (he : AreElems σ each.val e) (le : e.length ≤ 8) (n : Usize)
    (hn : n.val ≤ 256) : supply.Kind.unknowns_loop1 ⟨0#usize, n⟩ each (alloc.vec.Vec.new _) ⦃ r =>
      AreUnknowns σ r.val ((List.range n.val).flatMap fun s => e.map fun y => [(s, y)]) ⦄ := by
  have l : each.len.val = e.length := by simpa using elems_length he
  unfold supply.Kind.unknowns_loop1
  refine flat_loop (IsUnknown σ) _ _ _ _ [] .nil (fun s it it' x hs nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.Kind.unknowns_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  · refine spec_bind (Pₘ := fun o => List.Forall₂ (IsUnknown σ) o.val (([] ++ (List.range s.val).flatMap fun s => e.map fun y => [(s, y)]) ++
      (List.range each.len.val).map fun i => [(s.val, e.getD i 0)])) ?_
      fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · unfold supply.Kind.unknowns_loop1_loop0
      refine map_loop _ _ _ _ _ _ hx ?_ (fun i it it' y hi nx hy => ?_) fun it it' x nx => ?_
      · have := Nat.mul_le_mul (show s.val ≤ 256 by omega) le
        simp [List.length_flatMap, l]; omega
      · simp only [supply.Kind.unknowns_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair,
          vget each i (by simpa using hi), lift]
        exact pushed hy (.cons ⟨rfl, elems_at he (l ▸ hi)⟩ .nil)
      · simp only [supply.Kind.unknowns_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
    · convert ho using 2
      rw [l]
      exact List.ext_getElem (by simp) fun i h1 h2 => by simp at h1; simp [h1]
  · exact (spec_ok _).2 rfl
/-- The unknowns that enter all slots, if each turn of the inner loop gives the entry y c s. -/
theorem all_spec (last : Slice Element) (n slots : Usize) (hn : n.val ≤ 8) (hs : slots.val ≤ 256) (y : ℕ → ℕ → Pt σ)
    (turn : ∀ (c s : Usize) it it' (x : alloc.vec.Vec (Usize × Element)), c.val < n.val → s.val < slots.val → nextOf it = ok (some s, it') →
      x.val.length < Usize.max → supply.Kind.unknowns_loop0_loop0.body B κ last c it x ⦃ r => Pushed (IsEntry σ) it' x (s.val, y c.val s.val) r ⦄) :
    supply.Kind.unknowns_loop0 B ⟨0#usize, n⟩ κ last (alloc.vec.Vec.new _) slots ⦃ r =>
      AreUnknowns σ r.val ((List.range n.val).map fun c => (List.range slots.val).map fun s => (s, y c s)) ⦄ := by
  unfold supply.Kind.unknowns_loop0
  refine map_loop (IsUnknown σ) _ _ _ _ [] .nil (by simp; omega) (fun c it it' x hc nx hx => ?_) fun it it' x nx => ?_
  all_goals simp only [supply.Kind.unknowns_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
  · refine spec_bind ?_ fun o ho => pushed hx ho
    unfold supply.Kind.unknowns_loop0_loop0
    refine map_loop (IsEntry σ) _ _ _ _ [] .nil (by simp; omega) (fun s it it' x hs nx hx => turn c s it it' x hc hs nx hx) fun it it' x nx => ?_
    simp only [supply.Kind.unknowns_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl
theorem level_spec (h : κ ≠ .Gate) (last : Slice Element) (n slots : Usize) (hn : n.val ≤ coords σ) (hs : slots.val ≤ 256) :
    supply.Kind.unknowns_loop0 B ⟨0#usize, n⟩ κ last (alloc.vec.Vec.new _) slots ⦃ r =>
      AreUnknowns σ r.val ((List.range n.val).map fun c => (List.range slots.val).map fun s => (s, zed σ ^ c)) ⦄ := by
  refine all_spec last n slots (hn.trans (coords_le σ)) hs _ fun c s it it' x hc _ nx hx => ?_
  simp only [supply.Kind.unknowns_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, kind_eq, h, decide_false, Bool.false_eq_true,
    if_false]
  exact spec_bind (unit_spec c (by omega)) fun a ha => pushed hx ⟨rfl, ha⟩

variable [L : Laws B ρ]
theorem gate_spec (ne : ρ ≠ .Huge) {last : Slice Element} {y : List (Pt ρ)} (hy : AreElems ρ last.val y) (n slots : Usize)
    (hn : n.val = coords ρ) (hs : slots.val ≤ 256) (hl : y.length = slots.val) :
    supply.Kind.unknowns_loop0 B ⟨0#usize, n⟩ .Gate last (alloc.vec.Vec.new _) slots ⦃ r => AreUnknowns ρ r.val
      ((List.range (coords ρ)).map fun c => (List.range slots.val).map fun s => (s, aim ρ (y.getD s 0 * zed ρ ^ c))) ⦄ := by
  rw [← hn]
  refine all_spec last n slots (hn.trans_le (coords_le ρ)) hs _ fun c s it it' x hc hs nx hx => ?_
  simp only [supply.Kind.unknowns_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, kind_eq, decide_true, if_true,
    sget last s (by rw [elems_length hy]; omega)]
  exact spec_bind (unit_spec c (by omega)) fun a ha => spec_bind (points.mul_spec B ne _ _ _ _ (elems_at hy (by omega)) ha) fun b hb =>
    spec_bind (aim_spec ne hb) fun d hd => pushed hx ⟨rfl, hd⟩
omit L in
theorem basis_length (ρ : Ring) (κ : Kind) : (basis ρ κ).length ≤ 8 := by
  have := coords_le ρ
  have := lanes_le ρ
  have := List.length_filter_le (fun c => decide (c ≠ 5)) (List.range (coords ρ))
  rw [List.length_range] at this
  unfold basis
  split <;> (try split) <;> simp only [List.length_map, List.length_range, List.length_cons, List.length_nil] <;> omega
theorem unknowns_spec (v : Valid t) (h : Tame t ρ κ) (last : Slice Element) (y : List (Pt ρ))
    (hy : κ = .Gate → AreElems ρ last.val y ∧ y.length = t.slots.val) :
    supply.Kind.unknowns B κ t last ⦃ r => AreUnknowns ρ r.val (unknowns t ρ κ y) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  obtain ⟨s, es, hs⟩ := slots_ok κ t
  have lt := slot_lt v
  have le := (slots_pos v κ).2
  unfold supply.Kind.unknowns
  refine spec_bind (basis_spec h) fun each he => ?_
  have key := each_spec he (basis_length ρ κ) s (by omega)
  rw [hs] at key
  rcases κ with k | k | b | _
  · cases k <;> simp only [es, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, kind_eq, L.ring, ew, decide_true,
      reduceCtorEq, supply.Kind.Wire.injEq, decide_false] <;> try exact key
    · simpa [unknowns, hs, slotsOf, Single] using level_spec (B := B) (σ := ρ) (κ := .Wire .Equal) (by simp) last 1#usize s (coords_pos ρ) (by omega)
    · simpa [unknowns, hs, hw, slotsOf, Single] using level_spec (B := B) (σ := ρ) (κ := .Wire .Level) (by simp) last w s hw.le (by omega)
    · rename_i k
      have := h.2.2 k rfl
      simpa [unknowns, basis, List.map_eq_flatMap] using each_spec he (basis_length ρ _) k (by omega)
  · simp only [es, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false, if_true]
    exact (spec_ok _).2 .nil
  · simp only [es, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact key
  · simp only [es, bind_tc_ok, Std.uncurry_apply_pair, if_true, kind_eq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, L.ring, ew]
    have := gate_spec (B := B) (fun e => by simpa using h.1 e) (hy rfl).1 w s hw (by omega) ((hy rfl).2.trans hs.symm)
    rwa [hs] at this
omit L in
/-- The unknowns of whole and level wires, which the ring of bits computes for the widest ring. -/
theorem unknowns_huge [L : Laws B .Bit] (v : Valid t) {k : Shape} (h : k = .Whole ∨ k = .Level) (last : Slice Element) :
    supply.Kind.unknowns B (.Wire k) t last ⦃ r => AreUnknowns .Huge r.val (unknowns t .Huge (.Wire k) []) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok .Bit
  obtain ⟨s, es, hs⟩ := slots_ok (.Wire k) t
  have lt := slot_lt v
  have le := (slots_pos v (.Wire k)).2
  unfold supply.Kind.unknowns supply.basis
  rcases h with rfl | rfl <;> simp only [es, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, kind_eq, L.ring,
    ew, reduceCtorEq, supply.Kind.Wire.injEq, decide_false]
  · exact spec_bind (units_spec (ρ := .Huge) w hw) fun each he => by
      have := each_spec he (by simp [coords]) s (by omega)
      rwa [hs] at this
  · refine spec_bind (first_unit (ρ := .Bit)) fun _ _ => ?_
    simpa [unknowns, hs, hw, slotsOf, Single, coords] using
      level_spec (B := B) (σ := .Huge) (κ := .Wire .Level) (by simp) last w s hw.le (by omega)
omit L in
theorem tame_of (h : InUse t ρ κ) : Tame t ρ κ := by
  rcases κ with k | k | b | _ <;> simp only [InUse, CodeOk, Admits, Tame] at h ⊢
  · refine ⟨fun e => ?_, fun e q => ?_, fun j e => ?_⟩ <;> simp_all
  · exact ⟨fun e => by simp_all, nofun, nofun⟩
  all_goals exact ⟨fun e => absurd e h, nofun, nofun⟩
omit L in
theorem Tame.prime (h : Tame t ρ κ) : Tame t (primeOf ρ) κ :=
  ⟨by cases ρ <;> simp [primeOf], fun e => by have := h.2.1 e; cases ρ <;> simp_all [primeOf], h.2.2⟩

end Refine.LargeEngine.Proof.Frames
