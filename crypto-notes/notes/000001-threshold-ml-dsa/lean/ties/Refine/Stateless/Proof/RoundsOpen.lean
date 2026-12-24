import Refine.Stateless.Proof.RoundsSeal
/-! # A round opens its delivery -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions Classical nunatak_stateless

theorem place_eq (role : adder.Role) : ∃ m : Usize, party.place role = ok m ∧ m.val = placeOf role ∧ m.val < 3 := by
  cases role <;> exact ⟨_, rfl, rfl, by simp⟩
theorem slot_place_spec (i l : Usize) (hi : i.val < 3) (hl : l.val < 3) (h : i.val ≠ l.val) :
    link.slot_place i l ⦃ s => s.val = slotAt i.val l.val ∧ s.val < 6 ⦄ := by
  have := usize_big
  unfold link.slot_place slotAt
  step as ⟨a, ea⟩
  split
  · rename_i c
    have c : l.val < i.val := c
    simp only [bind_tc_ok]
    step as ⟨b, eb⟩
    rw [if_pos c]; scalar_tac
  · rename_i c
    have c : ¬ l.val < i.val := c
    step as ⟨b, eb⟩
    step as ⟨d, ed⟩
    rw [if_neg c]; scalar_tac
theorem made {a b c : Bool} {P : ℕ → Prop} (h0 : a = true ↔ P 0) (h1 : b = true ↔ P 1) (h2 : c = true ↔ P 2) :
    (ok (.make 3#usize [a, b, c]) : Result (Std.Array Bool 3#usize)) ⦃ x => ∀ l < 3, x.val[l]! = true ↔ P l ⦄ :=
  (spec_ok _).2 fun l hl => by interval_cases l <;> assumption
theorem due_spec (hw : Words64) (r : party.Run) (hx : r.exchanges.val < 2 ^ 32) : party.Run.due_from r ⦃ a =>
    ∀ l < 3, a.val[l]! = true ↔ Due r.role (listing r.session).attempts r.exchanges.val r.round.val l ⦄ := by
  obtain ⟨i, hi, e1, e2, e3, e4, e5, e6⟩ := ladder hw r hx
  have eqs (j : Fin 7) : (r.round = i j) = (r.round.val = r.exchanges.val + j) := by rw [UScalar.eq_equiv, hi]
  have les (j : Fin 7) : (r.round ≤ i j) = (r.round.val ≤ r.exchanges.val + j) := by rw [← hi]; simp
  have le : (r.round ≤ r.exchanges) = (r.round.val ≤ r.exchanges.val) := by simp
  have ge : (r.round ≥ 1#usize) = (1 ≤ r.round.val) := by simp
  unfold party.Run.due_from
  rw [attempts_eq]
  generalize r.session.kind = κ
  cases r.role <;> cases κ <;> simp only [kind_eq, bind_tc_ok, e1, e2, e3, e4, e5, e6, eqs, les, le, ge, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, reduceCtorEq, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
  all_goals
    try split_ifs
    all_goals
      try simp only [bind_tc_ok]
      refine made ?_ ?_ ?_ <;> simp only [Due, decide_eq_true_eq, Bool.false_eq_true, false_and, true_and, or_false, true_iff,
        false_iff, not_false_eq_true, iff_self] <;> omega
variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {k : keys.Keys}
theorem slot_names_spec (D : Draws T) (kd : Std.Array U8 64#usize) (m : Option Buf) (s : Option (Std.Array U8 64#usize))
    (h : ∀ y ∈ m, y.val.length < 2 ^ 31) : party.slot_names kd m s ⦃ b =>
      b = true ↔ s.map (bytes ·.val) = m.map fun x => slotOf T (bytes kd.val) (bytes x.val) ⦄ := by
  have := usize_big
  unfold party.slot_names
  cases m with
  | none => cases s <;> simp
  | some y =>
    have := short (h y rfl)
    refine spec_bind (slot_hash_spec D kd y.deref this.1 (by omega)) fun a ea => ?_
    refine spec_mono (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun x y => array_eq x y) _ _) fun b eb => ?_
    rw [eb, Option.map_some, ← deref_val y, ← ea]
    cases s with
    | none => simp
    | some z => simp only [decide_eq_true_eq, Option.map_some, Option.some.injEq, bytes_inj]; exact Std.Array.ext_iff
/-- What the link with the role in place l gives. -/
def openAt (T : Streams) (mac : Mac) (k : keys.Keys) (r : party.Run) (d : Carried) (l : ℕ) : Except Abort Bytes :=
  let me := placeOf r.role
  let kd := bytes k.kd.val
  if d.2[slotAt me l]! ≠ (r.sent.val[l]!).map (fun x => slotOf T kd (bytes x.val)) ∨
      d.2[slotAt l me]! ≠ (d.1[l]!).map (slotOf T kd) ∨
      ¬ ((d.1[l]!).isSome ↔ Due r.role (listing r.session).attempts r.exchanges.val r.round.val l) then .error .Link else
    let other := (r.parties.val[l]!).val
    (d.1[l]!).elim (.ok []) (openedAs T mac (bytes (k.pair.val[other]!).val) (bytes (k.names.val[other]!).val)
      (bytes r.view.val) other r.me.val)
theorem map_bang {α : Type} {N : Usize} (a : Std.Array (Option α) N) (f : α → Bytes) {j : ℕ} (h : j < N.val) :
    (a.val.map (·.map f))[j]! = (a.val[j]!).map f := by
  have hl : a.val.length = N.val := a.property
  rw [getElem!_pos _ j (by simpa [hl] using h), getElem!_pos a.val j (by omega), List.getElem_map]
theorem open_from_spec (R : Runs O) (D : Draws T) (r : party.Run) (d : link.Delivery) {x : Carried} (hx : IsCarried d x)
    (l : Usize) (due : Bool) (plain : Std.Array Buf 3#usize) (hl : l.val < 3) (hme : placeOf r.role ≠ l.val)
    (hd : due = true ↔ Due r.role (listing r.session).attempts r.exchanges.val r.round.val l.val)
    (hp : (r.parties.val[l.val]!).val < 4) (hm : ∀ m ∈ d.inbox.val, ∀ y ∈ m, y.val.length < 2 ^ 30)
    (hs : ∀ m ∈ r.sent.val, ∀ y ∈ m, y.val.length < 2 ^ 31) (h0 : (plain.val[l.val]!).val = []) :
    party.Run.open_from r k d l due plain ⦃ y plain' => Gives y (openAt T O.mac k r x l.val) fun _ z =>
      bytes (plain'.val[l.val]!).val = z ∧ ∀ j, j ≠ l.val → plain'.val[j]! = plain.val[j]! ⦄ := by
  have := usize_big
  obtain ⟨me, em, hme', m3⟩ := place_eq r.role
  obtain ⟨i, ei, hi, i6⟩ := spec_imp_exists (slot_place_spec me l m3 hl (by omega))
  obtain ⟨j, ej, hj, j6⟩ := spec_imp_exists (slot_place_spec l me hl m3 (by omega))
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (slot_names_spec D k.kd r.sent.val[l.val]! d.slots.val[i.val]! (hs _ (bang_mem r.sent hl)))
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (slot_names_spec D k.kd d.inbox.val[l.val]! d.slots.val[j.val]!
    fun y e => (hm _ (bang_mem d.inbox hl) y e).trans (by norm_num))
  unfold party.Run.open_from openAt
  simp only [em, ei, ej, eb, ec, bind_tc_ok, at_eq r.sent l hl, at_eq d.slots i i6, at_eq d.slots j j6, at_eq d.inbox l hl,
    ← hx.1, ← hx.2, ← hme', ← hi, ← hj, map_bang d.slots _ i6, map_bang d.slots _ j6, map_bang d.inbox _ hl, ← hd, ne_eq,
    Option.map_map, Function.comp_def, ← hb, ← hc, Option.isSome_map]
  have hy := hm _ (bang_mem d.inbox hl)
  cases b
  · simp [Gives]
  cases c
  · simp [Gives]
  generalize d.inbox.val[l.val]! = o at hy
  rcases o with _ | y <;> cases due
  · simp only [Bool.false_eq_true, if_false, Option.isSome_none, not_true_eq_false, or_self, Option.map_none, Option.elim_none]
    exact (spec_ok _).2 ⟨by rw [h0]; rfl, fun _ _ => rfl⟩
  · simp [Gives]
  · simp [Gives]
  have := hy y rfl
  simp only [if_true, at_eq r.parties l hl, at_eq k.pair _ (show _ < (4#usize).val from hp),
    at_eq k.names _ (show _ < (4#usize).val from hp), bind_tc_ok, not_true_eq_false,
    Option.isSome_some, or_self, if_false, Option.map_some, Option.elim_some]
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (decrypt_named_spec R D k.pair.val[(r.parties.val[l.val]!).val]!
    k.names.val[(r.parties.val[l.val]!).val]! r.view r.parties.val[l.val]! r.me y.deref (by rw [deref_val]; omega) (by rw [deref_val]; omega))
  rw [deref_val] at hz
  rw [ez]
  generalize openedAs T O.mac _ _ _ _ _ _ = w at hz ⊢
  rcases z with z | z <;> rcases w with w | w <;> simp only [Gives] at hz
  · simp only [bind_tc_ok, branch_ok, asserted l hl, mut_eq _ l hl, update_eq _ l _ hl, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨by simp only [bang_set _ l _ hl, if_true, hz], fun j hj => by simp only [bang_set _ l _ hl, if_neg hj]⟩
  · simp only [bind_tc_ok, branch_err, try_err]
    exact (spec_ok _).2 hz
theorem opens_spec (hw : Words64) (R : Runs O) (D : Draws T) (r : party.Run) (d : link.Delivery) (x : Carried) (hx : IsCarried d x)
    (hp : ∀ j < 3, (r.parties.val[j]!).val < 4) (hE : r.exchanges.val < 2 ^ 32) (hm : ∀ m ∈ x.1, ∀ y ∈ m, y.length < 2 ^ 30)
    (hs : ∀ m ∈ r.sent.val, ∀ y ∈ m, y.val.length < 2 ^ 31) : party.Run.open_delivery r k d ⦃ y =>
      Gives y (opens T O.mac k r x) fun p z => p.val.map (bytes ·.val) = z ⦄ := by
  have hm' : ∀ m ∈ d.inbox.val, ∀ y ∈ m, y.val.length < 2 ^ 30 := fun m h y e => by
    simpa using hm (m.map (bytes ·.val)) (hx.1 ▸ List.mem_map_of_mem h) (bytes y.val) (by simp [Option.mem_def.1 e])
  obtain ⟨me, em, hme, m3⟩ := place_eq r.role
  obtain ⟨due, ed, hd⟩ := spec_imp_exists (due_spec hw r hE)
  let g (l : ℕ) : Except Abort Bytes := if l = placeOf r.role then .ok [] else openAt T O.mac k r x l
  have eo : opens T O.mac k r x = if x.1[placeOf r.role]! ≠ none then .error .Link else (List.range 3).mapM g := rfl
  unfold party.Run.open_delivery party.Run.open_delivery_loop
  simp only [em, ed, bind_tc_ok, at_eq d.inbox me m3, eo, ← hx.1, ← hme, map_bang d.inbox _ m3]
  cases d.inbox.val[me.val]! with
  | some y => simp [Gives]
  | none =>
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, Option.map_none, ne_eq, not_true_eq_false]
  let I (i : ℕ) (y : Std.Array Buf 3#usize × Bool × Abort) : Prop := match (List.range i).mapM g with
    | .ok z => y.2.1 = true ∧ (List.range i).map (fun l => bytes (y.1.val[l]!).val) = z ∧ ∀ l, i ≤ l → l < 3 → (y.1.val[l]!).val = []
    | .error a => y.2.1 = false ∧ y.2.2 = a
  refine spec_bind (index_loop _ I (I 3) _ _ _ (by simp) ⟨rfl, rfl, fun l _ hl => ?_⟩ ?_ ?_) ?_
  · interval_cases l <;> rfl
  · rintro i it it' ⟨p, b, w⟩ hi en h
    have hi : i.val < 3 := hi
    simp only [party.Run.open_delivery_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [I, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil, List.map_append] at h ⊢
    generalize (List.range i.val).mapM g = z at h ⊢
    rcases z with a | z
    · obtain ⟨rfl, rfl⟩ := h
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
    obtain ⟨rfl, h1, h2⟩ := h
    by_cases c : i = me
    · subst c
      simp only [if_true, bne_self_eq_false, Bool.false_eq_true, if_false, g, hme]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [← h1, ← hme, List.map_singleton]; dsimp only; rw [h2 _ le_rfl hi]; rfl,
        fun l hl => h2 l (by omega)⟩
    · have c' : placeOf r.role ≠ i.val := fun e => c (by scalar_tac)
      simp only [if_true, bne_iff_ne, ne_eq, c, not_false_eq_true, at_eq due i hi, bind_tc_ok, g, if_neg c'.symm]
      refine spec_bind (open_from_spec R D r d hx i _ p hi c' (hd _ hi) (hp _ hi) hm' hs (h2 _ le_rfl hi)) ?_
      rintro ⟨y, p'⟩ hy
      simp only [uncurry'_pair, Std.uncurry_apply_pair] at hy ⊢
      generalize openAt T O.mac k r x i.val = u at hy ⊢
      rcases y with y | y <;> rcases u with u | u <;> simp only [Gives] at hy
      · refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, fun l hl l3 => by rw [hy.2 l (by omega)]; exact h2 l (by omega) l3⟩
        rw [← h1, ← hy.1]
        exact congrArg (· ++ _) (List.map_congr_left fun l hl => by rw [hy.2 l (by have := List.mem_range.1 hl; omega)])
      · exact (spec_ok _).2 ⟨_, rfl, rfl, hy⟩
  · rintro it it' ⟨p, b, w⟩ en h
    simp only [party.Run.open_delivery_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨p, b, w⟩ h
  simp only [I] at h
  generalize (List.range 3).mapM g = z at h ⊢
  rcases z with a | z
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, if_false, wipe_array]; exact (spec_ok _).2 rfl
  · obtain ⟨rfl, h1, -⟩ := h
    exact (spec_ok _).2 (show p.val.map _ = z by rw [← h1, three p, List.map_map]; rfl)

end Refine.Stateless.Round
