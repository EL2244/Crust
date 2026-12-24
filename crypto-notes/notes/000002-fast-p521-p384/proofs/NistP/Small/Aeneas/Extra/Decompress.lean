import NistP.Small.Aeneas.Extra.DecompressApi
import NistP.Small.Aeneas.Extra.Items
/-! # decompress -/
namespace NistP.Small.Aeneas
variable [rt' : Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump

local macro "side" : tactic => `(tactic| focus ((first | show _ ≤ _ | show _ < _ | show _ = _); scalar_tac))

@[step] theorem below_lift (x y : Nine) : curve.public.below x y ⦃ b => b = decide (num x.val < num y.val) ⦄ := by
  unfold curve.public.below
  (step as ⟨a, b, h, _⟩; try side)
  by_cases c : num x.val < num y.val <;> simp only [c, if_true, if_false] at h <;> simp [c] <;> scalar_tac
@[step] theorem pitch_spec (s : Usize) (h : s.val ≤ 66) : curve.public.pitch s ⦃ r => r.val = 8 * (s.val / 8 + 1) ⦄ := by
  unfold curve.public.pitch
  step*
@[step] theorem LIFT_val : curve.public.LIFT ⦃ r => r.val = 19 ⦄ := by unfold curve.public.LIFT curve.public.TABLES; simp only [bind_assoc]; step*
theorem widened_spec (m : machine.Memory) : curve.public.widened m ⦃ r => r.val = 0 ∨ r.val = 2 ^ 1 ⦄ := by
  unfold curve.public.widened machine.WIDE
  have := m.property
  step*

theorem splice' {α} {l x : List α} {a} (h : a + x.length ≤ l.length) (c : ℕ) : (l.setSlice! a x)[c]? = if a ≤ c ∧ c < a + x.length then x[c - a]? else l[c]? := by
  split <;> rename_i q
  · exact List.setSlice!_getElem?_middle _ _ _ _ (by omega)
  · by_cases c < a
    · exact List.setSlice!_getElem?_prefix _ _ _ _ (by omega)
    · exact List.setSlice!_getElem?_suffix _ _ _ _ (by omega)

/-- The places of lift: each has the bytes of a point, and ok says whether all x are below p. -/
theorem places_spec (m : machine.Memory) (b : Slice U8) (n k : Usize) (hL : L.val ≤ 66) (n0 : 0 < n.val) (hn : n.val ≤ 16) (hk : k.val ≤ 16) (l : b.length = (L.val + 1) * n.val) (input) :
    curve.public.Plan.lift_some_loop0 L ⟨0#usize, k⟩ m b input n true ⦃ y => (y.2 = true ↔ ∀ j < k.val, beNat (part (L.val + 1) (bl b.val) (j % n.val)).tail < slotOf m 0) ∧
      ∀ j < k.val, ∀ i ≤ L.val, y.1.val[8 * (L.val / 8 + 1) * j + i]? = b.val[(L.val + 1) * (j % n.val) + i]? ⦄ := by
  unfold curve.public.Plan.lift_some_loop0
  apply range_loop (fun k (y : Std.Array U8 1152#usize × Bool) => (y.2 = true ↔ ∀ j < k, beNat (part (L.val + 1) (bl b.val) (j % n.val)).tail < slotOf m 0) ∧
      ∀ j < k, ∀ i ≤ L.val, y.1.val[8 * (L.val / 8 + 1) * j + i]? = b.val[(L.val + 1) * (j % n.val) + i]?) (by simp) (by simp)
  · intro i r ⟨w, o⟩ _ hi e ⟨h1, h2⟩
    simp only [curve.public.Plan.lift_some_loop0.body, e, bind_tc_ok, machine.P]
    have lt := Nat.mod_lt i.val n0
    have a1 : (L.val + 1) * (i.val % n.val + 1) ≤ (L.val + 1) * n.val := Nat.mul_le_mul_left _ lt
    have a2 : (L.val + 1) * n.val ≤ 67 * 16 := Nat.mul_le_mul (by omega) hn
    have a3 : 8 * (L.val / 8 + 1) * i.val ≤ 72 * 15 := Nat.mul_le_mul (by omega) (by omega)
    have lw := w.property
    (step as ⟨i1, e1⟩; try side); (step as ⟨i2, e2⟩; try side)
    rw [Nat.mul_succ] at a1
    (step as ⟨i3, e3⟩; try side)
    try (focus (show _ ≤ _; rw [e1, e2]; scalar_tac))
    (step as ⟨i4, e4⟩; try side); (step as ⟨i5, e5⟩; try side)
    try (focus (show _ ≤ _; rw [e1, e4, e2, Nat.mul_succ]; scalar_tac))
    rw [e1, e2] at e3; rw [e1, e4, e2, Nat.mul_succ] at e5
    (step as ⟨s, hs, ls⟩; try side); (step as ⟨t, ht, lt'⟩; try side); (step as ⟨x, hx⟩; try side); (step as ⟨p, hp⟩; try side); (step as ⟨c, hc⟩; try side); (step as ⟨i6, e6⟩; try side)
    (step as ⟨i7, e7⟩; try side)
    try (focus (show _ ≤ _; rw [e6]; scalar_tac))
    (step as ⟨i8, e8⟩; try side)
    try (focus (show _ ≤ _; rw [e6]; scalar_tac))
    rw [e6] at e7 e8
    (step as ⟨i9, e9⟩; try side); (step as ⟨i10, e10⟩; try side); (step as ⟨u, back, hu, lu, hb⟩; try side); (step as ⟨v, hv⟩; try side)
    have es : bl s.val = part (L.val + 1) (bl b.val) (i.val % n.val) := by
      simp only [hs, List.slice, part, bl, ← List.map_drop, ← List.map_take, e3, e5, Nat.add_sub_cancel_left]
    refine ⟨_, rfl, ?_, fun j hj c hc => ?_⟩
    · simp only [Bool.and_eq_true, h1, hc, decide_eq_true_eq, hx, hp, ht, Nat.forall_lt_succ_right, ← es]
      simp [bl, List.map_tail]
    · have ls : s.val.length = L.val + 1 := by scalar_tac
      rw [hb, hv, splice' (by scalar_tac), e7, ls]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
      · have : 8 * (L.val / 8 + 1) * (j + 1) ≤ 8 * (L.val / 8 + 1) * i.val := Nat.mul_le_mul_left _ q
        rw [if_neg (by rw [Nat.mul_succ] at this; omega)]; exact h2 j q c hc
      · rw [if_pos (by omega), Nat.add_sub_cancel_left, hs, List.slice, e3, e5, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  · intro r ⟨w, o⟩ e h
    simp only [curve.public.Plan.lift_some_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem flat_get {T} {N : Usize} (l : List (Std.Array T N)) (i j) (h : j < N.val) : (flat l)[N.val * i + j]? = l[i]?.bind (·.val[j]?) := by
  induction l generalizing i with
  | nil => simp [flat]
  | cons a l ih =>
    have := a.property
    cases i with
    | zero => simp [flat, List.getElem?_append_left (this ▸ h)]
    | succ i => simp only [flat, List.map_cons, List.flatten_cons, List.getElem?_cons_succ] at ih ⊢; rw [List.getElem?_append_right (by rw [this]; nlinarith), this, ← ih i]; congr 1; rw [Nat.mul_succ]; omega
theorem flat_length {T} {N : Usize} (l : List (Std.Array T N)) : (flat l).length = N.val * l.length := by
  induction l with
  | nil => simp [flat]
  | cons a l ih => simp only [flat, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢; rw [ih, a.property]; ring
theorem flat_append {T} {N : Usize} (a b : List (Std.Array T N)) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

/-- The halves of the points, one after the other, are the first bytes of out. -/
theorem copied_spec (pts : Slice (curve.Point L)) (out : Std.Array U8 2112#usize) (k : Usize) (hL : L.val ≤ 66) (L0 : 0 < L.val) (hk : k.val = 2 * pts.length) (hn : pts.length ≤ 16) :
    curve.public.Plan.lift_some_loop1 ⟨0#usize, k⟩ pts out ⦃ y => y.length = pts.length ∧ flat (flat y.val) = out.val.take (L.val * k.val) ⦄ := by
  unfold curve.public.Plan.lift_some_loop1
  have lo := out.property
  apply range_loop (fun k (y : Slice (curve.Point L)) => y.length = pts.length ∧ ∀ j < k, ∀ i < L.val, (y.val[j / 2]?.bind (·.val[j % 2]?)).bind (·.val[i]?) = out.val[L.val * j + i]?) (by simp) (by simp)
  · intro i r w _ hi e ⟨h1, h2⟩
    simp only [curve.public.Plan.lift_some_loop1.body, e, bind_tc_ok, Std.lift, Array.to_slice_mut]
    have a1 : L.val * (i.val + 1) ≤ 66 * 32 := Nat.mul_le_mul hL (by omega)
    rw [Nat.mul_succ] at a1
    (step as ⟨i1, e1⟩; try side); (step as ⟨i2, e2⟩; try side); (step as ⟨p, b1, hp, hb1⟩; try side); (step as ⟨a, b2, ha, hb2⟩; try side); (step as ⟨i3, e3⟩; try side); (step as ⟨i4, e4⟩; try side)
    (step as ⟨i5, e5⟩; try side)
    try (focus (show _ ≤ _; rw [e4, Nat.mul_succ]; scalar_tac))
    rw [e4, Nat.mul_succ] at e5
    (step as ⟨s, hs, ls⟩; try side); (step as ⟨t, ht⟩; try side)
    refine ⟨_, rfl, by simp [hb1, h1], fun j hj c hc => ?_⟩
    have l1 : i1.val < w.val.length := by scalar_tac
    have lp := p.property
    have ls : s.val.length = L.val := by scalar_tac
    simp only [hb1, hb2, Slice.set_val_eq, List.getElem?_set, e1, ht]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
    · rw [← h2 j q c hc]
      split <;> [skip; rfl]
      rename_i z
      rw [if_pos (e1 ▸ l1), ← z, ← e1, List.getElem?_eq_getElem l1]
      simp only [Option.bind_some, Array.set_val_eq, List.getElem?_set, e2, if_neg (show ¬ i.val % 2 = j % 2 by omega)]
      simp [hp, l1]
    · rw [if_pos rfl, if_pos (e1 ▸ l1)]
      simp only [Option.bind_some, Array.set_val_eq, List.getElem?_set, e2, if_true, if_pos (show i.val % 2 < p.val.length by scalar_tac)]
      rw [Array.from_slice_val _ _ ls, hs, List.slice, e3, e5, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; simp
  · intro r w e ⟨h1, h2⟩
    simp only [curve.public.Plan.lift_some_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, List.ext_getElem? fun c => ?_⟩
    have a1 : L.val * k.val ≤ 66 * 32 := Nat.mul_le_mul hL (by omega)
    by_cases q : c < L.val * k.val
    · have d : c / L.val < k.val := Nat.div_lt_of_lt_mul q
      have := h2 _ d _ (Nat.mod_lt c L0)
      rw [List.getElem?_take_of_lt q, ← Nat.div_add_mod c L.val, ← this, flat_get _ _ _ (Nat.mod_lt c L0), ← flat_get (N := 2#usize) w.val (c / L.val / 2) (c / L.val % 2) (Nat.mod_lt _ two_pos)]
      simp [Nat.div_add_mod]
    · rw [List.getElem?_eq_none (by simp only [flat_length]; simp at h1 hk ⊢; rw [h1, ← hk]; omega), List.getElem?_eq_none (by simp; omega)]

theorem apart_given {ι : ℕ → List ℕ} {pre rest : List W} {b : List U8} {N w i h n} {c : List U8} (hN : N ≤ b.length) (fit : 8 * w * i + n ≤ N) (lc : c.length = n)
    (e : ∀ j < n, b[8 * w * i + j]? = c[j]?) (hι : ι h = values (bl c)) : ∀ g ∈ bytesGiven (pre.length + w * i) h n, g.Holds K.X ι (pre ++ packed b N ++ rest) := by
  simp only [bytesGiven, List.forall_mem_map, List.mem_range, Given.Holds]
  intro k hk
  have hk' : 8 * k < n := by unfold cellsOf at hk; omega
  rw [Nat.mul_assoc] at fit e
  rw [Nat.add_assoc, getD_mid _ _ _ (by rw [packed_length, cellsOf]; omega)]
  refine fields_of _ _ fun j hj => ?_
  have lt : 8 * k + j < n := by omega
  have l : (b.take N).length = N := by simp [hN]
  have := packed_byte (b.take N) (j := 8 * (w * i) + (8 * k + j)) (by omega)
  rw [show (8 * (w * i) + (8 * k + j)) / 8 = w * i + k by omega, show (8 * (w * i) + (8 * k + j)) % 8 = j by omega, show packed (b.take N) (b.take N).length = packed b N by simp [packed, List.take_take, hN]] at this
  have q := e _ lt
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at q
  rw [this, hι, values_bl]; simp [lc, lt, q]

/-- What is checked on the dump -/
def lifting (D : Dump) : Bool := D.form.size ≤ 66 && 0 < D.form.size && (List.range 4).all fun k => (D.lift k 0).prog == D.extras.getD (19 + k) [] && D.extras.getD (19 + k) [] != []

omit rt' in
theorem shown_same {a b : Bytes} (h : shown a = shown b) : a = b := List.map_injective_iff.2 (fun _ _ e => UInt8.toNat_inj.1 (List.head_eq_of_cons_eq e)) h

theorem shown_bytes {r : Run} {b m} {o : Slice U8} {v} (e : r.want = .data 0 [0] :: (List.range r.out).map fun j => .bits (1 + j / 8) (8 * (j % 8)) 8) (l : o.length = r.out)
    (sh : Shows K.X (resultsOf r (b, m, o)) r.want v) : v = st b :: shown (bl o.val) := by
  have sh := Shows.sh sh
  rw [e, resultsOf, ← l] at sh
  obtain _ | ⟨⟨_, h0⟩, h1⟩ := sh
  obtain rfl : _ = [number _] := h0
  rw [Sh.map h1 (g := fun j => [(o.val[j]!).val]) fun j hj _ d x => ?_]
  · congr 1
    · cases b <;> rfl
    · exact List.ext_getElem (by simp [shown, bl]) fun j h _ => by simp only [List.length_map, List.length_range] at h; simp [shown, bl, h]
  · have lt := List.mem_range.1 hj
    rw [show d = _ from x, getElem!_pos o.val j lt, ← packed_byte _ lt]
    exact congrArg (fun w : W => [w.toNat / _ % _]) (getD_mid [_] (packed _ _) _ (by rw [packed_length, cellsOf]; omega))

omit rt' in
theorem expanded_take : ∀ (u : List Bytes) m, (∀ c ∈ u, (C.decodeC c).isSome) → Extra.expanded C (u.take m) = (Extra.expanded C u).take (2 * C.bytes * m)
  | [], _, _ => by simp [Extra.expanded]
  | _ :: _, 0, _ => by simp [Extra.expanded]
  | a :: u, m + 1, h => by
    have := (Extra.below_of (h a (.head _))).2
    have ih := expanded_take u m fun c hc => h c (.tail _ hc)
    simp only [Extra.expanded, List.flatMap_cons, List.take_succ_cons] at ih ⊢
    rw [List.take_append, List.take_of_length_le (l := Option.getD _ _) (by rw [this]; nlinarith), this, show 2 * C.bytes * (m + 1) - 2 * C.bytes = 2 * C.bytes * m by rw [Nat.mul_succ]; omega, ih]

theorem lift_spec (g : K.Good) (f : Fine K) (o : Further C K.D K.X (system.Field.run K.f) K.free) (d : lifting K.D = true) (rt : Rooted C) (hL : L.val = C.bytes) {p words} (h : Planned K p words)
    {m} (hm : Constant K.D m K.free) {which : Usize} (hw : which.val < 4) (pts : Slice (curve.Point L)) (b : Slice U8) (n0 : 0 < pts.length) (hn : pts.length ≤ [1, 4, 8, 16].getD which.val 0)
    (l : b.length = (L.val + 1) * pts.length) : curve.public.Plan.lift_some p words m which pts b ⦃ y => Constant K.D y.2.1 K.free ∧ y.2.2.length = pts.length ∧
      if ∀ c ∈ cutUp C (bl b.val) pts.length, (C.decodeC c).isSome then y.1 = .Ok () ∧ bl (flat (flat y.2.2.val)) = Extra.expanded C (cutUp C (bl b.val) pts.length) else y.1 = .Err () ⦄ := by
  have k := g.ok.of false
  have size : K.D.form.size = L.val := k.size.trans hL.symm
  simp only [lifting, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, bne_iff_ne, decide_eq_true_eq, size] at d
  obtain ⟨⟨L66, L0⟩, d⟩ := d
  obtain ⟨n, i, en, ni, n16, er, es⟩ : ∃ n i, [1, 4, 8, 16].getD which.val 0 = n ∧ i ∈ further ∧ n ≤ 16 ∧ K.D.run i = K.D.lift which.val n ∧ ∀ ι r, Says C K.D.consts ι i r = Lift.Says C ι n r := by
    rcases (show which.val = 0 ∨ which.val = 1 ∨ which.val = 2 ∨ which.val = 3 by omega) with e | e | e | e <;> rw [e]
    exacts [⟨_, 38, rfl, by decide, by decide, rfl, fun _ _ => rfl⟩, ⟨_, 39, rfl, by decide, by decide, rfl, fun _ _ => rfl⟩, ⟨_, 44, rfl, by decide, by decide, rfl, fun _ _ => rfl⟩, ⟨_, 45, rfl, by decide, by decide, rfl, fun _ _ => rfl⟩]
  rw [en] at hn
  have lifted : Array.index_usize curve.public.LIFTED which ⦃ r => r.val = n ⦄ := by
    unfold curve.public.LIFTED; (step as ⟨r, hr⟩; try side); rw [hr, ← en]
    rcases (show which.val = 0 ∨ which.val = 1 ∨ which.val = 2 ∨ which.val = 3 by omega) with e | e | e | e <;> simp [e]
  set cs := cutUp C (bl b.val) pts.length
  let ds := (List.range n).map fun j => part (C.bytes + 1) (bl b.val) (j % pts.length)
  have same (Q : Bytes → Prop) : (∀ c ∈ ds, Q c) ↔ ∀ c ∈ cs, Q c := by
    simp only [ds, cs, cutUp, List.forall_mem_map, List.mem_range]
    exact ⟨fun a j hj => Nat.mod_eq_of_lt hj ▸ a j (by omega), fun a j _ => a _ (Nat.mod_lt _ n0)⟩
  have first : ds.take pts.length = cs := List.ext_getElem (by simp [ds, cs, cutUp, hn]) fun j a _ => by
    simp only [List.length_take, lt_min_iff] at a; simp [ds, cs, cutUp, Nat.mod_eq_of_lt a.1]
  unfold curve.public.Plan.lift_some
  refine spec_bind lifted fun u hu => ?_
  refine spec_bind (places_spec m b pts.len u L66 n0 (by scalar_tac) (by omega) l _) fun ⟨input, fine⟩ ⟨h1, h2⟩ => ?_
  simp only [hu, hm.slot f (show 0 < 17 by decide), show K.D.constant 0 = C.p from k.p, hL, Slice.len_val] at h1 h2
  (step as ⟨r, hr⟩; try side)
  cases fine
  · have bad : ¬ ∀ c ∈ cs, (C.decodeC c).isSome := fun a => absurd (h1.2 fun j hj => (Extra.below_of (((same _).2 a) _ (List.mem_map_of_mem (List.mem_range.2 hj)))).1) nofun
    simp [hr, hm, bad, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [hr, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  (step as ⟨t3, e3⟩; try side); (step as ⟨m1, s1, o1, _⟩; try side)
  rw [e3] at s1 o1
  have c1 := o1.constant f (by decide) hm
  have paced : (if which = 3#usize then do
        let i2 ← curve.public.widened m1
        let i3 ← machine.PACE
        let i4 ← Array.index_usize m1 i3
        let i5 ← Std.lift (i4 ||| i2)
        let a ← Array.update m1 i3 i5
        ok a
      else ok m1) ⦃ m2 => Constant K.D m2 K.free ∧ Only 119 120 m1 m2 ⦄ := by
    split; swap; · exact (spec_ok _).2 ⟨c1, fun _ _ => rfl⟩
    have := m1.property
    refine spec_bind (widened_spec m1) fun w hw => ?_
    (step as ⟨j, hj⟩; try side); (step as ⟨a, ha⟩; try side); (step as ⟨v, hv⟩; try side); (step as ⟨m2, e2⟩; try side)
    have := c1.add f hj ha hv e2
    rwa [show 0 ||| w.val / 16 = 0 by rcases hw with e | e <;> rw [e] <;> rfl] at this
  refine spec_bind paced fun m2 ⟨c2, o2⟩ => ?_
  (step as ⟨i2, e2⟩; try side); (step as ⟨i3, e3⟩; try side)
  simp only [Std.lift, bind_tc_ok]
  (step as ⟨i4, e4⟩; try side)
  refine spec_bind lifted fun i5 e5 => ?_
  have a1 : 2 * L.val * n ≤ 2 * 66 * 16 := Nat.mul_le_mul (by omega) n16
  (step as ⟨i6, e6⟩; try side)
  try (focus (show _ ≤ _; rw [e4, e5]; scalar_tac))
  rw [e4, e5] at e6
  (step as ⟨out, back, ho, lo, hb⟩; try side)
  let ι (h : ℕ) : List ℕ := if h = 13 then [K.D.b] else values (ds.getD (h - 60) [])
  have lds (j) (hj : j < ds.length) : ds[j].length = C.bytes + 1 := by
    have : (C.bytes + 1) * (j % pts.length + 1) ≤ (C.bytes + 1) * pts.length := Nat.mul_le_mul_left _ (Nat.mod_lt _ n0)
    simp only [ds, List.getElem_map, List.getElem_range, part, bl, List.length_take, List.length_drop, List.length_map]
    rw [Nat.mul_succ, ← hL, ← l] at this; rw [← hL]; simp only [Slice.length] at this ⊢; omega
  have pk : Lift.Packed C ι ds := fun j hj => ⟨by simp [ι, show 60 + j ≠ 13 by omega, hj], lds j hj, by
    simp only [ds, List.getElem_map, List.getElem_range]; exact h1.1 rfl j (by simpa [ds] using hj)⟩
  have ib : ι 13 = [(4 * C.b : C.F).val] := congrArg ([·]) k.b
  have a2 : 8 * (L.val / 8 + 1) * n ≤ 72 * 16 := Nat.mul_le_mul (by omega) n16
  refine spec_bind (plan_run f h (o.runs i ni) (j := i3) (by omega) (by rw [er, e3, e2]; exact (d _ hw).1) (by rw [er]; exact fun z => (d _ hw).2 ((d _ hw).1.symm.trans z)) ι c2
    (by rw [er]; simp [Dump.lift, make]) (by rw [er]; show 8 * (K.D.form.size / 8 + 1) * n ≤ _; rw [size]; have := input.property; scalar_tac) (by rw [er]; simp [Dump.lift, make]) (by rw [er]; simp [Dump.lift, make, size, lo, e6]) ?_ fun all => ?_) ?_
  · rw [er]
    simp only [Dump.lift, make, argsOf, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range, Run.in0At, Run.tableAt, size]
    refine ⟨?_, fun j hj => ?_⟩
    · have := (placed (D := K.D) (wl m2.val) [.number 3] [] (packed input.val (8 * (L.val / 8 + 1) * n)) rfl _ List.mem_cons_self).2
      simp only [Given.Holds, Format.has, if_true, List.take_zero, List.append_nil, Option.map_none, Option.getD_none, show packed _ 0 = [] from rfl] at this ⊢
      exact congrArg ([·]) (((h.b.symm.trans s1.symm).trans (o2.slot (.inr (by decide))).symm).trans (congrArg number this.symm))
    · have ld : j < ds.length := by simpa [ds] using hj
      have a3 : 8 * (L.val / 8 + 1) * (j + 1) ≤ 8 * (L.val / 8 + 1) * n := Nat.mul_le_mul_left _ hj
      have a4 : (L.val + 1) * (j % pts.length + 1) ≤ (L.val + 1) * pts.length := Nat.mul_le_mul_left _ (Nat.mod_lt _ n0)
      rw [Nat.mul_succ] at a3 a4
      have := apart_given (K := K) (ι := ι) (pre := Small.words (wl m2.val) ([Item.number 3].flatMap K.D.cells)) (rest := []) (b := input.val) (N := 8 * (L.val / 8 + 1) * n) (w := L.val / 8 + 1) (i := j) (h := 60 + j)
        (c := (b.val.drop ((L.val + 1) * (j % pts.length))).take (L.val + 1)) (by have := input.property; scalar_tac) (n := L.val + 1) (by omega) (by simp only [Slice.length] at l a4; simp; omega)
        (fun c hc => by rw [List.getElem?_take_of_lt hc, List.getElem?_drop, hL]; exact h2 j hj c (by omega))
        (by simp [ι, show 60 + j ≠ 13 by omega, ds, hj, part, bl, hL, List.map_take, List.map_drop])
      simpa [words_length, packed, cellsOf] using this
  · have := (es ι [[2]]).mp (all _) ds (by simp [ds]) rt pk ib
    unfold Lift.Lifts at this; split at this <;> simp at this
  rintro ⟨b, m3, res⟩ ⟨m', e', lr, -, c3, r, sh, sy⟩
  have lf := (es ι r).mp sy ds (by simp [ds]) rt pk ib
  have er' : r = st b :: shown (bl res.val) := shown_bytes (by rw [er]; simp [Dump.lift, make, places]) (by rw [er]; simp [Dump.lift, make, size, lr, lo, e6]) sh
  have c3 := c3 (by rw [er]; simp [Dump.lift, make])
  subst er'
  (step as ⟨r1, hr1⟩; try side)
  unfold Lift.Lifts at lf
  split at lf <;> rename_i all <;> rw [same] at all
  · obtain ⟨x, y⟩ := List.cons.inj lf
    obtain rfl : b = true := by revert x; cases b <;> simp [st]
    simp only [hr1, if_true, bind_tc_ok]
    (step as ⟨i7, e7⟩; try side)
    refine spec_bind (copied_spec pts _ i7 L66 (by omega) e7 (by omega)) fun q ⟨q1, q2⟩ => (spec_ok _).2 ⟨c3, q1, ?_⟩
    rw [if_pos all]
    refine ⟨rfl, ?_⟩
    have lr : res.val.length = 2 * L.val * n := by scalar_tac
    have a5 : L.val * (2 * pts.length) ≤ 2 * L.val * n := by nlinarith
    have : Extra.expanded C ds = bl res.val := (shown_same y ▸ List.flatMap_congr fun x hx => by obtain ⟨P, e⟩ := Option.isSome_iff_exists.1 ((same _).2 all x hx); simp [e])
    dsimp only
    rw [← first, expanded_take _ _ ((same _).2 all), this, q2, e7, hb, bl, bl, ← List.map_take, ← hL]
    congr 1
    refine List.ext_getElem? fun c => ?_
    by_cases q : c < L.val * (2 * pts.length)
    · rw [List.getElem?_take_of_lt (by simpa using q), List.getElem?_take_of_lt (by nlinarith), splice' (by rw [(Array.repeat _ _).property]; scalar_tac), if_pos (by omega)]; rfl
    · rw [List.getElem?_eq_none ((List.length_take_le ..).trans (by simpa using q)), List.getElem?_eq_none ((List.length_take_le ..).trans (by nlinarith))]
  · obtain rfl : b = false := by have x := (List.cons.inj lf).1; revert x; cases b <;> simp [st]
    simp [hr1, c3, all, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

omit rt' in
theorem cutUp_add (b : Bytes) (i n) : cutUp C b (i + n) = cutUp C b i ++ cutUp C ((b.drop ((C.bytes + 1) * i)).take ((C.bytes + 1) * n)) n := by
  simp only [cutUp, List.range_add, List.map_append, List.map_map]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have : (C.bytes + 1) * (j + 1) ≤ (C.bytes + 1) * n := Nat.mul_le_mul_left _ (List.mem_range.1 hj)
  simp only [Function.comp, part, List.drop_take, List.take_take, List.drop_drop, Nat.mul_add]
  rw [Nat.min_eq_left (by rw [Nat.mul_succ] at this; omega)]

theorem lift_all_spec (g : K.Good) (f : Fine K) (o : Further C K.D K.X (system.Field.run K.f) K.free) (d : lifting K.D = true) (rt : Rooted C) (hL : L.val = C.bytes) {p words} (h : Planned K p words)
    {c} (hc : Params K c) (q) (pts : Slice (curve.Point L)) (b : Slice U8) (few : 2 * C.bytes * pts.length ≤ Usize.max) : curve.public.Plan.lift_all p words c q pts b ⦃ y => y.2.2.length = pts.length ∧
      if b.length = (C.bytes + 1) * pts.length ∧ ∀ c ∈ cutUp C (bl b.val) pts.length, (C.decodeC c).isSome then y.1 = .Ok () ∧ bl (flat (flat y.2.2.val)) = Extra.expanded C (cutUp C (bl b.val) pts.length)
      else y.1 = .Err () ⦄ := by
  have L0 : 0 < L.val ∧ L.val ≤ 66 := by
    simp only [lifting, Bool.and_eq_true, decide_eq_true_eq, show K.D.form.size = L.val from (g.ok.of false).size.trans hL.symm] at d; omega
  have a0 : (L.val + 1) * pts.length ≤ Usize.max := (Nat.mul_le_mul_right _ (by omega)).trans few
  unfold curve.public.Plan.lift_all
  (step as ⟨i1, e1⟩; try side); (step as ⟨i3, e3⟩; try side)
  try (focus (show _ ≤ _; rw [e1]; scalar_tac))
  (step as ⟨r, hr⟩; try side)
  rw [e1, hL] at e3
  by_cases l : b.length = (C.bytes + 1) * pts.length; swap
  · have : b.len ≠ i3 := fun e => l (by rw [← Slice.len_val, e, e3]; simp)
    simp [hr, this, l, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have : b.len = i3 := UScalar.eq_of_val_eq (by rw [e3]; simpa using l)
  simp only [hr, this, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, l, true_and]
  have two : (if p.f.unit = 1#usize then ok (Array.make 2#usize [2#usize, 5#usize]) else ok (Array.make 2#usize [4#usize, 8#usize])) ⦃ a => ∃ x y : Usize, a.val = [x, y] ∧ 2 ≤ x.val ∧ x.val < y.val ∧ 5 ≤ y.val ∧ y.val ≤ 8 ⦄ := by
    split <;> exact (spec_ok _).2 ⟨_, _, rfl, by decide⟩
  refine spec_bind two fun a ⟨four, eight, ea, b1, b2, b3, b4⟩ => ?_
  (step as ⟨x, ex⟩; try side); (step as ⟨y, ey⟩; try side)
  simp only [ea, List.getElem_cons_zero, List.getElem_cons_succ] at ex ey
  subst x y
  let all (n : ℕ) := ∀ c ∈ cutUp C (bl b.val) n, (C.decodeC c).isSome
  have loop' : curve.public.Plan.lift_all_loop i1 p.f.kind p.f.unit p.f.entry p.f.least p.f.last p.f.bits p.f.limbs p.f.passes p.f.set p.b p.start p.weigh p.end p.ahead words c q pts b four eight 0#usize true ⦃ y =>
      y.2.1.length = pts.length ∧ if all pts.length then y.2.2 = true ∧ bl (flat (flat y.2.1.val)) = Extra.expanded C (cutUp C (bl b.val) pts.length) else y.2.2 = false ⦄ := by
    unfold curve.public.Plan.lift_all_loop
    apply loop.spec_decr_nat (fun s => pts.length - s.2.2.1.val) (fun s => s.2.1.length = pts.length ∧ s.2.2.1.val ≤ pts.length ∧
      if s.2.2.2 then all s.2.2.1.val ∧ bl (flat (flat (s.2.1.val.take s.2.2.1.val))) = Extra.expanded C (cutUp C (bl b.val) s.2.2.1.val) else ¬ all pts.length)
    · rintro ⟨q, w, i, fine⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      unfold curve.public.Plan.lift_all_loop.body
      cases fine
      · simpa [h1] using (fun a => absurd a h3 : all _ → _)
      simp only [if_true] at h3 ⊢
      split <;> rename_i more; swap
      · obtain e : i.val = pts.length := by scalar_tac
        rw [e, List.take_of_length_le h1.le] at h3
        simpa [h1, h3.1] using h3.2
      (step as ⟨left, el⟩; try side)
      simp only [Std.lift, bind_tc_ok]
      have cb (x : Prop) [Decidable x] : (UScalar.cast_fromBool .Usize (decide x)).val = if x then 1 else 0 := by by_cases x <;> simp [*]
      (step as ⟨u, eu⟩; try side)
      try (focus (show _ ≤ _; rw [cb, cb]; split <;> split <;> scalar_tac))
      (step as ⟨which, ew⟩; try side)
      try (focus (show _ ≤ _; rw [eu, cb, cb, cb]; split <;> split <;> split <;> scalar_tac))
      rw [eu, cb, cb, cb] at ew
      have w4 : which.val < 4 := by rw [ew]; split <;> split <;> split <;> omega
      have lifted : Array.index_usize curve.public.LIFTED which ⦃ r => r.val = [1, 4, 8, 16].getD which.val 0 ⦄ := by
        unfold curve.public.LIFTED; (step as ⟨r, hr⟩; try side); rw [hr]
        rcases (show which.val = 0 ∨ which.val = 1 ∨ which.val = 2 ∨ which.val = 3 by omega) with e | e | e | e <;> simp [e]
      refine spec_bind lifted fun k ek => ?_
      have k1 : 0 < k.val := by rw [ek]; rcases (show which.val = 0 ∨ which.val = 1 ∨ which.val = 2 ∨ which.val = 3 by omega) with e | e | e | e <;> simp [e]
      (step as ⟨n, en⟩; try side)
      have en : n.val = min left.val k.val := by scalar_tac
      have lw : left.val = pts.length - i.val ∧ i.val < pts.length := by scalar_tac
      (step as ⟨e, ee⟩; try side)
      refine spec_bind (memory_spec f hc q) fun ⟨m, mb⟩ ⟨hm, _⟩ => ?_
      (step as ⟨s, back, hs, ls, hb⟩; try side)
      have a1 : (L.val + 1) * e.val ≤ (L.val + 1) * pts.length := Nat.mul_le_mul_left _ (by omega)
      have a2 : (L.val + 1) * e.val = (L.val + 1) * i.val + (L.val + 1) * n.val := by rw [ee, Nat.mul_add]
      (step as ⟨i18, e18⟩; try side)
      try (focus (show _ ≤ _; rw [e1]; scalar_tac))
      (step as ⟨i19, e19⟩; try side)
      try (focus (show _ ≤ _; rw [e1]; scalar_tac))
      rw [e1] at e18 e19
      (step as ⟨t, ht, lt⟩; try side)
      try (focus (show _ ≤ _; rw [← hL] at l; scalar_tac))
      have ls : s.length = n.val := by scalar_tac
      refine spec_bind (lift_spec g f o d rt hL h hm w4 s t (by omega) (by omega) (by rw [ls]; scalar_tac)) fun ⟨r, m1, s2⟩ ⟨_, l2, z⟩ => ?_
      have et : bl t.val = ((bl b.val).drop ((C.bytes + 1) * i.val)).take ((C.bytes + 1) * n.val) := by
        simp only [ht, List.slice, bl, List.map_take, List.map_drop, e18, e19, a2, Nat.add_sub_cancel_left, ← hL]
      have whole : cutUp C (bl b.val) e.val = cutUp C (bl b.val) i.val ++ cutUp C (bl t.val) n.val := by rw [ee, cutUp_add, et]
      simp only [ls] at z l2
      split at z <;> rename_i y
      · obtain ⟨rfl, z⟩ := z
        change (core.result.Result.is_ok _ >>= _) ⦃ _ ⦄
        simp only [core.result.Result.is_ok, bind_tc_ok, spec_ok]
        refine ⟨by simp [hb, h1], by omega, ?_, by omega⟩
        simp only [if_true, all, whole, List.forall_mem_append]
        refine ⟨⟨h3.1, y⟩, ?_⟩
        have : (back s2).val.take e.val = w.val.take i.val ++ s2.val := List.ext_getElem? fun c => by
          have l2 : s2.val.length = n.val := l2
          have lt : (w.val.take i.val).length = i.val := by simp; scalar_tac
          rw [hb, Slice.setSlice!_val, List.getElem?_take, splice' (by scalar_tac), List.getElem?_append, lt, List.getElem?_take]
          split_ifs <;> first | rfl | omega | exact (List.getElem?_eq_none (by omega)).symm
        rw [this, flat_append, flat_append, Extra.expanded, List.flatMap_append, bl, List.map_append]
        exact congrArg₂ _ h3.2 z
      · obtain rfl := z
        change (core.result.Result.is_ok _ >>= _) ⦃ _ ⦄
        simp only [core.result.Result.is_ok, bind_tc_ok, spec_ok]
        refine ⟨by simp [hb, h1], by omega, (if_neg (by simp)).mpr fun a => y fun c hc => a c ?_, by omega⟩
        have := cutUp_add (C := C) (bl b.val) e.val (pts.length - e.val)
        rw [Nat.add_sub_cancel' (by omega)] at this
        rw [this, whole]; simp [hc]
    · simp [all, cutUp, flat, bl, Extra.expanded]
  refine spec_bind loop' fun ⟨p1, w, fine⟩ ⟨h1, h2⟩ => ?_
  (step as ⟨r, hr⟩; try side)
  refine ⟨h1, ?_⟩
  split at h2 <;> rename_i a <;> [rw [if_pos a]; rw [if_neg a]] <;> simp_all

/-- STATUS: decompress gives the points of any number of strings, or fails with zeros. -/
theorem decompresses (g : K.Good) (f : Fine K) (o : Further C K.D K.X (system.Field.run K.f) K.free) (d : lifting K.D = true) (rt : Rooted C) {e : curve.public.Extra L} (h : Extended K e) : Decompresses C e := by
  intro w pts b few
  unfold curve.public.Extra.decompress
  refine spec_bind (lift_all_spec g f o d rt h.curve.size h.plan h.curve.params w.p pts b few) fun ⟨r, q, s⟩ ⟨l, z⟩ => ?_
  dsimp only at l z ⊢
  split at z <;> rename_i a
  · obtain ⟨rfl, z⟩ := z
    change (core.result.Result.is_err _ >>= _) ⦃ _ ⦄
    simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok, if_pos a.1, Extra.Decompressed, if_pos a.2, z, status]
  · obtain rfl := z
    change (core.result.Result.is_err _ >>= _) ⦃ _ ⦄
    simp only [core.result.Result.is_err, bind_tc_ok, if_true]
    refine spec_bind (core.slice.Slice.fill.spec _ s _ (by simp [curve.Point.Insts.CoreCloneClone, curve.Point.Insts.CoreCloneClone.clone])) fun t ⟨_, ht⟩ => (spec_ok _).2 ?_
    have : status (.Err ()) :: shown (bl (flat (flat t.val))) = refusal (2 * C.bytes * pts.length) := by
      rw [ht, show s.length = pts.length from l]
      simp [flat, bl, shown, status, refusal, h.curve.size, Nat.mul_comm, Nat.mul_left_comm]
      generalize pts.val.length = n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm, Nat.add_assoc]
    simp only [this]
    split <;> [skip; trivial]
    rename_i c
    rw [Extra.Decompressed, if_neg fun x => a ⟨c, x⟩]; simp [cutUp]

end NistP.Small.Aeneas
