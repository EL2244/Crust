import Refine.Aggregate.Proof.Decode.Coef
import Refine.Aggregate.Proof.Load.Sort
open Refine.Aggregate.Packed aggregate_verify.table aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

def keyN {N : Usize} (a : Array U64 N) : List ℕ := a.val.map (·.val)

def rowsR (t : U32 × alloc.vec.Vec (Array U64 3#usize)) : Dec.Rows := (t.1.val, arr keyN t.2.val)

def patR (p : alloc.vec.Vec (U64 × field.E 4#usize)) : Pattern := arr (fun x => (x.1.val, lim x.2)) p.val

def tplR (p : terms.Template 4#usize) : ℕ × List REntry :=
  (p.rb.val, p.entries.val.map fun x => ⟨x.1.val, x.2.1.val, x.2.2.1.val, lim x.2.2.2⟩)

namespace Rows

abbrev K3 := Std.Array U64 3#usize
abbrev K5 := Std.Array U64 5#usize

theorem cast_le (x : U64) (n : Usize) (h : x.val ≤ n.val) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_of_le_of_lt h n.hBounds)
theorem cast_64 (x : Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega)
    (by rcases System.Platform.numBits_eq with h | h <;> simp [h])))
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem keyN_make {N : Usize} (l : List U64) (h) : keyN (Array.make N l h) = l.map (·.val) := by simp [keyN]
theorem keyN_getD {N : Usize} (a : Std.Array U64 N) (j : ℕ) (h : j < a.val.length) : (keyN a).getD j 0 = a.val[j].val := by
  rw [keyN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
theorem sort_spec {N : Usize} (v : alloc.vec.Vec (Std.Array U64 N)) :
    terms.sort_keys v ⦃ r => arr keyN r.val = sortKeys (arr keyN v.val) ∧ r.val.length = v.val.length ⦄ := by
  refine spec_mono (sort_keys_val v) fun r hr => ⟨?_, by simp [hr]⟩
  rw [hr, arr, arr, sortKeys, List.toList_toArray]
  exact congrArg List.toArray (List.map_mergeSort fun _ _ _ _ =>
    decide_eq_decide.2 ⟨fun h => not_lt.2 h, fun h => not_lt.1 h⟩)
theorem halves (x i : U64) (h : i.val = (x &&& 1#u64).val) : i.val = x.val % 2 := by
  rw [h, UScalar.val_and]; exact Nat.and_one_is_mod _

theorem hcast_small (s : U64) (h : s.val < 64) : (UScalar.hcast .I64 s).val = s.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)

theorem add_signed (s t : I64) : lift (I64.checked_add s t) ⦃ o => ∀ z, o = some z → z.val = s.val + t.val ⦄ := by
  refine (spec_ok _).2 fun z e => ?_
  have h := core.num.checked_add_IScalar_bv_spec s t
  rw [show core.num.checked_add_IScalar s t = some z from e] at h
  exact h.2.2.1

theorem add_spec (k s : U64) : (do let o ← lift (U64.checked_add k s); core.option.Option.ok_or o BAD) ⦃ r =>
    IfOk r fun x => x.val = k.val + s.val ⦄ := by
  step as ⟨o, ho⟩
  cases o <;> simp_all [core.option.Option.ok_or]

theorem following_rows (last : Option U64) (ch : U64) :
    rows.following last ch ⦃ r => IfOk r fun x => x.val = following (last.map (·.val)) ch.val ⦄ := by
  unfold rows.following
  cases last with
  | none => simp [following]
  | some k =>
    dsimp only
    split
    · simp
    · exact add_spec k ch

theorem progression_spec (rs : alloc.vec.Vec K3) (cnt : Usize) (pat lim k0 st : U64) (s0 ss : I64)
    (h : rs.val.length + cnt.val ≤ Usize.max) :
    rows.progression rs cnt pat lim (k0, st) (s0, ss) ⦃ r rs' => IfOk r fun k =>
      rs'.val.length = rs.val.length + cnt.val ∧ ∃ s, iter (progStep pat.val st.val ss.val) cnt.val 0
        (arr keyN rs.val, k0.val, s0.val) = (arr keyN rs'.val, k.val, s) ⦄ := by
  unfold rows.progression rows.progression_loop
  refine iter_loop (fun s : alloc.vec.Vec K3 × U64 × I64 => (arr keyN s.1.val, s.2.1.val, s.2.2.val))
    (progStep pat.val st.val ss.val) (fun i s => s.1.val.length = rs.val.length + i) (by simp) rfl ?_ ?_
  · rintro j it it' ⟨a, k, s⟩ - hj e l
    unfold rows.progression_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    have tail : ∀ (k' : U64) (s' : I64), ¬ s' < 0#i64 → ¬ s' ≥ 64#i64 → (IScalar.hcast .U64 s').val = s'.val.toNat := by
      intro _ s' h1 h2
      have a1 : 0 ≤ s'.val := by scalar_tac
      have a2 : s'.val < 64 := by scalar_tac
      rw [IScalar.hcast_val_eq]
      simp only [UScalarTy.numBits]
      omega
    split
    · have hj0 : 0 < j.val := by scalar_tac
      step as ⟨o1, h1⟩
      rcases o1 with _ | k'
      · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with add_signed as ⟨o2, h2⟩
      rcases o2 with _ | s'
      · simp
      simp only [bind_tc_ok]
      split; · simp
      split; · simp
      split; · simp
      step as ⟨i, hi⟩
      step as ⟨b, hb⟩
      have := tail k' s' ‹_› ‹_›
      have a1 : k'.val = k.val + st.val := by simp at h1; omega
      have a2 : s'.val = s.val + ss.val := h2 _ rfl
      simp [hb, hi, this, l, arr_push, progStep, keyN_make, hj0, a1, a2]
      omega
    · have hj0 : ¬ 0 < j.val := by scalar_tac
      split; · simp
      split; · simp
      split; · simp
      step as ⟨i, hi⟩
      step as ⟨b, hb⟩
      have := tail k s ‹_› ‹_›
      simp [hb, hi, this, l, arr_push, progStep, keyN_make, hj0]
      omega
  · rintro it ⟨a, k, s⟩ e l h
    unfold rows.progression_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, l, _, h.symm⟩

theorem read_row_spec (rd : Rd) (rs : alloc.vec.Vec K3) (key : Option U64) (n npat : Usize) (lim : U64) (h : Good rd.s)
    (hn : rs.val.length < n.val) :
    rows.read_row CS rd rs key n npat lim ⦃ r rd' rs' => IfOk r fun k => Good rd'.s ∧
      rs.val.length < rs'.val.length ∧ rs'.val.length ≤ n.val ∧
      readRow (arr keyN rs.val) (key.map (·.val)) (cd rd.s) = (arr keyN rs'.val, k.val, cd rd'.s) ⦄ := by
  unfold rows.read_row
  step as ⟨r, rd1, hr⟩
  refine tried hr fun op ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨i, hi, _⟩
  have hi := halves op i hi
  split
  · have h0 : op.val % 2 = 0 := by scalar_tac
    step as ⟨i1, h1, _⟩
    have h1 : i1.val = op.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using h1
    step with following_rows as ⟨r, hr⟩
    refine tried hr fun k ek => ?_
    dsimp only
    step as ⟨r, rd2, hr⟩
    refine tried hr fun p ⟨g2, e2⟩ => ?_
    dsimp only
    step as ⟨r, rd3, hr⟩
    refine tried hr fun s ⟨g3, e3⟩ => ?_
    dsimp only
    step as ⟨i2, _⟩
    split; · simp
    split; · simp
    split; · simp
    step as ⟨b, hb⟩
    simp [hb, g3, arr_push, keyN_make, readRow, e1, e2, e3, h0, ek, h1]
    omega
  · have h0 : ¬ op.val % 2 = 0 := by scalar_tac
    step as ⟨i1, h1, _⟩
    have h1 : i1.val = op.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using h1
    step as ⟨r, hr⟩
    refine tried hr fun cnt ec => ?_
    dsimp only
    split; · simp
    step as ⟨i3, h3⟩
    split; · simp
    have c1 : 3 ≤ cnt.val := by scalar_tac
    have c2 : rs.val.length + cnt.val ≤ n.val := by scalar_tac
    step as ⟨r, rd2, hr⟩
    refine tried hr fun ch ⟨g2, e2⟩ => ?_
    dsimp only
    step with following_rows as ⟨r, hr⟩
    refine tried hr fun k ek => ?_
    dsimp only
    step as ⟨r, rd3, hr⟩
    refine tried hr fun p ⟨g3, e3⟩ => ?_
    dsimp only
    step as ⟨r, rd4, hr⟩
    refine tried hr fun s ⟨g4, e4⟩ => ?_
    dsimp only
    step as ⟨r, rd5, hr⟩
    refine tried hr fun st ⟨g5, e5⟩ => ?_
    dsimp only
    step as ⟨r, rd6, hr⟩
    refine tried hr fun ss ⟨g6, e6⟩ => ?_
    dsimp only
    step as ⟨i4, _⟩
    split; · simp
    split; · simp
    split; · simp
    step as ⟨i5, h5⟩
    have h5 : i5.val = s.val := by rw [h5, hcast_small s (by scalar_tac)]
    step with progression_spec rs cnt p lim k st i5 ss (by scalar_tac) as ⟨r, rs', hr⟩
    refine hr.mono fun k' ⟨l, s', e⟩ => ⟨g6, by omega, by omega, ?_⟩
    rw [h5, ek, ec, h1] at e
    simp only [readRow, e1, e2, e3, e4, e5, e6, h0, if_false, e]

end Rows
open Refine.Aggregate.Load.Dec.Rows

@[step] theorem read_rows_spec (rd : Rd) (npat max : Usize) (rb : U32) (h : Good rd.s) (hrb : rb.val ≤ 6) :
    rows.read_rows CS rd npat max rb ⦃ r rd' => IfOk r fun x =>
      Good rd'.s ∧ readRows (cd rd.s) = (arr keyN x.val, cd rd'.s) ∧ x.val.length ≤ max.val ⦄ := by
  unfold rows.read_rows rows.read_rows_loop
  step as ⟨r, rd1, hr⟩
  refine tried hr fun n0 ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨i, hi⟩
  split; · simp
  have hm : n0.val ≤ max.val := by have := cast_64 max; scalar_tac
  step as ⟨n, hn⟩
  have hn : n.val = n0.val := by rw [hn, cast_le _ _ hm]
  step as ⟨lim, _⟩
  refine loop.spec_decr_nat (fun x => n.val - x.2.1.val.length) (fun x => Good x.1.s ∧ x.2.1.val.length ≤ n.val ∧
    ∃ f, n.val - x.2.1.val.length ≤ f ∧
      rowsTo n.val f (arr keyN x.2.1.val) (x.2.2.map (·.val)) (cd x.1.s) = readRows (cd rd.s)) _ _ _ ?_
    ⟨g1, by simp [alloc.vec.Vec.with_capacity], n.val, by simp, by simp [alloc.vec.Vec.with_capacity, readRows, e1, hn]⟩
  rintro ⟨rd2, a, key⟩ ⟨g, l, f, hf, e⟩
  dsimp only at g l hf e
  unfold rows.read_rows_loop.body
  dsimp only
  split
  · have ha : a.val.length < n.val := by scalar_tac
    step with read_row_spec rd2 a key n npat lim g ha as ⟨r, rd3, a', hr⟩
    refine tried hr fun k ⟨g3, l1, l2, e3⟩ => ?_
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [rowsTo, arr_size, ha, if_true, e3] at e
    exact (spec_ok _).2 ⟨g3, l2, ⟨f, by dsimp only; omega, e⟩, by dsimp only; omega⟩
  · have ha : ¬ a.val.length < n.val := by scalar_tac
    refine (spec_ok _).2 ⟨g, ?_, by omega⟩
    rw [← e]
    cases f <;> simp [rowsTo, ha]

namespace Rows

theorem read_following_spec (rd : Rd) (last : Option U64) (ch bound : Usize) (h : Good rd.s) :
    sections.read_following CS rd last ch bound ⦃ r rd' => IfOk r fun x => Good rd'.s ∧
      x.val = following (last.map (·.val)) (v ch.val (cd rd.s)).1 ∧ (v ch.val (cd rd.s)).2 = cd rd'.s ⦄ := by
  unfold sections.read_following
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g1, e1⟩ => ?_
  dsimp only
  step with following_rows as ⟨r, hr⟩
  refine tried hr fun k ek => ?_
  dsimp only
  step as ⟨i, _⟩
  split; · simp
  simp [g1, e1, ek]

theorem read_dropped_spec (rd : Rd) (nb : Usize) (h : Good rd.s) : sections.read_dropped CS rd nb ⦃ r rd' =>
    IfOk r fun x => Good rd'.s ∧ readRising 16 17 (cd rd.s) = (nats x.val, cd rd'.s) ⦄ := by
  unfold sections.read_dropped sections.read_dropped_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  refine iter_loop (fun s : Rd × alloc.vec.Vec U64 × Option U64 => (nats s.2.1.val, s.2.2.map (·.val), cd s.1.s))
    (risingStep 17) (fun i s => Good s.1.s ∧ s.2.1.val.length = i) (by simp) ⟨g0, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, a, last⟩ - hj e ⟨g, l⟩
    unfold sections.read_dropped_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    step with read_following_spec rd last 17#usize nb g as ⟨r, rd1, hr⟩
    refine tried hr fun k ⟨g1, ek, e1⟩ => ?_
    dsimp only
    have ek : k.val = following _ (v 17 (cd rd.s)).1 := ek
    have e1 : (v 17 (cd rd.s)).2 = _ := e1
    step as ⟨b, hb⟩
    simp [hb, g1, l, nats_push, risingStep, e1, ek]
  · rintro it ⟨rd1, a, last⟩ e ⟨g, l⟩ h
    unfold sections.read_dropped_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, g, ?_⟩
    simp only [readRising, e0]
    have : iter (risingStep 17) n.val 0 (#[], none, cd rd0.s) = _ := h.symm
    rw [this]

theorem keep_spec (rs : alloc.vec.Vec K3) (base : Slice K3) (drop : Slice U64)
    (h : rs.val.length + base.val.length ≤ Usize.max) :
    sections.keep rs base drop ⦃ o => arr keyN o.val = keep (arr keyN rs.val) (arr keyN base.val) (nats drop.val) ⦄ := by
  unfold sections.keep sections.keep_loop
  refine iter_loop (fun s : alloc.vec.Vec K3 × Usize => (arr keyN s.1.val, s.2.val))
    (keepStep (arr keyN base.val) (nats drop.val)) (fun i s => s.1.val.length ≤ rs.val.length + i) (by simp) le_rfl ?_ ?_
  · rintro j it it' ⟨a, d⟩ - hj e l
    unfold sections.keep_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    have hj' : j.val < base.val.length := by simpa using hj
    split
    · have hd : d.val < drop.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hy : y.val = j.val := by rw [hy, cast_64]
      split
      · step as ⟨d1, h1⟩
        have : (nats drop.val).getD d.val 0 = j.val := by rw [nats_getD _ _ hd, ← hx]; scalar_tac
        simp only [keepStep, nats_size, hd, this, and_self, if_true, h1, and_true]
        omega
      · step as ⟨k, hk⟩
        step as ⟨b, hb⟩
        have : ¬ (nats drop.val).getD d.val 0 = j.val := by rw [nats_getD _ _ hd, ← hx]; scalar_tac
        simp only [keepStep, this, and_false, if_false, hb, arr_push, arr_getD _ _ _ hj', hk, and_true]
        simp; omega
    · have hd : ¬ d.val < drop.val.length := by scalar_tac
      step as ⟨k, hk⟩
      step as ⟨b, hb⟩
      simp only [keepStep, nats_size, hd, false_and, if_false, hb, arr_push, arr_getD _ _ _ hj', hk, and_true]
      simp; omega
  · rintro it ⟨a, d⟩ e l h
    unfold sections.keep_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [keep, arr_size]
    exact congrArg Prod.fst h

theorem repeats_spec {N : Usize} (v : Slice (Std.Array U64 N)) (h : 0 < N.val) : sections.repeats v ⦃ _ => True ⦄ := by
  have main : sections.repeats_loop v 1#usize ⦃ _ => True ⦄ := by
    unfold sections.repeats_loop
    refine loop.spec_decr_nat (fun i => v.val.length - i.val) (fun i => 1 ≤ i.val) _ _ _ ?_ (by simp)
    intro i hi
    unfold sections.repeats_loop.body
    step*
    scalar_tac
  unfold sections.repeats
  step with main

theorem read_template_spec (rd : Rd) (np : Usize) (earlier : Slice (U32 × alloc.vec.Vec K3)) (h : Good rd.s)
    (he : ∀ t ∈ earlier.val, t.1.val ≤ 6 ∧ t.2.val.length ≤ 2 ^ 22) :
    sections.read_template CS rd np earlier ⦃ r rd' => IfOk r fun x => Good rd'.s ∧ x.1.val ≤ 6 ∧
      readTemplate (arr rowsR earlier.val) (cd rd.s) = (rowsR x, cd rd'.s) ⦄ := by
  unfold sections.read_template
  step as ⟨r, rd1, hr⟩
  refine tried hr fun hd ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨i, hi, _⟩
  have hi := halves hd i hi
  split
  · have h0 : hd.val % 2 = 0 := by scalar_tac
    split
    split; · simp
    all_goals
      have h12 : hd.val ≤ 12 := by scalar_tac
      step as ⟨i1, h1, _⟩
      have h1 : i1.val = hd.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using h1
      step as ⟨rb, hrb⟩
      have hrb : rb.val = hd.val / 2 := by
        rw [hrb, ← h1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      step with shl_usize 4#usize rb (by simp) (by omega) as ⟨i2, _⟩
      step as ⟨r, rd2, hr⟩
      refine tried hr fun x ⟨g2, e2, _⟩ => ?_
      simp [g2, readTemplate, e1, e2, h0, rowsR, hrb]
      omega
  · have h0 : ¬ hd.val % 2 = 0 := by scalar_tac
    step as ⟨i1, h1, _⟩
    have h1 : i1.val = hd.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using h1
    step as ⟨r, hr⟩
    refine tried hr fun d ed => ?_
    dsimp only
    split; · simp
    split; · simp
    step as ⟨i4, h4⟩
    have hi4 : i4.val < earlier.val.length := by scalar_tac
    step as ⟨rb, base, hb⟩
    obtain ⟨b1, b2⟩ := he (rb, base) (hb ▸ List.getElem_mem hi4)
    dsimp only at b1 b2
    have eb : (arr rowsR earlier.val).getD ((arr rowsR earlier.val).size - hd.val / 2) (0, #[]) = rowsR (rb, base) := by
      rw [arr_size, show earlier.val.length - hd.val / 2 = i4.val by scalar_tac, arr_getD _ _ _ hi4, hb]
    step with read_dropped_spec as ⟨r, rd2, hr⟩
    refine tried hr fun dr ⟨g2, e2⟩ => ?_
    dsimp only
    step as ⟨r, rd3, hr⟩
    refine tried hr fun a ⟨g3, e3, l3⟩ => ?_
    dsimp only
    step with keep_spec a base.deref dr.deref (by rw [deref_val]; scalar_tac) as ⟨a1, k1⟩
    step with sort_spec as ⟨a2, k2, _⟩
    step with repeats_spec a2.deref (by simp) as ⟨b⟩
    split; · simp
    refine (spec_ok _).2 ⟨g3, b1, ?_⟩
    simp only [readTemplate, e1, h0, if_false, eb, e2, e3, rowsR, k2, k1, deref_val]

theorem read_paid_template_spec (rd : Rd) (np : Usize) (earlier : Slice (U32 × alloc.vec.Vec K3)) (room budget : U64)
    (h : Good rd.s) (he : ∀ t ∈ earlier.val, t.1.val ≤ 6 ∧ t.2.val.length ≤ 2 ^ 22) :
    sections.read_paid_template CS rd np earlier room budget ⦃ r rd' room' _ => IfOk r fun x => Good rd'.s ∧
      x.1.val ≤ 6 ∧ readTemplate (arr rowsR earlier.val) (cd rd.s) = (rowsR x, cd rd'.s) ∧
      room'.val + x.2.val.length = room.val ⦄ := by
  unfold sections.read_paid_template
  step with read_template_spec rd np earlier h he as ⟨r, rd1, hr⟩
  refine tried hr fun ⟨rb, v⟩ ⟨g1, b1, e1⟩ => ?_
  dsimp only
  step as ⟨r, rm1, hr⟩
  refine tried hr fun _ s1 => ?_
  dsimp only
  step as ⟨r, bg1, hr⟩
  refine tried hr fun _ s2 => ?_
  exact (spec_ok _).2 ⟨g1, b1, e1, by simpa using s1⟩

end Rows

@[step] theorem read_templates_spec (rd : Rd) (np : Usize) (room budget : U64) (h : Good rd.s) (hroom : room.val ≤ 2 ^ 22) :
    sections.read_templates CS rd np room budget ⦃ r rd' _ => IfOk r fun x =>
      Good rd'.s ∧ readTemplates (cd rd.s) = (arr rowsR x.val, cd rd'.s) ∧
      ∀ t ∈ x.val, t.1.val ≤ 6 ∧ t.2.val.length ≤ room.val ⦄ := by
  unfold sections.read_templates sections.read_templates_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  refine iter_loop (fun s : Rd × U64 × U64 × alloc.vec.Vec (U32 × alloc.vec.Vec K3) => (arr rowsR s.2.2.2.val, cd s.1.s))
    templateStep (fun i s => Good s.1.s ∧ s.2.2.2.val.length = i ∧ s.2.1.val ≤ room.val ∧
      ∀ t ∈ s.2.2.2.val, t.1.val ≤ 6 ∧ t.2.val.length ≤ room.val) (by simp)
    ⟨g0, rfl, le_rfl, by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro j it it' ⟨rd, rm, bg, a⟩ - hj e ⟨g, l, q1, q2⟩
    unfold sections.read_templates_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    step with read_paid_template_spec rd np a.deref rm bg g (fun t ht => by
      have := q2 t (deref_val a ▸ ht); omega) as ⟨r, rd1, rm1, bg1, hr⟩
    refine tried hr fun ⟨rb, v⟩ ⟨g1, b1, e1, s1⟩ => ?_
    dsimp only at s1 ⊢
    step as ⟨b, hb⟩
    rw [deref_val] at e1
    simp only [hb, g1, arr_push, templateStep, e1, true_and, and_true]
    refine ⟨by simp [l], by omega, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact q2 t ht
    · rw [List.mem_singleton.1 ht]; exact ⟨b1, by scalar_tac⟩
  · rintro it ⟨rd1, rm, bg, a⟩ e ⟨g, l, q1, q2⟩ h
    unfold sections.read_templates_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, g, by rw [readTemplates, e0]; exact h.symm, q2⟩

namespace Rows

theorem lim_words (e : field.E 4#usize) : lim e = (e.val[0]!.val, e.val[1]!.val, e.val[2]!.val, e.val[3]!.val) := rfl

theorem place_row_spec (out : alloc.vec.Vec K5) (pat : Slice (U64 × field.E 4#usize)) (pos sh : U64)
    (h : out.val.length + pat.val.length ≤ Usize.max) (hp : pos.val < 2 ^ 32) :
    sections.place_row out pat pos sh ⦃ r o => IfOk r fun _ => o.val.length = out.val.length + pat.val.length ∧
      arr keyN o.val = placeRow (arr keyN out.val) (arr (fun x => (x.1.val, lim x.2)) pat.val) pos.val sh.val ⦄ := by
  unfold sections.place_row sections.place_row_loop
  refine iter_loop (fun s : alloc.vec.Vec K5 => arr keyN s.val)
    (fun i t => let x := (arr (fun x : U64 × field.E 4#usize => (x.1.val, lim x.2)) pat.val).getD i (0, (0, 0, 0, 0))
      t.push [pos.val + sh.val + x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2])
    (fun i s => s.val.length = out.val.length + i) (by simp) rfl ?_ ?_
  · rintro j it it' a - hj e l
    unfold sections.place_row_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    have hj' : j.val < pat.val.length := by simpa using hj
    obtain ⟨⟨c, x⟩, ex, hx⟩ := spec_imp_exists (Slice.index_usize_spec pat j hj')
    simp only [ex, bind_tc_ok, uncurry_apply_pair]
    split; · simp
    step as ⟨i1, h1⟩
    split; · simp
    step as ⟨w, hw⟩
    subst hw
    step*
    rw [arr_getD _ _ _ hj', ← hx, out1_post, arr_push, keyN_make, lim_words]
    simp [*]
    omega
  · rintro it a e l h
    unfold sections.place_row_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, l, by rw [placeRow, arr_size]; exact h⟩

theorem place_rows_spec (t : U32 × alloc.vec.Vec K3) (pats : Slice (alloc.vec.Vec (U64 × field.E 4#usize)))
    (room budget : U64) (ht : t.1.val ≤ 6) (hroom : room.val ≤ 2 ^ 22) :
    sections.place_rows t pats room budget ⦃ r room' _ => IfOk r fun o => room'.val ≤ room.val ∧
      arr keyN o.val = placeRows (rowsR t) (arr patR pats.val) ⦄ := by
  obtain ⟨rb, v⟩ := t
  dsimp only at ht
  unfold sections.place_rows sections.place_rows_loop
  refine iter_loop (fun s : U64 × U64 × alloc.vec.Vec K5 => arr keyN s.2.2.val)
    (fun i out => let r := (arr keyN v.val).getD i []
      placeRow out ((arr patR pats.val).getD (r.getD 1 0) #[]) (4096 * (r.getD 0 0 % 4) + 64 * (r.getD 0 0 / 4)) (r.getD 2 0))
    (fun _ s => s.2.2.val.length + s.1.val = room.val) (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨rm, bg, a⟩ - hj e l
    unfold sections.place_rows_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    have hj' : j.val < v.val.length := by simpa using hj
    step as ⟨k, hk⟩
    step as ⟨key, e0⟩
    step as ⟨p, e1⟩
    step as ⟨sh, e2⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [bit_word _ (by omega)] at h3
    have : 2 ^ rb.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) ht
    split; · simp
    have hk4 : key.val / 4 < 64 := by
      have : ¬ i2.val ≥ i3.val := by simpa using ‹¬ i2 ≥ i3›
      omega
    clear h3 this
    step as ⟨i5, h5⟩
    split; · simp
    have hp : p.val < pats.val.length := by have := cast_64 pats.len; scalar_tac
    step as ⟨i6, h6⟩
    have h6 : i6.val = p.val := by rw [h6, cast_le _ pats.len (by simpa using hp.le)]
    step as ⟨pt, hpt⟩
    step as ⟨r, rm1, hr⟩
    refine tried hr fun _ s1 => ?_
    dsimp only
    step as ⟨r, bg1, hr⟩
    refine tried hr fun _ s2 => ?_
    dsimp only
    have s1' : rm1.val + pt.val.length = rm.val := by simpa using s1
    have um : 2 ^ 22 ≤ Usize.max := by clear * -; scalar_tac
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step with place_row_spec a pt.deref i13 sh (by rw [deref_val]; omega) (by omega) as ⟨r, o, hr⟩
    refine tried hr fun _ ⟨l1, q⟩ => ?_
    rw [deref_val] at l1 q
    refine (spec_ok _).2 ⟨rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [q, arr_getD _ _ _ hj', ← hk, keyN_getD k 0 (by simp), keyN_getD k 1 (by simp), keyN_getD k 2 (by simp), ← e0, ← e1,
      ← e2, arr_getD _ _ _ hp, h13, h12, h11, h10, h9]
    simp only [hpt, h6, patR]
  · rintro it ⟨rm, bg, a⟩ e l h
    unfold sections.place_rows_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, by dsimp only at l ⊢; omega, ?_⟩
    rw [placeRows, rowsR, arr_size]
    exact h

theorem entries_of_spec (pl : Slice K5) : sections.entries_of 4#usize pl ⦃ o =>
    (o.val.map fun x => (⟨x.1.val, x.2.1.val, x.2.2.1.val, lim x.2.2.2⟩ : REntry)) =
      (pl.val.map keyN).map Dec.entryOf ⦄ := by
  unfold sections.entries_of sections.entries_of_loop
  refine exit_loop (fun i s => s.val.length = i ∧ (s.val.map fun x =>
    (⟨x.1.val, x.2.1.val, x.2.2.1.val, lim x.2.2.2⟩ : REntry)) = ((pl.val.take i).map keyN).map Dec.entryOf)
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro j it it' a hj e ⟨l, q⟩
    unfold sections.entries_of_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    have hj' : j.val < pl.val.length := by simpa using hj
    obtain ⟨k, ek, hk⟩ := spec_imp_exists (Slice.index_usize_spec pl j hj')
    simp only [ek, bind_tc_ok]
    step as ⟨p, p_post⟩
    step as ⟨a1, a1_post⟩
    step*
    have c8 : ∀ x : U64, (UScalar.cast .U8 x).val = x.val % 256 := fun x => by simp [UScalar.cast_val_eq]
    refine ⟨by simp [*], ?_⟩
    rw [entries1_post, List.map_append, q, List.take_add_one, List.getElem?_eq_getElem hj', ← hk]
    simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, Dec.entryOf, keyN_getD k 0 (by simp),
      keyN_getD k 1 (by simp), keyN_getD k 2 (by simp), keyN_getD k 3 (by simp), keyN_getD k 4 (by simp),
      ← p_post, ← a1_post, ← b_post, ← c_post, ← d_post, i2_post, i5_post, i7_post, c8, i1_post, i4_post, i3_post, i6_post,
      lim_val (e := e) (a := a1) (b := b) (c := c) (d := d) (by simp [e_post])]
    congr 3 <;> omega
  · rintro it a e ⟨l, q⟩
    unfold sections.entries_of_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using q⟩

end Rows

@[step] theorem built_templates_spec (trows : Slice (U32 × alloc.vec.Vec (Array U64 3#usize)))
    (pats : Slice (alloc.vec.Vec (U64 × field.E 4#usize))) (room budget : U64)
    (h : ∀ t ∈ trows.val, t.1.val ≤ 6) (hroom : room.val ≤ 2 ^ 22) :
    sections.built_templates (D := 4#usize) trows pats room budget ⦃ r _ => IfOk r fun x =>
      x.val.map tplR = (arr rowsR trows.val).toList.map (built (arr patR pats.val)) ⦄ := by
  unfold sections.built_templates sections.built_templates_loop
  refine exit_loop (fun i s => s.1.val ≤ 2 ^ 22 ∧ s.2.2.val.length = i ∧
    s.2.2.val.map tplR = ((trows.val.take i).map rowsR).map (built (arr patR pats.val)))
    (by simp) ⟨hroom, rfl, by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro j it it' ⟨rm, bg, a⟩ hj e ⟨q1, l, q⟩
    unfold sections.built_templates_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair] at *
    have hj' : j.val < trows.val.length := by simpa using hj
    step as ⟨t, ht⟩
    step with place_rows_spec t pats rm bg (h t (ht ▸ List.getElem_mem hj')) q1 as ⟨r, rm1, bg1, hr⟩
    refine tried hr fun o ⟨u1, u2⟩ => ?_
    dsimp only
    step with sort_spec as ⟨o1, k, _⟩
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    split; · simp
    step with repeats_spec o1.deref (by simp) as ⟨b⟩
    split; · simp
    step as ⟨rb, v, hv⟩
    step with entries_of_spec as ⟨en, he⟩
    step as ⟨b, hb⟩
    refine ⟨by omega, by simp [hb, l], ?_⟩
    rw [hb, List.map_append, q, List.take_add_one, List.getElem?_eq_getElem hj', ← ht]
    simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil, tplR, built, he, deref_val, ← u2, ← k]
    have : t = (rb, v) := ht.trans hv.symm
    simp [this, rowsR, arr]
  · rintro it ⟨rm, bg, a⟩ e ⟨_, l, q⟩
    unfold sections.built_templates_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [arr] using q⟩

end Refine.Aggregate.Load.Dec
