import Refine.Yedoma.Proof.Deal.Steps
/-! # The code enters numbers as the steps say -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire)
open Refine.SeedEngine (Words64)
variable [X : Engine] {d : deal.Dealing} {D : Dealing} {r : X.Run}

omit X in
theorem entry_at (h : IsDealing d D) {i : ℕ} (hi : i < D.entries.length) :
    ∃ hi' : i < d.entries.val.length, D.entries[i] = .of d.entries.val[i] := by
  have e := (entries_eq h).1
  exact ⟨by simpa [e] using hi, by simp [e]⟩
theorem numbers_same {all i a t} (e : D.numbers all i r = some (a, t)) : t = r := by
  obtain ⟨_, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨hi, e2⟩ := run_entry.1 e0
  cases e2
  generalize D.entries[i] = y at e1
  obtain ⟨_, _, _, _, _, _ | _, _ | w, _, _⟩ := y
  case false.some => obtain ⟨_, -, -, -, e⟩ := known_iff.1 e1; cases e; rfl
  all_goals obtain ⟨_, e⟩ := run_entry.1 e1; cases e; rfl
theorem append_follows (h : IsDealing d D) (i : Usize) (all : Slice Secrets) (out : alloc.vec.Vec U32) {a t}
    (e : D.numbers (secrets all.val) i.val r = some (a, t)) (hl : out.val.length + a.length ≤ Usize.max) :
    deal.Dealing.append d r i all out ⦃ v => nats v.val = nats out.val ++ a ⦄ := by
  obtain ⟨_, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨hi, e2⟩ := run_entry.1 e0
  cases e2
  obtain ⟨hi', ee⟩ := entry_at h hi
  rw [ee] at e1
  have late (e3 : entry (secrets all.val) i.val r = some (a, t)) : (do
      let z ← Slice.index_usize all i
      let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
      alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out (alloc.vec.Vec.deref v)) ⦃ v => nats v.val = nats out.val ++ a ⦄ := by
    obtain ⟨h1, e4⟩ := run_entry.1 e3
    cases e4
    simp only [secrets, List.length_map, List.getElem_map, secret, nats] at h1 hl
    step as ⟨z, hz⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by simpa [hz] using hl)) fun v hv => ?_
    simp [hv, hz, secrets, secret, nats]
  unfold deal.Dealing.append
  step as ⟨x, hx⟩
  rw [← hx] at e1
  cases es : x.source with
  | none => simp only [Entry.of, es] at e1; exact late e1
  | some w =>
    simp only []
    step as ⟨y, hy⟩
    obtain rfl : y = x := hy.trans hx.symm
    cases el : y.late with
    | true => simp only [Entry.of, es, el] at e1; simpa using late e1
    | false =>
      simp only [Entry.of, es, el] at e1
      obtain ⟨l, e5, -, -, e6⟩ := known_iff.1 e1
      cases e6
      simp only [nats, List.length_map] at hl
      simp only [e5, bind_tc_ok, Bool.false_eq_true, if_false]
      refine spec_mono (extend_spec' _ (fun _ => rfl) _ _ hl) fun v hv => ?_
      simp [hv, nats]
theorem joined_follows (h : IsDealing d D) (i : Usize) (hi : i.val < d.bins.val.length) (all : Slice Secrets) {m t}
    (e : (nats d.bins.val[i.val].entries.val).mapM (D.numbers (secrets all.val)) r = some (m, t)) (hl : m.flatten.length < lanes) :
    deal.Dealing.joined d r i all ⦃ z => secret z = m.flatten ⦄ := by
  obtain ⟨-, f⟩ := mapM_reads (fun _ _ _ => numbers_same) e
  have len := f.length_eq
  have := lanes_le
  unfold deal.Dealing.joined deal.Dealing.joined_loop
  step as ⟨b, hb⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  rw [← hb] at f len
  simp only [nats, List.length_map] at len
  refine span_loop stepsSize _ (fun k (z : Secrets) => secret z = (m.take k).flatten) _ _ _ _ (by simp [secret, nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' z _ hk e hz
    have hk : k.val < m.length := by simpa [len] using hk
    simp only [deal.Dealing.joined_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    have g := List.forall₂_iff_get.1 f |>.2 k.val (by simpa [nats, len] using hk) hk
    have c : ((m.take (k.val + 1)).flatten).length ≤ m.flatten.length := ((List.take_prefix _ _).flatten).length_le
    rw [List.take_succ_eq_append_getElem hk, List.flatten_append] at c
    have f := append_follows h j all z.val (a := m[k.val]) (t := r) (by simpa [nats, hj] using g)
      (by have := congrArg List.length hz; simp [secret, nats] at this c ⊢; simp at hl; omega)
    step with f as ⟨v, hv⟩
    exact .inl ⟨_, rfl, by rw [List.take_succ_eq_append_getElem hk, List.flatten_append, ← hz]; simpa [secret] using hv⟩
  · intro it it' z e hz
    simpa [deal.Dealing.joined_loop.body, e, len] using hz
theorem digits_follow (digits : Slice Wire) (v : Slice U32) :
    Moves (deal.enter_digits r digits v) (Dealing.enterDigits digits.val (nats v.val) r) Eq := by
  intro t e
  obtain ⟨_, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨⟨h1, h2⟩, e2⟩ := run_need.1 e0
  cases e2
  rw [forM_as_fold] at e1
  unfold deal.enter_digits deal.enter_digits_loop
  have f := planes_spec v digits.len (by simpa [nats] using h2) (by simpa using h1)
  step with f as ⟨p, hp⟩
  have lp : p.val.length = digits.val.length := by simpa [columnsOf] using congrArg List.length hp
  refine list_follows _ _ _ (fun k (x : X.Run × alloc.vec.Vec (alloc.vec.Vec U64)) _ t => x.1 = t ∧ x.2.val.length = p.val.length ∧
    ∀ j, k ≤ j → x.2.val[j]? = p.val[j]?) _ _ _ _ (by simp) e1 ⟨rfl, rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, q⟩ _ t _ u - hi e ⟨rfl, g1, g2⟩ hi' e3
    have hi : i.val < digits.val.length := by simpa using hi
    obtain ⟨-, e4⟩ := changes_iff.1 e3
    simp only [deal.enter_digits_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨a, back, ha, hb⟩
    have : vec (plane (nats v.val) i.val) = a := by
      have g := g2 i.val le_rfl
      have k := congrArg (·[i.val]?) hp
      simp only at g1
      simp [columnsOf, hi, lp, g1] at k g
      rw [← k, ha, g, vec_of_val]
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    simp [this, ← hw] at e4
    simp only [yedoma.seed_engine.run.Run.enter_bits]
    step with (spec_of_eq (p := (· = u)) e4 rfl) as ⟨u', hu⟩
    exact ⟨_, rfl, hu, by simpa [hb] using g1, fun j hj => by
      rw [← g2 j (by omega)]; simp [hb, List.getElem?_set, show i.val ≠ j by omega]⟩
  · rintro it it' ⟨_, q⟩ e5 ⟨g, -⟩
    simpa [deal.enter_digits_loop.body, e5] using g
theorem enter_follows (h : IsDealing d D) (me : Usize) (all : Slice Secrets) (late) :
    Moves (deal.Dealing.enter d r me late all) (D.enter me.val late (secrets all.val) r) Eq := by
  intro t e
  obtain ⟨_, _, e0, e1⟩ := run_bind.1 e
  obtain ⟨hm, e2⟩ := run_need.1 e0
  cases e2
  obtain ⟨_, t1, e2, e3⟩ := run_bind.1 e1
  rw [forM_as_fold] at e2 e3
  obtain ⟨h1, h2⟩ := entries_eq h
  unfold deal.Dealing.enter deal.Dealing.enter_loop0 deal.Dealing.enter_loop1
  apply spec_bind (Pₘ := (· = t1))
  · refine list_follows _ _ _ (fun _ x _ t => x = t) _ _ _ _ (by simp [h2]) e2 rfl ?_ ?_
    · rintro i it it' x _ _ _ u - hi e rfl hi' e4
      have hi : i.val < d.bins.val.length := by simpa using hi
      simp only [h2, List.getElem_map, run_ite] at e4
      simp only [deal.Dealing.enter_loop0.body, e, bind_tc_ok]
      step as ⟨b, hb⟩
      simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, ← hb] at e4
      split at e4
      · next c =>
        obtain ⟨m, t2, e5, e6⟩ := run_bind.1 e4
        obtain rfl := (mapM_reads (fun _ _ _ => numbers_same) e5).1
        obtain ⟨_, _, e7, -⟩ := run_bind.1 e6
        have f := joined_follows h i hi all (hb ▸ e5) (run_need.1 e7).1.2
        rw [if_pos (UScalar.eq_of_val_eq c.1)]
        step as ⟨b1, hb1⟩
        rw [if_pos (by rw [hb1, ← hb]; exact c.2)]
        step with f as ⟨z, hz⟩
        step as ⟨b2, hb2⟩
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
        have g := digits_follow (r := t2) (alloc.vec.Vec.deref b2.inputs) (alloc.vec.Vec.deref z.val) u
          (by rw [deref_val, deref_val, hb2, ← hb]; rw [← hz] at e6; exact e6)
        step with g as ⟨r', hr⟩
        simp [hr]
      · next c =>
        cases e4
        split
        · next c1 =>
          step as ⟨b1, hb1⟩
          rw [if_neg fun c2 => c ⟨congrArg UScalar.val c1, by rw [hb1, ← hb] at c2; exact c2⟩]
          simp
        · simp
    · rintro it it' x e rfl
      simp [deal.Dealing.enter_loop0.body, e]
  · rintro _ rfl
    refine list_follows _ _ _ (fun _ x _ t => x = t) _ _ _ _ (by simp [h1]) e3 rfl ?_ ?_
    · rintro i it it' x _ _ _ u - hi e rfl hi' e4
      have hi : i.val < d.entries.val.length := by simpa using hi
      have hi2 : i.val < D.entries.length := by simpa [h1] using hi
      have k := knows_spec h i me hi2 hm
      rw [show D.entries.zipIdx[i.val - (0#usize).val] = (D.entries[i.val], i.val) by simp, run_ite] at e4
      rw [getElem!_pos D.entries _ hi2] at k
      obtain ⟨_, ee⟩ := entry_at h hi2
      simp only [deal.Dealing.enter_loop1.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [ee, ← hy] at e4 k
      by_cases c : (Entry.of y).late = late ∧ (Entry.of y).bits ≠ [] ∧ (Entry.of y).Knows me.val
      · rw [if_pos c] at e4
        obtain ⟨m, t2, e5, e6⟩ := run_bind.1 e4
        obtain rfl := numbers_same e5
        obtain ⟨_, _, e7, -⟩ := run_bind.1 e6
        have := (run_need.1 e7).1.2
        have := lanes_le
        rw [if_pos (show y.late = late from c.1)]
        step as ⟨b, hb⟩
        rw [if_neg (by simpa [hb, Entry.of] using c.2.1)]
        step with k as ⟨b1, hb1⟩
        rw [if_pos (hb1.2 c.2.2)]
        simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
        have f := append_follows h i all (alloc.vec.Vec.with_capacity U32 y.count) e5 (by simp [alloc.vec.Vec.with_capacity]; omega)
        step with f as ⟨v, hv⟩
        have g := digits_follow (r := t2) (alloc.vec.Vec.deref y.bits) (alloc.vec.Vec.deref v) u
          (by rw [deref_val, deref_val, hv]; simpa [alloc.vec.Vec.with_capacity, nats, Entry.of] using e6)
        step with g as ⟨r', hr⟩
        simp [hr]
      · rw [if_neg c] at e4
        cases e4
        split
        · next c1 =>
          step as ⟨b, hb⟩
          split
          · simp
          · next c2 =>
            step with k as ⟨b1, hb1⟩
            rw [if_neg fun c3 => c ⟨c1, by simpa [hb, Entry.of] using c2, hb1.1 c3⟩]
            simp
        · simp
    · rintro it it' x e5 g
      simpa [deal.Dealing.enter_loop1.body, e5] using g
end Refine.Yedoma.Deal
