import NistP.Small.Aeneas.Extra.BatchBase
import NistP.Small.Aeneas.Params.Hex
/-! # RANGE, WEIGH and SIGNS on the crate's memory -/
namespace NistP.Small.Aeneas.Weigh
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Batch Dump
variable {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {ws : Slice U64}
set_option exponentiation.threshold 600

omit [Routines] in
theorem power_val (k : Usize) (h : k.val < 576) : curve.power k ⦃ r => num r.val = 2 ^ k.val ⦄ := by
  unfold curve.power
  step as ⟨i8, e8⟩; step as ⟨i7, e7⟩; step as ⟨i9, e9⟩; step as ⟨pw, ep⟩
  have all : ∀ e < 576, Param.value ((List.replicate 9 0).set (e / 64) (1 <<< (e % 64) % 2 ^ 64)) = 2 ^ e := by decide +kernel
  rw [Param.num_eq, ← all _ h, ep]
  simp [nl, List.map_set, e9, e8, e7, U64.size, U64.numBits]

omit [Routines] in
theorem same_array {T : Type} [DecidableEq T] {N} (inst : core.cmp.PartialEq T T) (h : ∀ a b, inst.ne a b = ok (decide (a ≠ b))) (x y : Std.Array T N) :
    core.array.equality.PartialEqArray.eq inst x y = ok (decide (x = y)) := by
  have zip (f : T × T → Result Bool) (h : ∀ a b, f (a, b) = ok (decide (a = b))) : ∀ l r : List T, l.length = r.length → List.allM f (l.zip r) = ok (decide (l = r)) := fun l => by
    induction l with
    | nil => rintro (_ | _) e; exacts [rfl, nomatch e]
    | cons a l ih => rintro (_ | ⟨b, r⟩) e; · cases e
                     by_cases c : a = b <;> simp [List.allM, h, c, ih r (by simpa using e), pure]
  rw [core.array.equality.PartialEqArray.eq, if_pos (by simp), zip _ (fun a b => by simp [h]) _ _ (by simp)]
  simp [Std.Array.eq_iff]
omit [Routines] in
theorem same_point (x y : curve.Point L) : curve.Point.Insts.CoreCmpPartialEqPoint.eq x y = ok (decide (x = y)) :=
  same_array _ (fun a b => by simp [Array.Insts.CoreCmpPartialEqArray, core.array.equality.PartialEqArray.ne, same_array core.cmp.PartialEqU8 (fun a b => by simp [core.cmp.PartialEqU8])]) x y

omit [Routines] in
theorem strings_length (a : curve.public.Claim L) {q} (hq : q < 6) : (strings a q).length = L.val := by
  interval_cases q <;> first | exact half_length _ (by decide) | simp [strings, bl]

omit [Routines] in
theorem spread_spec (a : curve.public.Claim L) (h : L.val ≤ 72) : curve.public.spread a ⦃ y => ∀ q (hq : q < y.val.length), bl (y.val[q].val.take L.val) = strings a q ⦄ := by
  unfold curve.public.spread curve.public.spread_loop
  have l1 := a.key.property
  have l2 := a.r.property
  step as ⟨a1, h1⟩; step as ⟨a2, h2⟩; step as ⟨a4, h4⟩; step as ⟨a5, h5⟩
  generalize hn : Std.Array.make 6#usize [a1, a2, a4, a5, a.s, a.h] _ = nums
  have st (q) (hq : q < nums.val.length) : bl nums.val[q].val = strings a q := by
    subst hn
    have : q < 6 := by simpa using hq
    interval_cases q <;> simp [strings, half, h1, h2, h4, h5, l1, l2]
  apply range_loop (fun i (b : Std.Array (Std.Array U8 72#usize) 6#usize) => ∀ q < i, ∀ hq : q < b.val.length, bl (b.val[q].val.take L.val) = strings a q) (by simp) (by simp)
  · intro i r b _ hi e inv
    have hi : i.val < 6 := hi
    simp only [curve.public.spread_loop.body, e, bind_tc_ok]
    step as ⟨x, back, hx, hb⟩
    have lx := x.property
    step as ⟨s, back1, hs, _, hb1⟩; step as ⟨y, hy⟩; step as ⟨s1, hs1⟩
    have ly := y.property
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, fun q hq lq => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with c | rfl
    · rw [← inv q c (by simpa [hb] using lq)]; simp [hb, List.getElem_set_ne c.ne']
    · rw [← st _ (by simpa using hi), ← hy]
      simp [hb, hb1, hs2, hs1, List.setSlice!, h, List.take_of_length_le ly.le]
  · intro r b e inv
    simp only [curve.public.spread_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun q hq => inv q (by simpa using hq) hq⟩

omit [Routines] in
theorem flat_at {n : Usize} : ∀ (l : List (Std.Array U8 n)) (q) (hq : q < l.length) {k}, k ≤ n.val → (((l.map (·.val)).flatten).drop (n.val * q)).take k = l[q].val.take k
  | a :: l, 0, _, k, h => by simp [List.take_append_of_le_length, h]
  | a :: l, q + 1, hq, k, h => by
    rw [List.map_cons, List.flatten_cons, Nat.mul_succ, add_comm, ← List.drop_drop, List.drop_left' a.property]; exact flat_at l q (by simpa using hq) h

def inputs (m : machine.Memory) (a : curve.public.Claim L) (bits : List U8) (h : ℕ) : List ℕ := if 100 ≤ h then values (strings a (h - 100)) else if h = 1 then values (bl bits) else [slotOf m (h + 7)]

theorem read (k : Kitted K L p ws) (m) (a : curve.public.Claim L) (bits) : Read C (inputs m a bits) 6 fun q => beNat (strings a q) :=
  fun j hj => ⟨_, by simp [inputs], (strings_length a hj).trans k.size, rfl⟩

theorem filled (k : Kitted K L p ws) {j} (h : j = 7 ∨ j = 8 ∨ j = 14) : K.D.batches.getD (j - 7) [] = K.D.extras.getD j [] ∧ K.D.extras.getD j [] ≠ [] := by
  refine ⟨?_, (k.filled j (by rcases h with rfl | rfl | rfl <;> decide)).resolve_right (by omega)⟩
  unfold Dump.batches; dsimp only
  rcases h with rfl | rfl | rfl <;> split <;> simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_set_ne]

theorem claim_run (k : Kitted K L p ws) {i} (hi : i ∈ further) {j : Usize} (hj : j.val = 7 ∨ j.val = 8) (pe : (K.D.run i).prog = K.D.batches.getD (j.val - 7) []) {l : List ℕ} {aft kp n1}
    (e : Itemized K.D (K.D.run i) (l.map .number) aft kp ((List.range 6).flatMap (fun q => bytesGiven ((K.D.run i).in0At + 9 * q) (100 + q) K.D.form.size) ++ bytesGiven (K.D.run i).in1At 1 n1))
    (e0 : (K.D.run i).in0 = 432) (e1 : (K.D.run i).in1 = n1) (eo : (K.D.run i).out = 0) (hl : ∀ x ∈ l, x < 8) {m} (hc : Constant K.D m K.free) (a : curve.public.Claim L) (bits : Slice U8) (hb : n1 = 0 ∨ bits.length = n1)
    (hm : Meets C K.D.consts (inputs m a bits.val) i) : curve.public.Plan.on_claim p ws j m a bits ⦃ y => Same (kp.flatMap K.D.cells) m y.2 ∧ Constant K.D y.2 K.free ∧
      ∃ v, Out K y.2 aft v ∧ Says C K.D.consts (inputs m a bits.val) i (st y.1 :: v) ⦄ := by
  have sz : K.D.form.size = L.val := (k.good.ok.of false).size.trans k.size.symm
  have l72 : L.val ≤ 72 := by have := k.size; have := k.curve; omega
  unfold curve.public.Plan.on_claim
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (spread_spec a l72) fun y hy => ?_
  have ly : y.val.length = 6 := y.property
  have fl : ((y.to_slice.val.map (·.val)).flatten).length = 432 := by
    simp only [Std.Array.val_to_slice, List.length_flatten, List.map_map, Function.comp_def, List.Vector.length_val]; simp [ly]
  rw [core.slice.SliceArray.as_flattened, dif_pos (by rw [fl]; scalar_tac), bind_tc_ok]
  have f := filled k (j := j.val) (by omega)
  refine spec_bind (batch_items k.fine k.plan (k.further.runs i hi) (by omega) (pe.trans f.1) (by rw [pe, f.1]; exact f.2) e (inputs m a bits.val) hc (by rw [e0]; simpa using fl.ge) (by rw [e1]; omega) (by rw [eo]; rfl) ?_ ?_ hm) ?_
  · simp only [List.forall_mem_map]
    intro x hx
    have := hl x hx
    simp only [In, inputs, if_neg (show ¬ 100 ≤ 10 + x by omega), if_neg (show 10 + x ≠ 1 by omega), show 10 + x + 7 = 17 + x by omega]
  · have at0 : (words (wl m.val) ((l.map Item.number).flatMap K.D.cells)).length = (K.D.run i).in0At := by rw [words_length, ← e.memIn, Run.in0At, Run.tableAt, e.tables]; rfl
    rw [List.forall_mem_append, e0, e1]
    refine ⟨List.forall_mem_flatMap.2 fun q hq => ?_, ?_⟩
    · have hq := List.mem_range.1 hq
      refine inner_given (by rw [at0]) (by omega) (by simpa using fl.ge) ?_
      have := flat_at y.val q (by omega) (k := L.val) l72
      rw [sz, show 8 * (9 * q) = (72#usize).val * q by simp; omega]
      simp only [Slice.from_val, Std.Array.val_to_slice, this, hy, inputs, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
    · rw [← List.append_nil (_ ++ packed bits.val n1)]
      exact bytes_given (by rw [List.length_append, at0, packed_length, Run.in1At, e0]) (hb.imp_right fun h => ⟨h, rfl⟩)
  · rintro ⟨b, m1, o⟩ ⟨lo, s, c, v, ov, sy⟩
    obtain e : o.val = [] := List.length_eq_zero_iff.1 lo
    exact (spec_ok _).2 ⟨s, c, v, ov, by simpa [e, bl, shown] using sy⟩

def InRange (C : Curve) (a : curve.public.Claim L) : Prop := (∀ q < 4, beNat (strings a q) < C.p) ∧ beNat (strings a 4) < C.n ∧ beNat (strings a 5) < C.n

theorem range_run (k : Kitted K L p ws) {j : Usize} (hj : j.val = 7) {m} (hc : Constant K.D m K.free) (a : curve.public.Claim L) (bits : Slice U8) :
    curve.public.Plan.on_claim p ws j m a bits ⦃ y => Constant K.D y.2 K.free ∧ (y.1 = true ↔ InRange C a) ⦄ := by
  have few : C.bytes ≤ 71 := by have := k.curve; omega
  refine spec_mono (claim_run k (i := 50) (by decide) (.inl hj) (by rw [hj]; rfl) (l := []) (aft := [.number 0, .number 1]) (kp := []) (n1 := 0) ⟨rfl, rfl, rfl, List.append_assoc .., rfl, rfl, rfl⟩ rfl rfl rfl nofun hc a bits (.inl rfl)
    fun h => nomatch h [] _ few (read k m a _)) fun y ⟨_, c, v, _, s⟩ => ⟨c, ?_⟩
  have := (List.cons.inj (s _ few (read k m a _))).1
  unfold InRange
  generalize y.1 = b at this ⊢
  split at this <;> rename_i q <;> cases b <;> simp [st] at this 
  exacts [iff_of_true rfl q, iff_of_false nofun q]

theorem weigh_run (k : Kitted K L p ws) {j : Usize} (hj : j.val = 8) {m} (hc : Constant K.D m K.free) (a : curve.public.Claim L) (bits : Slice U8) (lb : bits.length = 16) {l} (hl : l ≤ 200)
    (hs : beNat (strings a 4) < C.n) (hh : beNat (strings a 5) < C.n) (h1 : slotOf m 18 < C.n) (h2 : slotOf m 19 < C.n) (h3 : slotOf m 20 = C.n + 1 - 2 ^ l)
    (h4 : slotOf m 21 < C.n ∧ 2 * (slotOf m 21 : C.S) = K.D.consts.rr) : curve.public.Plan.on_claim p ws j m a bits ⦃ y => Constant K.D y.2 K.free ∧ slotOf y.2 20 = slotOf m 20 ∧ slotOf y.2 21 = slotOf m 21 ∧
      slotOf y.2 18 < C.n ∧ slotOf y.2 19 < C.n ∧ 2 * (slotOf y.2 18 : C.S) = 2 * slotOf m 18 - weightAt 0 l (beNat (bl bits.val)) * beNat (strings a 5) ∧
      2 * (slotOf y.2 19 : C.S) = 2 * slotOf m 19 - weightAt 0 l (beNat (bl bits.val)) * beNat (strings a 4) ⦄ := by
  have l16 : (bl bits.val).length = 16 := by simpa [bl] using lb
  have use (r) (s : Says C K.D.consts (inputs m a bits.val) 51 r) := s _ (bl bits.val) (slotOf m 18) (slotOf m 19) (slotOf m 21) 0 l hl (read k m a _) hs hh rfl l16.ge rfl rfl h1 h2 (congrArg ([·]) h3) rfl ⟨h4.1, by rw [pow_zero, one_mul]; exact h4.2⟩
  refine spec_mono (claim_run k (i := 51) (by decide) (.inr hj) (by rw [hj]; rfl) (l := [1, 2, 3, 4]) (aft := [.number 1, .number 2]) (kp := [.number 3, .number 4]) (n1 := 16) ⟨rfl, rfl, rfl, List.append_assoc .., rfl, rfl, rfl⟩ rfl rfl rfl
    (by decide) hc a bits (.inr lb) fun h => by obtain ⟨_, _, -, -, -, -, ⟨⟩⟩ := use _ (h [])) fun y ⟨s, c, v, ⟨_, e1, _, e2, e3⟩, sy⟩ => ?_
  obtain ⟨a', b', x1, x2, x3, x4, e⟩ := use _ sy
  subst e3 e2 e1
  simp only [List.cons.injEq, and_true] at e
  rw [List.take_of_length_le l16.le, ← e.2.1] at x3
  rw [List.take_of_length_le l16.le, ← e.2.2] at x4
  exact ⟨c, s.slot (by simp only [List.flatMap_cons, cells, t0]; simp), s.slot (by simp only [List.flatMap_cons, cells, t0]; simp), e.2.1 ▸ x1, e.2.2 ▸ x2, x3, x4⟩

@[step] theorem SIGNS_val : curve.public.SIGNS ⦃ r => r.val = 14 ⦄ := by unfold curve.public.SIGNS curve.public.TABLES; simp only [bind_assoc]; step*

theorem signs_run (k : Kitted K L p ws) {m} (hc : Constant K.D m K.free) (x : Nine) (out : Slice U8) (lo : out.length = L.val) (lt : num x.val + slotOf m 18 < 2 ^ 576) :
    curve.public.Plan.write_signs p ws m x out ⦃ y => Constant K.D y.1 K.free ∧ slotOf y.1 18 = slotOf m 18 ∧ y.2.length = L.val ∧ bl y.2.val = beBytes C.bytes (num x.val + slotOf m 18) ⦄ := by
  have sz : K.D.form.size = L.val := (k.good.ok.of false).size.trans k.size.symm
  unfold curve.public.Plan.write_signs
  step as ⟨i, hi⟩
  refine spec_bind (set_slot_spec m i x (by omega)) fun m1 ⟨s1, o1, _⟩ => ?_
  rw [hi] at s1 o1
  simp only [Std.lift, bind_tc_ok]
  step as ⟨j, hj⟩
  have f := filled k (j := 14) (by omega)
  have k18 : slotOf m1 18 = slotOf m 18 := o1.slot (by omega)
  have use (r) (s : Says C K.D.consts (fun h => [slotOf m1 (h + 7)]) 61 r) := s _ _ (congrArg ([·]) s1) (congrArg ([·]) k18) lt
  refine spec_bind (batch_items k.fine k.plan (k.further.runs 61 (by decide)) (by omega) (hj ▸ f.1) (f.1 ▸ f.2 :) (bef := [.number 0, .number 1]) (aft := []) (kp := [.number 1]) (more := [])
    ⟨rfl, rfl, rfl, (List.append_nil _).symm, rfl, rfl, rfl⟩ (fun h => [slotOf m1 (h + 7)]) (o1.constant k.fine (by omega) hc) (Nat.zero_le _) (Nat.zero_le _) (lo.trans sz.symm) (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩) nofun
    fun h => nomatch use _ (h [])) fun ⟨b, m2, o⟩ ⟨l, s, c, v, ov, sy⟩ => (spec_ok _).2 ⟨c, (s.slot (by simp only [List.flatMap_cons, cells, t0]; simp)).trans k18, l.trans lo, ?_⟩
  obtain rfl : v = [] := ov
  have : shown (bl o.val) = _ := (List.append_nil _).symm.trans (List.cons.inj (use _ sy)).2
  exact List.map_injective_iff.2 (fun a b e => UInt8.toNat_inj.1 (List.cons.inj e).1) this

end NistP.Small.Aeneas.Weigh
