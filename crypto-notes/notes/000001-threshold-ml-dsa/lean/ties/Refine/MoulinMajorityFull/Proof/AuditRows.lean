import Refine.MoulinMajorityFull.Proof.AuditRowsSum
open Common Moulin MoulinMajority
open _root_.Rust moulin_majority_full.dist moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

section
omit X
variable {d : audit.Drawn} {T K A rows}
theorem candidate_spec {U V : Type} {R : U → V → Prop} (all : Slice U) (c : Usize) {n f} (h : Tab R all.val n f)
    (hc : 2816 * (c.val + 1) ≤ n) : audit.candidate all c ⦃ s => Tab R s.val 2816 (after (2816 * c.val) f) ⦄ := by
  unfold audit.candidate COORDINATES
  have := h.1
  have := all.property
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s, es, _⟩
  have := h.slice (a := i.val) (b := i2.val) (by omega)
  rw [← es, show i2.val - i.val = 2816 by omega, hi] at this
  exact this
theorem of_spec {F V : Type} (I : field.Scalar F) (hc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x)
    {R : F → V → Prop} (hd : DrawnOf d T K A rows) (all : Slice F) {n f} (h : Tab R all.val n f) (hn : 2816 * (T + K) ≤ n) :
    d.of I all ⦃ v => Tab R (show alloc.vec.Vec F from v).val (2816 * K) fun n => f (placeOf A n) ⦄ := by
  unfold audit.Drawn.of COORDINATES
  have hK := hd.most
  have big := usize_big
  have len : d.audited.val.length = K := by rw [← nats_length, hd.audited, length_sort, hd.card]
  step as ⟨i, hi⟩
  simp only [secret.Secret.new, bind_tc_ok]
  unfold audit.Drawn.of_loop
  refine Scan.span_loop _ (fun p (v : alloc.vec.Vec F) => Tab R v.val (2816 * p) fun n => f (placeOf A n)) _ _ _ _ (by simp)
    (Tab.nil _) ?_ ?_
  · intro p it it' v _ hp e I
    have hp : p.val < K := by simpa [len] using hp
    simp only [audit.Drawn.of_loop.body, e, bind_tc_ok]
    step as ⟨c, ec⟩
    have ec : c.val = (A.sort (· ≤ ·)).getD p.val 0 := by
      rw [← hd.audited, ec, List.getD_eq_getElem _ _ (by simpa [len] using hp)]; simp [nats]
    have lt : c.val < T + K := by
      rw [ec, List.getD_eq_getElem _ _ (by simpa [hd.card] using hp)]
      exact mem_range.1 (hd.within ((mem_sort _).1 (List.getElem_mem _)))
    step with candidate_spec all c h (by omega) as ⟨s, hs⟩
    step with secret_extend _ hc v s (by rw [I.1, hs.1]; omega) as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [ew, Nat.mul_add_one]
    refine I.append (hs.congr fun g hg => ?_)
    rw [after, placeOf, show (2816 * p.val + g) / 2816 = p.val by omega, show (2816 * p.val + g) % 2816 = g by omega, ec]
  · intro it it' v e I
    simp only [audit.Drawn.of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [len] using I⟩
theorem on_rows_spec {F : Type} {I : field.Scalar F} {m : ℕ} [NeZero m] (L : Laws I m) (hm : m ≤ 2 ^ 44) (hd : DrawnOf d T K A rows)
    (values : Slice F) {f} (h : Tab (Is L) values.val (2816 * K) f) :
    d.on_rows I values ⦃ v => Tab (Is L) (show alloc.vec.Vec F from v).val 40 fun g => onRow K rows g f ⦄ := by
  unfold audit.Drawn.on_rows audit.ROWS
  have hK := hd.most
  have big := usize_big
  have len := h.1
  step as ⟨v, ev, lv⟩
  simp only [secret.Secret.new, bind_tc_ok]
  have first : audit.Drawn.on_rows_loop0 I ⟨0#usize, values.len⟩ values v ⦃ w =>
      Tab (fun (x : U64) (y : ℕ) => x.val = y) (show alloc.vec.Vec U64 from w).val (2816 * K) fun j => (f j).val ⦄ := by
    unfold audit.Drawn.on_rows_loop0
    refine Scan.span_loop _ (fun p (w : alloc.vec.Vec U64) => Tab (fun (x : U64) (y : ℕ) => x.val = y) w.val (2816 * K)
      fun j => if j < p then (f j).val else 0) _ _ _ _ (by simp) ?_ ?_ ?_
    · rw [ev]; simpa [len] using Tab.replicate (n := 2816 * K) (x := 0#u64) (R := fun (x : U64) (y : ℕ) => x.val = y)
        (f := fun _ => 0) fun _ _ => rfl
    · intro p it it' w _ hp e J
      have hp : p.val < 2816 * K := by simpa [len] using hp
      have := J.1
      simp only [audit.Drawn.on_rows_loop0.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with tab_slice values p h hp as ⟨x, hx⟩
      step with L.value x hx.1 as ⟨y, hy⟩
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      exact J.set (by rw [if_pos (by omega), hy, hx.2]) fun j _ c => if_congr (by omega) rfl rfl
    · intro it it' w e J
      simp only [audit.Drawn.on_rows_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, J.congr fun j hj => if_pos (by simpa [len] using hj)⟩
  step with first as ⟨w, hw⟩
  step as ⟨bytes, hb⟩
  have hb : bytes.val = 352 * K := by rw [hb]; simp [len]; omega
  have small : ∀ x ∈ (show alloc.vec.Vec U64 from w).val, x.val < 2 ^ 44 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [hw.2 j hj]; exact (ZMod.val_lt _).trans_le hm
  unfold audit.Drawn.on_rows_loop1
  refine Scan.span_loop _ (fun p (s : alloc.vec.Vec F) => Tab (Is L) s.val p fun g => onRow K rows g f) _ _ _ _ (by simp)
    (Tab.nil _) ?_ ?_
  · intro p it it' s _ hp e J
    have hp : p.val < 40 := by simpa using hp
    have := hd.length
    have m1 : bytes.val * (p.val + 1) ≤ bytes.val * 40 := Nat.mul_le_mul_left _ hp
    have m2 : bytes.val * (p.val + 1) = bytes.val * p.val + bytes.val := Nat.mul_add_one ..
    simp only [audit.Drawn.on_rows_loop1.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hi1] at hi2
    step as ⟨row, er, lr⟩
    have lr : row.val.length = 352 * K := by rw [← hb]; scalar_tac
    step with on_row_spec row (alloc.vec.Vec.deref w) (by rw [deref_val, hw.1, lr]; omega) (by omega) (by rwa [deref_val]) as ⟨x, hx⟩
    step with L.reduce x as ⟨y, gy, hy⟩
    step with secret_push _ s y (by rw [J.1]; omega) as ⟨z, ez⟩
    refine ⟨_, rfl, ez ▸ J.push ⟨gy, ?_⟩⟩
    rw [hy, hx, lr, show 8 * (352 * K) = 2816 * K by omega, onRow, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn := mem_range.1 hn
    have e1 : 2816 * K * p.val = 8 * i.val := by rw [hi, hb]; ring
    rw [picked, hd.rows _ hp n hn, deref_val, getElem!_pos (show alloc.vec.Vec U64 from w).val n (by rw [hw.1]; exact hn), hw.2,
      show row.val[n / 8]! = d.rows.val[(2816 * K * p.val + n) / 8]! by
        rw [getElem!_pos row.val _ (by omega), getElem!_pos d.rows.val _ (by omega)]
        simp only [er, List.slice, List.getElem_take, List.getElem_drop]
        congr 1; omega]
    split <;> simp
  · intro it it' s e J
    simp only [audit.Drawn.on_rows_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩
theorem lift_spec {c k} (hc : ClassIs c k) (x : Slice field.Fp) {n f} (h : Tab IsP x.val n f) :
    audit.lift c x ⦃ s => Tab IsP s.val n fun j => f j * liftAt k.row (j % 2816) ⦄ := by
  unfold audit.lift audit.lift_loop
  have len := h.1
  refine Scan.span_loop _ (fun p (s : Slice field.Fp) => Tab IsP s.val n fun j => if j < p then f j * liftAt k.row (j % 2816) else f j)
    _ _ _ _ (by simp) (h.congr fun _ _ => by simp) ?_ ?_
  · intro p it it' s _ hp e J
    have hp : p.val < n := by simpa [len] using hp
    have := J.1
    simp only [audit.lift_loop.body, e, bind_tc_ok, COORDINATES]
    step with tab_slice s p J hp as ⟨a, ha⟩
    step as ⟨i, hi⟩
    step with hc.2 i as ⟨w, hw⟩
    step as ⟨b, gb, hb⟩
    step with fp_mul_spec a b ha.1 gb as ⟨y, gy, hy⟩
    step as ⟨s', es⟩
    refine ⟨_, rfl, ?_⟩
    rw [es, Slice.set_val_eq]
    refine J.set ⟨gy, ?_⟩ fun j _ c => if_congr (by omega) rfl rfl
    have := ha.2
    rw [if_neg (by omega)] at this
    rw [if_pos (by omega), ← this, ← hi, ← hw, ← hb]
    exact hy
  · intro it it' s e J
    simp only [audit.lift_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun j hj => if_pos (by simpa [len] using hj)⟩
end
def Writes : Prop :=
  (∀ (s : Slice field.Fp) n f, n ≤ 2 ^ 20 → Tab IsP s.val n f →
    wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s ⦃ v => _root_.Rust.bytes v.val = MoulinMajority.pack [(false, n)] (ofP f) ⦄) ∧
  ∀ (s : Slice field.Fq) n f, n ≤ 2 ^ 20 → Tab IsQ s.val n f →
    wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s ⦃ v => _root_.Rust.bytes v.val = MoulinMajority.pack [(true, n)] (ofQ f) ⦄
def Seeds (l : link.Link) (C : ℕ) (seeds : ℕ → Bytes) : Prop :=
  ∀ c : Usize, c.val < C → l.seed c ⦃ s => _root_.Rust.bytes s.val = seeds c.val ∧ s.val.length = 64 ⦄
def toldOf (r : Row) (K : ℕ) (A : Finset ℕ) (rows : ℕ → ℕ → Bool) (x : Vals) : Vals :=
  cut (40, 40) fun g => onRow K rows g fun n => ((liftAt r (n % 2816) : Fp), (1 : Fq)) * x (placeOf A n)
omit X in
theorem toldOf_audit {G : Setup} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (r : Broadcast G) :
    toldOf t.row t.audits r.audited r.rows (P.nonceMask t i o) = (P.audit t i o r).toCoordinator := by
  funext g
  simp only [toldOf, Plan.audit, onRow, placeOf, liftAt, Nat.cast_ite]
omit X in
theorem pack_two (a : ℕ → Fp) (b : ℕ → Fq) (v : Vals) (ha : ∀ g < 40, a g = (v g).1) (hb : ∀ g < 40, b g = (v g).2) :
    MoulinMajority.pack [(false, 40)] (ofP a) ++ MoulinMajority.pack [(true, 40)] (ofQ b) = MoulinMajority.pack [(false, 40), (true, 40)] v := by
  simp only [MoulinMajority.pack, List.append_nil, ofP, ofQ, skip, span, Bool.false_eq_true, if_false, if_true, Nat.zero_add]
  rw [sum_congr (g := fun g => ZMod.val (v g).1 * 2 ^ (width false * g)) rfl fun g hg => by rw [ha g (mem_range.1 hg)],
    sum_congr (f := fun g => ZMod.val (b g) * 2 ^ (width true * g)) (g := fun g => ZMod.val (v g).2 * 2 ^ (width true * g)) rfl
      fun g hg => by rw [hb g (mem_range.1 hg)]]
omit X in
theorem entries_spec {d : audit.Drawn} {T K A rows} (hd : DrawnOf d T K A rows) (l : link.Link) {R no} (hr : Rounders l.quorum.val R no)
    {seeds} (hs : l.place.val < R → Seeds l (T + K) seeds) {c k} (hc : ClassIs c k) (hw : Writes) (p : dealt.Points) {n n'} {x : Vals}
    (hp : Tab IsP (show alloc.vec.Vec field.Fp from p.kept).val n fun j => (x j).1)
    (hq : Tab IsQ (show alloc.vec.Vec field.Fq from p.kept_q).val n' fun j => (x j).2) (hn : 2816 * (T + K) ≤ n) (hn' : 2816 * (T + K) ≤ n') :
    d.entries l c p ⦃ v => owned v.val = [if l.place.val < R then (A.sort (· ≤ ·)).flatMap seeds else [],
      MoulinMajority.pack [(false, 40), (true, 40)] (toldOf k.row K A rows x)] ⦄ := by
  unfold audit.Drawn.entries link.RUN_KEY
  have hK := hd.most
  have big := usize_big
  have len : d.audited.val.length = K := by rw [← nats_length, hd.audited, length_sort, hd.card]
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.new,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  step with of_spec field.Fp.Insts.Moulin_majority_fullFieldScalar (fun _ => rfl) hd _ hp.deref hn as ⟨a, ha⟩
  step with lift_spec hc a.slice ha as ⟨b, hb⟩
  step with on_rows_spec fpLaws (by decide) hd (alloc.vec.Vec.deref ⟨b⟩) (Tab.deref (v := ⟨b⟩) hb) as ⟨u, hu⟩
  step with hw.1 _ _ _ (by decide) hu.deref as ⟨first, e1⟩
  step with of_spec field.Fq.Insts.Moulin_majority_fullFieldScalar (fun _ => rfl) hd _ hq.deref hn' as ⟨a', ha'⟩
  step with on_rows_spec fqLaws (by decide) hd _ ha'.deref as ⟨u', hu'⟩
  step with hw.2 _ _ _ (by decide) hu'.deref as ⟨second, e2⟩
  step with rounds_spec hr l.place as ⟨r, er⟩
  have cnt : (if r = true then ok (d, d.audited.len) else ok (d, 0#usize) : Result (audit.Drawn × Usize)) ⦃ y =>
      y.1 = d ∧ y.2.val = if l.place.val < R then K else 0 ⦄ := by
    by_cases c : l.place.val < R <;> simp [er, c, len]
  step with cnt as ⟨d', count, ed, ec⟩
  subst ed
  have le : count.val ≤ K := by rw [ec]; split <;> omega
  step as ⟨i, hi⟩
  have loop : audit.Drawn.entries_loop ⟨0#usize, count⟩ d' l.line l.quorum l.place l.keys l.rid l.digest l.round l.run_keys l.seeds
      l.mode l.passed l.deals (alloc.vec.Vec.with_capacity U8 i) ⦃ v => _root_.Rust.bytes v.val = ((A.sort (· ≤ ·)).take count.val).flatMap seeds ⦄ := by
    unfold audit.Drawn.entries_loop
    refine Scan.span_loop _ (fun p (v : alloc.vec.Vec U8) => v.val.length = 64 * p ∧
      _root_.Rust.bytes v.val = ((A.sort (· ≤ ·)).take p).flatMap seeds) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · intro p it it' v _ hp e J
      have pl : l.place.val < R := by by_contra c; rw [if_neg c] at ec; omega
      have sl : p.val < (A.sort (· ≤ ·)).length := by rw [length_sort, hd.card]; omega
      simp only [audit.Drawn.entries_loop.body, e, bind_tc_ok]
      step as ⟨c, ec⟩
      have ec : c.val = (A.sort (· ≤ ·))[p.val] := by
        rw [ec]; simp only [← hd.audited, nats, List.getElem_map]
      have lt : c.val < T + K := ec ▸ mem_range.1 (hd.within ((mem_sort _).1 (List.getElem_mem _)))
      step with hs pl c lt as ⟨s, es, ls⟩
      step with extend_spec core.clone.CloneU8 (fun _ => rfl) v s (by rw [J.1, ls]; omega) as ⟨w, ew⟩
      refine ⟨_, rfl, by rw [ew, List.length_append, J.1, ls]; rfl, ?_⟩
      rw [ew, bytes_append, J.2, es, ec, List.take_add_one, List.getElem?_eq_getElem sl, List.flatMap_append,
        Option.toList_some, List.flatMap_singleton]
    · intro it it' v e J
      simp only [audit.Drawn.entries_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, J.2⟩
  step with loop as ⟨sd, es⟩
  have l1 : first.val.length = 220 := by rw [← bytes_length, e1]; simp [MoulinMajority.pack, Form.size, width]
  have l2 : second.val.length = 115 := by rw [← bytes_length, e2]; simp [MoulinMajority.pack, Form.size, width]
  step as ⟨i3, hi3⟩
  step with extend_spec core.clone.CloneU8 (fun _ => rfl) (alloc.vec.Vec.with_capacity U8 i3) first.deref
    (by simp [deref_val, l1, alloc.vec.Vec.with_capacity]; omega) as ⟨r1, er1⟩
  step with extend_spec core.clone.CloneU8 (fun _ => rfl) r1 second.deref
    (by simp [er1, deref_val, l1, l2, alloc.vec.Vec.with_capacity]; omega) as ⟨r2, er2⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity _ 2#usize) sd (by show 0 < _; omega) as ⟨x1, ex1⟩
  step with alloc.vec.Vec.push_spec x1 r2 (by rw [ex1]; show 1 < _; omega) as ⟨x2, ex2⟩
  rw [ex2, ex1]
  show [_root_.Rust.bytes sd.val, _root_.Rust.bytes r2.val] = _
  rw [es, ec, er2, er1, bytes_append, deref_val, deref_val, e2, show _root_.Rust.bytes (_ ++ first.val) = _root_.Rust.bytes first.val from rfl, e1]
  refine congrArg₂ (fun a b => [a, b]) ?_ (pack_two _ _ _ (fun g hg => ?_) fun g hg => ?_)
  · split
    · rw [List.take_of_length_le (by rw [length_sort, hd.card])]
    · rfl
  · simp only [toldOf, cut, if_pos hg, onRow, Prod.fst_sum, Prod.fst_mul, mul_comm]
  · simp only [toldOf, cut, if_pos hg, onRow, Prod.snd_sum, Prod.snd_mul, one_mul]
end Refine.MoulinMajorityFull.Audit
