import Refine.GlazeEngine.Proof.Slots
/-! # The parts from which the stages are built -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

variable [X : glaze_engine.Ext] {r : Request} {R : Prog.Run} {p p' : program.Program} {g : gates.Gates} {ls : List (Fresh × ℕ)} {h c : ℕ}
omit X in
theorem St.before {d e f ms p''} (st : St r R p ls h c) (q : Quiet R p p' d) (go : Go r R p' p'' ls ms h (c + d) e) (le : d + e ≤ f) :
    Go r R p p'' ls ms h c f := ((st.quiet q).trans (by rwa [List.append_nil])).weaken le
omit X in
theorem Go.quiet {d e f ms p''} (go : Go r R p p' ls ms h c d) (q : Quiet R p' p'' e) (le : d + e ≤ f) : Go r R p p'' ls ms h c f := by
  have := (go.trans (go.st.quiet q)).weaken le
  rwa [List.append_nil] at this
omit X in
theorem signNo_lt {s} (hs : s ∈ signs r.n) : signNo r s < r.n + 7 := by
  cases s <;> simp only [signNo, bit_mem_signs, index_mem_signs] at hs ⊢ <;> omega
omit X in
theorem read_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x} (h : x ∈ v.val[i.val]?) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i lt)
  rw [alloc.vec.Vec.index_slice_index, e]
/-- An input of a sum: its vector holds Y and is ready, and its factor is f. -/
def InputIs (R : Prog.Run) (p : program.Program) (n : ℕ) (x : program.Input) (y : (ℕ → Fp) × (ℕ → Val)) : Prop :=
  Has R p x.wires n y.2 ∧ Rdys p x.wires ∧ Scales R p x.factor 0 n y.1
theorem InputIs.mono {n x y} (a : InputIs R p n x y) (l : Later R p p') : InputIs R p' n x y :=
  ⟨a.1.mono l, a.2.1.mono a.1.valid l, a.2.2.mono l le_rfl⟩
/-- The sum of the listed inputs. -/
theorem sum_spec (st : St r R p ls h c) (F : Fits r) (hc : c + 2 ^ 17 < 2 ^ 31) {s : Slice program.Input} {l} (hl : List.Forall₂ (InputIs R p r.A) s.val l)
    (pos : 0 < l.length ∧ l.length ≤ 8) : p.lanes s ⦃ y => Quiet R p y.2 (2 ^ 17) ∧
      Has R y.2 y.1 r.A (fun k => (l.map fun z => z.1 k • z.2 k).sum) ∧ Rdys y.2 y.1 ⦄ := by
  have := few F
  have at' (j) (hj : j < l.length) : InputIs R p r.A s.val[j]! (l.getD j default) := by
    rw [getElem!_pos _ _ (hl.length_eq ▸ hj), List.getD_eq_getElem _ _ hj]; exact hl.get _ _
  refine spec_mono (lanes_spec st.good hl.length_eq pos.1 (F := fun j => (l.getD j default).1) (Y := fun j => (l.getD j default).2) (Nat.zero_le _)
    (fun j hj => ⟨(at' j hj).1, (at' j hj).2.2⟩) (st.room (by omega))) fun y ⟨q, a, _, _, rd⟩ =>
      ⟨q.weaken (by omega) le_rfl, a.congr fun k _ => ?_, rd (Nat.zero_le _) fun j hj => (at' j hj).2.1⟩
  rw [← List.sum_ofFn.trans (Fin.sum_univ_eq_sum_range (fun j => (l.getD j default).1 k • (l.getD j default).2 k) _)]
  exact congrArg _ (List.ext_getElem (by simp) fun i _ _ => by simp_all)

variable (C : Core r g) (st : St r R p ls h c)
include C st
section
variable (a : Roots r R p g (r.n + 7))
include a
theorem signed_at (hc : c + 2 ^ 17 < 2 ^ 31) {s} (hs : signOf s ∈ signs r.n) {x : U64} {t : Fp} (hx : Word x t) :
    g.signed p s x ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ InputIs R y.2 r.A y.1
      (fun k => t * (wires r R.vals k).inv (signOf s), fun k => val r ((wires r R.vals k).x (source (signOf s)))) ⦄ := by
  obtain ⟨-, z, hz, held⟩ := a.each _ hs (signNo_lt hs)
  unfold gates.Gates.signed
  refine spec_bind (sources_at C st hc hs) fun ⟨u, p1⟩ ⟨q, hu⟩ => spec_bind (number_spec C hs) fun i hi => ?_
  rw [read_at (hi ▸ hz), bind_tc_ok]
  have f := (st.after q).fresh C.placed.fits (x := source _) hs hu
  exact spec_bind (factor_stored R 0 hx (held.mono q.toLater)) fun _ hf => spec.ret ⟨q, f.1, f.2, hf⟩
theorem product_call (hc : c + 2 ^ 19 < 2 ^ 31) {s t} (hp : Paired r.n (source (signOf s)) (source (signOf t))) :
    g.product p s t ⦃ y => Quiet R p y.2 (2 ^ 19) ∧ Both r R y.2 y.1 (signOf s) (signOf t) ⦄ := by
  have F := C.placed.fits; have := few F; have big := usize_big
  obtain ⟨⟨x, hx, fx⟩, -⟩ := a.each _ hp.1 (signNo_lt hp.1)
  obtain ⟨⟨y, hy, fy⟩, -⟩ := a.each _ hp.2.1 (signNo_lt hp.2.1)
  unfold gates.Gates.product gates.Gates.product_loop
  refine spec_bind (sources_at C st (by omega) hp.1) fun ⟨u, p1⟩ ⟨q1, hu⟩ => ?_
  refine spec_bind (sources_at C (st.after q1) (by omega) hp.2.1) fun ⟨v, p2⟩ ⟨q2, hv⟩ => ?_
  have s2 := (st.after q1).after q2
  refine spec_bind (products_of_spec s2.good s2.layout (hu.mono q2.toLater) hv (joined F hp) (s2.room (by omega))) fun ⟨w, p3⟩ ⟨q3, hw, lt⟩ => ?_
  have s3 := s2.after q3
  refine spec_bind (number_spec C hp.1) fun i hi => ?_
  rw [read_at (hi ▸ hx), bind_tc_ok]
  refine spec_bind (number_spec C hp.2.1) fun j hj => ?_
  rw [read_at (hj ▸ hy), bind_tc_ok]
  let z k := (wires r R.vals k).inv (signOf s) * (wires r R.vals k).inv (signOf t)
  refine spec_bind (Pₘ := fun b : alloc.vec.Vec U64 => Fps b.val r.A z) ?_ fun b hb => ?_
  · have len : x.len.val = r.A := by simpa using fx.1
    refine index_loop _ (fun k (l : alloc.vec.Vec U64) => Fps l.val k z) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ (fun k it it' l hk e hl => ?_) fun it it' l e hl => ?_
    · rw [len] at hk
      simp only [gates.Gates.product_loop.body, e, bind_tc_ok]
      refine spec_bind (vec_read _ (fx.1 ▸ hk)) fun f hf => spec_bind (vec_read _ (fy.1 ▸ hk)) fun f' hf' => ?_
      refine spec_bind (fp_mul (hf ▸ fx.2 k hk) (hf' ▸ fy.2 k hk)) fun m hm => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hl.1]; omega)) fun l' hl' => spec.ret ⟨l', rfl, by simp [hl', hl.1], fun j hj => ?_⟩
      rw [hl']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [prefix_get (List.prefix_append ..) (hl.1 ▸ c)]; exact hl.2 j c
      · simpa [← hl.1] using hm
    · simp only [gates.Gates.product_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, len ▸ hl⟩
  refine spec_bind (store_spec s3.good (s := b.deref) (n := r.A) (x := z) (by simpa using hb) (s3.room (by omega))) fun ⟨k, p4⟩ ⟨q4, hk⟩ => spec.ret ?_
  have base := hw.base s3.good.toFormed fun k hk => (oneAt_eq q3.toLater ▸ lt k hk).le
  exact ⟨Quiet.then (Quiet.then (Quiet.then q1 q2 le_rfl) q3 le_rfl) q4 (by omega),
    (base.1.congr fun k hk => (val_xx F hk hp).symm).mono q4.toLater, base.2.mono hw.valid q4.toLater, hk⟩
theorem by_sign_at (hc : c + 2 ^ 20 < 2 ^ 31) {s} {j : Usize} {y} (next : ls ++ line r (twin (signOf s) j.val) <+: order r)
    (hy : Lanes r R p y (·.carried r.n r.far (twin (signOf s) j.val))) (rdy : Rdys p y) : g.by_sign p s j y ⦃ z =>
      Go r R p z.2 ls (line r (twin (signOf s) j.val)) h c (2 ^ 20) ∧ Lanes r R z.2 z.1 (·.times (signOf s) j.val) ⦄ := by
  have F := C.placed.fits; have := few F
  have used := (line_at (V := R.vals) F next F.1).2.2.1
  have pr : Paired r.n (source (signOf s)) (twin (signOf s) j.val) := by
    have : (twin (signOf s) j.val, 0) ∈ order r := next.subset (List.mem_append_right _ (List.mem_map.2 ⟨0, List.mem_range.2 F.1, rfl⟩))
    obtain ⟨t, ht, m⟩ := List.mem_flatMap.1 this
    exact Masks.paired (s := t) ⟨by have := List.mem_range.1 ht; unfold last at this; omega, (List.mem_product.1 m).1⟩
  obtain ⟨-, z, hz, held⟩ := a.each _ pr.1 (signNo_lt pr.1)
  unfold gates.Gates.by_sign
  refine spec_bind (sources_at C st (by omega) pr.1) fun ⟨u, p1⟩ ⟨q1, hu⟩ => ?_
  refine spec_bind (twins_at C (st.after q1) (by omega) used) fun ⟨v, p2⟩ ⟨q2, hv⟩ => ?_
  have q := Quiet.then q1 q2 le_rfl
  have s2 := st.after q
  refine spec_bind (number_spec C pr.1) fun i hi => ?_
  rw [read_at (hi ▸ hz), bind_tc_ok]
  refine spec_mono (times_sign_call s2.good s2.layout (hu.mono q2.toLater) (held.mono q.toLater) (hy.mono q.toLater) (rdy.mono hy.valid q.toLater)
    (s2.unused F next hv) (joined F pr) (s2.room (by omega))) fun ⟨w, p3⟩ ⟨q3, hw⟩ => ⟨?_, hw.congr fun k hk => ?_⟩
  · have e : ((List.range r.A).map fun k => val r ((wires r R.vals k).carried r.n r.far (twin (signOf s) j.val)) - cell (addr r k (twin (signOf s) j.val))) =
        (line r (twin (signOf s) j.val)).map (val r ∘ masked r R.vals) := by
      rw [line, List.map_map]
      exact List.map_congr_left fun k hk => by simp only [Function.comp, masked, map_sub, val_x F (List.mem_range.1 hk) used]
    exact st.before q (s2.step (e ▸ q3)) (by omega)
  · beta_reduce
    rw [Wires.times, map_smul, map_add, map_smul, val_x F hk (x := source _) pr.1, val_xx F hk pr, s2.count, ← (line_at (V := R.vals) F next hk).2.1]; rfl
theorem merge_at (hc : c + 2 ^ 21 < 2 ^ 31) {s} {j : Usize} {x y F} (next : ls ++ line r (twin (signOf s) j.val) <+: order r) (hx : Lanes r R p x F)
    (hy : Lanes r R p y (·.carried r.n r.far (twin (signOf s) j.val))) (rdy : Rdys p y) : g.merge p x s j y ⦃ z =>
      Go r R p z.2 ls (line r (twin (signOf s) j.val)) h c (2 ^ 21) ∧ Lanes r R z.2 z.1 fun w => F w + w.times (signOf s) j.val ⦄ := by
  have := few C.placed.fits
  unfold gates.Gates.merge
  refine spec_bind (by_sign_at C st a (by omega) next hy rdy) fun ⟨w, p1⟩ ⟨go, hw⟩ => ?_
  refine spec_mono (combine_spec go.st.good (hx.mono go.later) hw fp_one fp_one (go.st.room (by omega))) fun ⟨z, p2⟩ ⟨q, hz, _⟩ =>
    ⟨go.quiet q (by omega), hz.congr fun k _ => by simp only [one_smul, map_add]⟩
theorem chain_step_at (hc : c + 2 ^ 21 < 2 ^ 31) {d : ℕ} (ch : Chain r R p g d) (rdy : d + 3 ≤ r.n → Rdys p g.chain)
    (next : ls ++ (if d + 3 ≤ r.n then line r (twin (bit (r.n - 3 - d)) 0) else []) <+: order r) : g.chain_step p ⦃ y =>
      Go r R p y.2 ls (if d + 3 ≤ r.n then line r (twin (bit (r.n - 3 - d)) 0) else []) h c (2 ^ 21) ∧ Chain r R y.2 y.1 (d + 1) ∧
        y.1 = { g with next_bit := y.1.next_bit, chain := y.1.chain } ⦄ := by
  have F := C.placed.fits; have := few F; have A := C.placed.attempts; have n3 := F.2.1
  have nb := ch.next; have v := ch.value
  unfold gates.Gates.chain_step
  split_ifs at nb next ⊢ with c
  · obtain ⟨i, e, hi⟩ := Option.map_eq_some_iff.1 nb
    rw [min_eq_left (by omega)] at v
    simp only [e]
    refine spec_bind (ones_spec st.good.toFormed (by omega)) fun o ⟨ho, ro⟩ => ?_
    rw [A] at ho
    refine spec_bind (combine_spec st.good v ho fp_one fp_one (st.room (by omega))) fun ⟨y, p1⟩ ⟨q1, hy, ry⟩ => ?_
    have s1 := st.after q1
    have hy' : Lanes r R p1 y (·.carried r.n r.far (twin (bit i.val) 0)) := hy.congr fun k _ => by
      beta_reduce
      rw [Wires.carried, map_add, st.unit, one_smul, one_smul, add_comm, hi, show r.n - 3 - (r.n - 3 - d) = d by omega]
    refine spec_bind (by_sign_at C s1 (a.mono q1.toLater) (by omega) (s := .Chain i) (j := 0#usize) (by simpa [signOf, hi] using next) hy' (ry (rdy c) ro))
      fun ⟨w, p2⟩ ⟨go, hw⟩ => spec_bind half_spec fun f hf => spec_bind half_spec fun f' hf' => ?_
    refine spec_bind (combine_spec go.st.good (hy'.mono go.later) hw hf hf' (go.st.room (by omega))) fun ⟨z, p3⟩ ⟨q3, hz, _⟩ => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec.ret ⟨?_, ⟨?_, hz.congr fun k _ => ?_⟩, rfl⟩
    · exact hi ▸ st.before q1 (go.quiet q3 le_rfl) (by omega)
    · have := Usize.checked_sub_bv_spec i 1#usize
      dsimp only
      split at this <;> rename_i e' <;> rw [e'] <;> simp at this ⊢ <;> omega
    · beta_reduce
      rw [min_eq_left (by omega), Wires.chain, Wires.carried, hi, show r.n - 3 - (r.n - 3 - d) = d by omega, map_smul, map_add _ _ (Wires.times ..), smul_add,
        signOf, hi]
      rfl
  · obtain e := Option.map_eq_none_iff.1 nb
    simp only [e]
    refine spec.ret ⟨(st.quiet (Step.refl st.good)).weaken (by omega), ⟨by rw [e, if_neg (by omega)]; rfl, ?_⟩, rfl⟩
    rwa [min_eq_right (by omega)] at v ⊢
end

/-! ## The same under one bound on the size -/
variable (hc : c + 2 ^ 24 < 2 ^ 31)
include hc
theorem keys_spec (later : Bool) {l : Usize} (hl : l.val < 3) :
    g.keys p later l ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ At y.2 y.1 r.A (addr r · (key later l.val)) ⦄ := keys_at C st (by omega) later hl
theorem sources_spec {s} (hs : signOf s ∈ signs r.n) :
    g.sources p s ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ At y.2 y.1 r.A (addr r · (source (signOf s))) ⦄ := sources_at C st (by omega) hs
variable (a : Roots r R p g (r.n + 7))
include a
theorem merge_spec {s} {j : Usize} {x y F} (next : ls ++ line r (twin (signOf s) j.val) <+: order r) (hx : Lanes r R p x F)
    (hy : Lanes r R p y (·.carried r.n r.far (twin (signOf s) j.val))) (rdy : Rdys p y) : g.merge p x s j y ⦃ z =>
      Go r R p z.2 ls (line r (twin (signOf s) j.val)) h c (2 ^ 21) ∧ Lanes r R z.2 z.1 fun w => F w + w.times (signOf s) j.val ⦄ :=
  merge_at C st a (by omega) next hx hy rdy
theorem chain_step_spec {d : ℕ} (ch : Chain r R p g d) (rdy : d + 3 ≤ r.n → Rdys p g.chain)
    (next : ls ++ (if d + 3 ≤ r.n then line r (twin (bit (r.n - 3 - d)) 0) else []) <+: order r) : g.chain_step p ⦃ y =>
      Go r R p y.2 ls (if d + 3 ≤ r.n then line r (twin (bit (r.n - 3 - d)) 0) else []) h c (2 ^ 21) ∧ Chain r R y.2 y.1 (d + 1) ∧
        y.1 = { g with next_bit := y.1.next_bit, chain := y.1.chain } ⦄ := chain_step_at C st a (by omega) ch rdy next
theorem form_spec (T : Three r R p g) (rdy : Rdys p g.triple) {t : Usize} (ht : t.val < 128 ∧ t.val % 8 = 0) :
    g.form p t ⦃ y => Quiet R p y.2 (2 ^ 20) ∧ Lanes r R y.2 y.1 (·.form t.val) ∧ Rdys y.2 y.1 ⦄ := by
  have F := C.placed.fits; have := few F; have A := C.placed.attempts; have big := usize_big
  obtain ⟨⟨x, y, z, e, hx, hy, hz⟩, tr⟩ := T
  let W := wires r R.vals
  have at' {i : Usize} {n} (e : i.val = n) (lt : n < 128) : g.coefficients.index_usize i ⦃ f => Word f (coef n) ⦄ := by
    have len : i.val < g.coefficients.val.length := by rw [C.coefficients.1]; omega
    refine spec_mono (Array.index_usize_spec _ _ len) fun f hf => ?_
    subst e
    exact hf ▸ getElem!_pos g.coefficients.val i.val len ▸ C.coefficients.2 _ lt
  have read {u : Usize} (hu : u.val < 8) : g.coefficients.index_usize (t ||| u) ⦃ f => Word f (coef (t.val + u.val)) ⦄ := by
    obtain ⟨m, hm⟩ : ∃ m, t.val = 2 ^ 3 * m := ⟨t.val / 8, by omega⟩
    exact at' (by rw [UScalar.val_or, hm, Nat.two_pow_add_eq_or_of_lt hu]) (by omega)
  let one : (ℕ → Fp) × (ℕ → Val) := (fun _ => coef (t.val + 0), fun _ => val r 1)
  let sg (i : ℕ) : (ℕ → Fp) × (ℕ → Val) := (fun k => coef (t.val + 2 ^ i) * (W k).inv (index i), fun k => val r ((W k).x (source (index i))))
  let pr (m i j : ℕ) : (ℕ → Fp) × (ℕ → Val) := (fun k => coef (t.val + m) * ((W k).inv (index i) * (W k).inv (index j)),
    fun k => val r ((W k).xx (source (index i)) (source (index j))))
  unfold gates.Gates.form gates.Gates.form_loop0 gates.Gates.form_loop1
  refine spec_bind (ones_spec st.good.toFormed (by omega)) fun o ⟨ho, ro⟩ => ?_
  rw [A, st.unit] at ho
  refine spec_bind (at' (n := t.val + 0) rfl ht.1) fun f hf => spec_bind (factor_number R p 0 r.A hf) fun f1 h1 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => Quiet R p y.1 (2 ^ 17 * 3) ∧ List.Forall₂ (InputIs R y.1 r.A) y.2.val (one :: (List.range 3).map sg)) ?_ ?_
  · refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Input) => Quiet R p y.1 (2 ^ 17 * k) ∧
      List.Forall₂ (InputIs R y.1 r.A) y.2.val (one :: (List.range k).map sg)) _ _ _ _ (by simp)
      ⟨Step.refl st.good, .cons ⟨ho, ro, h1⟩ .nil⟩ (fun i it it' ⟨p1, l⟩ hi e ⟨q, hl⟩ => ?_) fun it it' ⟨p1, l⟩ e h => ?_
    · have hi : i.val < 3 := by simpa using hi
      simp only [gates.Gates.form_loop0.body, e, Std.lift, bind_tc_ok]
      refine spec_bind (Pₘ := fun u : Usize => u.val = 2 ^ i.val) (by
        step as ⟨u, hu⟩
        · have := System.Platform.numBits_eq; omega
        · rw [hu, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by interval_cases i.val <;> scalar_tac)]) fun u hu => ?_
      refine spec_bind (read (u := u) (by rw [hu]; interval_cases i.val <;> decide)) fun f hf => ?_
      refine spec_bind (signed_at C (st.after q) (a.mono q.toLater) (by omega) (s := .Index i) (by simp [signOf]; omega) (hu ▸ hf)) fun ⟨w, p2⟩ ⟨q2, hw⟩ => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := hl.length_eq; simp at this; omega)) fun l' hl' => spec.ret ⟨_, rfl, Quiet.then q q2 (by omega), ?_⟩
      rw [hl', List.range_succ, List.map_append, ← List.cons_append]
      exact List.rel_append (hl.imp fun _ _ b => b.mono q2.toLater) (.cons hw .nil)
    · simp only [gates.Gates.form_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, h⟩
  rintro ⟨p1, l⟩ ⟨q, hl⟩
  let ps := [pr 3 0 1, pr 5 0 2, pr 6 1 2]
  refine spec_bind (Pₘ := fun y => List.Forall₂ (InputIs R p1 r.A) y.val ((one :: (List.range 3).map sg) ++ ps)) ?_ fun l1 h2 => ?_
  · refine index_loop _ (fun k (y : alloc.vec.Vec program.Input) => List.Forall₂ (InputIs R p1 r.A) y.val ((one :: (List.range 3).map sg) ++ ps.take k))
      _ _ _ _ (by simp) (by simpa using hl) (fun i it it' l hi e' hl => ?_) fun it it' l e h => ?_
    · have hi : i.val < 3 := by simpa using hi
      obtain ⟨w, m, s, s', hw, b, hm, m8, ep⟩ : ∃ w, ∃ m : Usize, ∃ s s', w ∈ g.pairs.val[i.val]? ∧ Both r R p w (index s) (index s') ∧
          (Array.make 3#usize [3#usize, 5#usize, 6#usize]).index_usize i = ok m ∧ m.val < 8 ∧ ps.take (i.val + 1) = ps.take i.val ++ [pr m.val s s'] := by
        obtain rfl | rfl | rfl : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
        exacts [⟨x, 3#usize, 0, 1, by simp [e], hx, rfl, by simp, rfl⟩, ⟨y, 5#usize, 0, 2, by simp [e], hy, rfl, by simp, rfl⟩,
          ⟨z, 6#usize, 1, 2, by simp [e], hz, rfl, by simp, rfl⟩]
      have b := b.mono q.toLater
      simp only [gates.Gates.form_loop1.body, e', Std.lift, bind_tc_ok]
      refine spec_bind (Pₘ := (· = w)) (by rw [read_at hw]; exact spec.ret rfl) ?_
      rintro _ rfl
      refine spec_bind (Pₘ := (· = m)) (hm ▸ spec.ret rfl) ?_
      rintro _ rfl
      refine spec_bind (read m8) fun f hf => spec_bind (factor_stored R 0 hf b.2.2) fun f1 h1 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := hl.length_eq; simp at this; omega)) fun l' hl' => spec.ret ⟨_, rfl, ?_⟩
      rw [hl', ep, ← List.append_assoc]
      exact List.rel_append hl (.cons ⟨b.1, b.2.1, h1⟩ .nil)
    · simp only [gates.Gates.form_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, h⟩
  refine spec_bind (read (u := 7#usize) (by simp)) fun f hf => spec_bind (factor_number R p1 0 r.A hf) fun f3 h3 => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := h2.length_eq; simp [ps] at this; omega)) fun l2 e2 => ?_
  have all : List.Forall₂ (InputIs R p1 r.A) l2.deref.val ((one :: (List.range 3).map sg) ++ ps ++
      [(fun _ => coef (t.val + 7), fun k => val r ((W k).times (index 2) 0))]) := by
    rw [show l2.deref.val = _ from (by simp : l2.deref.val = l2.val).trans e2]
    exact List.rel_append h2 (.cons ⟨tr.mono q.toLater, rdy.mono tr.valid q.toLater, h3⟩ .nil)
  refine spec_mono (sum_spec (st.after q) F (by omega) all (by simp [ps])) fun ⟨u, p2⟩ ⟨q2, hu, ru⟩ =>
    ⟨Quiet.then q q2 (by omega), hu.congr fun k _ => ?_, ru⟩
  simp only [Wires.form, Fin.sum_univ_eight, Wires.sign, Wires.both, map_add, map_smul, smul_smul, ps, one, sg, pr, W, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reducePow]
  abel
end Refine.GlazeEngine.Prog
