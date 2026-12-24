import Refine.LargeEngine.Proof.Relay.Places.Hand
import Refine.LargeEngine.Proof.Relay.Places.Roots
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof Calls
namespace Places

/-- The form and the square of a lift. -/
def formStep (held : List (List Vector)) (formed : Bool) (w : Words) (zero : Option Words) (a n : ℕ) (x : Lifting) : Except Abort Lifting :=
  if ¬ formed then pure x else if zero = none then (fun y => { x with e := y.1, texts := y.2 }) <$> addTerms .Bit 1 a n (x.e, x.texts)
  else (fun y => { x with bits := y.1, texts := y.2, e := x.e.addAt a (wordsIn held w 1 n) }) <$> addPoints .Bit 1 a n (x.bits, x.texts)
def squareStep (held : List (List Vector)) (ρ : Ring) (m : ℕ) (zero : Option Words) (a n : ℕ) (x : Lifting) : Except Abort Lifting :=
  match zero with
  | none => (fun y => { x with θ := y.1, texts := y.2 }) <$> addTerms ρ m a n (x.θ, x.texts)
  | some w => (fun y => { x with squares := y.1, texts := y.2, θ := x.θ.addAt a (wordsIn held w 0 n) }) <$>
      addPoints ρ m a n (x.squares, x.texts)
theorem lift_eq (held : List (List Vector)) (x : Lifting) (st : Step) {m ρ formed w zero iota} (e : st.kind = .Lift m ρ formed w zero iota) :
    Desk.lift held x st = formStep held formed w zero x.sizes.length st.count.val x >>= fun y =>
      squareStep held st.ring m.val zero x.sizes.length st.count.val y >>= fun y =>
        pure { y with sizes := y.sizes ++ List.replicate st.count.val m.val } := by
  unfold Desk.lift formStep squareStep
  rw [e]
  cases formed <;> cases zero <;> simp

variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
/-- What the lifts have sent. -/
structure Lifted (d : Desk) (ρ : Ring) (lanes : ℕ) (texts : Slice Text) (s : relay.Sent Self (UScalar ty)) (x : Lifting) : Prop where
  bits : Holds .Bit s.bits x.bits
  squares : Holds ρ s.squares x.squares
  e : Holds .Bit s.e x.e
  θ : Holds ρ s.theta x.θ
  sizes : nats s.sizes.val = x.sizes
  texts : List.Forall₂ Reads texts.val x.texts ∧ x.texts.length = d.plan.terms.n.val
  points : x.bits.planes = (if d.plan.values then 0 else 8 * d.plan.terms.n.val) ∧ x.squares.planes = x.bits.planes
  values : x.e.planes = d.plan.terms.slots.val * 4 ∧ x.θ.planes = d.plan.terms.slots.val * 4
  counts : x.bits.count = lanes ∧ x.squares.count = lanes ∧ x.e.count = lanes ∧ x.θ.count = lanes
variable {r : relay.Relay} {d : Desk} {t₀ replies : List Text} {z : Table} {calls lanes k : ℕ} (h : Scene r d t₀ replies z calls lanes k)
include h
theorem take_form_spec (formed : Bool) (w : Words) (zero : Option Words) (a count : Usize) {texts s x n} (hx : Lifted d ρ n texts s x)
    (room : a.val + count.val ≤ n) (hw : formed = true → zero ≠ none → Lies d.plan w (.Lift ρ) count.val) :
    relay.Relay.take_form H r (formed, w, zero.isSome) (a, count) texts s ⦃ o texts' s' =>
      match formStep z.held formed w zero a.val count.val x with
      | .ok y => o = .Ok () ∧ Lifted d ρ n texts' s' y ∧ y.sizes = x.sizes
      | .error e => o = .Err e ⦄ := by
  have W := words64 H.BaseInst
  have sz := Supply.sizes h.plan.terms
  obtain ⟨t1, t2⟩ := hx.texts
  obtain ⟨c1, c2, c3, c4⟩ := hx.counts
  unfold relay.Relay.take_form formStep
  cases formed with
  | false => simpa [pure, Except.pure] using hx
  | true =>
    cases zero with
    | none =>
      simp only [Build.unc, Option.isSome_none, if_true, if_false, Bool.false_eq_true, not_true]
      step with values_spec base.Bit.Insts.Large_engineBaseBaseU64 texts _ s.e _ a count 1#usize t1 hx.e (by omega) rfl (by omega)
        as ⟨o, texts', p, k1⟩
      cases m : addTerms .Bit 1 a.val count.val (x.e, x.texts) with
      | error e => rw [m] at k1; exact k1
      | ok y =>
        rw [m] at k1
        obtain ⟨p1, p2, p3⟩ := addTerms_shape m
        exact ⟨k1.1, ⟨hx.bits, hx.squares, k1.2.1, hx.θ, hx.sizes, ⟨k1.2.2, p3.trans t2⟩, hx.points, ⟨p1.trans hx.values.1, hx.values.2⟩,
          c1, c2, p2.trans c3, c4⟩, rfl⟩
    | some zero =>
      obtain ⟨l1, l2, l3⟩ := hw rfl nofun
      have sized := held_sized h.held l1 (i := 1) (ρ := .Bit) (κ := .Zero false) (by rw [l2]; rfl) nofun
      simp only [Build.unc, Option.isSome_some, if_true, if_false, not_true, reduceCtorEq]
      step with points_spec base.Bit.Insts.Large_engineBaseBaseU64 texts _ s.bits _ a count 1#usize t1 hx.bits
        (by rw [hx.points.1, t2]; simp only [coords]; split <;> omega) rfl (by omega) as ⟨o, texts', p, k1⟩
      cases m : addPoints .Bit 1 a.val count.val (x.bits, x.texts) with
      | error e => rw [m] at k1; subst k1; simp [branch_err, residual, Functor.map, Except.map]
      | ok y =>
        rw [m] at k1
        obtain ⟨rfl, k2, k3⟩ := k1
        obtain ⟨p1, p2, p3⟩ := addPoints_shape m
        simp only [branch_ok, bind_tc_ok]
        step with part_spec onBit r z.held w 1#usize count _ _ h.table.held sized l3 as ⟨u, hu⟩
        step with Calls.Planes.add_at_spec base.Bit.Insts.Large_engineBaseBaseU64 s.e _ hx.e u _ hu a
          (by rw [hx.values.1]; exact (words_planes sized).ge) (by rw [words_count]; omega) as ⟨v, hv⟩
        exact ⟨⟨k2, hx.squares, hv, hx.θ, hx.sizes, ⟨k3, p3.trans t2⟩, ⟨p1.trans hx.points.1, hx.points.2.trans p1.symm⟩, hx.values,
          p2.trans c1, c2, c3, c4⟩, rfl⟩
theorem take_square_spec (hρ : ρ = .Small ∨ ρ = .Wide) (m : Usize) (zero : Option Words) (a count : Usize) {texts s x n}
    (hx : Lifted d ρ n texts s x) (room : a.val + count.val ≤ n) (hm : 1 ≤ m.val ∧ m.val ≤ bitsOf ρ) (hc : 1 ≤ count.val)
    (hw : ∀ w ∈ zero, Spare d.plan w (.Zero ρ false) count.val) :
    relay.Relay.take_square H r (m, zero) (a, count) texts s ⦃ o texts' s' =>
      match squareStep z.held ρ m.val zero a.val count.val x with
      | .ok y => o = .Ok () ∧ Lifted d ρ n texts' s' y ∧ y.sizes = x.sizes
      | .error e => o = .Err e ⦄ := by
  have sz := Supply.sizes h.plan.terms
  obtain ⟨t1, t2⟩ := hx.texts
  obtain ⟨c1, c2, c3, c4⟩ := hx.counts
  have wd : Width ρ m.val := by rcases hρ with rfl | rfl <;> simp only [Width, bitsOf] at hm ⊢ <;> omega
  have w8 : coords ρ = 8 ∧ LargeEngine.lanes ρ = 4 := by rcases hρ with rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold relay.Relay.take_square squareStep
  cases zero with
  | none =>
    step with values_spec H.BaseInst texts _ s.theta _ a count m t1 hx.θ (by omega) wd (by omega) as ⟨o, texts', p, k1⟩
    cases e : addTerms ρ m.val a.val count.val (x.θ, x.texts) with
    | error e' => rw [e] at k1; exact k1
    | ok y =>
      rw [e] at k1
      obtain ⟨p1, p2, p3⟩ := addTerms_shape e
      exact ⟨k1.1, ⟨hx.bits, hx.squares, hx.e, k1.2.1, hx.sizes, ⟨k1.2.2, p3.trans t2⟩, hx.points, ⟨hx.values.1, p1.trans hx.values.2⟩,
        c1, c2, c3, p2.trans c4⟩, rfl⟩
  | some w =>
    have sp := hw w rfl
    have sized := spare_sized h.held sp hc (ρ := ρ) (κ := .Zero false) rfl
    step with points_spec H.BaseInst texts _ s.squares _ a count m t1 hx.squares
      (by rw [hx.points.2, hx.points.1, t2, w8.1]; split <;> omega) wd (by omega) as ⟨o, texts', p, k1⟩
    cases e : addPoints ρ m.val a.val count.val (x.squares, x.texts) with
    | error e' => rw [e] at k1; subst k1; simp [branch_err, residual, Functor.map, Except.map]
    | ok y =>
      rw [e] at k1
      obtain ⟨rfl, k2, k3⟩ := k1
      obtain ⟨p1, p2, p3⟩ := addPoints_shape e
      simp only [branch_ok, bind_tc_ok]
      step with part_spec H r z.held w 0#usize count _ _ h.table.held sized sp.1.2.2 as ⟨u, hu⟩
      step with Calls.Planes.add_at_spec H.BaseInst s.theta _ hx.θ u _ hu a
        (by rw [hx.values.2, ← w8.2]; exact (words_planes sized).ge) (by rw [words_count]; omega) as ⟨v, hv⟩
      exact ⟨⟨hx.bits, k2, hx.e, hv, hx.sizes, ⟨k3, p3.trans t2⟩, ⟨hx.points.1, p1.trans hx.points.2⟩, hx.values,
        c1, p2.trans c2, c3, c4⟩, rfl⟩
theorem take_lift_spec {i : ℕ} (hi : i < d.plan.steps.val.length) (hρ : (stepAt d.plan i).ring = ρ) (hk : kindNumber (stepAt d.plan i) = 1)
    {texts s x n} (hx : Lifted d ρ n texts s x) (hn : n < 2 ^ 44) (room : x.sizes.length + (stepAt d.plan i).count.val ≤ n) :
    relay.Relay.take_lift H r (stepAt d.plan i) texts s ⦃ o texts' s' => match Desk.lift z.held x (stepAt d.plan i) with
      | .ok y => o = .Ok () ∧ Lifted d ρ n texts' s' y ∧
          ∃ m, 1 ≤ m ∧ m ≤ bitsOf ρ ∧ y.sizes = x.sizes ++ List.replicate (stepAt d.plan i).count.val m
      | .error e => o = .Err e ⦄ := by
  have wd := Calls.wide (W := words64 H.BaseInst)
  have ok := h.plan.steps i hi
  unfold StepOk at ok
  generalize stepAt d.plan i = st at *
  unfold relay.Relay.take_lift
  cases e : st.kind with
  | Gate => simp [kindNumber, e] at hk
  | Values => simp [kindNumber, e] at hk
  | Lift m rho formed w zero iota =>
    simp only [e, hρ] at ok
    obtain ⟨-, -, o1, -, o2, o3, o4, -, -, -, o5, o6, o7, -⟩ := ok
    have len : s.sizes.len.val = x.sizes.length := by simp [← hx.sizes, nats]
    rw [lift_eq _ _ _ e, hρ, ← len]
    step with take_form_spec H h formed w zero s.sizes.len st.count hx (by omega) (fun a b => by
      rwa [if_pos ⟨a, fun c => b (o6.2 c)⟩] at o5) as ⟨o, t1, s1, k1⟩
    generalize formStep _ _ _ _ _ _ _ = F at k1 ⊢
    rcases F with e | y
    · subst k1; simp [branch_err, residual, Bind.bind, Except.bind]
    obtain ⟨rfl, k2, k3⟩ := k1
    simp only [branch_ok, bind_tc_ok]
    step with take_square_spec H h o2 m zero s.sizes.len st.count k2 (by omega) ⟨o3, o4⟩ o1 o7 as ⟨o, t2, s2, k1⟩
    rw [show ∀ f : Lifting → Except Abort Lifting, Except.ok y >>= f = f y from fun _ => rfl]
    generalize squareStep _ _ _ _ _ _ _ = F at k1 ⊢
    rcases F with e | y'
    · subst k1; simp [branch_err, residual, Bind.bind, Except.bind]
    obtain ⟨rfl, k4, k5⟩ := k1
    simp only [branch_ok, bind_tc_ok]
    step as ⟨j, hj⟩
    step with alloc.vec.Vec.resize_spec core.clone.CloneUsize s2.sizes j m (by simp) as ⟨v, hv⟩
    have l2 : s2.sizes.val.length = s.sizes.len.val := by rw [len, ← k3, ← k5, ← k4.sizes]; simp [nats]
    refine ⟨{ k4 with sizes := ?_ }, m.val, o3, o4, by rw [← k3, ← k5]⟩
    rw [hv, List.resize, if_pos (by omega), List.take_of_length_le (by omega), ← k4.sizes, show j.val - s2.sizes.val.length = st.count.val by omega]
    simp [nats]
theorem take_lifts_spec (c : places.Class) (hc : ClassOk d.plan d.round (classOf c)) (hρ : c.ring = ρ) (hk : c.kind.val = 1) {texts s x}
    (hx : Lifted d ρ c.lanes.val texts s x) (h0 : x.sizes = []) :
    relay.Relay.take_lifts H r c texts s ⦃ o texts' s' => match ((nats c.steps.val).map (stepAt d.plan)).foldlM (Desk.lift z.held) x with
      | .ok y => o = .Ok () ∧ Lifted d ρ c.lanes.val texts' s' y ∧ y.sizes.length = c.lanes.val ∧ ∀ m ∈ y.sizes, 1 ≤ m ∧ m ≤ bitsOf ρ
      | .error e => o = .Err e ⦄ := by
  have ms : 2 * c.lanes.val ≤ _ := hc.mass
  have := h.plan.mass
  unfold relay.Relay.take_lifts relay.Relay.take_lifts_loop
  refine exit_loop _ (fun i (s : Slice Text × relay.Sent Self (UScalar ty)) =>
    ∃ y, (((nats c.steps.val).map (stepAt d.plan)).take i).foldlM (Desk.lift z.held) x = .ok y ∧ Lifted d ρ c.lanes.val s.1 s.2 y ∧
      y.sizes.length = (((nats c.steps.val).take i).map fun j => (stepAt d.plan j).count.val).sum ∧ ∀ m ∈ y.sizes, 1 ≤ m ∧ m ≤ bitsOf ρ) _ _ _
    ⟨x, rfl, hx, by simp [h0], by simp [h0]⟩ (fun i it it' ⟨t, s⟩ hi nx ⟨y, f1, f2, f3, f4⟩ => ?_) fun it it' ⟨t, s⟩ nx ⟨y, f1, f2, f3, f4⟩ => ?_
  · have hi : i.val < c.steps.val.length := by simpa using hi
    have hi' : i.val < (nats c.steps.val).length := by simpa [nats] using hi
    have e : (nats c.steps.val)[i.val] = c.steps.val[i.val].val := by simp [nats]
    have part : _ + _ ≤ c.lanes.val := hc.part (i := i.val) hi'
    obtain ⟨q1, -, q2, q3⟩ := hc.steps _ (List.getElem_mem hi')
    dsimp only [classOf] at part q1 q2 q3 f2
    rw [e] at part q1 q2 q3
    have e' : ((nats c.steps.val).map (stepAt d.plan))[i.val]'(by simpa using hi') = stepAt d.plan c.steps.val[i.val].val := by
      rw [List.getElem_map, e]
    simp only [relay.Relay.take_lifts_loop.body, nx, bind_tc_ok, Build.unc, Build.idx _ _ hi, h.table.names.1, Build.idx _ _ q1,
      ← Build.stepAt_lt q1]
    step with take_lift_spec H h q1 (q2.trans hρ) (q3.trans hk) f2 (by omega) (by omega) as ⟨o, t', s', k1⟩
    cases m : Desk.lift z.held y (stepAt d.plan c.steps.val[i.val].val) with
    | error e =>
      rw [m] at k1; subst k1
      simp only [branch_err, residual, bind_tc_ok, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      rw [foldlM_error (by simpa using hi') f1 (e' ▸ m)]
    | ok y' =>
      rw [m] at k1
      obtain ⟨rfl, k2, b, k3, k4, k5⟩ := k1
      simp only [branch_ok, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, y', by rw [foldlM_next (by simpa using hi') f1, e', m], k2, ?_, fun a ha => ?_⟩
      · rw [k5, List.length_append, f3, List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, e]; simp
      · rcases List.mem_append.1 (k5 ▸ ha) with u | u
        exacts [f4 a u, List.eq_of_mem_replicate u ▸ ⟨k3, k4⟩]
  · simp only [relay.Relay.take_lifts_loop.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at f1 f3
    refine ⟨_, rfl, ?_⟩
    rw [f1]; exact ⟨rfl, f2, f3.trans hc.lanes.symm, f4⟩
/-- The start of the lifts of a class, and the values that they give. -/
def noLift (d : Desk) (z : Table) (c : Class) : Lifting :=
  let (points, values) := (Grid.zero (if d.plan.values then 0 else 8 * d.plan.terms.n.val) c.lanes,
    Grid.zero (d.plan.terms.slots.val * LargeEngine.lanes c.ring) c.lanes)
  ⟨points, points, values, values, [], z.texts⟩
def rooted (d : Desk) (ρ : Ring) (x : Lifting) : Grid :=
  if d.plan.values then rootsOf x.θ x.e x.sizes else rootsOf ((d.values ρ).apply x.squares x.θ) ((d.values .Bit).apply x.bits x.e) x.sizes
omit h in
theorem lifts_eq (d : Desk) (z : Table) (c : Class) (k : ℕ) : d.lifts z c k =
    (fun x => d.handed { z with texts := x.texts } c.ring (.Aimed .Lanes) (2 * c.lanes) (d.round + k) none (some (rooted d c.ring x))) <$>
      (c.steps.map (stepAt d.plan)).foldlM (Desk.lift z.held) (noLift d z c) := by
  rw [← bind_pure_comp]
  unfold Desk.lifts rooted noLift
  cases d.plan.values <;> rfl
omit h in
theorem lifts_spec {texts : Slice Text} (h : Scene r d texts.val replies z calls lanes k) (c : places.Class)
    (hc : ClassOk d.plan d.round (classOf c)) (hρ : c.ring = ρ) (hk : c.kind.val = 1) :
    relay.Relay.lifts H r c texts ⦃ o texts' =>
      match ((nats c.steps.val).map (stepAt d.plan)).foldlM (Desk.lift z.held) (noLift d z (classOf c)) with
      | .ok y => ∃ p, o = .Ok p ∧ Holds ρ p (rooted d ρ y) ∧ List.Forall₂ Reads texts'.val y.texts ∧ y.texts.length = d.plan.terms.n.val ∧
          (rooted d ρ y).planes = d.plan.terms.slots.val * LargeEngine.lanes ρ ∧ (rooted d ρ y).count = 2 * c.lanes.val
      | .error e => o = .Err e ⦄ := by
  have W := words64 H.BaseInst
  have wd := Calls.wide
  have ms : 2 * c.lanes.val ≤ _ := hc.mass
  have := h.plan.mass
  have sz := Supply.sizes h.plan.terms
  have two : ρ = .Small ∨ ρ = .Wide := by
    obtain ⟨q1, -, q2, q3⟩ := hc.steps _ hc.head
    have ok := (h.plan.steps _ q1).2.2.2.2
    have q3 := q3.trans hk
    cases e : (stepAt d.plan ((classOf c).steps.headD 0)).kind <;> simp only [kindNumber, e] at q3 ok <;> first | omega | skip
    exact (q2.trans hρ) ▸ ok.1
  have w8 : coords ρ = 8 ∧ LargeEngine.lanes ρ = 4 ∧ ρ ≠ .Huge := by rcases two with rfl | rfl <;> exact ⟨rfl, rfl, nofun⟩
  unfold relay.Relay.lifts
  rw [h.table.names.1]
  step as ⟨σ, hσ⟩
  step with Terms.values_spec _ σ h.plan.terms as ⟨v, hv⟩
  step as ⟨n, hn⟩
  have one : (UScalar.cast_fromBool .Usize (decide ¬d.plan.values = true)).val = if d.plan.values then 0 else 1 := by
    cases d.plan.values <;> simp
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast_fromBool .Usize (decide ¬d.plan.values = true) = b at one
  have : n.val * b.val = if d.plan.values then 0 else 8 * d.plan.terms.n.val := by rw [one, hn]; split <;> simp
  have : n.val * b.val < 2 ^ 16 := by rw [this]; split <;> omega
  step as ⟨cols, hcols⟩
  rw [hσ] at hv
  step with Calls.Planes.new_spec base.Bit.Insts.Large_engineBaseBaseU64 cols c.lanes (by omega) (by omega) as ⟨x1, h1⟩
  step with Calls.Planes.new_spec H.BaseInst cols c.lanes (by omega) (by omega) as ⟨x2, h2⟩
  step with Calls.Planes.new_spec base.Bit.Insts.Large_engineBaseBaseU64 v c.lanes (by rw [hv, w8.2.1]; omega) (by omega) as ⟨x3, h3⟩
  step with Calls.Planes.new_spec H.BaseInst v c.lanes (by rw [hv, w8.2.1]; omega) (by omega) as ⟨x4, h4⟩
  rw [hcols, ‹n.val * b.val = _›] at h1 h2
  rw [hv, ← hρ] at h3
  rw [hv] at h4
  have start : Lifted d ρ c.lanes.val texts ⟨x1, x2, x3, x4, alloc.vec.Vec.with_capacity Usize c.lanes⟩ (noLift d z (classOf c)) :=
    ⟨h1, h2, h3, by rw [← hρ] at h4 ⊢; exact h4, by simp [noLift, nats, alloc.vec.Vec.with_capacity], h.table.texts, ⟨rfl, rfl⟩,
      by simp [noLift, classOf, hρ, w8.2.1], rfl, rfl, rfl, rfl⟩
  step with take_lifts_spec H h c hc hρ hk start rfl as ⟨o, t', s, k1⟩
  generalize List.foldlM (m := Except Abort) _ _ _ = F at k1 ⊢
  rcases F with e | y
  · subst k1; simp [branch_err, residual]
  obtain ⟨rfl, k2, k3, k4⟩ := k1
  obtain ⟨c1, c2, c3, c4⟩ := k2.counts
  obtain ⟨v1, v2⟩ := k2.values
  have sizes : nats s.sizes.deref.val = y.sizes := by simpa using k2.sizes
  have l : s.sizes.deref.val.length = c.lanes.val := by rw [← k3, ← sizes]; simp [nats]
  have ranged : ∀ m ∈ s.sizes.deref.val, 1 ≤ m.val ∧ m.val ≤ bitsOf ρ := fun m hm => k4 _ (sizes ▸ List.mem_map_of_mem hm)
  simp only [branch_ok, bind_tc_ok, rooted]
  by_cases b : d.plan.values = true
  · simp only [b, if_true, bind_tc_ok]
    step with roots_spec H.BaseInst two s.theta s.e s.sizes.deref _ _ k2.θ k2.e (v1.trans v2.symm) (c3.trans c4.symm) (by omega)
      (l.trans c4.symm) ranged as ⟨p, hp⟩
    exact ⟨p, rfl, sizes ▸ hp, k2.texts.1, k2.texts.2, w8.2.1 ▸ v2, congrArg _ c4⟩
  · have p1 := k2.points
    simp only [b, if_false, Bool.false_eq_true, bind_assoc_eq] at p1 ⊢
    step with reader_spec h.table.readers (ρ := .Bit) nofun (IScalar.hcast .Usize 0#isize) (Numbers.number_cast .Bit) as ⟨m, hm⟩
    step with Matrix.apply_spec base.Bit.Insts.Large_engineBaseBaseU64 m _ hm s.bits s.e _ _ k2.bits k2.e
      (by rw [values_cols h.plan.terms, p1.1, Nat.mul_comm]; rfl) v1 (c3.trans c1.symm) as ⟨e, he⟩
    step as ⟨σ', hσ'⟩
    rw [hσ']
    step with reader_spec h.table.readers w8.2.2 _ (Numbers.number_cast ρ) as ⟨m', hm'⟩
    step with Matrix.apply_spec H.BaseInst m' _ hm' s.squares s.theta _ _ k2.squares k2.θ
      (by rw [values_cols h.plan.terms, p1.2, p1.1, Nat.mul_comm, w8.1]) (by rw [values_rows, w8.2.1, v2]) (c4.trans c2.symm) as ⟨θ, hθ⟩
    step with roots_spec H.BaseInst two θ e s.sizes.deref _ _ hθ he (v1.trans v2.symm) (c3.trans c4.symm) (show y.θ.count < _ by omega)
      (l.trans c4.symm) ranged as ⟨p, hp⟩
    exact ⟨p, rfl, sizes ▸ hp, k2.texts.1, k2.texts.2, w8.2.1 ▸ v2, congrArg _ c4⟩

end Places
end Refine.LargeEngine
