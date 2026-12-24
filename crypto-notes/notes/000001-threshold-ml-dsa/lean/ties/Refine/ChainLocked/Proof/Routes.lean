import Refine.ChainLocked.Proof.Routes.Gate
import Refine.ChainLocked.Proof.Pieces.Longest
import Refine.ChainLocked.Proof.Forms.Votes
import Refine.Freshet.Proof.Card
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Maps prepare
open Refine.RangeKeys (Wide)
open Refine.Freshet (max_eq Short)
open Refine.Freshet.Prepare (Group)
/-! # The routes of pieces, cards and calls to retire -/
namespace Routes
variable {g : Group}


theorem vec_same (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) :=
  Eq.trans (b := core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref)
    (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]) (by rw [slice_eq]; simp)
theorem wide_cast (hw : Wide) (x : U64) : (UScalar.cast .Usize x).val = x.val := by
  have w := max_eq hw
  have : x.val ≤ Usize.max := by rw [w]; scalar_tac
  scalar_tac
theorem coordinator_spec (e : U64) (a n : Usize) (h1 : 1 ≤ n.val) (hn : n.val < 2 ^ 32) (ha : a.val < 2 ^ 32) (hw : Wide) :
    rules.coordinator e a n ⦃ r => r.val = coordinator e.val a.val n.val ⦄ := by
  unfold rules.coordinator coordinator
  have := usize_cast_u64 n
  unfold Wide at hw
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have := wide_cast hw i
  have : i.val < n.val := by rw [hi]; exact Nat.mod_lt _ (by omega) |>.trans_le (by omega)
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  simp_all
theorem due_spec (hw : Wide) (x : rules.Plan) (h : PlanGood g x) (now patience : U64) :
    x.due now patience ⦃ r => r.val = (planOf g x).due now.val patience.val ⦄ := by
  unfold rules.Plan.due Plan.due
  step with Reads.sat_sub now x.began as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  simp only [lift, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step as ⟨r, hr⟩
  have : r.val = min (UScalar.cast .Usize k).val x.group.val.setting.f.val := by rw [hr]; simp
  rw [this, wide_cast hw, hk, hi, hj, h.1.setting.f]; simp [planOf]
theorem headOf_inj {a b : wire.Head} : headOf a = headOf b ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [headOf, Head.mk.injEq, wire.Head.mk.injEq, bytes_inj, UScalar.eq_equiv, Std.Array.eq_iff]
theorem planned_spec (plan : Option rules.Plan) (h : wire.Head) : rules.planned plan h ⦃ r => (∀ x ∈ r, x ∈ plan) ∧
    r.map (planOf g) = (plan.map (planOf g)).filter fun x => x.term = (headOf h).term ∧ x.epoch = (headOf h).epoch ⦄ := by
  unfold rules.planned
  cases plan with
  | none => simp
  | some x =>
    simp only [branch_some, bind_tc_ok, array_eq]
    split_ifs <;> simp_all [planOf, headOf, Option.filter, UScalar.eq_equiv, Std.Array.eq_iff]
theorem running_spec (gate : Option rules.Gate) (h : wire.Head) : rules.running gate h ⦃ r => (∀ x ∈ r, x ∈ gate) ∧
    r.map gateOf = (gate.map gateOf).filter fun x => x.head = { headOf h with kind := 0, about := 0 } ⦄ := by
  unfold rules.running
  cases gate with
  | none => simp
  | some x =>
    simp only [branch_some, bind_tc_ok]
    step with head_eq_spec x.head { h with kind := 0#u8, about := 0#u8 } as ⟨b, hb⟩
    have e : (gateOf x).head = { headOf h with kind := 0, about := 0 } ↔ b = true :=
      (headOf_inj (b := { h with kind := 0#u8, about := 0#u8 })).trans hb.symm
    split <;> simp_all [Option.filter]
theorem invited_spec (hw : Wide) (plan : Option rules.Plan) (hp : ∀ x ∈ plan, PlanGood g x) (a : Usize) (no : Bool) (now patience) :
    rules.invited plan a no now patience ⦃ r => routeOf r = (plan.map (planOf g)).elim .early fun x =>
      if a.val < x.tried ∨ no = true then .drop else if a.val ≤ x.due now.val patience.val then .begin else .early ⦄ := by
  unfold rules.invited
  cases plan with
  | none => simp [routeOf]
  | some x =>
    have := due_spec hw x (hp x rfl) now patience
    simp only [Option.map_some, Option.elim_some, show (planOf g x).tried = x.tried.val from rfl, nums]
    split
    · simp [*, routeOf]
    · split
      · simp [*, routeOf]
      · step with this as ⟨d, hd⟩
        rw [← hd]
        split <;> simp_all [routeOf]
theorem wanted_spec (x : rules.Plan) (hx : PlanGood g x) (gate : Option rules.Gate) (hg : ∀ y ∈ gate, GateGood y) (i : Usize) (h : wire.Head)
    (hi : i.val < 2 ^ 32) : rules.wanted x gate i h ⦃ b => b = true ↔ if h.kind.val = 34 then h.about.val = 0 ∧ i.val ∉ (planOf g x).carded
      else ∃ y ∈ gate.map gateOf, y.Wants i.val (headOf h) ⦄ := by
  obtain ⟨-, -, -, -, -, -, k7, -⟩ := kinds
  have := hx.2.2
  unfold rules.wanted
  simp only [nums, k7]
  split
  · split
    · step as ⟨b, hb⟩
      simp_all [planOf, has, nats]
    · simp_all
  · cases gate with
    | none => simp
    | some y => simpa using wants_spec y (hg y rfl) i h hi
/-- The end of route, where a piece must fit its kind and be wanted. -/
theorem taken_spec (hw : Wide) (plan : Option rules.Plan) (hp : ∀ x ∈ plan, PlanGood g x) (gate : Option rules.Gate)
    (hg : ∀ y ∈ gate, GateGood y) (i : Usize) (h : wire.Head) (total : Usize) (hi : i.val < 2 ^ 32) :
    (match plan with
      | none => ok rules.Route.Drop
      | some x => do
        let grp ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x.group
        let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x.shape
        let n ← wire.longest grp s h.kind
        if total <= n then do
          let b ← rules.wanted x gate i h
          if b then ok rules.Route.Take else ok rules.Route.Drop
        else ok rules.Route.Drop : Result rules.Route) ⦃ r => routeOf r =
      if ∃ x ∈ plan.map (planOf g), total.val ≤ longest x.group x.shape (headOf h).kind ∧
        if (headOf h).kind = 34 then (headOf h).about = 0 ∧ i.val ∉ x.carded else ∃ y ∈ gate.map gateOf, y.Wants i.val (headOf h)
      then .take else .drop ⦄ := by
  cases plan with
  | none => simp [routeOf]
  | some x =>
    have hx := hp x rfl
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Option.map_some, Option.mem_def, Option.some.injEq,
      exists_eq_left']
    step with longest_spec hw h.kind hx.1 hx.2.1 as ⟨n, hn⟩
    have e : longest (planOf g x).group (planOf g x).shape (headOf h).kind = n.val := hn.symm
    rw [e]
    split
    · step with wanted_spec x hx gate hg i h hi as ⟨b, hb⟩
      have hb' : b = true ↔ if (headOf h).kind = 34 then (headOf h).about = 0 ∧ i.val ∉ (planOf g x).carded
        else ∃ y, gate.map gateOf = some y ∧ y.Wants i.val (headOf h) := hb
      split
      · rw [if_pos ⟨by scalar_tac, hb'.1 ‹_›⟩]; simp [routeOf]
      · rw [if_neg fun c => ‹¬ b = true› (hb'.2 c.2)]; simp [routeOf]
    · rw [if_neg fun c => by have := c.1; scalar_tac]; simp [routeOf]
theorem route_spec (hw : Wide) (plan : Option rules.Plan) (gate : Option rules.Gate) (sender : Option Usize) (peers : Usize)
    (h : wire.Head) (total : Usize) (carded : Bool) (now patience : U64) (hp : ∀ x ∈ plan, PlanGood g x) (hg : ∀ x ∈ gate, GateGood x)
    (hs : ∀ i ∈ sender, i.val < peers.val) (hn : peers.val < 2 ^ 32) :
    rules.route plan gate (sender, peers) h total carded (now, patience) ⦃ r => routeOf r = route (plan.map (planOf g))
      (gate.map gateOf) (sender.map (·.val)) peers.val (headOf h) total.val carded now.val patience.val ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, k8, k9⟩ := kinds
  have k0 := Refine.Freshet.sig_len
  have hk : (headOf h).kind = h.kind.val := rfl
  unfold rules.route route
  simp only [uncurry_apply_pair]
  cases sender with
  | none =>
    simp only [Option.map_none, nums, k8, k9, k0, hk]
    by_cases c1 : h.kind.val = 0 <;> by_cases c2 : h.kind.val = 35 <;> by_cases c3 : total.val ≤ 3309 <;> simp [c1, c2, c3, routeOf]
  | some i =>
    have hi := hs i rfl
    obtain ⟨p, ep, p1, p2⟩ := spec_imp_exists (planned_spec (g := g) plan h)
    obtain ⟨q, eq, q1, q2⟩ := spec_imp_exists (running_spec gate h)
    have hp' : ∀ x ∈ p, PlanGood g x := fun x hx => hp x (p1 x hx)
    have rest := taken_spec hw p hp' q (fun x hx => hg x (q1 x hx)) i h total (by omega)
    simp only [Option.map_some, ep, eq, bind_tc_ok, ← p2, ← q2, UScalar.eq_equiv, k8, k9, k0, hk] at rest ⊢
    by_cases c1 : h.kind.val = 35
    · by_cases c2 : total.val = 3309
      · simp [c1, c2, routeOf]
      · cases p <;> simpa [c1, c2] using rest
    · by_cases c2 : h.kind.val = 0
      · cases q with
        | some y => cases p <;> simpa [c2] using rest
        | none =>
          by_cases c3 : total.val = 0
          · simp only [c2, c3, lift, bind_tc_ok]
            have ha : (core.convert.num.FromUsizeU8.from h.attempt).val = h.attempt.val := by simp
            obtain ⟨k, ek, hk⟩ := spec_imp_exists (coordinator_spec h.epoch (core.convert.num.FromUsizeU8.from h.attempt) peers
              (by omega) hn (by scalar_tac) hw)
            have := invited_spec hw p hp' (core.convert.num.FromUsizeU8.from h.attempt) (if i.val = k.val then carded else true) now patience
            rw [ha] at hk this
            have hk' : coordinator (headOf h).epoch h.attempt.val peers.val = k.val := hk.symm
            by_cases c : i.val = k.val <;> simpa [ek, hk', c, show (headOf h).attempt = h.attempt.val from rfl] using this
          · cases p <;> simpa [c2, c3] using rest
      · cases p <;> simpa [c1, c2] using rest

theorem signature_eq (x : Slice U8) : judge.signature x = ok (if x.val.length = 3309 then some x else none) := by
  simp [judge.signature, bytes.bytes.Bytes.copy_from_slice, chain_scheme.keys.Signature.new, bytes.bytes.Bytes.len,
    core.bool.Bool.then_some, UScalar.eq_equiv, sig_val]
theorem take_spec {S κ} {i : ext.Keys κ} {k K d sign} (x : rules.Calls) (m : Usize) (σ : Slice U8) (law : KeysAre i k S K d sign)
    (hr : Rises x.calls.items) (hm : m.val < 2 ^ 32) : rules.Calls.take i x k m σ ⦃ r y => y.tab = x.tab ∧ Rises y.calls.items ∧
      (r, funOf bytesOf y.calls) = call S K d (bytes x.tab.val) (funOf bytesOf x.calls) m.val (bytesOf σ) ⦄ := by
  unfold rules.Calls.take Spec.call
  step as ⟨b, hb⟩
  have e : (funOf bytesOf x.calls m.val).isSome = b := by simp [funOf, hb]
  rw [e]
  split
  · simp [hr]
  · step with Refine.Freshet.retirement_spec x.tab as ⟨v, hv⟩
    have hl : v.val.length = 65 := by rw [← bytes_length, hv]; simp
    step with law.verify m v.deref σ hm (by simp [Short, hl]) as ⟨c, hc⟩
    rw [show bytesOf v.deref = 14 :: bytes x.tab.val by simp [bytesOf, hv]] at hc
    rw [← hc, signature_eq, bytes_length]
    split
    · split
      · simp only [bind_tc_ok]
        step as ⟨_, z, _, hz⟩
        exact ⟨hz ▸ hr.put _ _, by rw [if_pos ⟨‹_›, ‹_›⟩, Reads.funOf_put _ _ _ _ _ hz]⟩
      · simp [*]
    · simp [*]
theorem card_spec (hw : Wide) {S κ} {i : ext.Checks κ} {k K d} (x : rules.Plan) (hx : PlanGood g x) (m : Usize) (card : Slice U8)
    (law : ChecksAre i k S K d) (hc : Small card.val) : rules.Plan.card i x k m card ⦃ b z =>
      (b = true ↔ m.val ∉ (planOf g x).carded ∧ (planOf g x).Takes S K d (bytesOf card)) ∧
        planOf g z = { planOf g x with carded := insert m.val (planOf g x).carded } ∧ PlanGood g z ⦄ := by
  have := hx.2.2
  unfold rules.Plan.card
  step as ⟨b, s, hb, hs⟩
  have new : b = true ↔ m.val ∉ (planOf g x).carded := by simp [hb, planOf, has, nats]
  have next : planOf g { x with carded := s } = { planOf g x with carded := insert m.val (planOf g x).carded } ∧
      PlanGood g { x with carded := s } := by
    refine ⟨?_, hx.1, hx.2.1, hs ▸ hx.2.2.add _⟩
    simp only [planOf, Plan.mk.injEq, true_and, and_true, hs]
    ext j; simp [nats, mem_add, eq_comm]
  split
  · simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with Refine.Freshet.card_read_spec hw hx.1.setting card (lt_trans hc (by norm_num)) as ⟨r, hr⟩
    simp only [← new, ‹b = true›, true_and, Plan.Takes, show (planOf g x).group = g from rfl]
    cases r with
    | Err _ => exact (spec_ok _).2 ⟨by simp [show _ = _ from hr, Except.toOption], next⟩
    | Ok p =>
      obtain ⟨c, a⟩ := p
      obtain ⟨e, good, ha⟩ := hr
      obtain ⟨l1, l2⟩ := good.short hx.1.setting.ok
      have l3 : x.shape.val.note.val.length ≤ 255 := by simpa [Refine.Freshet.Prepare.shapeOf] using hx.2.1.2.2.1
      dsimp only at e ha l1 l2
      simp only [uncurry_apply_pair, vec_clone, bind_tc_ok, freshet.prepare.shape.Shape.terms, e, Except.toOption, Option.mem_def,
        Option.some.injEq, exists_eq_left']
      step with Refine.Freshet.terms_encode_spec hw as ⟨v1, h1, _⟩
      · simp only [Short]; omega
      · simp only [Short]; omega
      step with Refine.Freshet.terms_encode_spec hw as ⟨v2, h2, _⟩
      · simp only [Short]; omega
      · simp only [Short]; omega
      rw [vec_same, bind_tc_ok]
      obtain ⟨asked, e3, h3⟩ : ∃ c, decide (v1.val = v2.val) = c ∧ (c = true ↔ v1.val = v2.val) := ⟨_, rfl, by simp⟩
      rw [e3]
      step with Refine.Freshet.vouch_body_spec hw as ⟨body, h4, h5⟩
      have same : asked = true ↔ ((planOf g x).shape.terms (Refine.Freshet.cardedOf c).terms.keys).bytes =
          (Refine.Freshet.cardedOf c).terms.bytes := by
        rw [h3, ← bytes_inj, h1, h2]; rfl
      split
      · refine spec_bind (Refine.RangeKeys.sfrom card a ha) fun rest ⟨h6, _⟩ => ?_
        step with law.count body.deref x.group.val.setting.t rest (by simp only [Short, deref_val]; omega) as ⟨y, hy⟩
        refine ⟨?_, next⟩
        rw [hy, ← same, hx.1.setting.t, ← hx.1.members]
        simp [*, bytesOf, bytes_drop, Refine.Freshet.cardedOf]
      · exact (spec_ok _).2 ⟨by simp [← same, *], next⟩
  · exact (spec_ok _).2 ⟨by simp [← new, ‹¬ b = true›], next⟩
end Routes
open Routes

theorem routes (S O R) : Routes S O R := fun U => ⟨fun e a n h1 h2 h3 => coordinator_spec e a n h1 h2 h3 U.wide, new_spec,
  fun x hx => ⟨fun i h hi => see_spec x hx i h hi, ask_spec x hx⟩, fun _ _ _ _ _ _ x m σ => take_spec x m σ, fun g =>
  ⟨route_spec U.wide, fun x hx => ⟨due_spec U.wide x hx, fun tab => ⟨by
    unfold rules.Plan.keeps
    cases e : x.recorded <;> simp [Plan.Keeps, planOf, e, array_eq, Std.Array.eq_iff], (spec_ok _).2 ⟨by simp [planOf], hx⟩⟩,
    fun _ _ _ _ _ m card => card_spec U.wide x hx m card⟩⟩⟩

theorem tries : Tries := by
  intro plan gate sender peers h total carded now patience
  unfold route
  cases sender with
  | none => constructor <;> (dsimp only; split <;> simp)
  | some i =>
    dsimp only
    split
    · simp
    split
    · rename_i c2
      cases e : plan.filter fun x => x.term = h.term ∧ x.epoch = h.epoch with
      | none => simp
      | some x =>
        obtain ⟨hx, hm⟩ := Option.filter_eq_some_iff.1 e
        simp only [decide_eq_true_eq] at hm
        simp only [Option.elim_some]
        split_ifs with d1 d2
        · simp
        · push Not at d1
          refine ⟨fun _ => ⟨c2.1, c2.2.2, by simpa using d1.2.2, by rw [d1.2.1], x, hx, hm.2, hm.1, d1.1, d2, d2.trans (min_le_right ..)⟩, by simp⟩
        · simp
    have take {c : Prop} [Decidable c] : (if c then Route.take else .drop) ≠ .begin ∧ ((if c then Route.take else .drop) = .take → c) := by
      split <;> simp [*]
    refine ⟨fun e => absurd e take.1, fun e => ?_⟩
    obtain ⟨x, hx, hl, -⟩ := take.2 e
    obtain ⟨hx, hm⟩ := Option.filter_eq_some_iff.1 hx
    simp only [decide_eq_true_eq] at hm
    exact ⟨x, hx, hm.2, hm.1, hl⟩

end Refine.ChainLocked
