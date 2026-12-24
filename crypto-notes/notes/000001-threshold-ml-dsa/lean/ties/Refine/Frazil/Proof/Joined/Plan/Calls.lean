import Refine.Frazil.Proof.Joined.Plan.Base
/-! # The calls of the scripts return, at these costs and with these results -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
variable {c : Program} {n : ℕ}

/-- The calls that the scripts make. -/
structure Made (c : Program) : Prop where
  turnTo : ∀ s, May c (.turnTo s) → Program.turn_to c s = ok (Build.turnTo s c)
  output : ∀ w, May c (.output w) → Program.output c w = ok (Build.output w c)
  source : ∀ y r k, May c (.source y r k) → Program.source c y r k = ok (Build.source y r k c)
  given : ∀ r k t U, May c (.given r k t U) → Program.given c r k t U = ok (Build.given r k t U c)
  keep : ∀ f U t, May c (.keep f U t) → Program.keep c f U t = ok (Build.keep f U t c)
  opens : ∀ f U t, May c (.open f U t) → Program.open c f U t = ok (Build.open f U t c)
  sumOf : ∀ (l : Slice _) b, May c (.sumOf l.val b) → Program.sum_of c l b = ok (Build.sumOf l.val b c)
  checkRing : ∀ b, May c (.checkRing b) → Program.check_ring c b = ok (Build.checkRing b c)
  low : ∀ a, May c (.low a) → Program.low c a = ok (Build.low a c)
  keepUnder : ∀ f U t w, May c (.keepUnder f U t w) → Program.keep_under c f U t w = ok (Build.keepUnder f U t w c)
  concat : ∀ l : Slice _, May c (.concat l.val) → Program.concat c l = ok (Build.concat l.val c)
  times : ∀ a p, May c (.and a p) → Program.and c a p = ok (Build.and a p c)
  count : ∀ w : Wire, w.val < c.plan.nodes.val.length → Program.count c w = ok (Build.wire c w).count
  ready : ∀ p : Public, p.val < c.plan.publics.val.length → Program.ready_public c p = ok (shown c.plan p.val).ready
theorem made (E : Engine) (W : Words64) (c : Program) : Made c := by
  obtain ⟨a1, a2, a3, -, a5, -, -, -, -, a10, -, a12, -, a14, a15, -, -, -, -, -, -, -, -, a24, -, -, ⟨b1, -, -, -, b5, b6⟩, a28, a29⟩ := (E.calls W).2 c
  exact ⟨a1, a2, a3, a5, a14, a15, a24, b1, b5, b6, a12, a10, fun w h => (a28 w h).2, a29⟩
theorem of_eq {α : Type} {x : Result α} {a : α} {Q : α → Prop} (e : x = ok a) (h : Q a) : x ⦃ Q ⦄ := by rw [e]; exact .ret h
/-- A live wire. -/
def Live (c : Program) (w : Wire) (ring : Ring) (count r : ℕ) : Prop := Has c w.val ∧ Wired c.plan w ring count r
theorem Goes.live {c' w ring k r} (g : Goes c c') (h : Live c w ring k r) : Live c' w ring k r := ⟨g.1.has _ h.1, g.grows.wired h.2⟩
theorem Go.live {c' l w ring k r} (g : Go l c c') (h : Live c w ring k r) : Live c' w ring k r := g.goes.live h
theorem live_of {c' : Program} {w : Wire} {x : Node} {k r} (h : Has c' w.val ∧ node c'.plan w.val = x) (hk : x.count.val = k)
    (hr : x.ready.val = r) : Live c' w x.ring k r ∧ IsOp c'.plan w x.op :=
  ⟨⟨h.1, ⟨h.1.1, by rw [h.2], by rw [h.2, hk]⟩, by rw [h.2, hr]⟩, h.1.1, by rw [h.2]⟩
theorem St.ready_le (h : St c n) {w : ℕ} (hw : w < c.plan.nodes.val.length) : (node c.plan w).ready.val * 512 ≤ n := h.rounds.1 _ (bang_mem hw)
theorem St.readyOf_le (h : St c n) {f : Form} (hf : ∀ w ∈ reads f, Has c w) : readyOf c f * 512 ≤ n := by
  have : readyOf c f ≤ n / 512 := most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have := h.ready_le (hf w hw).1; omega
  omega
theorem vec_length {α : Type} (l : List α) : (vec l).val.length ≤ l.length := by unfold Build.vec; split <;> simp

/-- The regions after a draw. -/
theorem drawn_on (h : St c n) (hn : n + 4 < 2 ^ 31) (u y ring count sealed) (p : Prop) : let a := Build.drawn u y ring count sealed (Build.need c p)
    a.1 = word c.plan.nodes.val.length ∧ ∃ r i sl, Adds c a.2 [⟨ring, count, 0#usize, Build.knows c y, false, sl, sealed, .Drawn r i⟩] [] [] ∧
      r.val < a.2.plan.regions.val.length ∧ (region a.2.plan r.val).stream = u := by
  have := h.lengths
  intro a
  let G : Region := ⟨u, y, Build.unitOf ring, Build.slotOf c ring, 0#u32, (0#usize, 0#usize), none, false, 0#usize, 0#usize⟩
  let all := c.plan.regions.val
  let r := (((List.range all.length).filter fun i => { all[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD all.length
  have hr : r < all.length ∧ all[r]!.stream = u ∨ r = all.length := by
    cases e : ((List.range all.length).filter fun i => { all[i]! with len := 0#usize, start := 0#usize } = G).getLast? with
    | none => exact .inr (by simp only [r, e]; rfl)
    | some i =>
      have m := List.mem_filter.1 (List.mem_of_getLast? e)
      have q := of_decide_eq_true m.2
      exact .inl (by simp only [r, e, Option.getD_some]; exact ⟨List.mem_range.1 m.1, congrArg (·.stream) q⟩)
  have ev : a.2.plan.regions = vec ((all ++ if r < all.length then [] else [G]).set r
    { all.getD r G with len := word ((all.getD r G).len.val + Build.room ring count.val) }) := rfl
  have len : ((all ++ if r < all.length then [] else [G]).set r
    { all.getD r G with len := word ((all.getD r G).len.val + Build.room ring count.val) }).length ≤ all.length + 1 := by
    simp only [List.length_set, List.length_append]; split <;> simp
  have lt : r < (all ++ if r < all.length then [] else [G]).length := by
    rcases hr with hr | hr <;> simp [hr]
  have al : all.length ≤ n := this.2.2.2
  refine ⟨rfl, word r, (all.getD r G).len, Build.slotOf c ring, ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [ev]; exact (vec_length _).trans len
  · rw [ev, vec_val (by omega), wval (by omega)]; simpa using lt
  · rw [region, ev, vec_val (by omega), wval (by omega), getElem!_pos _ _ (by simpa using lt), List.getElem_set_self]
    rcases hr with hr | hr
    · simpa [hr.1] using hr.2
    · simp [hr, G]
theorem drawn_adds (h : St c n) (hn : n + 4 < 2 ^ 31) (u ring count sealed) (p : Prop) : let a := Build.drawn u .All ring count sealed (Build.need c p)
    a.1 = word c.plan.nodes.val.length ∧ ∃ r i sl, Adds c a.2 [⟨ring, count, 0#usize, 0#u32, false, sl, sealed, .Drawn r i⟩] [] [] ∧
      r.val < a.2.plan.regions.val.length ∧ (region a.2.plan r.val).stream = u := drawn_on h hn u .All ring count sealed p

variable (E : Engine) (W : Words64) (h : St c n)
include E W h
theorem turn_go {s : ℕ} (hs : s < c.plan.terms.slots.val) (hn : n + 1 < 2 ^ 31) :
    Script.turnTo s c ⦃ _a c' => St c' (n + 1) ∧ Go [] c c' ⦄ := by
  have ok : (Call.turnTo (word s)).Ok c := by show (word s).val < _; rw [show (word s).val = s from by
    show (BitVec.ofNat _ s).toNat = s; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hs.trans c.plan.terms.slots.bv.isLt)]; exact hs
  have := h.next E (K := 1) ok le_rfl hn (ns := []) (us := []) (ss := []) ⟨by simp; rfl, by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
    (by simp) (by simp) (by simp)
  unfold Script.turnTo
  exact of_eq (a := ((), Build.turnTo (word s) c))
    (by rw [show Script.word s = word s from rfl, (made E W c).turnTo _ (h.may ok le_rfl hn)]; exact map_pure _ _)
    ⟨this.1, this.2, fun _ o w a b => ⟨(o w a b).1, .inl (o w a b).2⟩⟩
theorem turn_ok {s : ℕ} (hs : s < c.plan.terms.slots.val) (hn : n + 1 < 2 ^ 31) :
    Script.turnTo s c ⦃ _a c' => St c' (n + 1) ∧ Goes c c' ⦄ :=
  spec_mono (turn_go E W h hs hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.goes⟩
theorem checkRing_ok {b : ℕ} (hb : 1 ≤ b ∧ b ≤ 41) (hn : n + 1 < 2 ^ 31) :
    Program.check_ring c (word b) ⦃ c' => St c' (n + 1) ∧ Extends c c' ∧ c'.wide = some (word b) ⦄ := by
  have ok : (Call.checkRing (word b)).Ok c := by show 1 ≤ (word b).val ∧ (word b).val ≤ 41; rwa [wval (by omega)]
  obtain ⟨k, a, d⟩ := h.built
  have := h.lengths
  exact of_eq ((made E W c).checkRing _ (h.may ok le_rfl hn)) ⟨⟨⟨n + 1, le_rfl, .call _ d ok (by simp [Call.cost]; omega) hn⟩,
    (h.mono (Nat.le_succ n)).lengths, (h.mono (Nat.le_succ n)).rounds, h.masks, h.bare⟩, E.grows _ _ (h.may ok le_rfl hn), rfl⟩
theorem checkRing_plan {b : ℕ} (hb : 1 ≤ b ∧ b ≤ 41) (hn : n + 1 < 2 ^ 31) : Program.check_ring c (word b) ⦃ c' => c'.plan = c.plan ⦄ := by
  have ok : (Call.checkRing (word b)).Ok c := by show 1 ≤ (word b).val ∧ (word b).val ≤ 41; rwa [wval (by omega)]
  exact of_eq ((made E W c).checkRing _ (h.may ok le_rfl hn)) rfl
theorem output_go {w : Wire} (hw : Has c w.val) (hn : n + 1 < 2 ^ 31) :
    Script.output w c ⦃ _a c' => St c' (n + 1) ∧ Go [] c c' ∧ Marked c'.plan w ⦄ := by
  have ok : (Call.output w).Ok c := hw
  obtain ⟨k, a, d⟩ := h.built
  have l := h.lengths
  have e : (Build.output w c).plan.nodes.val = c.plan.nodes.val.set w.val { Build.wire c w with output := true } := vec_val (by simp; omega)
  have u := h.mono (Nat.le_succ n)
  unfold Script.output
  refine of_eq (a := ((), Build.output w c)) (by rw [(made E W c).output _ (h.may ok le_rfl hn)]; exact map_pure _ _)
    ⟨⟨⟨n + 1, le_rfl, .call _ d ok (by simp [Call.cost]; omega) hn⟩, ⟨by rw [e]; simp; omega, u.lengths.2⟩, ⟨fun x hx => ?_, u.rounds.2⟩,
      fun s hs y hy => by rw [e]; simpa using h.masks s hs y hy, h.bare⟩, ⟨⟨E.grows _ _ (h.may ok le_rfl hn), rfl, rfl, rfl⟩, fun S o u a b => ?_⟩, by rw [e]; simpa using hw.1, ?_⟩
  · rw [e] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [u.rounds.1 x hx, u.ready_le hw.1]
  · have a' : u < c.plan.nodes.val.length := by rw [e] at a; simpa using a
    have q := ((E.grows _ _ (h.may ok le_rfl hn)).nodes.2 u a').1
    change node (Build.output w c).plan u = _ at q
    change (node (Build.output w c).plan u).op = _ at b
    change (node (Build.output w c).plan u).known.val = _ ∧ _
    rw [q] at b ⊢
    exact ⟨(o u a' b).1, .inl (o u a' b).2⟩
  · simp [node, e, hw.1]
theorem output_ok {w : Wire} (hw : Has c w.val) (hn : n + 1 < 2 ^ 31) :
    Script.output w c ⦃ _a c' => St c' (n + 1) ∧ Goes c c' ∧ Marked c'.plan w ⦄ :=
  spec_mono (output_go E W h hw hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
theorem source_go {ring : Ring} {k K : ℕ} (hr : Build.RingOk ring) (hk : k + Build.room ring k + 4 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.source ring k c ⦃ w c' => St c' (n + K) ∧ Go [] c c' ∧ Live c' w ring k 0 ∧ Sourced c'.plan w ⦄ := by
  have v : (word k).val = k := wval (by omega)
  have ok : (Call.source .All ring (word k)).Ok c := hr
  have ck : (Call.source .All ring (word k)).cost c ≤ K := by simp only [Call.cost, v]; omega
  obtain ⟨e, r, i, sl, A, a, b⟩ := drawn_adds h (by omega) .Source ring (word k) false (¬ Build.Inner ring)
  obtain ⟨s, g⟩ := h.next E ok ck hn A (by simp; omega) (by simp) (by simp)
  obtain ⟨x, y⟩ := live_of (Adds.last (t := []) h (by omega) A (by simp) (by simp) e) v (r := 0) rfl
  exact of_eq ((made E W c).source _ _ _ (h.may ok ck hn)) ⟨s, A.pure g (by simp), x, y.1, r, i, y.2, a, b⟩
theorem source_ok {ring : Ring} {k K : ℕ} (hr : Build.RingOk ring) (hk : k + Build.room ring k + 4 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.source ring k c ⦃ w c' => St c' (n + K) ∧ Goes c c' ∧ Live c' w ring k 0 ∧ Sourced c'.plan w ⦄ :=
  spec_mono (source_go E W h hr hk hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
theorem given_go {ring : Ring} {k r K : ℕ} (hr : Build.RingOk ring) (hk : k + r + 4 ≤ K) (ht : r * 512 ≤ n) (hn : n + K < 2 ^ 31) :
    Script.given ring k r c ⦃ w c' => St c' (n + K) ∧ Go [w.val] c c' ∧ Live c' w ring k r ∧ IsOp c'.plan w .Given ⦄ := by
  have v : (word k).val = k := wval (by omega)
  have v' : (word r).val = r := wval (by omega)
  have l := h.lengths
  have ok : (Call.given ring (word k) (word r) 0#u32).Ok c := hr
  have ck : (Call.given ring (word k) (word r) 0#u32).cost c ≤ K := by simp only [Call.cost, v, v']; omega
  have A : Adds c (Build.given ring (word k) (word r) 0#u32 c).2 [⟨ring, word k, word r, 0#u32, false, Build.slotOf c ring, false, .Given⟩] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨s, g⟩ := h.next E ok ck hn A (by simp; omega) (by simp [v']; omega) (by simp)
  obtain ⟨x, y⟩ := live_of (Adds.last (t := []) h (by omega) A (by simp) (by simp) rfl) v v'
  exact of_eq ((made E W c).given _ _ _ _ (h.may ok ck hn)) ⟨s, A.go g fun i a _ => by
    obtain rfl : i = 0 := by simpa using a
    exact ⟨rfl, List.mem_singleton.2 (wval (by omega)).symm⟩, x, y⟩
theorem given_ok {ring : Ring} {k r K : ℕ} (hr : Build.RingOk ring) (hk : k + r + 4 ≤ K) (ht : r * 512 ≤ n) (hn : n + K < 2 ^ 31) :
    Script.given ring k r c ⦃ w c' => St c' (n + K) ∧ Goes c c' ∧ Live c' w ring k r ∧ IsOp c'.plan w .Given ⦄ :=
  spec_mono (given_go E W h hr hk ht hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
theorem low_go {a : Wire} {ring k r} (ha : Live c a ring k r) (hn : n + 4 < 2 ^ 31) :
    Script.low a c ⦃ w c' => St c' (n + 4) ∧ Go [] c c' ∧ Live c' w .Bit k r ∧ IsOp c'.plan w (.Low a) ⦄ := by
  have l := h.lengths
  have ok : (Call.low a).Ok c := ha.1
  have ck : (Call.low a).cost c ≤ 4 := by simp [Call.cost]
  have A : Adds c (Build.low a c).2 [⟨.Bit, (node c.plan a.val).count, (node c.plan a.val).ready, 0#u32, false, Build.slotOf c .Bit, false, .Low a⟩] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨s, g⟩ := h.next E ok ck hn A (by simp) (by have := h.ready_le ha.1.1; simp; omega) (by simp)
  obtain ⟨x, y⟩ := live_of (Adds.last (t := []) h (by omega) A (by simp) (by simp) rfl) ha.2.1.2.2 ha.2.2
  exact of_eq ((made E W c).low _ (h.may ok ck hn)) ⟨s, A.pure g (by simp), x, y⟩
theorem low_ok {a : Wire} {ring k r} (ha : Live c a ring k r) (hn : n + 4 < 2 ^ 31) :
    Script.low a c ⦃ w c' => St c' (n + 4) ∧ Goes c c' ∧ Live c' w .Bit k r ∧ IsOp c'.plan w (.Low a) ⦄ :=
  spec_mono (low_go E W h ha hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
theorem sumOf_go {l : Slice Wire} {k K : ℕ} (one : Bool) (h0 : l.val ≠ []) (hl : ∀ w ∈ l.val, ∃ r, Live c w .Bit k r) (hk : l.val.length + 4 ≤ K)
    (hn : n + K < 2 ^ 31) : Program.sum_of c l one ⦃ w c' => St c' (n + K) ∧ Go [] c c' ∧
      Live c' w .Bit k (Build.most (l.val.map fun x => (node c.plan x.val).ready.val)) ∧ ∃ v, IsOp c'.plan w (.Sum v one) ⦄ := by
  have len := h.lengths
  have ok : (Call.sumOf l.val one).Ok c := ⟨h0, fun x hx => (hl x hx).choose_spec.1⟩
  have ck : (Call.sumOf l.val one).cost c ≤ K := by simp only [Call.cost]; omega
  have r : Build.most (l.val.map fun x => (node c.plan x.val).ready.val) ≤ n / 512 := most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have := h.ready_le (hl w hw).choose_spec.1.1; omega
  have v := wval (r.trans_lt (by omega : n / 512 < 2 ^ 32))
  have A : Adds c (Build.sumOf l.val one c).2 [⟨.Bit, (node c.plan (l.val[0]!).val).count, word (Build.most (l.val.map fun x => (node c.plan x.val).ready.val)),
      l.val.foldl (fun k x => k &&& (Build.wire c x).known) (Build.set (2 ^ 32 - 1)), false, Build.slotOf c .Bit, false, .Sum (vec l.val) one⟩] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨s, g⟩ := h.next E ok ck hn A (by simp; omega) (by simp only [List.mem_singleton, forall_eq, v]; simp; omega) (by simp)
  have f := (hl _ (bang_mem (List.length_pos_iff.2 h0))).choose_spec.2.1.2.2
  obtain ⟨x, y⟩ := live_of (Adds.last (t := []) h (by omega) A (by simp) (by simp) rfl) f v
  exact of_eq ((made E W c).sumOf _ _ (h.may ok ck hn)) ⟨s, A.pure g (by simp), x, _, y⟩
theorem sumOf_ok {l : Slice Wire} {k K : ℕ} (one : Bool) (h0 : l.val ≠ []) (hl : ∀ w ∈ l.val, ∃ r, Live c w .Bit k r) (hk : l.val.length + 4 ≤ K)
    (hn : n + K < 2 ^ 31) : Program.sum_of c l one ⦃ w c' => St c' (n + K) ∧ Goes c c' ∧
      Live c' w .Bit k (Build.most (l.val.map fun x => (node c.plan x.val).ready.val)) ∧ ∃ v, IsOp c'.plan w (.Sum v one) ⦄ :=
  spec_mono (sumOf_go E W h one h0 hl hk hn) fun ⟨_, _⟩ t => ⟨t.1, t.2.1.goes, t.2.2⟩
theorem readyAt_ok {u : Public} {ring k r} (hu : Told c.plan u ring k r) :
    Script.readyAt u c ⦃ a c' => c' = c ∧ a = (shown c.plan u.val).ready.val ∧ a * 512 ≤ n ⦄ := by
  unfold Script.readyAt
  exact of_eq (a := (_, c)) (by rw [(made E W c).ready _ hu.1.1]; exact map_pure _ _) ⟨rfl, rfl, h.rounds.2 _ (bang_mem hu.1.1)⟩

end Refine.Frazil.Joined
