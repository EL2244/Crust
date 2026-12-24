import Refine.SeedEngineFirm.Proof.Builder.Quiet
import Refine.SeedEngine.Proof.Full.Running
/-! # One call that is no tally and no grow -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Summed)
open Build (word vec snoc need wire head card told bare addNode addShown addStep word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Fine Held Formed Own Core Rest Unclosed Ruled Keeps' Marks Adds Even Wider From Packs Sendable fixedOf mem_get room lanesOf
  dotCost lateAt)
variable {c d e : Program} {n m z : ℕ}

/-- d has grown from c, and the first z wires stand. -/
structure Turn (z : ℕ) (c d : Program) : Prop where
  marks : ∃ k, Marks c d k
  lines : (bareLines c.plan).take c.growth.covered.val.length <+: bareLines d.plan
  shut : ∀ l, l <+: c.plan.regions.val → (∀ G ∈ l, G.apart = true) → l <+: d.plan.regions.val
  ruled : Ruled c → Ruled d
  calm : Calm c d
  even : Even none c → Even none d
  nodes : c.plan.nodes.val.take z <+: d.plan.nodes.val
theorem Turn.wider (a : Turn z c d) : Wider c.plan d.plan := let ⟨_, x⟩ := a.marks; x.wider
theorem Turn.back (a : Turn z c d) : d.refused = false → c.refused = false := let ⟨_, x⟩ := a.marks; x.refused
theorem turn_of {k j} (a : Adds c d k) (b : Marks c d j) (r : d.refused = false → Core c → Rest c → Unclosed c → Keeps' c d)
    (q : Calm c d) (v : Even none c → Even none d) : Turn z c d :=
  ⟨⟨_, b⟩, a.lines.2.2, a.regions.2, fun x ok => let ⟨g, y, u⟩ := x (b.refused ok); let o := r ok g y u; ⟨o.1, o.2.1, o.2.2 u⟩, q, v,
    (List.take_prefix ..).trans a.lists.1⟩
theorem Turn.trans (a : Turn z c d) (b : Turn z d e) : Turn z c e := by
  obtain ⟨_, x⟩ := a.marks
  obtain ⟨_, y⟩ := b.marks
  refine ⟨⟨_, x.trans y⟩, List.IsPrefix.trans ?_ b.lines, fun l h1 h2 => b.shut l (a.shut l h1 h2) h2, b.ruled ∘ a.ruled, a.calm.trans b.calm,
    b.even ∘ a.even, (List.prefix_take_iff.2 ⟨a.nodes, by simp⟩).trans b.nodes⟩
  exact List.prefix_take_iff.2 ⟨a.lines, by have := x.fixed.2.2.2; simp; omega⟩
/-- A change of switches and of the firm part, or a refusal. -/
theorem turn_edit (h : Firm c n) (e : d = { c with plan.firm := d.plan.firm, packs := d.packs, refused := d.refused })
    (h1 : fixedOf d.plan = fixedOf c.plan) (h2 : bareTallies d.plan = bareTallies c.plan ∧ firmBits d.plan = firmBits c.plan)
    (ok : d.refused = false → c.refused = false) : Turn z c d := by
  have q : Calm c d := ⟨h2, by rw [e]; simp, by rw [e]; simp, by rw [e]; simp⟩
  refine turn_of ((Adds.refl h.under).same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ok ?_)
    ((Marks.refl h.under).same ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1⟩ ok) (fun _ g r _ => (Full.keeps_marks h g r ?_ ?_ ?_ ?_
      (fun y hz => .inl ⟨y, ?_, _, _, rfl⟩) (fun _ => ?_) h1 q.wires).1) q fun v => v.same ?_ ?_ ?_ ?_ ?_ ?_
  any_goals (rw [e])
  exacts [g.slot, Full.alike_all _, Full.wires_all _, by rwa [e] at hz]
theorem turn_need (h : Firm c n) (p : Prop) : Turn z c (need c p) := turn_edit h rfl rfl ⟨rfl, rfl⟩ fun x => ((need_refused ..).1 x).1
theorem turn_packed (h : Firm c n) (on : Bool) : Turn z c { c with packs := on } := turn_edit h rfl rfl ⟨rfl, rfl⟩ id
theorem bits_onFirm {f : firm.Firm → firm.Firm} (hf : ∀ F, (f F).wide = F.wide) : firmBits (onFirm f c).plan = firmBits c.plan := by
  unfold firmBits onFirm; cases c.plan.firm <;> simp [hf]
theorem turn_onFirm (h : Firm c n) (f : firm.Firm → firm.Firm) (hf : ∀ F, (f F).span = F.span ∧ (f F).audit = F.audit ∧ (f F).locks = F.locks)
    (ht : ∀ F, (f F).tallies = F.tallies ∧ (f F).wide = F.wide) : Turn z c (onFirm f c) :=
  turn_edit h rfl (fixed_onFirm hf) ⟨congrArg (List.map _) (tallies_onFirm fun F => (ht F).1), bits_onFirm fun F => (ht F).2⟩ id
/-- A call that plain programs have too. -/
theorem turn_call (h : Firm c n) (x : Full.Call) (hx : Fine c x) (hc : n + x.cost c < 2 ^ 31) (q : Calm c (x.next c))
    (ho : ∀ w, x = .first (.output w) → z ≤ w.val) : Turn z c (x.next c) := by
  have no : (x ≠ .grow ∧ ∀ i π, x ≠ .named i π) ∧ (∀ r, x ≠ .check r) ∧ ∀ U l, x ≠ .first (.guard U l) := by
    refine ⟨⟨?_, fun _ _ => ?_⟩, fun _ => ?_, fun _ _ => ?_⟩ <;> rintro rfl <;> cases hx
  have b := h.marks x hx hc no.1.1 no.1.2 no.2.1
  have r : Ruled c → Ruled (x.next c) := fun y => y.of b.refused fun ok g r => Full.keeps_call h g r x hx hc no.1.1 no.1.2 no.2.1 ok
  have v : Even none c → Even none (x.next c) := fun v => v.fine x hx no.2.2
  by_cases o : ∃ w, x = .first (.output w)
  · obtain ⟨w, rfl⟩ := o
    refine ⟨⟨_, b⟩, List.take_prefix .., fun _ a _ => a, r, q, v, ?_⟩
    show _ <+: (Build.output w c).plan.nodes.val
    rw [Full.output_nodes h, ← List.take_set_of_le (ho w rfl)]
    exact List.take_prefix ..
  · have a := h.adds (by omega) x hx no.1.1 (fun w e => o ⟨w, e⟩) no.2.1 no.2.2
    exact ⟨⟨_, b⟩, a.lines.2.2, a.regions.2, r, q, v, (List.take_prefix ..).trans a.lists.1⟩

/-! ## Places -/
theorem packs_spans (c d : Program) (s : Usize) (e : d.plan = c.plan) (p : d.packs = (c.packs && decide (Spans c s))) : Full.Packs d s := by
  intro x F hF
  rw [p, Bool.and_eq_true, decide_eq_true_eq] at x
  rw [e] at hF ⊢
  simpa [Spans, span, show c.plan.firm = some F from hF] using x.2
theorem turn_under (h : Firm c n) (f U) : Turn z c (under' c f U) := (turn_need h _).trans (turn_packed (h.need _) _)
theorem sendable (h : Firm c n) {f : Form} (hf : Formed c f) {U after} (ha : after.val < 2 ^ 32) (ok : (under' c f U).refused = false) :
    Sendable (under' c f U) f (after' c f after) := by
  have y := ((need_refused ..).1 ok).2.1
  refine ⟨⟨hf.2.1, fun w hw => (hf.2.2 w hw).1⟩, hf.head h, ⟨fun a e => (y.2 a e).1, fun w hw => ?_⟩, fun _ => packs_spans c _ _ rfl rfl⟩
  have := h.small
  have b : Build.most ((starWires f).map fun w => (node c.plan w).ready.val) ≤ n := Build.most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf.stars w hw).2).2.2.1
  rw [word_val (by omega)]
  exact le_max_of_le_right (Build.le_most (List.mem_map_of_mem (f := fun w => (node c.plan w).ready.val) hw))
theorem turn_opened (h : Firm c n) (hn : n < 2 ^ 31) {f : Form} (U : U32) (t : Usize) (rule : ℕ) (hp : f.products.val.length < cap)
    (ht : t.val + 1 < 2 ^ 32) (x : c.refused = false → Sendable c f t) : Turn z c (Full.opened f U t rule c).2 :=
  have a := (Adds.refl h.under).opened f U t rule (by omega)
  turn_of a ((((Marks.refl h.under).need _).told _ ⟨rfl, vec_nil⟩ (by omega)).addRow _ (fun _ e => by cases e) (by omega))
    (fun ok g r _ => Full.keeps_opened h g r U t (x (a.refused ok)) rule hp ht ok) ((Quiet.refl c).opened ..).calm fun v => v.opened ..
theorem turn_open (h : Firm c n) (hs : m < 2 ^ 31) {f : Form} (hf : Formed c f) (U : U32) (after : Usize)
    (hm : n + (f.products.val.length + 2) * ((head c f).count.val + 1) + 1 ≤ m) (hr : max n after.val + 1 ≤ m) (hz : n + lanesOf c f ≤ m) :
    Turn z c («open» f U after c).2 := by
  have := Full.costs f.products.val.length (head c f).count.val
  have := star_after h hf after
  exact ((turn_under h f U).trans (turn_opened (firm_under h f U) (by omega) U (after' c f after) 1 (by unfold cap; omega) (by omega)
    (sendable h hf (by omega)))).trans (turn_packed ((firm_under h f U).openedStar (m := m) (by omega) hf.stars hf.2.1
      (fun _ hw => (hf.wires hw).lt) U (after' c f after) 1 hm (by omega) hz) _)
theorem turn_keepIn (h : Firm c n) (hs : m < 2 ^ 31) {f : Form} (hf : Formed c f) (U : U32) (after : Usize) (also : U32)
    (hr : max n after.val + 1 ≤ m) (hm : n + (f.products.val.length + 1) * ((head c f).count.val + 1) + 1 +
      ((listed also.val).length + 1) * (room (head c f).ring (head c f).count.val + 2) ≤ m) (hz : n + lanesOf c f ≤ m)
    (ha : also.val = 0 ∨ ¬ Build.Binary (head c f).ring) : Turn z c (keepIn f U after also c).2 := by
  have := Nat.le_mul_of_pos_right (f.products.val.length + 1) (Nat.add_one_pos (head c f).count.val)
  have := Nat.le_mul_of_pos_left (room (head c f).ring (head c f).count.val + 2) (Nat.add_one_pos (listed also.val).length)
  have := star_after h hf after
  have h' := firm_under h f U
  have a : Adds (under' c f U) (Full.keepIn f U (after' c f after) also (under' c f U)).2 (n + 240) :=
    (((Adds.refl h'.under).need _).maskedIn _ _ _ _ (by omega)).addLine _ _ _ _ _ _ _ (by omega)
  exact ((turn_under h f U).trans (turn_of a ((Marks.refl h'.under).keepIn _ _ _ _ (by omega) (h'.short' (by show n + room (head c f).ring (head c f).count.val < _; omega)))
    (fun ok g r _ => Full.keeps_keepIn h' g r U (after' c f after) (sendable h hf (by omega) (a.refused ok)) also (by unfold cap; omega) (by omega)
      (by show n + room (head c f).ring (head c f).count.val < _; omega) ha ok) ((Quiet.refl _).keepIn ..).calm fun v => v.keepIn ..)).trans
    (turn_packed (h'.keepIn (m := m) (by omega) hf U (after' c f after) also (by omega) hm hz) _)
theorem turn_late (h : Firm c n) {e : Usize} (he : e.val < c.growth.ahead.val.length) (after : Usize)
    (hc : n + (dotCost c c.growth.ahead.val[e.val]!.inner + dotCost c c.growth.ahead.val[e.val]!.dot + after.val) < 2 ^ 31) :
    Turn z c (late e after c).2 := by
  rw [late_eq]
  exact turn_of ((Adds.refl h.under).lateAt _ _ _ (by omega)) (h.marks_lateAt _ _ _ (by omega))
    (fun ok g r _ => Full.keeps_lateAt h g r he (late_round h he after) hc (packs_spans c _ _ rfl rfl) ok) ((Quiet.refl c).lateAt ..).calm
    fun v => v.lateAt ..
/-- A drawn wire of the caller outside K and F is a source. -/
theorem source_of (h : Firm c n) (g : Core c) (u : Unclosed c) {w : ℕ} (hw : Own c w) {G a} (e : (node c.plan w).op = .Drawn G a)
    (hr : (node c.plan w).ring ≠ .K ∧ (node c.plan w).ring ≠ .F) : From c.plan w .Source := by
  obtain ⟨x1, x2, x3⟩ := Full.has_iff.1 hw.1
  rcases u.uses w x1 G a e with y | ⟨s, hs, y⟩ | ⟨j, hj, y⟩ | ⟨j, hj, y⟩
  · exact y
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 y
    rcases List.mem_append.1 hb with hb | hb
    swap
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      exact absurd rfl ((x2 s hs).2 z hz)
    have hb : s.mask = some b := by simpa using hb
    have no : s.out = none := Option.not_isSome_iff_eq_none.1 fun o => (x2 s hs).1 o (by rw [hb]; rfl)
    obtain ⟨p, v, k, ep, -, x⟩ := g.stepOk h hs
    unfold StepOk at x
    rw [show step (Full.tuned c.plan v k) p = s from ep] at x
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, x13, -, -, -, -, -, x19⟩ := x
    have r : (node c.plan b.val).ring = s.ring := (x13 b hb).1.2.1
    revert x19
    cases s.kind <;> simp [hb, no, ← r, hr]
  · have := x3 j hj; omega
  · have := hw.2 j hj; omega

end Refine.SeedEngineFirm.Builder
