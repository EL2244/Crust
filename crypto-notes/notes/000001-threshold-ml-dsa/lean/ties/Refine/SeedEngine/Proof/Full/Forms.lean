import Refine.SeedEngine.Proof.Full.Shapes
/-! # Open and kept places on forms -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq word_of_val most_le getElem!_snoc getElem!_prefix)
open Build.Code (wiresOf pairs Forms.bind_eq Forms.take_loop Forms.take_mem Forms.empty_eq Forms.toVec_eq Forms.most_snoc Forms.ruled_eq
  Forms.wires_map Forms.wires_length Forms.all_none Forms.all_some Forms.ringNe_eq Forms.isOpen_eq Forms.formClone_eq Forms.multiplies_eq
  Forms.set_last Forms.kept_rule Forms.plan_ext shape_loop0_eq head_linear head_product mod32 mod32_val shl_eq shr_eq bitAt bit_one_iff
  bit_zero_iff bitAt_zero word_wide)
open Build (Starred Binary)

theorem round_eq {r : ℕ} (hr : r + 1 < 2 ^ 32) (after : Usize) (hc : after.val + 1 < 2 ^ 32) :
    word (max (word r).val after.val) + 1#usize = ok (word (max r after.val + 1)) := by
  rw [word_val (by omega), add_eq _ _ (by rw [word_val (by omega)]; simp; omega), word_val (by omega)]; rfl
/-- The place that the code gives to a form. -/
def placeOf (c : Program) (kind : Kind) (f : Form) (U : U32) (after : Usize) : Step :=
  sent (narrowed c (head c f).slot) (bare (word (max (Build.readyOf c f) after.val + 1)) kind (head c f).ring (head c f).count U) f (head c f).slot
/-- The call x for a place in slot s. -/
def spanned {α : Type} (s : Usize) (x : Makes α) : Makes α := fun c => let a := x (narrowed c s); (a.1, { a.2 with packs := c.packs })
/-- The call x on a form, after the wires of its star and under the rules on stars. -/
def starred {α : Type} (f : Form) (U : U32) (after : Usize) (x : Usize → Makes α) : Makes α := fun c =>
  spanned (head c f).slot (x (word (max after.val (most ((starWires f).map fun w => (node c.plan w).ready.val)))))
    (need c (Starred c f ∧ (f.star.isSome → Panel c U True)))
theorem placeOf_plain {f : Form} (h0 : f.star = none) (hp : Whole (head c f).ring ∨ (c.packs = true → Spans c (head c f).slot)) (kind : Kind)
    (U : U32) (after : Usize) : placeOf c kind f U after = sends c kind f U after := by
  unfold placeOf sends
  rw [readyOf_split, stars_none h0, List.map_nil, Build.most_nil, Nat.zero_max]
  rcases hp with a | a
  · exact sent_whole a ..
  · rw [narrowed_of a]
theorem panel_star (c : Program) (U : U32) (a b : Prop) : Panel c U (a ∨ b) ↔ Panel c U a ∧ (b → Panel c U True) := by
  unfold Panel; by_cases a <;> by_cases b <;> simp [*]; omega
/-- An open place and its line. -/
def openedAs (s : Step) (f : Form) (rule : ℕ) : Makes (Place × Public) := fun c =>
  let a := told s c
  (a.1, addLine s.ring s.count f none (some a.1.2) (some s.slot) rule a.2)
section
variable [M : Mode]
theorem sends_starred (h : Firm c n) {f : Form} (hf : Exists c f) (kind : Kind) (U : U32) {after : Usize} (hc : after.val < 2 ^ 32) (p : Prop) :
    sends (narrowed (need c p) (head c f).slot) kind f U (word (max after.val (most ((starWires f).map fun w => (node c.plan w).ready.val)))) =
      placeOf c kind f U after := by
  have := reads_le h hf.2.1
  have := h.small
  have e := readyOf_split c f
  show sent (narrowed c (head c f).slot) (bare (word (max (readyOf c f) (word _).val + 1)) kind (head c f).ring (head c f).count U) f
    (head c f).slot = _
  rw [word_val (by omega), placeOf, e]
  congr 3; omega
/-- send on the place that was just added with its reply. -/
theorem send_told (h : Firm c n) {f : Form} (s : Step) (d : Option Dot) (slot : Usize) (hl : Placed c { s with dot := d } f slot)
    (hr : FormRing s.ring) (hk : s.packed = none) (hm : s.mask = none) :
    Program.send { (told s c).2 with plan.steps := snoc c.plan.steps { s with «public» := some (word c.plan.publics.val.length), dot := d } }
      (word c.plan.steps.val.length) f = ok (some slot, need (told (sent (narrowed c slot) { s with dot := d } f slot) c).2
        (Lies c (sent (narrowed c slot) { s with dot := d } f slot))) := by
  rw [send_last c.plan.steps _ rfl (by have := h.lens; omega) slot (by exact hl) (by exact hr) (by exact hk) (by simp [hm]),
    sent_congr (c := c) (by exact Build.told_terms c s) (by exact Build.told_parties c s) (by exact Build.told_packs c s)
      (by exact Build.told_follows c s) (by rfl) (by exact Build.told_run c s)]
  generalize narrowed c slot = e
  refine congrArg (fun x => ok (_, x)) (ext'' rfl rfl rfl rfl rfl rfl ?_)
  simp only [Build.need_refused, hm, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true]
  rfl
theorem opened_as (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32) (after : Usize) (rule : ℕ)
    (hc : after.val + 1 < 2 ^ 32) : Program.opened c f U after (ruled rule) = ok (openedAs (placeOf c .Open f U after) f rule (need c
      ((Shaped c f ∧ Starred c f) ∧ Panel c U (f.products.val ≠ [] ∨ f.star.isSome) ∧ Lies c (placeOf c .Open f U after)))) := by
  have hs := h.small
  obtain ⟨-, l1, l2, l3, -⟩ := h.lens
  replace l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  replace l2 : c.plan.publics.val.length + 1 < 2 ^ 32 := by omega
  replace l3 : c.plan.lines.val.length + 1 < 2 ^ 32 := by omega
  have hy := reads_le h hf.2.1
  unfold Program.opened
  simp only [shape_eq W h hf, bind_tc_ok, unc, Forms.multiplies_eq, fun p => panel_eq (c := need c p) h.terms, need_need, larger_eq,
    round_eq (show Build.readyOf c f + 1 < _ by omega) after hc, fun p => step_eq' (c := need c p) l1 h.forced]
  refine Forms.bind_eq (shown_eq' (by exact l2) ..) ?_
  simp only [unc, Build.addShown_steps, Build.addStep_steps, Build.addStep_fst]
  refine Forms.bind_eq (idxMut_last _ _ l1) (Forms.bind_eq (send_told (h.need _) (f := f) (bare (word (max (Build.readyOf c f) after.val + 1)) .Open
    (head c f).ring (head c f).count U) none (head c f).slot (by exact ⟨hf, rfl⟩) hr rfl rfl) ?_)
  have e1 (p) : sent (narrowed (need c p) (head c f).slot) { bare (word (max (Build.readyOf c f) after.val + 1)) .Open (head c f).ring
    (head c f).count U with dot := none } f (head c f).slot = placeOf c .Open f U after := rfl
  have e5 : (placeOf c .Open f U after).ring = (head c f).ring ∧ (placeOf c .Open f U after).count = (head c f).count ∧
    (placeOf c .Open f U after).slot = (head c f).slot := ⟨rfl, rfl, rfl⟩
  simp only [unc, e1, plain_eq, bind_tc_ok, Build.need_plan, Build.told_lines, push_eq _ _ l3, openedAs, e5]
  generalize placeOf c .Open f U after = s
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp only [Build.need_refused, Build.told_refused, Build.addLine_refused, decide_eq_true_eq, Build.need_plan]
  show _ ∧ Lies c s ↔ _
  tauto
theorem opened_any (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32) (after : Usize) (rule : ℕ)
    (hc : after.val + 1 < 2 ^ 32) : Program.opened c f U after (ruled rule) = ok (starred f U after (opened f U · rule) c) := by
  rw [opened_as W h hf hr U after rule hc]
  unfold starred spanned opened openedAs
  dsimp only
  rw [sends_starred h hf .Open U (by omega)]
  generalize placeOf c .Open f U after = s
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  show (told s (need c _)).2.refused = false ↔ (told s (need (need c _) (Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧ Lies c s))).2.refused = false
  rw [need_need, panel_star]
  exact iff_of_eq (congrArg (fun p => (told s (need c p)).2.refused = false) (propext (by tauto)))
theorem opened_eq (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (h0 : f.star = none)
    (hp : Whole (head c f).ring ∨ (c.packs = true → Spans c (head c f).slot)) (U : U32) (after : Usize) (rule : ℕ)
    (hc : after.val + 1 < 2 ^ 32) : Program.opened c f U after (ruled rule) = ok (opened f U after rule c) := by
  rw [opened_as W h hf hr U after rule hc, placeOf_plain h0 hp, need_congr c (q := Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧
    Lies c (sends c .Open f U after)) (by simp [Starred, h0, hr.outer])]
  rfl
end

/-! ## Places with masks -/
/-- The place after masked_in. -/
def filled (c : Program) (s : Step) (y : Family) (k also : U32) : Step :=
  { s with
    mask := (drawnIn .Mask y s.ring s.count also false c).1.head?, «public» := some (word c.plan.publics.val.length)
    out := (maskedIn s y k also c).1.head?
    also := vec ((drawnIn .Mask y s.ring s.count also false c).1.zip (maskedIn s y k also c).1).tail }
theorem maskedIn_steps (s : Step) (y : Family) (k also : U32) : (maskedIn s y k also c).2.plan.steps = snoc c.plan.steps (filled c s y k also) := rfl
theorem admits_need (p : Prop) (y : Family) : Build.Admits (need c p) y ↔ Build.Admits c y := by cases y <;> rfl
theorem maskedIn_refused (s : Step) (y : Family) (k also : U32) : (maskedIn s y k also c).2.refused = false ↔ c.refused = false ∧
    Build.Admits c y ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders c.plan.parties.preparers := by
  refine (Build.addStep_refused ..).trans ?_
  show ((need _ (Build.Admits c y ∧ 0 < s.count.val)).refused = false ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧
    Within s.senders c.plan.parties.preparers) ↔ _
  rw [Build.need_refused]
  show ((c.refused = false ∧ _) ∧ _) ↔ _
  tauto
theorem maskedIn_need (p : Prop) (s : Step) (k also : U32) :
    maskedIn s .All k also (need c p) = ((maskedIn s .All k also c).1, need (maskedIn s .All k also c).2 p) := by
  refine Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_)
  simp only [maskedIn_refused, Build.need_refused, Build.Admits, Build.need_plan]
  tauto
theorem slotsOf_length (ring : Ring) (also : U32) : (slotsOf c ring also).length = (listed also.val).length + 1 := by simp [slotsOf]
theorem maskedIn_nodes [Mode] (h : Firm c n) (s : Step) (y : Family) (k also : U32) : ∃ x l, x.slot = slotOf c s.ring ∧
    (maskedIn s y k also c).2.plan.nodes.val = c.plan.nodes.val ++ x :: l ∧
    (drawnIn .Mask y s.ring s.count also false c).1.head? = some (word c.plan.nodes.val.length) ∧
    (maskedIn s y k also c).1 = (List.range' (c.plan.nodes.val.length + ((listed also.val).length + 1)) ((listed also.val).length + 1)).map word := by
  have l1 := h.lens.1
  have l2 := listed_le also.val
  obtain ⟨g, hg, e1⟩ : ∃ g : ℕ → Usize → Node, (∀ i s, (g i s).slot = s) ∧
      (drawnIn .Mask y s.ring s.count also false c).2.plan.nodes = vec (c.plan.nodes.val ++ (slotsOf c s.ring also).mapIdx g) :=
    ⟨_, fun _ _ => rfl, rfl⟩
  have e2 : (drawnIn .Mask y s.ring s.count also false c).2.plan.nodes.val = c.plan.nodes.val ++ (slotsOf c s.ring also).mapIdx g := by
    rw [e1, vec_val (by simp [slotsOf_length]; omega)]
  have e3 : (maskedIn s y k also c).2.plan.nodes = vec ((drawnIn .Mask y s.ring s.count also false c).2.plan.nodes.val ++
    (slotsOf c s.ring also).map fun j => ⟨s.ring, s.count, s.round, k, false, j, false, .Shown⟩) := rfl
  have e4 : (maskedIn s y k also c).1 = (List.range' (drawnIn .Mask y s.ring s.count also false c).2.plan.nodes.val.length
    ((slotsOf c s.ring also).map fun j => (⟨s.ring, s.count, s.round, k, false, j, false, .Shown⟩ : Node)).length).map word := rfl
  refine ⟨g 0 (slotOf c s.ring), ?_, hg .., ?_, ?_, ?_⟩
  rotate_left
  · rw [e3, e2, vec_val (by simp [slotsOf_length]; omega), List.append_assoc, slotsOf, List.mapIdx_cons, List.cons_append]
  · show ((List.range' c.plan.nodes.val.length (List.mapIdx _ (slotsOf c s.ring also)).length).map word).head? = _
    rw [List.length_mapIdx, slotsOf_length, List.range'_succ]; rfl
  · rw [e4, e2]; simp [slotsOf_length]
/-- masked_in reads the ring, count, round and senders of a place alone. -/
theorem maskedIn_like {s s' : Step} (h1 : s'.ring = s.ring) (h2 : s'.count = s.count) (h3 : s'.round = s.round) (h4 : s'.senders = s.senders)
    (y : Family) (k also : U32) : maskedIn s' y k also c = ((maskedIn s y k also c).1, { (maskedIn s y k also c).2 with
      plan.steps := snoc c.plan.steps { s' with mask := (filled c s y k also).mask, «public» := (filled c s y k also).public
                                                out := (filled c s y k also).out, also := (filled c s y k also).also } }) := by
  have e1 : (drawnIn .Mask y s.ring s.count also false c).2.plan.steps = c.plan.steps := rfl
  have e2 : (drawnIn .Mask y s.ring s.count also false c).2.plan.publics = c.plan.publics := rfl
  simp only [maskedIn, filled, h1, h2, h3, h4, addStep, addShown, addNodes, need, e1, e2]
theorem maskedIn_fixed (s : Step) (y : Family) (k also : U32) :
    (maskedIn s y k also c).2.plan.terms = c.plan.terms ∧ (maskedIn s y k also c).2.plan.parties = c.plan.parties ∧
      (maskedIn s y k also c).2.packs = c.packs ∧ (maskedIn s y k also c).2.follows = c.follows ∧
      (maskedIn s y k also c).2.plan.lines = c.plan.lines ∧ (maskedIn s y k also c).2.«name» = c.«name» ∧
      (maskedIn s y k also c).2.plan.firm = c.plan.firm ∧ (maskedIn s y k also c).2.plan.run = c.plan.run := by
  simp only [maskedIn, addStep, addShown, addNodes, need, drawnIn, and_self]
theorem maskedIn_narrowed (s : Step) (y : Family) (k also : U32) (t : Usize) : maskedIn s y k also (narrowed c t) =
    ((maskedIn s y k also c).1, { (maskedIn s y k also c).2 with packs := (narrowed c t).packs }) := rfl
theorem same_steps (s : Step) (y : Family) (k also : U32) (hd : s.dot = none) : (maskedIn s y k also c).2 =
    { (maskedIn s y k also c).2 with plan.steps := snoc c.plan.steps { filled c s y k also with dot := none } } := by
  have : (filled c s y k also).dot = none := hd
  rw [← this, ← maskedIn_steps]
variable [M : Mode]
/-- send on the place that masked_in has just filled. -/
theorem send_masked (h : Firm c n) {f : Form} (s : Step) (d : Option Dot) (k also : U32) (slot : Usize)
    (hl : Placed c { s with dot := d } f slot) (hr : FormRing s.ring) (hk : s.packed = none) :
    Program.send { (maskedIn s .All k also c).2 with plan.steps := snoc c.plan.steps { filled c s .All k also with dot := d } }
      (word c.plan.steps.val.length) f = ok (some slot, need (maskedIn (sent (narrowed c slot) { s with dot := d } f slot) .All k also c).2
        (Lies c (sent (narrowed c slot) { s with dot := d } f slot) ∧ slotOf c s.ring = slot)) := by
  obtain ⟨l0, l1, -⟩ := h.lens
  obtain ⟨x, l, hx, en, em, -⟩ := maskedIn_nodes h s .All k also
  obtain ⟨f1, f2, f3, f4, -, -, f5, f6⟩ := maskedIn_fixed (c := c) s .All k also
  have w0 := word_val (show c.plan.nodes.val.length < 2 ^ 32 by omega)
  have em' : (filled c s .All k also).mask = some (word c.plan.nodes.val.length) := em
  have g : (filled c s .All k also).round = s.round ∧ (filled c s .All k also).kind = s.kind ∧ (filled c s .All k also).ring = s.ring ∧
    (filled c s .All k also).count = s.count ∧ (filled c s .All k also).senders = s.senders ∧ (filled c s .All k also).voids = s.voids ∧
    (filled c s .All k also).packed = s.packed ∧ (filled c s .All k also).read = s.read ∧ (filled c s .All k also).inner = s.inner ∧
    (filled c s .All k also).parts = s.parts ∧ (filled c s .All k also).unseen = s.unseen ∧ (filled c s .All k also).part = s.part :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [maskedIn_like (s := s) (s' := sent (narrowed c slot) { s with dot := d } f slot) rfl rfl rfl rfl]
  generalize filled c s .All k also = t at *
  generalize (maskedIn s .All k also c).2 = M at *
  have old (w : Usize) (hw : w.val < c.plan.nodes.val.length) : wire M w = wire c w := by
    rw [wire, wire, node, node, en]; exact getElem!_prefix (List.prefix_append ..) hw
  have new : wire M (word c.plan.nodes.val.length) = x := by rw [wire, node, en, w0]; simp
  rw [send_last c.plan.steps _ rfl (by omega) slot ?_ (by exact g.2.2.1 ▸ hr) (by exact g.2.2.2.2.2.2.1.trans hk) ?_,
    sent_congr (c := c) (by exact f1) (by exact f2) (by exact f3) (by exact f4) (by exact f5) (by exact f6)]
  · unfold wire node at new
    simp only [sent, Lies, f4, g, em', wire, node, Option.mem_def, Option.some.injEq, forall_eq', new, hx]
  · cases d with
    | none =>
      obtain ⟨a, b⟩ := Build.Code.Lies.grow (c' := M) hl.1 _ en
      exact ⟨a, hl.2.trans (congrArg Node.slot b.symm)⟩
    | some d =>
      have len : c.plan.nodes.val.length ≤ M.plan.nodes.val.length := by rw [en]; simp
      exact ⟨hl.1, fun w hw => (hl.2.1 w hw).trans_le len, hl.2.2.1.trans_le len, hl.2.2.2.trans (congrArg Node.slot (old _ hl.2.2.1).symm)⟩
  · intro a ha
    have : t.mask = some a := ha
    rw [em'] at this
    cases this
    show _ < M.plan.nodes.val.length
    rw [en, w0]; simp
/-- A kept place and its line. -/
def keptAs (s : Step) (f : Form) (also : U32) : Makes (alloc.vec.Vec Wire) := fun c =>
  let a := maskedIn s .All 0#u32 also c
  (vec a.1, addLine s.ring s.count f a.1.head? none (some s.slot) 0 a.2)
theorem keepIn_as (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32) (after : Usize) (also : U32)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + room (head c f).ring (head c f).count.val < 2 ^ 32) : let s := placeOf c .Kept f U after
    Program.keep_in c f U after also = ok (keptAs s f also (need c ((Shaped c f ∧ Starred c f) ∧ Panel c U (f.products.val ≠ [] ∨ f.star.isSome) ∧
      Lies c s ∧ slotOf c s.ring = s.slot ∧
      (also.val = 0 ∨ also.val < 2 ^ c.plan.terms.slots.val ∧ ¬ also.val.testBit s.slot.val ∧ ¬ Whole s.ring)))) := by
  have hs := h.small
  obtain ⟨l0, l1, -, l3, -⟩ := h.lens
  replace l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  replace l3 : c.plan.lines.val.length + 1 < 2 ^ 32 := by omega
  obtain ⟨-, hn, -⟩ := head_facts h hf
  have hy := reads_le h hf.2.1
  have s1 : c.plan.terms.slots.val < 32 := by have := h.terms; unfold Valid at this; omega
  have s2 := h.slotOf_lt (head c f).ring
  have l2 := listed_le also.val
  unfold Program.keep_in
  simp only [shape_eq W h hf, bind_tc_ok, unc, Forms.multiplies_eq, fun p => panel_eq (c := need c p) h.terms, need_need, larger_eq,
    round_eq (show Build.readyOf c f + 1 < _ by omega) after hc.1, fun p => step_eq' (c := need c p) l1 h.forced, Build.need_plan, shr_eq _ _ s1,
    fun p => slotOf_eq (need c p) hr.wire, need_slotOf, shr_eq _ _ s2, lift, whole_eq hr, need_eq, Build.addStep_fst]
  refine Forms.bind_eq (maskedIn_eq W (h.need _) _ _ hr.wire _ _ _ _ _ ⟨hc.2, by omega⟩ fun _ => .inl rfl) ?_
  simp only [unc]
  rw [same_steps _ _ _ _ rfl]
  refine Forms.bind_eq (send_masked (h.need _) (f := f) _ none _ _ (head c f).slot (by exact ⟨hf, rfl⟩) hr rfl) ?_
  obtain ⟨-, -, -, -, -, eo⟩ := maskedIn_nodes h (placeOf c .Kept f U after) .All 0#u32 also
  have e0 : (maskedIn (bare (word (max (Build.readyOf c f) after.val + 1)) .Kept (head c f).ring (head c f).count U) .All 0#u32 also c).1 =
      (maskedIn (placeOf c .Kept f U after) .All 0#u32 also c).1 := by
    rw [maskedIn_like (s' := placeOf c .Kept f U after)
      (s := bare (word (max (Build.readyOf c f) after.val + 1)) .Kept (head c f).ring (head c f).count U) rfl rfl rfl rfl]
  have e1 (p) : sent (narrowed (need c p) (head c f).slot) { bare (word (max (Build.readyOf c f) after.val + 1)) .Kept (head c f).ring
    (head c f).count U with dot := none } f (head c f).slot = placeOf c .Kept f U after := rfl
  have e2 := (maskedIn_fixed (c := c) (placeOf c .Kept f U after) .All 0#u32 also).2.2.2.2.1
  have e3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire) (vec (maskedIn (placeOf c .Kept f U after) .All 0#u32 also c).1)
      0#usize = ok (word (c.plan.nodes.val.length + ((listed also.val).length + 1))) := by
    rw [eo, idx _ _ (by rw [vec_val (by simp; omega)]; simp), vec_val (by simp; omega), List.range'_succ]; rfl
  have e4 : (maskedIn (placeOf c .Kept f U after) .All 0#u32 also c).1.head? =
    some (word (c.plan.nodes.val.length + ((listed also.val).length + 1))) := by rw [eo, List.range'_succ]; rfl
  have e5 : (placeOf c .Kept f U after).ring = (head c f).ring ∧ (placeOf c .Kept f U after).count = (head c f).count ∧
    (placeOf c .Kept f U after).slot = (head c f).slot := ⟨rfl, rfl, rfl⟩
  simp only [unc, e1, maskedIn_need, e0, e3, need_need, plain_eq, bind_tc_ok, Build.need_plan, e2, push_eq _ _ l3, Forms.kept_rule, keptAs, e4,
    e5, addLine]
  generalize maskedIn (placeOf c .Kept f U after) .All 0#u32 also c = M
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp only [Build.need_refused]
  refine and_congr_right fun _ => ?_
  show (((Shaped c f ∧ Starred c f) ∧ Panel c U _) ∧ _) ∧ Lies c (placeOf c .Kept f U after) ∧ slotOf c (head c f).ring = (head c f).slot ↔ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bitAt_zero, bit_zero_iff, UScalar.eq_equiv (x := also)]
  by_cases e : slotOf c (head c f).ring = (head c f).slot
  · rw [e]; simp only [show (0#u32).val = 0 from rfl]; tauto
  · tauto
theorem keepIn_any (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32) (after : Usize)
    (also : U32) (hc : after.val + 1 < 2 ^ 32 ∧ n + room (head c f).ring (head c f).count.val < 2 ^ 32) :
    Program.keep_in c f U after also = ok (starred f U after (keepIn f U · also) c) := by
  rw [keepIn_as W h hf hr U after also hc]
  unfold starred spanned keepIn keptAs
  dsimp only
  rw [sends_starred h hf .Kept U (by omega)]
  generalize placeOf c .Kept f U after = s
  rw [maskedIn_need, maskedIn_need, maskedIn_narrowed, maskedIn_need]
  have e : (maskedIn s .All 0#u32 also c).2.packs = c.packs := (maskedIn_fixed ..).2.2.1
  generalize maskedIn s .All 0#u32 also c = a at e
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl e rfl rfl ?_))
  show (need a.2 _).refused = false ↔ (need (need a.2 _) (Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧ Lies c s ∧ slotOf c s.ring = s.slot ∧
    (also.val = 0 ∨ also.val < 2 ^ c.plan.terms.slots.val ∧ ¬ also.val.testBit s.slot.val ∧ ¬ Whole s.ring))).refused = false
  simp only [Build.need_refused, panel_star]
  tauto
theorem keepIn_eq (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (h0 : f.star = none)
    (hp : c.packs = true → Spans c (head c f).slot) (U : U32) (after : Usize) (also : U32)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + room (head c f).ring (head c f).count.val < 2 ^ 32) :
    Program.keep_in c f U after also = ok (keepIn f U after also c) := by
  rw [keepIn_as W h hf hr U after also hc, placeOf_plain h0 (.inr hp)]
  exact congrArg (fun p => ok (keptAs _ f also (need c p))) (propext (by simp [Starred, h0, hr.outer]))
theorem keepIn_zero (h : Firm c n) (f : Form) (U : U32) (after : Usize) :
    (keepIn f U after 0#u32 c).1 = vec [word (c.plan.nodes.val.length + 1)] := by
  obtain ⟨-, -, -, -, -, eo⟩ := maskedIn_nodes h (sends c .Kept f U after) .All 0#u32 0#u32
  simp only [keepIn, maskedIn_need, eo, listed_zero]; rfl
theorem keep_eq (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (h0 : f.star = none)
    (hp : c.packs = true → Spans c (head c f).slot) (U : U32) (after : Usize)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + room (head c f).ring (head c f).count.val < 2 ^ 32) :
    Program.keep c f U after = ok (keep f U after c) := by
  unfold Program.keep
  simp only [keepIn_eq W h hf hr h0 hp U after _ hc, bind_tc_ok, unc, keepIn_zero h, Build.Code.one_idx, keep]
theorem _root_.Refine.SeedEngine.Batch.Full.Firm.narrowed (h : Firm c n) (s : Usize) : Firm (narrowed c s) n :=
  { h with extra := fun F e => { h.extra F e with } }
theorem keep_any (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (hr : FormRing (head c f).ring) (U : U32) (after : Usize)
    (hc : after.val + 1 < 2 ^ 32 ∧ n + room (head c f).ring (head c f).count.val < 2 ^ 32) :
    Program.keep c f U after = ok (starred f U after (keep f U) c) := by
  unfold Program.keep
  simp only [keepIn_any W h hf hr U after _ hc, bind_tc_ok, unc, starred, spanned, keepIn_zero ((h.need _).narrowed _), Build.Code.one_idx, keep]
theorem noted_eq (h : Firm c n) (j : Usize) (hj : j.val < 32) (ring : Ring) (count round : Usize) :
    Program.noted c j ring count round = ok (told (bare round (.Note j) ring count (one j)) c) := by
  unfold Program.noted
  simp only [need_eq, bind_tc_ok, mod32, shl_eq]
  rw [need_true c (by simpa using hj)]
  exact told_code h round _ ring count _ fun a u c => ok ((a, u), c)

end Refine.SeedEngine.Batch.Full.Code
