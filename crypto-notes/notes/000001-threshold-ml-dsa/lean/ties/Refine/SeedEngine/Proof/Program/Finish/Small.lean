import Refine.SeedEngine.Proof.Program.Shape
import Refine.SeedEngine.Proof.Program.Regions
/-! # Ties, dealers and the tests before the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

/-- A loop on a range whose state before turn k is f k. -/
theorem range_eq {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : ℕ → σ) (out : β) (a b : Usize) (s : σ)
    (hab : a.val ≤ b.val) (h0 : s = f a.val)
    (hs : ∀ (i : Usize) it it', a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body (it, f i.val) = ok (.cont (it', f (i.val + 1))))
    (hd : ∀ it it', nextOf it = ok (none, it') → body (it, f b.val) = ok (.done out)) : loop body (⟨a, b⟩, s) = ok out := by
  refine eq_ok (index_loop body (fun k x => a.val ≤ k ∧ x = f k) _ a b s hab ⟨le_rfl, h0⟩ ?_ ?_)
  · rintro i it it' _ hi e ⟨h, rfl⟩
    exact of_eq (hs i it it' h hi e) ⟨_, rfl, by omega, rfl⟩
  · rintro it it' _ e ⟨-, rfl⟩
    exact of_eq (hd it it' e) ⟨_, rfl, rfl⟩
theorem mem_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem exists_take {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (p : α → Prop) :
    (∃ x ∈ l.take (i + 1), p x) ↔ (∃ x ∈ l.take i, p x) ∨ p l[i]! := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos l i h]
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (p : α × β) : uncurry f p = f p.1 p.2 := by cases p; rfl
theorem empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
theorem formClone_eq (f : Form) : Form.Insts.CoreCloneClone.clone f = ok f := by
  unfold Form.Insts.CoreCloneClone.clone
  rw [vecClone_eq _ (fun _ => rfl)]
  obtain ⟨a, b, d⟩ := f
  cases b <;> cases d <;> simp [core.option.Option.Insts.CoreCloneClone.clone, BuiltinClone]

/-- All places have a round from 1 on. -/
def Late (c : Program) : Prop := ∀ s ∈ c.plan.steps.val, 0 < s.round.val
/-- No line lies in a ring that serves checks alone. -/
def Outer (c : Program) : Prop := ∀ L ∈ c.plan.lines.val, ¬ Inner L.ring
/-- No line has too many products. -/
def Short (c : Program) : Prop := ∀ L ∈ c.plan.lines.val, L.form.products.val.length < 2 ^ 31 - 1
theorem modulus_eq (h : Sound c n) (t : Usize) (ht : t.val < c.plan.ties.val.length) : Plan.modulus c.plan t = ok 0#usize := by
  obtain ⟨w, e, hw⟩ := h.ties _ (mem_at ht)
  unfold Plan.modulus
  simp only [idx _ _ ht, bind_tc_ok, empty_eq, e]
  rw [if_neg (by simp), idx _ _ (by rw [e]; simp), bind_tc_ok, e]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.getElem!_cons_zero, nodeAt c w hw, bind_tc_ok, ringEq_eq]
  rcases (h.wire hw).1 with (r | r | r | r) | ⟨_, r | r, -⟩ | r | r | r | r <;> simp only [wire, r, reduceCtorEq, decide_false] <;> rfl
def modQ : Modulus := ⟨.Residue, .F, mldsa.ring.Q, SUMS, 23#usize, QUOTIENT_BITS⟩
def modP : Modulus := ⟨.Short, .P26, fp.MOD, SHORT_SUMS, 10#usize, SHORT_QUOTIENT_BITS⟩
theorem moduli0 : Array.index_usize MODULI 0#usize = ok modQ := by
  refine eq_ok ?_
  step as ⟨r, hr⟩
  simp only [hr, MODULI]; rfl
theorem moduli1 : Array.index_usize MODULI 1#usize = ok modP := by
  refine eq_ok ?_
  step as ⟨r, hr⟩
  simp only [hr, MODULI]; rfl
theorem check0 : modQ.check = .F := rfl
theorem check1 : modP.check = .P26 := rfl
theorem linked_eq (h : Sound c n) (ring : Ring) : Plan.linked c.plan ring = ok (decide (ring = .F ∧ c.plan.ties.val ≠ []),
    decide (ring = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val)) := by
  unfold Plan.linked Plan.linked_loop0
  refine range_eq _ (fun k => (decide (ring = .F ∧ 0 < k),
    decide (ring = .F ∧ ∃ t ∈ c.plan.ties.val.take k, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.ties.val.length := by simpa using hi
    obtain ⟨w, ew, hw⟩ := h.ties _ (mem_at hi)
    simp only [Plan.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair, modulus_eq h i hi, moduli0, check0, ringEq_eq, exists_take hi]
    by_cases r : program.Ring.F = ring
    · subst r
      have inner (b : Bool) : Plan.linked_loop0_loop0 ⟨0#usize, (c.plan.ties.val[i.val]!).len⟩ c.plan.nodes c.plan.ties b i =
          ok (b || decide (0 < (node c.plan w.val).slot.val)) := by
        unfold Plan.linked_loop0_loop0
        refine range_eq _ (fun k => b || decide (0 < k ∧ 0 < (node c.plan w.val).slot.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro j it it' _ hj e
          have hj : j.val = 0 := by simpa [ew, -List.getElem!_eq_getElem?_getD] using hj
          simp only [Plan.linked_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi]
          rw [idx _ _ (by rw [ew, hj]; simp), bind_tc_ok, ew, hj]
          simp only [List.getElem!_cons_zero, nodeAt c w hw, bind_tc_ok]
          simp [wire]
        · intro it it' e
          simp [Plan.linked_loop0_loop0.body, e, ew, -List.getElem!_eq_getElem?_getD]
      simp only [idx _ _ hi, bind_tc_ok, inner, decide_true, if_true]
      simp [ew, -List.getElem!_eq_getElem?_getD]
    · simp [r, Ne.symm r]
  · intro it it' e
    simp [Plan.linked_loop0.body, e, List.length_pos_iff]
/-- widens passes on firm programs alone, and notes the bits of their check ring. -/
theorem widens_eq (c : Program) : ∃ b, firm.Program.widens c =
    ok (c.plan.firm.isSome && b, { c with plan.firm := c.plan.firm.map ({ · with wide := c.wide.getD 0#usize }) }) := by
  have w (r k) : ∃ b, firm.within r k = ok b := by unfold firm.within; cases r <;> exact ⟨_, rfl⟩
  have o (s r k) : ∃ b, firm.opens_wide s r k = ok b := by
    unfold firm.opens_wide
    simp only [Forms.isOpen_eq, empty_eq, ringEq_eq, bind_tc_ok]
    cases s.ring <;> exact ⟨_, by simp only [bind_tc_ok]; rfl⟩
  choose w hw using w
  choose o ho using o
  have l0 (v k g) : firm.Program.widens_loop0 ⟨0#usize, v.len⟩ v k g = ok (g && v.val.all fun x => w x.ring k) := by
    unfold firm.Program.widens_loop0
    have := Forms.take_loop v.val (fun (it, x) => firm.Program.widens_loop0.body v k it x) (fun t => g && t.all fun x => w x.ring k) id v.len
      (by simp) (fun i it it' hi e => ?_) fun it it' s e => ?_
    · simpa using this
    · simp only [firm.Program.widens_loop0.body, e, bind_tc_ok, unc, idx _ _ hi, hw, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_assoc]
    · simp only [firm.Program.widens_loop0.body, e, bind_tc_ok]; rfl
  have l1 (v r k g) : firm.Program.widens_loop1 ⟨0#usize, v.len⟩ v r k g = ok (g && v.val.all fun x => o x r k) := by
    unfold firm.Program.widens_loop1
    have := Forms.take_loop v.val (fun (it, x) => firm.Program.widens_loop1.body v r k it x) (fun t => g && t.all fun x => o x r k) id v.len
      (by simp) (fun i it it' hi e => ?_) fun it it' s e => ?_
    · simpa using this
    · simp only [firm.Program.widens_loop1.body, e, bind_tc_ok, unc, idx _ _ hi, ho, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_assoc]
    · simp only [firm.Program.widens_loop1.body, e, bind_tc_ok]; rfl
  have u : core.option.Option.unwrap_or c.wide 0#usize = c.wide.getD 0#usize := by cases c.wide <;> rfl
  unfold firm.Program.widens
  simp only [lift, bind_tc_ok, l0, l1, u, core.option.Option.is_some]
  generalize List.all _ _ = x
  generalize List.all _ _ = y
  refine ⟨x && y && decide (c.wide.getD 0#usize ≤ 22#usize), ?_⟩
  cases c.plan.firm <;> cases x <;> cases y <;> simp
theorem widens_plain (h : c.plan.firm = none) : firm.Program.widens c = ok (false, c) := by
  obtain ⟨b, e⟩ := widens_eq c
  rw [e, h, Option.isSome_none, Bool.false_and, Option.map_none, ← h]
/-- A loop that raises a flag at each entry with p. -/
theorem any_eq {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (p : α → Prop) (s : Bool)
    (hs : ∀ (i : Usize) it it' x, i.val < v.val.length → nextOf it = ok (some i, it') →
      body (it, x) = ok (.cont (it', x || decide (p v.val[i.val]!))))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, v.len⟩, s) = ok (s || decide (∃ x ∈ v.val, p x)) :=
  range_eq body (fun k => s || decide (∃ x ∈ v.val.take k, p x)) _ _ _ _ (by simp) (by simp)
    (fun i it it' _ hi e => by
      have hi : i.val < v.val.length := by simpa using hi
      rw [hs i it it' _ hi e]; simp only [exists_take hi, Bool.decide_or, Bool.or_assoc])
    fun it it' e => by rw [hd it it' _ e]; simp
theorem later_any {a b : Bool} (e : Plan.linked c.plan .F = ok (a, b)) : Program.later c = ok (decide (c.plan.run ∨ c.follows ∨
    (∃ x ∈ c.plan.nodes.val, x.ring = .Short ∨ x.ring = .P26 ∨ x.op = .Zero ∨ ∃ l u, x.op = .Pick l u) ∨
    (∃ s ∈ c.plan.steps.val, s.dot ≠ none ∨ s.parts.val ≠ [] ∨ s.also.val ≠ []) ∨ (∃ t ∈ c.plan.ties.val, 1 < t.val.length) ∨ b = true)) := by
  unfold Program.later Program.later_loop0 Program.later_loop1 Program.later_loop2
  dsimp only
  rw [any_eq _ _ (fun x : Node => x.ring = .Short ∨ x.ring = .P26 ∨ x.op = .Zero ∨ ∃ l u, x.op = .Pick l u) _ (fun i it it' y hi z => ?_) fun it it' y z => ?_,
    bind_tc_ok, any_eq _ _ (fun s : Step => s.dot ≠ none ∨ s.parts.val ≠ [] ∨ s.also.val ≠ []) _ (fun i it it' y hi z => ?_) fun it it' y z => ?_,
    bind_tc_ok, any_eq _ _ (fun t : alloc.vec.Vec Wire => 1 < t.val.length) _ (fun i it it' y hi z => ?_) fun it it' y z => ?_, bind_tc_ok, e, bind_tc_ok, unc]
  · simp only [Bool.decide_or, Bool.decide_coe, Bool.or_assoc]
    congr!
  · simp only [Program.later_loop2.body, z, bind_tc_ok, unc, idx _ _ hi]
    simp [-List.getElem!_eq_getElem?_getD]
    congr!
  · simp only [Program.later_loop2.body, z, bind_tc_ok, unc]
  · simp only [Program.later_loop1.body, z, bind_tc_ok, unc, idx _ _ hi, empty_eq]
    generalize c.plan.steps.val[i.val]! = s
    cases s.dot <;> simp
  · simp only [Program.later_loop1.body, z, bind_tc_ok, unc]
  · simp only [Program.later_loop0.body, z, bind_tc_ok, unc, idx _ _ hi]
    generalize c.plan.nodes.val[i.val]! = x
    cases x.ring <;> cases x.op <;> simp
  · simp only [Program.later_loop0.body, z, bind_tc_ok, unc]
theorem rings_eq (v : alloc.vec.Vec Node) : Program.unmixed_loop ⟨0#usize, v.len⟩ v false =
    ok (decide (∃ x ∈ v.val, ¬ (PlainRing x.ring ∨ x.ring = .Short ∨ x.ring = .P26))) := by
  unfold Program.unmixed_loop
  rw [any_eq _ _ (fun x : Node => ¬ (PlainRing x.ring ∨ x.ring = .Short ∨ x.ring = .P26)) _ (fun i it it' y hi z => ?_) fun it it' y z => ?_,
    Bool.false_or]
  · congr!
  · simp only [Program.unmixed_loop.body, z, bind_tc_ok, unc, idx _ _ hi]
    generalize v.val[i.val]! = x
    cases x.ring <;> simp [PlainRing]
  · simp only [Program.unmixed_loop.body, z, bind_tc_ok, unc]
theorem unpacked_eq (c : Program) : Program.unpacked c = ok (decide (Unpacked c.plan)) := by
  unfold Program.unpacked Program.unpacked_loop0 Program.unpacked_loop1
  dsimp only
  rw [any_eq _ _ IsPicks _ (fun i it it' y hi z => ?_) fun it it' y z => ?_, bind_tc_ok,
    any_eq _ _ (fun s : Step => s.form.isSome ∧ s.packed = none ∧ s.senders = c.plan.parties.preparers ∧
      (s.ring = .Bit ∨ (∃ n, s.ring = .Z n) ∨ s.ring = .Residue ∧ s.kind = .Open)) _ (fun i it it' y hi z => ?_) fun it it' y z => ?_]
  · exact congrArg ok (Bool.eq_iff_iff.2 (by simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]; rfl))
  · simp only [Program.unpacked_loop1.body, z, bind_tc_ok, unc, idx _ _ hi, Forms.isOpen_eq, ringEq_eq]
    generalize c.plan.steps.val[i.val]! = s
    cases s.ring <;> cases s.form <;> cases s.packed <;> simp [and_comm]
  · simp only [Program.unpacked_loop1.body, z, bind_tc_ok, unc]
  · simp only [Program.unpacked_loop0.body, z, bind_tc_ok, unc, idx _ _ hi, ringEq_eq]
    congr 4
    exact Bool.eq_iff_iff.2 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl)
  · simp only [Program.unpacked_loop0.body, z, bind_tc_ok, unc]
theorem fitLoose_any (V : Valid c.plan.terms) {p : Prop} [Decidable p] (e : Program.later c = ok (decide p)) : Program.fit_loose c =
    ok (need c (c.plan.terms.slots.val = 1 ∨ (∀ s ∈ c.plan.steps.val, ∀ v, s.kind ≠ .Loose v) ∨ ¬ p ∧ ¬ Unpacked c.plan)) := by
  unfold Program.fit_loose Program.fit_loose_loop
  dsimp only
  rw [e, bind_tc_ok, unpacked_eq, bind_tc_ok, any_eq _ _ (fun s : Step => ∃ v, s.kind = .Loose v) _ (fun i it it' y hi z => ?_) fun it it' y z => ?_, bind_tc_ok, need_eq]
  · refine congrArg ok (need_congr _ ?_)
    have one := V.2.2.2.2.1
    have : c.plan.terms.slots > 1#usize ↔ ¬ c.plan.terms.slots.val = 1 := by
      rw [gt_iff_lt, UScalar.lt_equiv]; show 1 < _ ↔ _; omega
    simp only [Bool.false_or, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, this, ← not_or]
    generalize (p ∨ Unpacked c.plan) = p
    refine ⟨fun x => ?_, fun x ⟨⟨⟨s, hs, v, e⟩, hp⟩, a⟩ => x.elim a fun y => y.elim (fun z => z s hs v e) fun z => z hp⟩
    by_contra y
    push_neg at y
    exact x ⟨⟨y.2.1, y.2.2⟩, y.1⟩
  · simp only [Program.fit_loose_loop.body, z, bind_tc_ok, unc, idx _ _ hi]
    generalize c.plan.steps.val[i.val]! = s
    cases s.kind <;> simp
  · simp only [Program.fit_loose_loop.body, z, bind_tc_ok, unc]
/-- No zeros, and no tie above slot 0. -/
def Early (P : Plan) : Prop := (∀ n ∈ P.nodes.val, n.op ≠ .Zero) ∧ ∀ t ∈ P.ties.val, ∀ w ∈ t.val, (node P w.val).slot.val = 0
theorem later_eq (h : Sound c n) : Program.later c = ok (decide (¬ Early c.plan)) := by
  rw [later_any (linked_eq h .F)]
  refine congrArg ok (decide_eq_decide.2 ?_)
  have a : (∃ x ∈ c.plan.nodes.val, x.ring = .Short ∨ x.ring = .P26 ∨ x.op = .Zero ∨ ∃ l u, x.op = .Pick l u) ↔
      ∃ x ∈ c.plan.nodes.val, x.op = .Zero := exists_congr fun x => and_congr_right fun hx => by
    obtain ⟨r, -, -, -, o⟩ := h.nodes x hx
    revert r o
    obtain ⟨ring, _, _, _, _, _, _, op⟩ := x
    rintro ((rfl | rfl | rfl | rfl) | ⟨k, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl) o <;> cases op <;> first | exact o.elim | simp
  have b : ¬ ∃ s ∈ c.plan.steps.val, s.dot ≠ none ∨ s.parts.val ≠ [] ∨ s.also.val ≠ [] := fun ⟨s, hs, x⟩ => by
    obtain ⟨-, a, b, d, -⟩ := h.steps s hs
    simp [a, b, d] at x
  have d : ¬ ∃ t ∈ c.plan.ties.val, 1 < t.val.length := fun ⟨t, ht, x⟩ => by
    obtain ⟨w, ew, -⟩ := h.ties t ht
    simp [ew] at x
  rw [a, eq_false b, eq_false d, h.modes.1, h.modes.2.2.1, Early, not_and_or]
  simp [Nat.pos_iff_ne_zero]
theorem unmixed_eq (h : Sound c n) : Program.unmixed c = ok (need c ((∀ n ∈ c.plan.nodes.val, PlainRing n.ring) ∨ Early c.plan)) := by
  have a : (∃ x ∈ c.plan.nodes.val, ¬ (PlainRing x.ring ∨ x.ring = .Short ∨ x.ring = .P26)) ↔ ¬ ∀ x ∈ c.plan.nodes.val, PlainRing x.ring := by
    simp only [not_forall, exists_prop]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rcases (h.nodes x hx).1 with (r | r | r | r) | ⟨k, r | r, -⟩ | r | r | r | r <;> simp [r, PlainRing]
  unfold Program.unmixed
  simp only [later_eq h, rings_eq, a, bind_tc_ok, need_eq, decide_eq_true_eq, widens_plain h.kind.1]
  split <;> rename_i x <;> simp only [bind_tc_ok, unc, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, if_false] <;>
    refine congrArg ok (need_congr _ ?_)
  · simp [x]
  · exact iff_of_true (by simp) (.inl (not_not.1 x))
theorem fitLoose_eq (h : Sound c n) : Program.fit_loose c =
    ok (need c ((c.plan.terms.slots.val = 1 ∨ ∀ s ∈ c.plan.steps.val, ∀ v, s.kind ≠ .Loose v) ∨ Early c.plan ∧ ¬ Unpacked c.plan)) := by
  rw [fitLoose_any h.terms (later_eq h), not_not, or_assoc]
theorem deals_eq (h : Sound c n) (U : U32) (m : Usize) :
    Plan.deals c.plan U m = ok (decide (m.val = 0 ∧ ∃ x ∈ c.plan.numbers.val, U.val.testBit (x.owner.val % 32))) := by
  unfold Plan.deals Plan.deals_loop
  refine range_eq _ (fun k => decide (m.val = 0 ∧ ∃ x ∈ c.plan.numbers.val.take k, U.val.testBit (x.owner.val % 32))) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.numbers.val.length := by simpa using hi
    have hm := (h.numbers _ (mem_at hi)).1
    have hb : (word ((c.plan.numbers.val[i.val]!).owner.val % 32)).val < 32 := by rw [mod32_val]; omega
    simp only [Plan.deals_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, mod32, shr_eq _ _ hb, lift, bit_one_iff, mod32_val, exists_take hi]
    have : (c.plan.numbers.val[i.val]!).modulus = m ↔ m.val = 0 := by rw [UScalar.eq_equiv, hm, eq_comm]
    simp only [this]
    by_cases a : U.val.testBit ((c.plan.numbers.val[i.val]!).owner.val % 32) <;> by_cases b : m.val = 0 <;>
      simp [a, b, -List.getElem!_eq_getElem?_getD]
  · intro it it' e
    simp [Plan.deals_loop.body, e]
/-- The form is x times x plus x. -/
def Squares (f : Form) : Prop := ∃ x, f.products.val = [(x, x)] ∧ f.linear = some x ∧ f.star = none
theorem squares_eq (f : Form) : Form.squares f = ok (decide (Squares f)) := by
  unfold Form.squares Squares
  by_cases e : f.products.len = 1#usize
  · have l1 : f.products.val.length = 1 := by simpa using congrArg UScalar.val e
    obtain ⟨⟨a, b⟩, ep⟩ := List.length_eq_one_iff.1 l1
    have l : (0#usize : Usize).val < f.products.val.length := by simp [l1]
    simp only [if_pos e, bind_tc_ok, uncurry_eq, idx _ _ l, wireEq_eq, ep]
    cases f.star <;> cases f.linear <;> by_cases q : a = b <;>
      simp [q, core.option.Option.is_none, core.option.Option.Insts.CoreCmpPartialEqOption.eq, wireEq_eq, eq_comm]
    all_goals exact fun x y z => absurd (y.symm.trans z) q
  · have : ¬ ∃ x, f.products.val = [(x, x)] ∧ f.linear = some x ∧ f.star = none := fun ⟨x, y, _⟩ =>
      e (UScalar.eq_of_val_eq (by simp [y]))
    simp [if_neg e, this]
theorem reads_eq (f : Form) (m : Slice Bool) (p : ℕ → Prop) (hm : ∀ w ∈ reads f, w < m.val.length ∧ m.val[w]! = decide (p w)) :
    Form.reads f m = ok (decide (∃ w ∈ reads f, p w)) := by
  have at' (w : Usize) (h : w.val ∈ reads f) : Slice.index_usize m w = ok (decide (p w.val)) := by rw [sidx _ _ (hm _ h).1, (hm _ h).2]
  have l : Form.reads_loop ⟨0#usize, f.products.len⟩ f.products m false = ok (decide (∃ x ∈ f.products.val, p x.1.val ∨ p x.2.val)) := by
    unfold Form.reads_loop
    refine range_eq _ (fun k => decide (∃ x ∈ f.products.val.take k, p x.1.val ∨ p x.2.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' _ hi e
      have hi : i.val < f.products.val.length := by simpa using hi
      have a := at' (f.products.val[i.val]!).1
        (mem_reads (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨_, mem_at hi, by simp⟩))
      have b := at' (f.products.val[i.val]!).2
        (mem_reads (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨_, mem_at hi, by simp⟩))
      simp only [Form.reads_loop.body, e, bind_tc_ok, uncurry_eq, idx _ _ hi, a, b, exists_take hi]
      by_cases q : p (f.products.val[i.val]!).1.val <;> simp [q, -List.getElem!_eq_getElem?_getD]
    · intro it it' e
      simp [Form.reads_loop.body, e]
  have all : (∃ w ∈ reads f, p w) ↔ ((∃ x ∈ f.products.val, p x.1.val ∨ p x.2.val) ∨ ∃ a ∈ f.linear, p a.val) ∨
      ∃ x ∈ f.star, p x.1.val ∨ p x.2.val := by
    simp only [reads, formWires, starWires, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList, List.mem_cons,
      List.not_mem_nil, or_false, Option.mem_def]
    grind
  unfold Form.reads
  simp only [l, bind_tc_ok, all]
  have a1 : ∀ a ∈ f.linear, Slice.index_usize m a = ok (decide (p a.val)) := fun a ha => at' a (mem_reads (by simp [formWires, Option.mem_def.1 ha]))
  have a2 : ∀ x ∈ f.star, Slice.index_usize m x.1 = ok (decide (p x.1.val)) ∧ Slice.index_usize m x.2 = ok (decide (p x.2.val)) :=
    fun x hx => ⟨at' _ (mem_reads' (by simp [starWires, Option.mem_def.1 hx])), at' _ (mem_reads' (by simp [starWires, Option.mem_def.1 hx]))⟩
  simp only [Bool.decide_or]
  generalize decide (∃ x ∈ f.products.val, p x.1.val ∨ p x.2.val) = A
  clear all
  generalize f.linear = y at *
  generalize f.star = z at *
  rcases y with _ | a <;> rcases z with _ | ⟨x, s⟩
  · simp
  · by_cases q : p x.val <;> simp [(a2 _ rfl).1, (a2 _ rfl).2, q]
  · simp [a1 _ rfl]
  · by_cases q : p x.val <;> simp [a1 _ rfl, (a2 _ rfl).1, (a2 _ rfl).2, q]
/-- The wires among l that read w modulo 2, and whether w lies under the mask of a place in l. -/
def lowsOf (l : List Node) (w : ℕ) : ℕ := (l.filter fun x => ∃ a, x.op = .Low a ∧ a.val = w).length
def Marked (P : Plan) (l : List Step) (w : ℕ) : Prop := ∃ s ∈ l, ∃ a ∈ s.mask, ∃ b, (node P a.val).op = .Low b ∧ b.val = w
theorem lowsOf_eq (l : List Node) (w : Usize) : lowsOf l w.val = (l.filter (·.op = .Low w)).length :=
  congrArg List.length (List.filter_congr fun x _ => decide_eq_decide.2
    ⟨fun ⟨a, e, q⟩ => UScalar.eq_of_val_eq q ▸ e, fun e => ⟨w, e, rfl⟩⟩)
theorem serve_iff (P : Plan) : ServeOnce P ↔ (∀ w, Marked P P.steps.val w → lowsOf P.nodes.val w = 1) ∧
    ∀ L ∈ P.lines.val, L.public.isSome ∧ Squares L.form ∨ ¬ ∃ w ∈ reads L.form, Marked P P.steps.val w := by
  constructor
  · refine fun h => ⟨?_, fun L hL => or_iff_not_imp_right.2 fun x => ?_⟩
    · rintro _ ⟨s, hs, a, ha, b, e, rfl⟩
      rw [lowsOf_eq]; exact (h s hs a ha b e).1
    · obtain ⟨_, hw, s, hs, a, ha, b, e, rfl⟩ := not_not.1 x
      exact (h s hs a ha b e).2 L hL hw
  · exact fun h s hs a ha w e => ⟨lowsOf_eq _ w ▸ h.1 _ ⟨s, hs, a, ha, w, e, rfl⟩,
      fun L hL hw => (h.2 L hL).resolve_right (not_not.2 ⟨_, hw, s, hs, a, ha, w, e, rfl⟩)⟩
theorem set_get {α : Type} [Inhabited α] (l : List α) {i : ℕ} (hi : i < l.length) (x : α) (w : ℕ) :
    (l.set i x)[w]! = if w = i then x else l[w]! := by
  split
  · subst w; simp [hi]
  · simp [List.getElem?_set_ne (Ne.symm ‹_›)]
theorem masks_eq (h : Sound c n) (hn : n < 2 ^ 31) : Program.masks_serve_once c = ok (decide (ServeOnce c.plan)) := by
  have hl := h.lengths.1
  obtain ⟨lows, e1, hz⟩ := spec_imp_exists (fromElem_spec core.clone.CloneI32 0#i32 rfl c.plan.nodes.len)
  obtain ⟨masks, e2, hm⟩ := spec_imp_exists (fromElem_spec core.clone.CloneBool false rfl c.plan.nodes.len)
  have low {w : ℕ} (hw : w < c.plan.nodes.val.length) {a : Usize} (e : (node c.plan w).op = .Low a) : a.val < c.plan.nodes.val.length := by
    have := (h.wire hw).2.2.2.2; rwa [e] at this
  obtain ⟨ls, l0, n0, v0⟩ := spec_imp_exists (show Program.masks_serve_once_loop0 ⟨0#usize, c.plan.nodes.len⟩ c.plan.nodes lows ⦃ r =>
      r.val.length = c.plan.nodes.val.length ∧ ∀ w < c.plan.nodes.val.length, (r.val[w]!).val = lowsOf c.plan.nodes.val w ⦄ by
    unfold Program.masks_serve_once_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec I32) => r.val.length = c.plan.nodes.val.length ∧
      ∀ w < c.plan.nodes.val.length, (r.val[w]!).val = lowsOf (c.plan.nodes.val.take k) w) _ _ _ _ (by simp)
      ⟨by simp [hz], fun w hw => by simp [hz, hw, lowsOf]⟩ ?_ ?_
    · rintro i it it' r hi e ⟨r1, r2⟩
      have hi : i.val < c.plan.nodes.val.length := by simpa using hi
      have nx (w : ℕ) : lowsOf (c.plan.nodes.val.take (i.val + 1)) w = lowsOf (c.plan.nodes.val.take i.val) w +
          if ∃ a, (node c.plan i.val).op = .Low a ∧ a.val = w then 1 else 0 := by
        rw [List.take_succ_eq_append_getElem hi, node_eq hi, lowsOf, List.filter_append, List.length_append, List.filter_singleton]
        split <;> simp [*, lowsOf]
      simp only [Program.masks_serve_once_loop0.body, e, bind_tc_ok, uncurry_apply_pair, nodeAt c i hi, wire]
      cases hx : (node c.plan i.val).op
      case Low a =>
        have ha := low hi hx
        have b : lowsOf (c.plan.nodes.val.take i.val) a.val ≤ i.val := (List.length_filter_le ..).trans (by simp)
        have := r2 _ ha
        simp only [idxMut r a (r1 ▸ ha), bind_tc_ok, uncurry_apply_pair]
        step as ⟨y, hy⟩
        have lv : (vec (r.val.set a.val y)).val = _ := vec_val (by simp; omega)
        refine ⟨_, rfl, by simp [lv, r1], fun w hw => ?_⟩
        rw [lv, set_get _ (r1 ▸ ha), nx, hx]
        by_cases q : w = a.val
        · subst q; simp [hy, ← this]
        · have : ¬ ∃ b, Op.Low a = .Low b ∧ b.val = w := fun ⟨b, x, y⟩ => q (by cases x; exact y.symm)
          rw [if_neg q, if_neg this, r2 w hw]; rfl
      all_goals exact (spec_ok _).2 ⟨_, rfl, r1, fun w hw => by rw [nx, hx, r2 w hw]; simp⟩
    · rintro it it' r e ⟨r1, r2⟩
      simp only [Program.masks_serve_once_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, r1, by simpa using r2⟩)
  obtain ⟨⟨ms, good⟩, l1, n1, v1, g1⟩ := spec_imp_exists (show Program.masks_serve_once_loop1 ⟨0#usize, c.plan.steps.len⟩ c.plan.nodes
      c.plan.steps ls masks true ⦃ r => r.1.val.length = c.plan.nodes.val.length ∧
        (∀ w < c.plan.nodes.val.length, r.1.val[w]! = decide (Marked c.plan c.plan.steps.val w)) ∧
        r.2 = decide (∀ w, Marked c.plan c.plan.steps.val w → lowsOf c.plan.nodes.val w = 1) ⦄ by
    unfold Program.masks_serve_once_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec Bool × Bool) => r.1.val.length = c.plan.nodes.val.length ∧
      (∀ w < c.plan.nodes.val.length, r.1.val[w]! = decide (Marked c.plan (c.plan.steps.val.take k) w)) ∧
      r.2 = decide (∀ w, Marked c.plan (c.plan.steps.val.take k) w → lowsOf c.plan.nodes.val w = 1)) _ _ _ _ (by simp)
      ⟨by simp [hm], fun w hw => by simp [hm, hw, Marked], by simp [Marked]⟩ ?_ ?_
    · rintro i it it' ⟨r, g⟩ hi e ⟨r1, r2, r3⟩
      dsimp only at r1 r2 r3
      have hi : i.val < c.plan.steps.val.length := by simpa using hi
      have hs := (h.steps _ (mem_at hi)).2.2.2.2
      have nx (w : ℕ) : Marked c.plan (c.plan.steps.val.take (i.val + 1)) w ↔ Marked c.plan (c.plan.steps.val.take i.val) w ∨
          ∃ a ∈ (c.plan.steps.val[i.val]!).mask, ∃ b, (node c.plan a.val).op = .Low b ∧ b.val = w := exists_take hi _
      simp only [Program.masks_serve_once_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi]
      cases hk : (c.plan.steps.val[i.val]!).mask with
      | none =>
        simp only [hk] at nx
        exact (spec_ok _).2 ⟨_, rfl, r1, by simpa [nx] using r2, by simpa [nx] using r3⟩
      | some a =>
        simp only [nodeAt c a (hs a hk), bind_tc_ok, wire]
        simp only [hk, Option.mem_def, Option.some.injEq, exists_eq_left'] at nx
        cases hx : (node c.plan a.val).op
        case Low b =>
          have hb := low (hs a hk) hx
          simp only [hx, Op.Low.injEq, exists_eq_left'] at nx
          have lv : (vec (r.val.set b.val true)).val = _ := vec_val (by simp; omega)
          have one : ls.val[b.val]! = 1#i32 ↔ lowsOf c.plan.nodes.val b.val = 1 := by
            rw [IScalar.eq_equiv, v0 _ hb]; simp
          simp only [idxMut r b (r1 ▸ hb), idx ls b (n0 ▸ hb), bind_tc_ok, uncurry_apply_pair]
          refine (spec_ok _).2 ⟨_, rfl, by simp [lv, r1], fun w hw => ?_, ?_⟩
          · dsimp only
            rw [lv, set_get _ (r1 ▸ hb), nx]
            by_cases q : w = b.val
            · simp [q]
            · simp [q, Ne.symm q, r2 w hw, -List.getElem!_eq_getElem?_getD]
          · simp only [r3, nx, one, or_imp, forall_and, forall_eq', Bool.decide_and]
        all_goals exact (spec_ok _).2 ⟨_, rfl, r1, by simpa [nx, hx] using r2, by simpa [nx, hx] using r3⟩
    · rintro it it' ⟨r, g⟩ e hr
      simp only [Program.masks_serve_once_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩)
  dsimp only at n1 v1 g1
  unfold Program.masks_serve_once
  simp only [e1, e2, bind_tc_ok, l0, l1, uncurry_apply_pair, serve_iff, Bool.decide_and, ← g1]
  unfold Program.masks_serve_once_loop2
  refine range_eq _ (fun k => good && decide (∀ L ∈ c.plan.lines.val.take k,
    L.public.isSome ∧ Squares L.form ∨ ¬ ∃ w ∈ reads L.form, Marked c.plan c.plan.steps.val w)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    obtain ⟨-, -, -, -, b, -⟩ := h.lines _ (mem_at hi)
    have := reads_eq (c.plan.lines.val[i.val]!).form ms.deref (Marked c.plan c.plan.steps.val) fun w hw => by
      rw [show ms.deref.val = ms.val by simp [alloc.vec.Vec.deref]]; exact ⟨n1 ▸ b w hw, v1 w (b w hw)⟩
    simp only [Program.masks_serve_once_loop2.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, squares_eq, this,
      List.take_succ_eq_append_getElem hi, List.forall_mem_append, List.forall_mem_singleton, ← getElem!_pos c.plan.lines.val i.val hi,
      core.option.Option.is_some, Bool.decide_and, Bool.and_assoc, Bool.decide_or, decide_not, Bool.decide_coe, Bool.decide_eq_true]
  · intro it it' e
    simp [Program.masks_serve_once_loop2.body, e]

end Refine.SeedEngine.Batch.Build.Code
