import Refine.SeedEngineFirm.Proof.BuiltRules.Rows
import Refine.SeedEngineFirm.Proof.Builder.Built
/-! # Each call that names no line anew -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open seed_engine.program.audit (Taken)
open Build (wire head Panel IsBits)
variable {c d : Program} {m n : ℕ} {L : List Line}

theorem Copies.of {also} (h : Copies c also) (ok : d.refused = false → c.refused = false) (e : d.plan = c.plan := by rfl) : Copies d also :=
  fun x => e ▸ h (ok x)
theorem copies_of (S : Sound c n) (also) : Copies c also := fun ok => .inr (S.ruled ok).1.regions.copied
theorem has_lt {w : ℕ} (h : Has c w) : w < c.plan.nodes.val.length := h.held.lt
theorem at_bits {a : Wire} {k} (h : Has c a.val) (y : IsBits c a k) : At c.plan c.slot a.val :=
  ⟨has_lt h, y.2.2.elim (fun e => e.trans (by rw [y.1]; exact Build.slotOf_bit ..)) id⟩
theorem audit_onFirm {f : firm.Firm → firm.Firm} (hf : ∀ F, (f F).audit = F.audit) (h : IsAudit c.plan) : IsAudit (onFirm f c).plan :=
  let ⟨F, a, b⟩ := h; ⟨f F, congrArg (Option.map f) a, (hf F).trans b⟩
theorem Neat.onFirm (a : Neat c d m L) (f : firm.Firm → firm.Firm) (hf : ∀ F, (f F).audit = F.audit := by exact fun _ => rfl) :
    Neat c (onFirm f d) m L := a.same id (audit_onFirm hf)
theorem Neat.bits (a : Neat c c m []) (hm : m + 40 < 2 ^ 32) {p : Prop} {k r U op}
    (h : p → (∀ w ∈ operands op, At c.plan c.slot w) ∧ ∀ V, op = .OfSet V → (members V.val).card ≤ c.plan.terms.f.val) :
    Called c (Build.newNode .Bit k r U op (Build.need c p)).2 :=
  ((a.need p).addNode _ (fun ok => let y := h ((need_refused ..).1 ok).2
    ⟨fun w hw => ⟨(y.1 w hw).1, (y.1 w hw).2.trans (Build.slotOf_bit _).symm⟩, y.2⟩) hm).called
theorem formAt_none {P : Plan} {s : Step} (h : s.form = none) : FormAt P s := by simp [FormAt, h]
theorem Neat.under (a : Neat c c m []) (f U) : Neat c (under' c f U) m [] := (a.need _).same

variable (S : Sound c n)
include S
theorem present_under {f} (y : Named c f) (U) : Present (under' c f U) f := by
  refine ⟨fun w hw => has_lt (y.2 w (List.mem_append_left _ hw)), fun ok sh ⟨k, r⟩ w hw => ⟨has_lt (y.2 w (List.mem_append_right _ hw)), ?_⟩⟩
  obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨⟨p, r2, r1⟩, here⟩ := ((need_refused ..).1 ok).2.1.2 a (Option.mem_toList.1 ha)
  have m : (formWires f)[0]! ∈ formWires f := mem_get (List.length_pos_iff.2 y.1)
  have lt := has_lt (y.2 _ (List.mem_append_left _ m))
  have := S.firm.lengths.1; have := S.small
  have z := (sh _ m).2.2.1
  unfold Full.Here wire at z
  rw [word_val (by omega)] at z
  change (head c f).ring = _ at r
  change (head c f).slot = slotOf _ (head c f).ring ∨ (head c f).slot = c.slot at z
  change (node c.plan w).slot = (head c f).slot
  rw [r] at z r1 r2
  have one (v : Wire) (hv : v ∈ [a.1, a.2]) (e : (wire c v).ring = .Z k) : (wire c v).slot = (head c f).slot :=
    ((here v hv).1.elim (·.trans (by rw [e]; simp [Build.slotOf])) id).trans (z.elim (·.trans (by simp [slotOf])) id).symm
  rcases List.mem_pair.1 hw with rfl | rfl
  exacts [one _ (by simp) (r1.resolve_right (by simp)).2.2.2.1, one _ (by simp) r2.2.1]
theorem called_late {e t : Usize} {on : Bool} (he : e.val < c.growth.ahead.val.length) : Called c (Full.lateAt e t on c).2 := by
  have h := S.firm
  have sm := S.small
  have ma := mem_get he
  obtain ⟨a1, a2, a3, a4, -⟩ := h.ahead _ ma
  have ms : step c.plan c.growth.ahead.val[e.val]!.place.val ∈ c.plan.steps.val := mem_get a1
  have y (ok : c.refused = false) : let a := c.growth.ahead.val[e.val]!; let s := step c.plan a.place.val
      Full.AheadFits c a ∧ s.ring = .Short ∧ a.dot.outer = s.count ∧ c.plan.run ≠ false := by
    obtain ⟨g, r, -⟩ := S.ruled ok
    have b := r.ahead _ ma
    have s1 := (h.steps _ ms).1
    obtain ⟨vr, vb, -, -, -, -, -, -, -, -, x9, x10, -⟩ := (g.steps _ a1).get (by omega)
    have d2 : (step c.plan _).count.val = _ := (x9 _ b.2.2.1).2.1
    rw [a2, a3, Nat.one_mul] at d2
    exact ⟨b, (x10 _ b.2.2.2.1).2.1, UScalar.eq_of_val_eq d2.symm, fun z => by simp [(g.batch z).2.2.1] at ma⟩
  unfold Full.lateAt Full.AheadFits at *
  dsimp only at y ⊢
  generalize c.growth.ahead.val[e.val]! = a at *
  generalize step c.plan a.place.val = s at *
  generalize hd : Build.need ({ c with slot := s.slot, packs := on, growth.ahead := _ } : Program) _ = d
  have b : Neat c d n [] := hd ▸ ((Neat.refl (few_of h)).same (e := { c with slot := s.slot, packs := on, growth.ahead := _ })).need _
  have e1 : d.plan = c.plan ∧ d.slot = s.slot := hd ▸ ⟨rfl, rfl⟩
  obtain ⟨l, r, t', ht, t1, t2, t3, t4, t5, t6⟩ := b.keepDot (x := a.inner) (e1.1 ▸ ⟨a4 _ (by simp), a4 _ (by simp)⟩) c.plan.parties.preparers t (by omega)
  generalize Full.keepDot a.inner c.plan.parties.preparers t d = Y at *
  have b' := (r.neat.same (e := { Y.2 with slot := c.slot, packs := c.packs })).addRow ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public,
    some s.slot, Build.ruled 39 ||| a.rule, some { a.dot with right.wire := Y.1 }, vec [], 0#usize⟩ (by omega)
  refine ⟨_, _, b', fun ok => ?_⟩
  obtain ⟨⟨b1, b2, b3, b4, -⟩, y2, y3, y4⟩ := y (b'.up.refused ok)
  refine ⟨?_, (absurd · y4)⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inr (.inl r.row), .inr (.inr (.inl ⟨s, b'.up.steps.subset ms, t', ht, _, b3, _, t1, by simp [b4], b2, rfl, vec_nil,
    ⟨y2.symm, y3, rfl, .inr ⟨b1, rfl, rfl⟩⟩, t2, t3, t4.trans b4.symm, t5, (t6 ok).trans e1.2⟩))⟩
theorem called_copy {P : Plan} {i : Usize} {t : Taken} (hx : (Call.copy P i t).Ok c) (hc : n + (Call.copy P i t).cost c < 2 ^ 31) :
    Called c (importLine P i.val (c, t)).2.1 := by
  obtain ⟨hP, run, et, au, hi, st, cp⟩ := hx
  simp only [Call.cost, Call.adds] at hc
  have h := S.firm
  have := h.lengths
  obtain ⟨s, K, a, M, e⟩ := import_parts (P := P) i.val c t ⟨by simp only; omega, by simp only; omega⟩
  generalize line P i.val = L at *
  obtain ⟨N, a1, a2, a3⟩ := a.nodes
  obtain ⟨l, a4, -, a5⟩ := a.wires
  have sm : s.1 = { c with plan.nodes := s.1.plan.nodes } := a.same.1
  have b : Neat c s.1 (n + N.length) [] := neat_plain (U := []) a1 (by rw [sm]; simp) (by rw [sm]) (by rw [sm]; simp) (by rw [sm])
    (by rw [sm]; exact ⟨rfl, rfl, id⟩) (by rw [sm]; exact id) (fun _ x hx => by obtain ⟨_, -, rfl⟩ := a3 x hx; exact nodeAt_of id) (few_of h) (by simp)
  have gv (u) (w) (hw : w ∈ rowWires { K with «public» := u }) : (node s.1.plan w).op = .Given := by
    have hw := mem_rowWires hw
    rw [show starWires K.form = [] from Full.stars_none (M.same.2.2.2.trans st), List.append_nil] at hw
    obtain ⟨x, y, o, rfl⟩ := M.wires hw
    unfold Img at o
    refine (List.mem_append.1 (a4 ▸ o)).elim (fun o => ?_) fun o => congrArg Node.op (a5 (x, y) o).2.2.2
    exact (b.up.nodes.2 _ (cp.wires _ o).2.1.1).1.trans (cp.wires _ o).2.2.2.2.2.1
  have no : c.plan.run ≠ false := by simp [S.modes.2 au]
  rw [e]
  split
  · have b' := b.addRow { K with «public» := none } (by omega)
    exact ⟨_, _, b', fun _ => ⟨by simpa using .inr (.inr (.inr ⟨b'.up.run.2.2 au, M.same.2.2.2.trans st, gv _, nofun⟩)), (absurd · no)⟩⟩
  · have b' := (b.addShown L.ring L.count 0#usize true (by omega)).addRow { K with «public» := some (addShown L.ring L.count 0#usize true s.1).1 } (by omega)
    refine ⟨_, _, b', fun _ => ⟨List.forall_mem_singleton.2 (.inr (.inr (.inr ⟨b'.up.run.2.2 au, M.same.2.2.2.trans st, gv _, ?_⟩))), (absurd · no)⟩⟩
    rintro _ ⟨⟩
    have := b.few.2.2.1
    show ((snoc s.1.plan.publics _).val[(word s.1.plan.publics.val.length).val]!).given = true
    rw [word_val (by omega), snoc_val _ (by omega), Build.getElem!_snoc]
theorem called_first (x : Build.Call) (hx : (Call.old (.first x)).Ok c) (no : ∀ w, x ≠ .output w) : Called c ((Call.old (.first x)).next c) := by
  have h := S.firm
  have sm := S.small
  have a := Neat.refl (few_of h)
  have cp := copies_of S
  have sl := h.slots_le.1
  have src : Unturned .Source := .inl rfl
  have back (p : Prop) (ok : (need c p).refused = false) := ((need_refused ..).1 ok).1
  have nm {f} (y : Named c f) (w) (hw : w ∈ formWires f) : w < c.plan.nodes.val.length := has_lt (y.2 w (List.mem_append_left _ hw))
  cases x <;> simp only [Call.next, Call.Ok, Full.Call.next, Build.Call.next] at hx ⊢
  case output w => exact absurd rfl (no w)
  case turnTo | factors => exact a.same.called
  case tie | numbers | checkRing => exact Neat.called (a.same fun y => (Bool.or_eq_false_iff.1 y).1)
  case source => exact ((a.need _).drawnIn (.inl rfl) _ _ _ _ _ (copies_zero _) (by omega)).called
  case paired =>
    unfold Full.paired; dsimp only; split
    exacts [(a.apart src _ _ _ _ (by omega)).called, ((a.apart src _ _ _ _ (by omega)).apart src _ _ _ _ (by omega)).called]
  case given => exact ((a.need _).addNode _ (fun _ => nodeAt_of id) (by omega)).called
  case ofSet => exact a.bits (by omega) fun y => ⟨nofun, by rintro _ ⟨⟩; exact y.2.le⟩
  case xor => exact a.bits (by omega) fun y => ⟨by simpa [operands] using ⟨at_bits hx.1 y.1, at_bits hx.2 y.2⟩, nofun⟩
  case not => exact a.bits (by omega) fun y => ⟨by simpa [operands] using at_bits hx y, nofun⟩
  case and | flip => exact a.bits (by omega) fun y => ⟨by simpa [operands] using at_bits hx.1 y.1, nofun⟩
  case concat l =>
    refine a.bits (by omega) fun y => ⟨fun w hw => ?_, nofun⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact at_bits (hx v (mem_vec hv)).1 (y v (mem_vec hv)).1
  case sumOf l _ =>
    refine a.bits (by omega) fun y => ⟨fun w hw => ?_, nofun⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact at_bits (hx.2 v (mem_vec hv)) (y v (mem_vec hv))
  case low w =>
    refine a.bits (by omega) fun ⟨⟨_, r⟩, _, r'⟩ => ⟨?_, nofun⟩
    simpa [operands] using show At c.plan c.slot w.val from ⟨has_lt hx, r'.elim (fun e => e.trans (by rw [r]; simp [Build.slotOf])) id⟩
  case zeros => exact (a.addNode _ (fun _ => by simp [NodeAt, operands]) (by omega)).called
  case givenPublic => exact (a.addShown _ _ _ _ (by omega)).called
  case input j r k t =>
    exact ((a.need _).maskedIn (bare t (.Input j) r k (Build.one j)) _ _ _ (copies_zero _) (fun _ => ⟨formAt_none rfl, nofun⟩) (by omega)).1.called
  case keep f U t =>
    exact let ⟨_, r⟩ := (a.under f U).keepIn (present_under S hx U) U (after' c f t) 0#u32 (copies_zero _) (by omega); (r.packed _).called
  case «open» f U t => exact let ⟨_, r, _⟩ := (a.under f U).opened (present_under S hx U) U (after' c f t) 1 (by omega); (r.packed _).called
  case keepUnder f U t w =>
    obtain ⟨p, e, y⟩ : ∃ p, (keepUnder f U t w c).2 = { underAt f U w p (after' c f t) (under' c f U) with packs := c.packs } ∧
      (p → Full.Shaped (under' c f U) f ∧ Panel (under' c f U) U (f.products.val ≠ []) ∧ c.slot = (head c f).slot) :=
      ⟨_, rfl, fun ⟨a, b, _, _, e, _⟩ => ⟨a, b, e⟩⟩
    obtain ⟨_, r⟩ := (a.under f U).underAt (present_under S hx.1 U) U (has_lt hx.2) (after' c f t) y (by omega)
    exact e ▸ (r.packed _).called
  case loose =>
    exact (((a.need _).drawnIn (.inr rfl) _ _ _ _ _ (copies_zero _) (by omega)).addStep _ rfl (by simp [gives, bare])
      (fun _ => ⟨by simp [bare], by simp [bare], formAt_none rfl⟩) (by omega)).called
  case sum => exact (a.told _ ⟨rfl, rfl, vec_nil⟩ (fun _ => formAt_none rfl) (by omega)).1.called
  case note => exact ((a.need _).told _ ⟨rfl, rfl, vec_nil⟩ (fun _ => formAt_none rfl) (by omega)).1.called
  case cut =>
    exact ((((a.need _).addShown _ _ _ _ (by omega)).addShown _ _ _ _ (by omega)).addStep _ rfl (by simp [gives, bare])
      (fun _ => ⟨by simp [bare], by simp [bare], formAt_none rfl⟩) (by omega)).called
  case claim f =>
    refine ⟨_, _, (a.need _).addRow ⟨(head c f).ring, (head c f).count, f, none, none, some c.slot, Build.ruled 2, none, vec [], 0#usize⟩ (by omega),
      fun ok => ?_⟩
    obtain ⟨-, y1, y2, -⟩ := (need_refused ..).1 ok
    refine ⟨?_, fun _ => ⟨le_rfl, by simp [New]⟩⟩
    simp only [List.nil_append, List.mem_singleton, forall_eq]
    refine .inl ⟨⟨y2, rfl, rfl⟩, rfl, vec_nil, _, rfl, fun w hw => ⟨nm hx w hw, ?_⟩⟩
    obtain ⟨z1, -, z2, -⟩ := y1 w hw
    have := nm hx w hw; have := h.lengths.1
    unfold Build.Here wire at z2
    rw [word_val (by omega), z1, y2] at z2
    exact z2.elim (·.trans (Build.slotOf_bit _)) id
  case sourceInAll k =>
    exact (neat_mapM (c := c) _ 80 (fun _ => True) (fun _ _ => True) (fun _ _ _ _ _ => id) (List.range c.plan.terms.slots.val) c n (.refl c) a.few
      trivial (by simp; omega) fun _ _ d _ _ u _ hk => ⟨(Neat.refl u).apart src _ _ _ _ hk, trivial, fun _ => trivial⟩).1.called
theorem called_next (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (no : (x ≠ .old .grow ∧ (∀ i π, x ≠ .old (.named i π)) ∧ ∀ u r, x ≠ .tally u r) ∧
    (∀ u, x ≠ .old (.tag u)) ∧ ∀ w, x ≠ .old (.first (.output w))) : Called c (x.next c) := by
  have h := S.firm
  have sm := S.small
  have a := Neat.refl (few_of h)
  have cp := copies_of S
  cases x
  case old x =>
    cases x
    case first x => exact called_first S x hx fun w e => no.2.2 w (by rw [e])
    case grow => exact absurd rfl no.1.1
    case named i π => exact absurd rfl (no.1.2.1 i π)
    case tag u => exact absurd rfl (no.2.1 u)
    case check => exact hx.elim
    case late e t => simp only [Call.next, late_eq]; exact called_late S hx
    all_goals simp only [Call.next, Call.Ok, Full.Call.next] at hx ⊢
    case follow | pack => exact a.same.called
    case tieParts => exact Neat.called (a.same fun y => (Bool.or_eq_false_iff.1 y).1)
    case picks => exact (a.addShown _ _ _ _ (by omega)).called
    case pick l _ =>
      refine ((a.need _).addNode _ (fun ok => ⟨fun w hw => ?_, fun _ e => by cases e⟩) (by omega)).called
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      exact at_bits (hx.1 v (mem_vec hv)) (((need_refused ..).1 ok).2 v (mem_vec hv))
    case keepIn f U t V =>
      exact let ⟨_, r⟩ := (a.under f U).keepIn (present_under S hx.1 U) U (after' c f t) V ((cp V).of fun y => ((need_refused ..).1 y).1) (by omega); (r.packed _).called
    case keepDot x U t =>
      obtain ⟨_, r, -⟩ := (a.same (e := { c with packs := c.packs && decide (Spans c (wire c x.left.wire).slot) })).keepDot (x := x)
        ⟨has_lt hx.1, has_lt hx.2⟩ U t (by omega)
      exact (r.packed _).called
    case openDot x o U t =>
      generalize hd : ({ c with packs := c.packs && decide (Spans c (wire c x.left.wire).slot) } : Program) = d
      have b : Neat c d n [] := hd ▸ a.same
      have hw : ∀ w ∈ x.left.wire :: x.right.wire :: o.toList, w.val < d.plan.nodes.val.length := by
        rw [← hd]; simpa using ⟨has_lt hx.1.1, has_lt hx.1.2, fun w hw => has_lt (hx.2 w hw)⟩
      have r := (b.need (Full.Dotted d x o ∧ Panel d U True ∧ Full.Lies d (Full.dotPlace d .Open x o U t))).openRow (s := Full.dotPlace d .Open x o U t)
        ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, vec_nil⟩ (fun ok => let z := ((need_refused ..).1 ok).2; (formAt_dot (d := d) hw z.1 z.2.1 .Open t).1) (by omega)
        (Build.ruled 1) d.«name».1
      subst hd
      exact (r.packed c.packs).called
    case openParts l U t =>
      obtain ⟨w, l, rfl⟩ := List.exists_cons_of_ne_nil hx.1
      refine Row.called (((a.need _).need _).openRow (f := lone (some w)) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, vec_nil⟩ (fun ok => ?_) (by omega) _ _)
      rintro _ ⟨⟩
      have z := ((need_refused ..).1 ok).2.1
      exact ⟨by simpa [Full.lone_wires, nats, dotWires, bare] using ⟨has_lt (hx.2 w List.mem_cons_self), rfl⟩,
        by simpa [lone, bare, Honest.decoded] using Nat.le_sub_one_of_lt (by simpa [Panel, Build.card] using z), fun _ => by simp [starWires, lone], nofun⟩
    case early L ψ μ r =>
      unfold Full.early
      dsimp only
      generalize hp : (c.plan.run = true ∧ _) = p
      generalize hs : ({ bare _ .Open _ _ _ with form := _, slot := _, dot := _, inner := _ } : Step) = s
      refine ((a.need p).told s (hs ▸ ⟨rfl, rfl, vec_nil⟩) (fun ok => ?_) (by omega)).1.same.called
      obtain ⟨ok, -, fo, -, y1, y2, -⟩ := hp ▸ (need_refused ..).1 ok
      have many := mt (S.rest ok).kind.senders.2.2.2.2.2.2 (by simp [fo])
      subst hs
      rintro _ ⟨⟩
      refine ⟨?_, ?_, fun _ => by simp [starWires, lone], fun _ => ⟨vec_nil, not_le.1 many⟩⟩
      · simpa [Full.lone_wires, nats, dotWires, Full.outerDot] using ⟨⟨has_lt hx.2.2, (y2.2.2.1 μ (by simp)).2.1⟩,
          ⟨has_lt hx.1, (y2.2.2.1 L.wire (by simp [Full.outerDot])).2.1⟩, ⟨has_lt hx.2.1.1, (y1.2.2.1 _ (by simp)).2.1⟩,
          has_lt hx.2.1.2, (y1.2.2.1 _ (by simp)).2.1⟩
      · simp only [Honest.decoded, bare, Build.card, Build.need] at many ⊢
        simp
        omega
  all_goals simp only [Call.next, Call.Ok] at hx ⊢
  case sourceIn => exact ((a.need _).drawnIn (.inl rfl) _ _ _ _ _ ((cp _).of fun y => ((need_refused ..).1 y).1) (by omega)).called
  case tieSum => exact Neat.called (Neat.onFirm ((a.need _).same fun y => (Bool.or_eq_false_iff.1 y).1) _)
  case bare w U t =>
    obtain ⟨_, r, -⟩ := ((a.need (c.plan.run ∧ (wire c w).ring = .Residue)).same (e := { need c _ with packs := false })).opened
      (present_lone (has_lt hx)) U t 1 (by omega)
    exact ((r.packed c.packs).then ((Neat.refl (r.packed c.packs).neat.few).onFirm _)).called
  case append => exact ((a.need _).onFirm _).called
  case tally u r => exact absurd rfl (no.1.2.2 u r)
  case copy => exact called_copy S hx hc

end Refine.SeedEngineFirm.Builder.Tidy
