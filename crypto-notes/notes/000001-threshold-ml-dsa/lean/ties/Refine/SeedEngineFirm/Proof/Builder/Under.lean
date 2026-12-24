import Refine.SeedEngineFirm.Proof.Builder.Turn
import Refine.SeedEngine.Proof.Full.Closed.Atoms
/-! # Places under a drawn bit, sources in further slots, and copies of lines -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Build (word vec snoc need wire head card told bare addNode addShown addStep word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Fine Held Formed Own Core Rest Unclosed Ruled Keeps' Marks Adds Even Wider From Packs Sendable fixedOf mem_get room lanesOf
  Appends Newer Plainly toldStep spent gives served_bit lineWires LineFits addRow get_left)
variable {c d : Program} {n m z : ℕ} {P : Plan}

theorem keeps_underAt (h : Firm c n) (hn : n < 2 ^ 31) (g : Core c) (r : Rest c) (u : Unclosed c) {f : Form} {after : Usize}
    (x : Sendable c f after) (U : U32) {w : Wire} (hw : Held c w.val) {p : Prop} (hp : f.products.val.length < cap) (ha : after.val + 1 < 2 ^ 31)
    (y : p → let s := Full.sends c .Kept f U after
      Full.Shaped c f ∧ Full.Lies c s ∧ s.ring = .Bit ∧ c.slot = s.slot ∧ (wire c w).count = s.count ∧ ∃ r i, (wire c w).op = .Drawn r i)
    (ok : (underAt f U w p after c).refused = false) : Keeps' c (underAt f U w p after c) := by
  unfold underAt Build.low Build.newNode at *
  simp only [Full.Closed.addLine_eq] at *
  generalize hq : (Build.Binary (wire (need c p) w).ring ∧ _) = q at *
  have rm := h.room
  have h0 := (h.need p).need q
  have b := h.wire hw.lt
  have fw := fun v hv => (x.wires.2 v (List.mem_append_left _ hv)).lt
  have hh := h.head x.wires.1 fw
  have rd := h.readyOf_le fw
  have e := h.sends_round fw .Kept U (after := after) (by omega)
  set s := Full.sends c .Kept f U after
  generalize hx : (⟨.Bit, (wire (need c p) w).count, _, _, _, _, _, .Low w⟩ : Node) = x0 at *
  obtain ⟨a1, v1⟩ := Full.addNode_appends h0 x0
  have h1 : Firm (addNode x0 (need (need c p) q)).2 (n + 1) := h0.addNode (by omega) le_rfl (hx ▸ ⟨served_bit.wire, b.2.1.trans (by omega),
    b.2.2.1.trans (by omega), by show (Build.slotOf _ .Bit).val < 32; rw [Build.slotOf_bit]; exact h.slot, nofun, by rintro _ ⟨⟩; exact ⟨rfl, hw.lt⟩⟩)
  have r1 : (addNode x0 (need (need c p) q)).2.plan.regions = c.plan.regions := rfl
  generalize addNode x0 (need (need c p) q) = a at *
  generalize hz : (⟨s.ring, s.count, s.round, 0#u32, false, c.slot, false, .Shown⟩ : Node) = x1 at *
  obtain ⟨a2, v2⟩ := Full.addNode_appends h1 x1
  have h2 : Firm (addNode x1 a.2).2 (2 ^ 31 + 2) := h1.addNode (by omega) (by omega) (hz ▸ ⟨hh.1, hh.2.1.trans (by omega),
    by show s.round.val ≤ _; omega, h.slot, nofun, nofun⟩)
  replace r1 : (addNode x1 a.2).2.plan.regions = c.plan.regions := r1
  generalize addNode x1 a.2 = o at *
  obtain ⟨a3, v3, k3⟩ := Full.told_appends h2 { s with mask := some a.1, out := some o.1, read := true }
  have all := (((Full.need_appends p).trans (Full.need_appends q)).trans a1).trans (a2.trans a3)
  have l := all.lengths; have l1 := a1.lengths; have l2 := a2.lengths
  simp only [List.nil_append, List.append_nil, List.cons_append, List.length_cons, List.length_nil, Build.need_plan] at all l l1 l2 v1
  have ok3 := (k3.1 ok).2
  obtain ⟨ok1, y1, -⟩ : (need c p).refused = false ∧ Build.Binary (wire c w).ring ∧ _ := hq ▸ (need_refused ..).1 (a1.refused (a2.refused (k3.1 ok).1))
  obtain ⟨s1, s2, s3, s4, s5, G, i, s6⟩ := y ((need_refused ..).1 ok1).2
  have pl : Plainly c s := Full.plainly_sends h g x s1 (.inl rfl) U hp (by omega)
  have rg : (told { s with mask := some a.1, out := some o.1, read := true } o.2).2.plan.regions = c.plan.regions := r1
  generalize told { s with mask := some a.1, out := some o.1, read := true } o.2 = zz at *
  set t := toldStep o.2 { s with mask := some a.1, out := some o.1, read := true }
  have n0 : node zz.2.plan a.1.val = x0 := v1 ▸ all.node_new 0
  have n1 : node zz.2.plan o.1.val = x1 := by rw [v2, l1.1]; exact all.node_new 1
  have sp : spent t = [a.1] := by simp [spent, t, toldStep, pl.bare.2.2.1]
  have gv : gives t = [o.1] := by simp [gives, t, toldStep, pl.bare.2.2.1]
  have wp : (word o.2.plan.publics.val.length).val = c.plan.publics.val.length := by rw [l2.2.1, l1.2.1]; exact word_val (by omega)
  have sh : shown zz.2.plan c.plan.publics.val.length = _ := all.shown_new 0
  have mem : t ∈ zz.2.plan.steps.val := all.steps ▸ List.mem_append_right _ (List.mem_singleton_self _)
  have nw : Newer c [t] := fun _ ht => List.mem_singleton.1 ht ▸ ⟨by simp [sp, gv]; omega, by simp [t, toldStep, pl.bare.2.2.2, wp]⟩
  have W := all.wider
  have w1 : IsWire zz.2.plan o.1.val s.ring s.count.val := ⟨by omega, by rw [n1, ← hz], by rw [n1, ← hz]⟩
  have k : Core zz.2 := by
    refine g.append all (fun v h1 h2 => ?_) (by simpa using pl.ring.1) (fun v h1 h2 => ?_) ⟨by simp [sp], ?_⟩ (g.regions.same W rg)
      (by simp [t, toldStep, s, Full.sends, Full.sent, bare])
    · rcases (by omega : v = a.1.val ∨ v = o.1.val) with rfl | rfl
      · refine ⟨?_, by rw [n0, ← hx]; nofun, by rw [n0, ← hx]; nofun⟩
        have q := W.fields hw.lt
        unfold NodeOk; simp only [n0, ← hx]
        exact ⟨Full.ok_bit, s5 ▸ ok3.2.1, h.capped b.2.1, W.terms ▸ g.bitSlot True, trivial, v1 ▸ hw.lt, q.1 ▸ y1, q.2.1,
          (congrArg (·.val) q.2.2.1).le, rfl⟩
      · refine ⟨?_, by rw [n1, ← hz]; nofun, fun _ => ⟨t, mem, by simp [gv, nats], by simp [Knows, n1, ← hz]⟩⟩
        unfold NodeOk; simp only [n1, ← hz]
        exact ⟨pl.ring.1.ok, ok3.2.1, pl.count, W.terms ▸ g.slot, trivial⟩
    · obtain rfl : v = c.plan.steps.val.length := by omega
      have pl' : Plainly zz.2 { s with read := true } := { pl.wider W with }
      refine pl'.fits (t := t) (all.step_new 0) rfl (a3.wider.parties ▸ ok3) (by simp [t, toldStep, pl.bare.2.2.1]) ?_
        (by rintro _ ⟨⟩; exact w1) ?_ (by simp [t, toldStep, pl.bare.2.2.2]) ⟨⟨_, _, _, rfl, rfl, rfl, by rw [n1, ← hz], by rw [n1, ← hz]⟩, nofun⟩
        ⟨by rintro _ ⟨⟩ _ ⟨⟩; omega, by simp [t, toldStep, pl.bare.2.2.1]⟩ ?_
      · rintro _ ⟨⟩
        exact ⟨⟨by omega, by rw [n0, ← hx]; exact s3.symm, by rw [n0, ← hx]; exact congrArg (·.val) s5⟩, .inr ⟨w, by rw [n0, ← hx]⟩,
          absurd (s3 ▸ served_bit)⟩
      · rintro _ ⟨⟩
        rw [IsShown, wp, sh]
        exact ⟨⟨by omega, rfl, rfl, fun y => by cases y.1⟩, rfl⟩
      · rintro _ ⟨⟩
        rw [wp, sh]
        exact ⟨rfl, fun q hq v hv => (h.steps _ (mem_get hq)).2.2.2.2.2 v (W.step hq ▸ hv :)⟩
    · simp only [List.mem_singleton, forall_eq, sp]
      refine ⟨by omega, .inr ⟨w, by rw [n0, ← hx], ?_, v1 ▸ hw.lt, W.from hw.lt (g.nodes _ hw.lt) (source_of h g u hw.1 s6 ?_)⟩,
        fun t ht m => by have := (g.masks.2 t ht _ m).1; omega⟩
      · have := (g.nodes _ hw.lt).2.2.2.2
        rw [show (node c.plan w.val).op = _ from s6] at this
        rw [n0, ← hx]; exact this.2.2.1
      · obtain ⟨j, y1⟩ := y1
        simp [show (node c.plan w.val).ring = _ from y1]
  have b := all.trans (Full.addRow_appends' ⟨s.ring, s.count, f, some o.1, none, some s.slot, Build.ruled 0, none, vec [], 0#usize⟩ (by omega))
  have has := Full.has_sends x .Kept U
  refine ⟨k.addRow' _, r.append h b nw (fun L hL => ?_) fun t' ht f' hf => ?_, fun _ => u.plain g b (by simp [← hx, ← hz])
    (congrArg (·.val.length) rg) (by simp [← hx, ← hz, s3])⟩
  · obtain rfl := List.mem_singleton.1 hL
    refine Full.row_fits b nw pl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, .inl rfl, rfl⟩ has (Full.lies_whole x.ring s2) nofun (.inr rfl) ?_ nofun
    rintro _ ⟨⟩
    exact ⟨.new g b (by omega) w1.1 (by simp [sp]; omega), w1, by show (node zz.2.plan _).ready = _; rw [n1, ← hz], rfl, rfl⟩
  · obtain rfl := List.mem_singleton.1 ht
    cases hf
    exact ⟨fun v hv => (has v hv).append b nw, fun _ => ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩
theorem turn_keepUnder (h : Firm c n) (hs : m < 2 ^ 31) {f : Form} (hf : Formed c f) (U : U32) {w : Wire} (hw : Held c w.val) (after : Usize)
    (hr : max n after.val + 1 ≤ m) (hm : n + (f.products.val.length + 2) * ((head c f).count.val + 1) + 2 ≤ m) (hz : n + lanesOf c f ≤ m) :
    Turn z c (keepUnder f U after w c).2 ∧ Firm (keepUnder f U after w c).2 m := by
  obtain ⟨p, e, y⟩ := keepUnder_eq f U after w c
  have := Full.costs f.products.val.length (head c f).count.val
  have := star_after h hf after
  have h' := firm_under h f U
  have k := firm_underAt h' (m := m) (by omega) hf U hw p (after' c f after) (by omega) hm hz
  have l := h.lengths.1
  have a : Adds (under' c f U) (underAt f U w p (after' c f after) (under' c f U)) (n + 40 + 40 + 80 + 40) :=
    ((((((Adds.refl h'.under).need _).need _).addNode _ (by omega)).addNode _ (by omega)).told _ (by omega)).addLine _ _ _ _ _ _ _ (by omega)
  have b : Marks (under' c f U) (underAt f U w p (after' c f after) (under' c f U)) (n + 40 + 40 + 40 + 40 + 40) := by
    refine (((((((Marks.refl h'.under).need _).need _).addNode _ (by omega)).addNode _ (by omega)).addShown _ _ _ _ (by omega)).addStep _
      (fun v hv => ?_) (by omega)).addRow _ ?_ (by omega)
    · obtain rfl : v = (Build.low w (need (under' c f U) p)).1 := by simpa [spent, Full.sends, Full.sent, bare] using hv
      exact (word_val (n := c.plan.nodes.val.length) (by omega)).ge
    · rintro _ ⟨⟩
      have e1 (x) : (snoc c.plan.nodes x).val = c.plan.nodes.val ++ [x] := snoc_val _ (by omega)
      have e2 (x y) : (snoc (snoc c.plan.nodes x) y).val = (snoc c.plan.nodes x).val ++ [y] := snoc_val _ (by simp [e1]; omega)
      show (word (snoc c.plan.nodes _).val.length).val < (snoc (snoc c.plan.nodes _) _).val.length ∧
        ((snoc (snoc c.plan.nodes _) _).val[(word (snoc c.plan.nodes _).val.length).val]!).op = _
      rw [word_val (by simp [e1]; omega), e2, Build.getElem!_snoc]; simp
  rw [e]
  exact ⟨((turn_under h f U).trans (turn_of a b (fun ok g r u => keeps_underAt h' (by omega) g r u (sendable h hf (by omega) (a.refused ok)) U hw
    (by unfold cap; omega) (by omega) y ok) ((((((Quiet.refl _).need _).need _).addNode _).addNode _).told _ |>.addRow _).calm
    fun v => (((((v.need _).need _).addNode _).addNode _).told rfl).addRow _)).trans (turn_packed k _), k.packed _⟩
theorem turn_sourceIn (h : Firm c n) (hs : m < 2 ^ 31) (y : Family) {ring : Ring} (hr : Serves ring) (count : Usize) (slots : U32)
    (h1 : n + 33 * (room ring count.val + 1) ≤ m) (h2 : count.val ≤ m) :
    Turn z c (sourceIn y ring count slots c).2 ∧ Firm (sourceIn y ring count slots c).2 m := by
  unfold sourceIn
  dsimp only
  generalize hV : (if slots.val < 2 ^ c.plan.terms.slots.val ∧ ¬ slots.val.testBit c.slot.val then slots else 0#u32) = V
  have in' : ∀ s ∈ listed V.val, s < c.plan.terms.slots.val := fun s hs => by
    have m := (Batch.Proof.mem_listed.1 (hV ▸ hs)).2
    split at m <;> rename_i z
    · exact not_le.1 fun w => by simp [Nat.testBit_lt_two_pow (z.1.trans_le (Nat.pow_le_pow_right (by norm_num) w))] at m
    · simp at m
  generalize (slots.val < 2 ^ c.plan.terms.slots.val ∧ _) = q
  have h0 := h.need (q ∧ LaneRing ring)
  have := Nat.mul_le_mul_right (room ring count.val + 1) (Nat.add_le_add_right (Batch.Proof.listed_le V.val) 1)
  have a := (Adds.refl h0.under).drawnIn .Source y ring count V false (by omega)
  refine ⟨(turn_need h _).trans (turn_of a ((Marks.refl h0.under).drawnIn (.inl rfl) _ _ _ _ _ (by omega) (h0.short' (by omega)))
    (fun ok g r _ => Full.keeps_sourceIn h0 g r y hr.form count V (by omega) (by unfold cap; omega) in' (Full.Served.safe ?_ _ _) ok)
    ((Quiet.refl _).drawnIn ..).calm fun v => v.drawnIn ..), h0.drawnIn (by omega) .Source y hr.form.wire V false (by omega) h2⟩
  rcases ((need_refused ..).1 (a.refused ok)).2.2 with e | e | e <;> simp [e, Full.Served, PlainRing]

/-! ## Copies -/
theorem Adding.appends {S k} {s : Program × Taken} {t : Taken} (a : Adding P S (c, t) s k) :
    ∃ N, Appends c s.1 N [] [] [] ∧ (∀ x ∈ N, ∃ w ∈ S, x = copyOf (node P w)) ∧ s.1.plan.regions = c.plan.regions :=
  let ⟨N, a1, _, a3⟩ := a.nodes
  have e := a.same.1
  ⟨N, Full.appends_of a1 (by rw [e]; simp) (by rw [e]; simp) (by rw [e]; simp) (by rw [e]) (by rw [e]; exact id), a3, by rw [e]⟩
/-- The copy of a wire has its ring, count and slot. -/
def CopyAt (P : Plan) (c : Program) (a : Wire × Wire) : Prop := let x := node P a.1.val; let y := node c.plan a.2.val
  a.1.val < P.nodes.val.length ∧ (a.2.val < c.plan.nodes.val.length ∧ (c.refused = false → Has c a.2.val)) ∧
    y.ring = x.ring ∧ y.count = x.count ∧ y.slot = x.slot ∧ y.op = .Given ∧ y.ready.val = 0
theorem Adding.img {S k} {s : Program × Taken} {t : Taken} (a : Adding P S (c, t) s k) (h : Firm c n) (cp : Copied P c t) {N U L}
    (b : Appends c d N U [] L) (e : d.plan.nodes = s.1.plan.nodes) (g : d.refused = false → Core d)
    (hS : ∀ w ∈ S, w < P.nodes.val.length ∧ ∀ n, (node P w).ring ≠ .L n) : ∀ x ∈ s.2.wires.val, CopyAt P d x := by
  obtain ⟨l, a2, -, a3⟩ := a.wires
  refine fun x hx => (List.mem_append.1 (a2 ▸ hx)).elim (fun o => ?_) fun o => ?_
  · obtain ⟨y1, y2, y3⟩ := cp.wires x o
    unfold CopyAt
    rw [b.node y2.1]
    exact ⟨y1, ⟨y2.1.trans_le b.wider.nodes, fun ok => let y := (y2.2 (b.refused ok)).held
      ⟨y.1.append b (Full.newer_nil c), b.node y2.1 ▸ y.2⟩⟩, y3⟩
  · obtain ⟨y1, y2, y3, y4⟩ := a3 x o
    replace y4 : node d.plan x.2.val = copyOf (node P x.1.val) := by rw [node, e]; exact y4
    obtain ⟨F, eF⟩ := firm_some h
    have y := h.extra F eF
    refine ⟨(hS _ y1).1, ⟨e ▸ y3, fun ok => ⟨⟨Full.has_iff.2 ⟨e ▸ y3, fun u hu => Full.not_spent fun v hv q => ?_, ?_⟩, fun j hj => .inr ?_⟩,
      y4 ▸ (hS _ y1).2⟩⟩, by rw [y4]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rcases ((g ok).masks.2 u hu v hv).2 with ⟨_, _, w, -⟩ | ⟨_, w, -⟩ <;> rw [q, y4] at w <;> cases w
    · simp [b.same.2.2.2.2.2.2.2.2.1, y.modes.2.1]
    · exact (y.tallies j (by simpa [tallies, b.firm, eF] using hj)).2.trans y2
/-- The wires that a line of a firm plan reads have the ring of the line. -/
theorem _root_.Refine.SeedEngineFirm.FirmOk.read (h : FirmOk P) {L : Line} (hL : L ∈ P.lines.val) {w : ℕ} (hw : w ∈ readBy L) :
    w < P.nodes.val.length ∧ (node P w).ring = L.ring := by
  obtain ⟨-, x1, x2, x3⟩ := (h.lines L hL).1
  simp only [mem_readBy, lineWires, nats, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    Option.mem_toList] at hw
  rcases hw with ((hw | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨d, hd, e⟩
  · split at x3
    · exact ⟨(x3.2.1.2.2 w hw).1, (x3.2.1.2.2 w hw).2.1⟩
    · obtain ⟨-, y1, -, -, -, a, ha, y⟩ := x3
      obtain rfl : w = a.val := by simpa [formWires, y1, show L.form.linear = some a from ha] using hw
      exact ⟨y.1, y.2.1⟩
  · split at x3
    · exact ⟨(x3.2.2.2.1 b hb).1, (x3.2.2.2.1 b hb).2.1⟩
    · rw [x3.2.2.2.1] at hb; cases hb
  · exact ⟨(x2 b hb).1.1, (x2 b hb).1.2.1⟩
  · rcases e with rfl | rfl
    exacts [⟨(x1 d hd).1.2.2.2.2.1, (x1 d hd).1.2.2.2.2.2.1⟩, ⟨(x1 d hd).2.1.1, (x1 d hd).2.1.2.1⟩]
/-- The copy K of a line L keeps the rules on lines. -/
theorem copy_fits (hP : FirmOk P) (run : P.run = true) {L K : Line} (hL : L ∈ P.lines.val) (st : L.form.star = none) {t : Taken}
    (M : Mirrors t L K) (cp : ∀ x ∈ t.wires.val, CopyAt P d x) (ok : d.refused = false) (e : P.terms = d.plan.terms) {u : Option Public}
    (hu : (L.public = none → u = none) ∧ ∀ v ∈ u, Full.Answers d.plan K v) : LineFits d { K with «public» := u } := by
  obtain ⟨m1, m2, m3, m4⟩ := M.same
  obtain ⟨⟨-, x1, x2, x3⟩, x4, -, x5, x6⟩ := hP.lines L hL
  have on := (hP.online run).lines L hL
  have img {a b k} (y : Img t a b) (z : IsWire P a.val L.ring k) : IsWire d.plan b.val K.ring k :=
    let q := cp _ y; ⟨q.2.1.1, by rw [q.2.2.1, m1]; exact z.2.1, by rw [q.2.2.2.1]; exact z.2.2⟩
  have pr : K.form.products.val = [] := List.length_eq_zero_iff.1 (by rw [← M.products.length_eq, on.2.1]; rfl)
  have no {α} {R : α → α → Prop} {a b : Option α} (y : List.Forall₂ R a.toList b.toList) (z : a = none) : b = none := by
    subst z; cases b <;> cases y; rfl
  refine ⟨fun w hw => ?_, fun x hx => ?_, fun b hb => ?_, ?_⟩
  · obtain ⟨_, _, y, rfl⟩ := M.wires hw
    exact ⟨((cp _ y).2.1.2 ok).held.1, (cp _ y).2.2.2.2.2.2.trans_le (Nat.zero_le _)⟩
  · obtain ⟨a, ha, p, q, rfl, y1, y2⟩ := forall₂_right M.dot (Option.mem_toList.2 hx)
    obtain ⟨z1, z2, z3, -, -, z4, z5⟩ := x1 a (Option.mem_toList.1 ha)
    have side {a' b' : Wire} {v : View} (y : Img t a' b') (z : SideOk P L.ring a { v with wire := a' }) :
        SideOk d.plan K.ring { a with left.wire := p, right.wire := q } { v with wire := b' } :=
      let q := cp _ y; ⟨q.2.1.1, by rw [q.2.2.1, m1]; exact z.2.1, by rw [q.2.2.2.1]; exact z.2.2⟩
    exact ⟨⟨m1 ▸ z1.1, ⟨z1.2.1.left, z1.2.1.right, z1.2.1.sizes, z1.2.1.lanes⟩, by simpa only [m1] using z1.2.2.1, z1.2.2.2.1, side y1 z1.2.2.2.2⟩, side y2 z2, m2 ▸ z3, pr,
      List.length_eq_zero_iff.1 (by rw [← M.parts.length_eq, z4]; rfl), z5.imp (no M.wire) hu.1⟩
  · obtain ⟨a, ha, y⟩ := forall₂_right M.parts hb
    exact ⟨m1 ▸ (hP.formed L hL).2.2 (List.ne_nil_of_mem ha), m2 ▸ img y (x2 a ha).1, M.parts.length_eq ▸ (x2 a ha).2.2⟩
  · have wh := (hP.formed L hL).2.1
    simp only [m3]
    cases o : L.slot <;> simp only [o] at x3 wh ⊢
    · simp [x3.2.2.2.1, x3.2.2.2.2.1] at on
    refine ⟨⟨e ▸ x3.1, m1 ▸ (firm_ring (hP.rings.1.trans (by norm_num)) x4).resolve_right fun ⟨_, k, y, _⟩ => hP.small L hL k y,
      by simp [Full.stars_none (m4.trans st)], by simp [pr]⟩, m1 ▸ wh, ⟨by simp [m4, st], by simp [pr, cap], fun w hw => ?_⟩, fun b hb => ?_, hu.2⟩
    · obtain ⟨b, hb, rfl⟩ : ∃ b ∈ K.form.linear.toList, b.val = w := by simpa [formWires, pr] using hw
      obtain ⟨a, ha, y⟩ := forall₂_right M.linear hb
      exact m2 ▸ img y (x3.2.1.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem ha)))
    · obtain ⟨a, ha, y⟩ := forall₂_right M.wire (Option.mem_toList.2 hb)
      have ha := Option.mem_toList.1 ha
      exact ⟨m2 ▸ img y (x3.2.2.2.1 a ha), hu.1 (x5.resolve_left fun z => nomatch z.symm.trans ha),
        fun ⟨k, z⟩ => nomatch (x6 k (m1 ▸ z)).1.symm.trans ha⟩

end Refine.SeedEngineFirm.Builder
