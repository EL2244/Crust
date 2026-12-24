import Refine.SeedEngine.Proof.Full.Rules.Rows
/-! # The calls of section 2 keep all rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card wire addNode newNode addShown addStep addLine told bare knows one head Rowed word_val vec_val snoc_val
  set_val vec_nil need_refused le_most most_le reads_none)
variable [M : Mode] {c d e : Program} {n : ℕ}

theorem Keeps'.trans (a : Keeps' c d) (b : Keeps' d e) : Keeps' c e := ⟨b.1, b.2.1, fun u => b.2.2 (a.2.2 u)⟩
theorem Keeps'.of_need {p : Prop} (a : Keeps' (Build.need c p) d) : Keeps' c d := ⟨a.1, a.2.1, fun u => a.2.2 (u.need p)⟩
theorem Keeps'.need (a : Keeps' c d) (p : Prop) : Keeps' c (Build.need d p) := ⟨a.1.need p, a.2.1.need p, fun u => (a.2.2 u).need p⟩
omit M in
theorem of_need {p : Prop} {x : Node} (ok : (addNode x (Build.need c p)).2.refused = false) : (c.refused = false ∧ p) ∧ 0 < x.count.val :=
  ⟨(need_refused ..).1 ((need_refused ..).1 ok).1, ((need_refused ..).1 ok).2⟩
omit M in
theorem feeds {P : Plan} (W : Wider c.plan P) {x : Node} (e : node P c.plan.nodes.val.length = x) {a : Wire} (ha : Own c a.val)
    (h1 : (wire c a).ring = .Bit) (h2 : (wire c a).ready.val ≤ x.ready.val) (h3 : ∀ j, x.known.val.testBit j → (wire c a).known.val.testBit j) :
    Feeds P c.plan.nodes.val.length a.val := by
  have f := W.fields ha.lt
  unfold Feeds
  rw [e, f.1, f.2.2.1, f.2.2.2.1]
  exact ⟨ha.lt, h1, h2, h3⟩
omit M in
theorem fold_bits {α : Type} (k : α → U32) (l : List α) (s : U32) {j : ℕ} (e : (l.foldl (fun a x => a &&& k x) s).val.testBit j) :
    s.val.testBit j ∧ ∀ x ∈ l, (k x).val.testBit j := by
  induction l generalizing s with
  | nil => exact ⟨e, by simp⟩
  | cons y l ih =>
    have := ih _ e
    simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at this
    exact ⟨this.1.1, List.forall_mem_cons.2 ⟨this.1.2, this.2⟩⟩
omit M in
theorem others_val (t : Valid c.plan.terms) {U : U32} (a : Within U (Build.holders c)) :
    U.val < 2 ^ c.plan.terms.n.val ∧ (knows c (.One U)).val = 2 ^ c.plan.terms.n.val - 1 - U.val := by
  have : 2 ^ c.plan.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) t.2.2.1
  have p : 0 < 2 ^ c.plan.terms.n.val := Nat.two_pow_pos _
  have hv : (Build.holders c).val = 2 ^ c.plan.terms.n.val - 1 := set_val (by omega)
  unfold Within at a
  rw [hv, Nat.and_two_pow_sub_one_eq_mod] at a
  have lt : U.val < 2 ^ c.plan.terms.n.val := a ▸ Nat.mod_lt _ p
  refine ⟨lt, ?_⟩
  have e : (~~~U).val = 2 ^ 32 - 1 - U.val := BitVec.toNat_not
  rw [knows, UScalar.val_and, hv, e, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨k, hk⟩ : 2 ^ c.plan.terms.n.val ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by have := t.2.2.1; omega)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by rcases k with _ | k <;> simp at hk ⊢⟩
  rw [show 2 ^ 32 - 1 - U.val = (2 ^ c.plan.terms.n.val - 1 - U.val) + 2 ^ c.plan.terms.n.val * k by rw [hk, Nat.mul_succ]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
omit M in
theorem ok_bit : RingOk .Bit := served_bit.ok
theorem Firm.capped (h : Firm c n) {k : ℕ} (hk : k ≤ n) : k < cap := by have := h.small; unfold cap; omega
omit M in
theorem lane_of {r : Ring} (h : Served r) (w : ¬ Whole r) : LaneRing r := by
  rcases h with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [Whole, LaneRing] at w ⊢
theorem sent_packed {s : Step} {f : Form} {slot k : Usize} (hr : FormRing s.ring) (e : k ∈ (sent c s f slot).packed) : k = slot ∧
    1 < c.plan.terms.slots.val ∧ s.senders.val = preparers c.plan ∧ (LaneRing s.ring ∨ Build.Binary s.ring) ∧ c.packs = true ∧ ¬ Whole s.ring := by
  have e' : (if _ then some slot else none) = some k := e
  split at e'
  · rename_i o
    exact ⟨(Option.some.inj e').symm, o.1, congrArg (·.val) o.2.2.2.2,
      (Classical.em (Build.Binary s.ring)).symm.imp_left (hr.lane o.2.2.1), o.2.1, o.2.2.1⟩
  · cases e'
theorem lies_whole {s : Step} {f : Form} {slot : Usize} (hr : FormRing s.ring) (y : Lies c (sent c s f slot)) (w : Whole s.ring) : slot.val = 0 := by
  rcases y with y | y | y
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 y
    exact absurd w (sent_packed hr hk).2.2.2.2.2
  · exact y
  · exact absurd w y.2
omit M in
theorem no_dot {s : Step} (e : s.dot = none) : dotWires s = [] := by simp [dotWires, e]

omit M in
theorem Packs.span {s : Usize} (x : Packs c s) (e : c.packs = true) :
    ∀ F ∈ fixedOf c.plan, c.plan.run = true ∨ 1 < F.1.val ∧ s.val < F.1.val := fun _ hF =>
  let ⟨G, hG, y⟩ := Option.map_eq_some_iff.1 hF; y ▸ x e G hG
/-- A form that a place may send after round after. -/
structure Sendable (c : Program) (f : Form) (after : Usize) : Prop where
  wires : formWires f ≠ [] ∧ ∀ w ∈ reads f, Own c w
  ring : FormRing (head c f).ring
  star : (∀ a ∈ f.star, StarOk c.plan (head c f).ring (head c f).count.val a.1.val a.2.val) ∧
    ∀ w ∈ starWires f, (node c.plan w).ready.val ≤ after.val
  packs : ¬ Whole (head c f).ring → Packs c (head c f).slot
theorem Formed.sendable (h : Firm c n) {f : Form} (x : Formed c f) (e : f.star = Option.none)
    (p : ¬ Whole (Build.head c f).ring → Packs c (Build.head c f).slot) (after) : Sendable c f after := ⟨⟨x.2.1, fun w hw => (x.2.2 w hw).1⟩, x.head h, ⟨by simp [e], by simp [stars_none e]⟩, p⟩
theorem Firm.wide_some (h : Firm c n) {r : Ring} (x : WireRing r) (y : ¬ Served r) : c.plan.firm.isSome :=
  h.mode.trans (x.elim (fun z => (z.resolve_left y).1) (·.1))

variable (h : Firm c n) (g : Core c) (r : Rest c)
include h g
theorem plainly_sends {f : Form} {after : Usize} (x : Sendable c f after) (y : Shaped c f) {kind : Kind} (hk : kind = .Kept ∨ kind = .Open) (U : U32)
    (hp : f.products.val.length < cap) (ha : after.val + 1 < 2 ^ 32) : Plainly c (sends c kind f U after) := by
  have hw := fun w hw => (x.wires.2 w (List.mem_append_left _ hw)).lt
  have z := h.head x.wires.1 hw
  have m : (formWires f)[0]! ∈ formWires f := mem_get (List.length_pos_iff.2 x.wires.1)
  refine ⟨⟨z.1, fun _ => hk.imp id .inl⟩, h.capped z.2.1, ⟨rfl, rfl, vec_nil, rfl⟩, (g.nodes _ (hw _ m)).2.2.2.1, nofun, ⟨nofun, fun _ => rfl⟩,
    ⟨by simp [sends, sent, bare], by simp [sends, sent, bare]⟩, ?_, fun k e => ?_,
    fun o => ⟨h.wide_some z.1 o, hk, iff_of_false nofun fun ⟨k, e⟩ => x.ring.small k e⟩, fun F hF k e => ?_, nofun, nofun⟩
  · rintro _ ⟨⟩
    refine ⟨⟨x.star.1, hp, fun w o => ⟨hw w o, (y w o).1, congrArg (·.val) (y w o).2.1⟩⟩, fun _ => x.wires.1, fun w o => ?_⟩
    rw [no_dot rfl, List.append_nil] at o
    rw [h.sends_round hw kind U ha]
    refine ⟨(x.wires.2 w o).lt, Nat.lt_succ_of_le ((List.mem_append.1 o).elim (fun o => ?_) fun o => (x.star.2 w o).trans (le_max_right ..))⟩
    exact (le_most (List.mem_map_of_mem (f := fun w => (node c.plan w).ready.val) o)).trans (le_max_left ..)
  · obtain ⟨a, b, d, e, -⟩ := sent_packed x.ring e
    exact ⟨a, b, d, rfl, e, hk⟩
  · obtain ⟨rfl, -, -, -, a, b⟩ := sent_packed x.ring e
    exact (x.packs b).span a F hF
omit h g in
theorem has_sends {f : Form} {after} (x : Sendable c f after) (kind U) :
    ∀ w ∈ reads f ++ dotWires (sends c kind f U after) ++ nats (sends c kind f U after).parts.val, Own c w := fun w o => by
  rw [no_dot rfl, show (sends c kind f U after).parts.val = [] from vec_nil] at o
  exact x.wires.2 w (by simpa [nats] using o)
include r
theorem keeps_opened {f : Form} (U : U32) (after : Usize) (x : Sendable c f after) (rule : ℕ) (hp : f.products.val.length < cap)
    (ha : after.val + 1 < 2 ^ 32) (ok : (opened f U after rule c).2.refused = false) : Keeps' c (opened f U after rule c).2 := by
  have y := ((need_refused ..).1 (((told_appends (h.need _) _).2.2.1 ok).1)).2
  have p := plainly_sends h g x y.1 (.inr rfl) U hp ha
  exact (keeps_open (h.need _) (g.need _) (r.need _) (s := sends c .Open f U after) { p with } ⟨rfl, rfl, rfl⟩ (has_sends x _ _)
    (lies_whole x.ring y.2.2) nofun _ _ ok).of_need
omit g r in
theorem masked_need (p : Prop) (s : Step) (family known also) (hm : n + room s.ring s.count.val < 2 ^ 32)
    (ok : (maskedIn s family known also (Build.need c p)).2.refused = false) : p :=
  ((need_refused ..).1 ((maskedIn_appends (h.need p) s family known also hm).2.2.2.1 ok).1.1).2
theorem keeps_kept' (p : Prop) {s : Step} {f : Form} (also : U32) (x : Plainly c s) (hm : n + room s.ring s.count.val < 2 ^ 32)
    (hk : s.kind = .Kept ∧ s.form = some f ∧ s.inner = none) (ha : ∀ a ∈ listed also.val, a < c.plan.terms.slots.val ∧ LaneRing s.ring)
    (has : ∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own c w) (whole : Whole s.ring → s.slot.val = 0)
    (dp : s.dot.isSome → s.parts.val = []) (rule nm) (ok : (maskedIn s .All 0#u32 also (Build.need c p)).2.refused = false)
    (hz : Drawsafe s.ring .All also) :
    Keeps' c (addRow ⟨s.ring, s.count, f, (maskedIn s .All 0#u32 also (Build.need c p)).1.head?, none, some s.slot, rule,
      s.dot, s.parts, nm⟩ (maskedIn s .All 0#u32 also (Build.need c p)).2) := by
  rw [(maskedIn_appends (h.need p) s .All 0#u32 also hm).2.1, List.range'_succ, List.map_cons, List.head?_cons]
  exact (keeps_kept (h.need p) (g.need p) (r.need p) also { x with } hm hk ha has whole dp rule nm ok hz).of_need
theorem keeps_keepIn {f : Form} (U : U32) (after : Usize) (x : Sendable c f after) (also : U32) (hp : f.products.val.length < cap)
    (ha : after.val + 1 < 2 ^ 32) (hm : n + room (head c f).ring (head c f).count.val < 2 ^ 32)
    (hz : also.val = 0 ∨ ¬ Build.Binary (head c f).ring)
    (ok : (keepIn f U after also c).2.refused = false) : Keeps' c (keepIn f U after also c).2 := by
  unfold keepIn at ok ⊢
  dsimp only at ok ⊢
  rw [Build.addLine_refused] at ok
  have y := masked_need h _ (sends c .Kept f U after) _ _ _ hm ok
  have p := plainly_sends h g x y.1 (.inl rfl) U hp ha
  refine keeps_kept' h g r _ (s := sends c .Kept f U after) also p hm ⟨rfl, rfl, rfl⟩ (fun a m => ?_) (has_sends x _ _) (lies_whole x.ring y.2.2.1)
    nofun _ _ ok (hz.elim (fun z _ => ⟨rfl, UScalar.eq_of_val_eq z⟩) fun z => Served.safe (x.ring.resolve_right fun ⟨_, k, e, _⟩ => z ⟨k, e⟩) _ _)
  have m := (Proof.mem_listed.1 m).2
  rcases y.2.2.2.2 with z | z
  · simp [z] at m
  · exact ⟨not_le.1 fun w => by simp [Nat.testBit_lt_two_pow (z.1.trans_le (Nat.pow_le_pow_right (by norm_num) w))] at m,
      x.ring.lane z.2.2 (hz.resolve_left fun e => by simp [e] at m)⟩
theorem keeps_entered (j : Usize) {ring : Ring} (hr : PlainRing ring) {count round : Usize} (hm : n + room ring count.val < 2 ^ 32)
    (hc : count.val < cap) (ok : (entered j ring count round c).2.refused = false) : Keeps' c (entered j ring count round c).2 := by
  have k := ((maskedIn_appends h (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j) 0#u32 hm).2.2.2.1 ok).1.2.1
  exact keeps_masked h g r _ _ (plainly_bare g round _ (.inl hr) (by rintro (rfl | rfl) <;> simp [PlainRing] at hr) hc) hm ok rfl
    (.inl ⟨j, rfl, k.1, rfl, rfl, rfl⟩) (Served.safe (.inl hr) _ _) (.inl (.inl hr))
theorem keeps_loose {ring : Ring} {count v : Usize} {U : U32} {round : Usize}
    (hm : n + room ring count.val + count.val + 1 < 2 ^ 32 - 2 ^ 22) (ok : (loose ring count v U round c).2.refused = false) :
    Keeps' c (loose ring count v U round c).2 := by
  unfold loose at *
  dsimp only at *
  generalize hp : ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Build.Panel c U True ∧ c.slot.val = 0) = p at *
  have h0 := h.need p
  have hc : count.val < cap := by unfold cap; omega
  obtain ⟨a, -, k0, -⟩ := drawnIn_appends h0 .Mask .All ring count 0#u32 true (by omega)
  have k := (need_refused ..).1 ok
  have y : p := ((need_refused ..).1 (k0.1 k.1).1).2
  rw [← hp] at y
  have hr : Served ring := by rcases y.1 with rfl | rfl <;> simp [Served, PlainRing]
  have h1 : Firm (drawn .Mask .All ring count true (Build.need c p)).2 (n + room ring count.val + count.val + 1) :=
    h0.drawn hm .Mask .All hr.wire true (by omega) (by omega)
  have g1 := (g.need p).drawnIn h0 .Mask .All hr.wire count 0#u32 true (by omega) hc (by simp [listed]) k.1 (safe_all _)
  have fr := drawn_from h0 (g.need p) .Mask .All ring count 0#u32 true (by omega)
  have nd := (a.node_new 0).trans (drawnNodes_get _ _ _ _ _ _ (Nat.succ_pos _))
  have l := a.lengths.1
  rw [drawnNodes_length, listed_none] at l
  have := h.room
  have w : (drawn .Mask .All ring count true (Build.need c p)).1.val = c.plan.nodes.val.length := word_val (n := c.plan.nodes.val.length) (by omega)
  set s : Step := { bare round (.Loose v) ring count U with mask := some (drawn .Mask .All ring count true (Build.need c p)).1 }
  have b := (addStep_appends h1 s).1
  have ab := a.trans b
  have sp : spent s = [(drawn .Mask .All ring count true (Build.need c p)).1] := by simp [spent, s, bare]
  have nw : Newer (Build.need c p) [s] := fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨fun x hx => ?_, by simp [s, bare]⟩
    rw [sp, show gives s = [] by simp [gives, s, bare], List.append_nil, List.mem_singleton] at hx
    exact hx ▸ w.ge
  refine Keeps'.of_need (p := p) ⟨Core.addStep h1 g1 s ?_ ⟨by simp [sp], fun x hx => ?_⟩ fun _ => rfl,
    (r.need p).plain h0 ab nw (by simp [s, bare]), fun u => u.append (g.need p) ab (fun i h2 h3 _ _ _ => .inr ⟨s, by simp, ?_⟩)
      (fun i h2 h3 => .inr (fr.2 i h2 h3)) fun x hx k => drawnNodes_ring (List.append_nil _ ▸ hx) ▸ hr.form.small k⟩
  · refine ((plainly_bare g round (kind := .Loose v) U hr (by rintro (rfl | rfl) <;> simp at y) hc).wider ab.wider).fits (t := s)
      (b.step_new 0) rfl k.2 (by simp [s, bare]) ?_ nofun nofun nofun ⟨y.2.1, y.1, rfl, rfl, rfl, rfl⟩ ⟨fun _ _ => nofun, by simp [s, bare]⟩ nofun
    rintro _ ⟨⟩
    rw [IsWire, w, show node (addStep s (drawn .Mask .All ring count true (Build.need c p)).2).2.plan c.plan.nodes.val.length = _ from nd]
    exact ⟨⟨l ▸ Nat.lt_succ_self _, rfl, rfl⟩, .inl ⟨_, _, rfl⟩, absurd hr⟩
  · rw [sp, List.mem_singleton] at hx
    subst hx
    rw [w]
    exact ⟨l ▸ Nat.lt_succ_self _, .inl (fr.1 0 (Nat.succ_pos _)), fun t ht m => absurd (g.masks.2 t ht _ m).1 (by rw [w]; omega)⟩
  · have : i < c.plan.nodes.val.length + 1 := h3.trans_eq l
    have : c.plan.nodes.val.length ≤ i := h2
    rw [sp, nats, List.map_singleton, w, List.mem_singleton]; omega
theorem keeps_cut {U : U32} {count : Usize} {k : Cut} {round : Usize} (hm : n + 32 * count.val + round.val + 3 < 2 ^ 32 - 2 ^ 22)
    (ok : (Build.cut U count k round c).2.refused = false) : Keeps' c (Build.cut U count k round c).2 := by
  unfold Build.cut at *
  dsimp only at *
  generalize hp : (0 < k.group.val ∧ k.group.val ∣ count.val ∧ 0 < k.kept.val ∧ k.kept.val ≤ k.bits.val ∧ k.bits.val ≤ 13 ∧
    k.offset.val < 2 ^ 13) = p at *
  have le : count.val / max k.group.val 1 * card U ≤ 32 * count.val := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (Proof.members_le _) (Nat.div_le_self ..)
  have gv : (word (count.val / max k.group.val 1 * card U)).val = _ := word_val (by omega)
  generalize word (count.val / max k.group.val 1 * card U) = G at *
  have h0 := h.need p
  have h1 := h0.addShown (m := n + count.val + round.val + 1) (by omega) (by omega) .Residue (count := count) (ready := round) false
    ⟨by omega, by omega⟩
  have h2 := h1.addShown (m := n + 32 * count.val + round.val + 2) (by omega) (by omega) .Bit (count := G) (ready := round) false
    ⟨by omega, by omega⟩
  obtain ⟨a1, w1⟩ := addShown_appends h0 .Residue count round false
  obtain ⟨a2, w2⟩ := addShown_appends h1 .Bit G round false
  have g2 := ((g.need p).addShown h0 served_residue.wire count round false).addShown h1 served_bit.wire G round false
  have z := (need_refused ..).1 ok
  have y : p := ((need_refused ..).1 z.1).2
  rw [← hp] at y
  have er : (addShown .Bit G round false (addShown .Residue count round false (Build.need c p)).2).2.plan.regions.val.length =
    (Build.need c p).plan.regions.val.length := rfl
  have l1 := a1.lengths.2.1
  have l2 := a2.lengths.2.1
  generalize addShown .Residue count round false (Build.need c p) = a at *
  generalize addShown .Bit G round false a.2 = b at *
  set s : Step := { bare round (.Cut k) .Residue count U with «public» := some a.1, voids := some b.1 }
  have a3 := (addStep_appends h2 s).1
  have all := (a1.trans a2).trans a3
  have sp : spent s = [] := by simp [spent, s, bare]
  simp only [List.length_singleton] at l1 l2
  have nw : Newer (Build.need c p) [s] := fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨by rw [sp]; simp [gives, s, bare], fun x hx => ?_⟩
    rcases (by simpa [s] using hx : x = a.1 ∨ x = b.1) with rfl | rfl <;> omega
  refine Keeps'.of_need (p := p) ⟨Core.addStep h2 g2 s ?_ (by simp [sp]) fun _ => rfl, (r.need p).plain h0 all nw (by simp [s, bare]),
    fun u => u.plain (g.need p) all (by simp) ?_⟩
  · have e1 : shown (addStep s b.2).2.plan a.1.val = _ := w1 ▸ all.shown_new 0
    have e2 : shown (addStep s b.2).2.plan b.1.val = _ := w2 ▸ (a2.trans a3).shown_new 0
    refine ((plainly_bare g round (kind := .Cut k) U served_residue (by rintro (x | x) <;> cases x) (by unfold cap; omega)).wider all.wider).fits
      (t := s) (a3.step_new 0) rfl z.2 (by simp [s, bare]) nofun nofun ?_ (fun _ _ => ⟨k, rfl⟩)
      ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, _, rfl, ?_⟩ ⟨nofun, by simp [s, bare]⟩ ?_
    · rintro _ ⟨⟩
      rw [IsShown, e1]
      exact ⟨⟨show _ < b.2.plan.publics.val.length by omega, rfl, rfl, fun x => by cases x.1⟩, rfl⟩
    · rw [IsShown, e2]
      exact ⟨show _ < b.2.plan.publics.val.length by omega, rfl, gv.trans (by rw [max_eq_left y.1]; rfl), fun x => by cases x.1⟩
    · rintro _ ⟨⟩
      rw [e1, w1]
      have st : b.2.plan.steps.val = c.plan.steps.val := by simpa using (a1.trans a2).steps
      exact ⟨rfl, fun q hq v hv => (h.steps _ (mem_get (st ▸ hq))).2.2.2.2.2 v (all.wider.step (st ▸ hq) ▸ hv :)⟩
  · exact er

end Refine.SeedEngine.Batch.Full
