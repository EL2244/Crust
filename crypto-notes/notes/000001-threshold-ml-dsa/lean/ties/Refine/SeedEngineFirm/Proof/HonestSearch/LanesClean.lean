import Refine.SeedEngineFirm.Proof.HonestSearch.LanesForm
import Refine.SeedEngineFirm.Proof.Dispute.Expand
import Refine.SeedEngine.Proof.Link.Honest
/-! # What a batch whose caller gives once has formed -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Dispute (GivenOnce)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys} {m m' m'' : Mem} {A : ℕ → Prop}
variable {w : ℕ}

def Sized (P : Plan) (m : Mem) (w : ℕ) : Prop := ∃ d, IsVec (deg P) (deg P) (node P w).ring (node P w).count.val d (m.points w)
/-- The sum was formed from vectors that have lasted. -/
def Made (P : Plan) (m : Mem) (w : ℕ) : Prop := ∃ m₀, Lasts P m₀ m ∧ (∀ a ∈ operands (node P w).op, (m₀.points a).There ∧ Sized P m₀ a) ∧
  (∀ p ∈ coefficients (node P w).op, (m₀.publics p).There) ∧ m.points w = linear (node P w) m₀.points m₀.publics
def Rowed (P : Plan) (z : Linked) (g : Bytes) (χ : ℕ → Expo) (m : Mem) : Prop := ∃ m₀, Lasts P m₀ m ∧ (∀ d ∈ dealers P,
  (replyAt P m₀ d.list.val).There ∧ (∀ u ∈ d.sums.val, (replyAt P m₀ u.gaps.val).There) ∧
    ∀ w ∈ listWire P d :: leafWires P d, (m₀.points w).There ∧ Sized P m₀ w) ∧ ∀ w, Late P w → m.points w = (Batch.rowsOf P z g χ m₀).points w
/-- The messages that are sent. -/
def sentBy (x : Member) : ℕ := match x.stage with
  | .Sent => x.done + 1
  | _ => x.done
/-- The state z of the link after d replies and s messages. -/
structure Linked' (P : Plan) (rid : Bytes) (views : List Bytes) (m : Mem) (l : Link) (d s : ℕ) (z : Linked) : Prop where
  factors : z.factors = []
  weights : l.after.val + 1 ≤ d → (replyAt P m (coinPlace P 0)).There ∧ linkWeigh P rid ⟨[], [], none⟩ m = some ⟨z.weights, [], none⟩
  coin : l.after.val + 3 < s → (replyAt P m (coinPlace P 1)).There ∧ l.after.val + 3 < views.length ∧
    ∀ c ∈ z.coin, c = (views[l.after.val + 3]!, chi (coinTape P rid m 1))
  rows : l.after.val + 4 < s → Rowed P ⟨z.weights, [], none⟩ views[l.after.val + 3]! (chi (coinTape P rid m 1)) m
structure Clean (x : Member) : Prop where
  wait : Absent x.mem x.waiting
  join : x.phase = .Joining → ∀ w, Batch.Proof.Safe.IsDrawn x.plan w → ¬ (x.mem.points w).There
  blind : sentBy x + 1 < rounds x.plan → ∀ w, DrawnFrom x.plan w .Blind → ¬ (x.mem.points w).There
  late : ∀ l ∈ x.plan.link, sentBy x ≤ l.after.val + 4 → ∀ w, Late x.plan w → ¬ (x.mem.points w).There
  outs : ∀ p < x.plan.steps.val.length, x.done < (step x.plan p).round.val →
    (∀ a ∈ moves (step x.plan p), ¬ (x.mem.points a.2.val).There) ∧ ∀ u ∈ (step x.plan p).public, ¬ (x.mem.publics u.val).There
  sums : ∀ w < x.plan.nodes.val.length, Unfolds x.plan w → (x.mem.points w).There → Made x.plan x.mem w
  link : x.phase ≠ .Joining → ∀ l ∈ x.plan.link, ∃ z ∈ x.link, Linked' x.plan x.rid x.views x.mem l x.done (sentBy x) z
  view : x.g = x.views[x.done]!
theorem operand_lt (h : NodeOk P w) {a} (ha : a ∈ operands (node P w).op) : a < w := by
  have k := h.2.2.2.2
  unfold operands at ha
  split at ha <;> rename_i e <;> try (rw [e] at k; simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha k)
  · rcases ha with rfl | rfl; exacts [k.2.1.1.1, k.2.2.1.1]
  · exact ha ▸ k.2.1.1
  · exact ha ▸ k.2.1.1.1
  · exact ha ▸ k.2.1.1.1
  · exact ha ▸ k.2.1
  · obtain ⟨c, hc, rfl⟩ := ha; exact (k.2.2 c hc).1.1
  · obtain ⟨c, hc, rfl⟩ := ha; exact (k.2.2.2.2.2.2.1 c hc).1
  · obtain ⟨c, hc, rfl⟩ := ha; exact (k.2.2 c hc).1.1
  · cases ha
theorem read_lt (h : Framed P) (K : LinkOk P) {d} (hd : d ∈ dealers P) (hw : w ∈ listWire P d :: leafWires P d) : w < P.nodes.val.length := by
  rcases List.mem_cons.1 hw with rfl | hw
  exacts [(Dispute.list_wire h (K.dealers d hd)).1, (Link.leaf_is K (K.dealers d hd) hw).choose_spec.1]
theorem Made.lasts (h : FirmOk P) (a : Made P m w) (s : Lasts P m m') (e : m'.points w = m.points w) : Made P m' w :=
  let ⟨m₀, a1, a2, a3, a4⟩ := a; ⟨m₀, a1.trans h s, a2, a3, e.trans a4⟩
theorem coin_lasts (s : Lasts P m m') {rid i} (t : (replyAt P m (coinPlace P i)).There) : coinTape P rid m' i = coinTape P rid m i := by
  rw [coinTape, s.reply t, coinTape]
theorem Linked'.lasts (h : FirmOk P) (o : Dispute.OwnLate P) {rid views views' l d s z} (hl : l ∈ P.link) (a : Linked' P rid views m l d s z)
    (t : Lasts P m m') (v : ∀ i < views.length, i < views'.length ∧ views'[i]! = views[i]!) : Linked' P rid views' m' l d s z := by
  refine ⟨a.factors, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · obtain ⟨a1, a2⟩ := a.weights c
    exact ⟨t.reply a1 ▸ a1, by rw [← a2]; simp only [linkWeigh, weightTape, coin_lasts t a1]⟩
  · obtain ⟨a1, a2, a3⟩ := a.coin c
    exact ⟨t.reply a1 ▸ a1, (v _ a2).1, by rw [(v _ a2).2, coin_lasts t a1]; exact a3⟩
  · obtain ⟨a1, a2, -⟩ := a.coin (by omega)
    obtain ⟨m₀, b1, b2, b3⟩ := a.rows c
    rw [(v _ a2).2, coin_lasts t a1]
    exact ⟨m₀, b1.trans h t, b2, fun w k => (t.same (op_unmasked h (.inr (late_given h ⟨l, hl, rfl⟩ (i := 0) k)))
      (b3 w k ▸ rows_there o _ _ _ _ k)).trans (b3 w k)⟩
theorem Linked'.same (h : FirmOk P) (o : Dispute.OwnLate P) {rid views l d s z} (hl : l ∈ P.link) (a : Linked' P rid views m l d s z)
    (t : Lasts P m m') : Linked' P rid views m' l d s z := a.lasts h o hl t fun _ i => ⟨i, rfl⟩
/-- A step that writes wires in A alone, which were not there and are no sums that wait and no shown wires. -/
theorem Clean.quiet (h : FirmOk x.plan) (c : Clean x) (s : Writes A x.mem m) (n : ∀ w, A w → ¬ (x.mem.points w).There ∧ ¬ Local (node x.plan w).op ∧
    (node x.plan w).op ≠ .Shown) (q : Queued x.plan x.waiting) : Absent m x.waiting ∧ (∀ p < x.plan.steps.val.length, x.done < (step x.plan p).round.val →
      (∀ a ∈ moves (step x.plan p), ¬ (m.points a.2.val).There) ∧ ∀ u ∈ (step x.plan p).public, ¬ (m.publics u.val).There) ∧
      ∀ w < x.plan.nodes.val.length, Unfolds x.plan w → (m.points w).There → Made x.plan m w := by
  refine ⟨fun r => ⟨(c.wait r).1, fun w hw => s.1 w (fun a => (n w a).2.1 (q r w hw).2) ▸ (c.wait r).2 w hw⟩, fun p hp r => ⟨fun a ha =>
    s.1 _ (fun t => (n _ t).2.2 ((flows h).wires p hp a ha).2.2.1) ▸ (c.outs p hp r).1 a ha, s.2 ▸ (c.outs p hp r).2⟩, fun w hw u t => ?_⟩
  have e := s.1 w fun a => (n w a).2.1 u.1
  exact (c.sums w hw u (e ▸ t)).lasts h (s.lasts fun w a => (n w a).1) e
theorem drawn_kind (d : Batch.Proof.Safe.IsDrawn P w) : ¬ Local (node P w).op ∧ (node P w).op ≠ .Shown ∧ (node P w).op ≠ .Given := by
  obtain ⟨G, i, e | e⟩ := d <;> simp [e, Local]
/-- Forming keeps the state clean. -/
theorem Clean.form (h : FirmOk x.plan) (o : Dispute.OwnLate x.plan) (c : Clean x) (q : Queued x.plan x.waiting)
    (T : ∀ w < x.plan.nodes.val.length, (x.toParty.form.mem.points w).There → Sized x.plan x.toParty.form.mem w) :
    Clean { x with toParty := x.toParty.form } := by
  obtain ⟨s, a, f⟩ := form_clean x.toParty q c.wait
  obtain ⟨w1, -⟩ := form_writes x.toParty
  have keep : ∀ w, ¬ Local (node x.plan w).op → x.toParty.form.mem.points w = x.mem.points w := fun w n => w1.1 w fun t => n (q _ _ t).2
  refine ⟨a, fun j w d => keep w (drawn_kind d).1 ▸ c.join j w d, fun j w d => keep w (drawn_kind (drawn_of d)).1 ▸ c.blind j w d,
    fun l hl j w d => keep w (by simp [late_given h ⟨l, hl, rfl⟩ (i := 0) d, Local]) ▸ c.late l hl j w d, fun p hp r => ⟨fun b hb =>
      keep b.2.val (by simp [((flows h).wires p hp b hb).2.2.1, Local]) ▸ (c.outs p hp r).1 b hb, s.2 ▸ (c.outs p hp r).2⟩, fun w hw u t => ?_,
    fun j l hl => let ⟨z, hz, k⟩ := c.link j l hl; ⟨z, hz, k.same h o hl s.lasts⟩, c.view⟩
  rcases f w u t with t | t
  · exact (c.sums w hw u t).lasts h s.lasts (s.1 w t)
  · exact ⟨_, .refl, fun b hb => ⟨t.1 b hb, T b ((operand_lt (h.nodes w hw) hb).trans hw) (t.1 b hb)⟩, t.2.1, t.2.2⟩
/-- The step of the link. -/
theorem link_step (h : FirmOk x.plan) (o : Dispute.OwnLate x.plan) (c : Clean x) (s : x.stage = .Ready) (j : x.phase ≠ .Joining)
    (v : x.views.length = x.done + 1) {a} (e : x.toParty.linkStep = .ok (.ok (), a)) (T : ∀ w < x.plan.nodes.val.length, (x.mem.points w).There → Sized x.plan x.mem w) :
    ∀ l ∈ x.plan.link, ∃ z ∈ a.link, Linked' x.plan x.rid x.views a.mem l x.done (x.done + 1) z := fun l hl => by
  obtain ⟨z, hz, k⟩ := c.link j l hl
  have sb : sentBy x = x.done := by simp [sentBy, s]
  have at' {i} : AtLink x.plan i x.done ↔ x.done = l.after.val + i := ⟨fun ⟨_, t, e⟩ => Option.mem_unique t hl ▸ e, fun e => ⟨l, hl, e⟩⟩
  have la : Lasts x.plan x.mem a.mem := (link_writes e).lasts fun w t => c.late l hl (by rw [sb, at'.1 t.1]) w t.2
  have k' := k.same h o hl la
  rw [sb] at k k'
  unfold Party.linkStep at e
  rw [show x.toParty.link = some z from hz] at e
  dsimp only at e
  split at e
  · next t =>
    have := at'.1 t
    refine ⟨z, ?_, k'.factors, k'.weights, by omega, by omega⟩
    have e := halts_pure.1 (need_bind.1 e).2
    split at e <;> cases e; rfl
  split at e
  · next t =>
    have d := at'.1 t
    obtain ⟨n, e⟩ := need_bind.1 e
    obtain ⟨b, q, e⟩ := draws_bind.1 e
    cases halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    refine ⟨_, rfl, k.factors, k'.weights, fun _ => ⟨la.reply n.2.1 ▸ n.2.1, by omega, ?_⟩, by omega⟩
    rintro _ ⟨⟩
    rw [coin_lasts la n.2.1, ← d, ← c.view]
  split at e
  · next t =>
    have d := at'.1 t
    obtain ⟨n, e⟩ := need_bind.1 e
    cases halts_pure.1 e
    obtain ⟨c1, c2, c3⟩ := k.coin (by omega)
    obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 n.1
    have K := link_ok h hl
    refine ⟨_, rfl, k.factors, k'.weights, fun _ => ⟨la.reply c1 ▸ c1, c2, nofun⟩, fun _ => ⟨x.mem, la, fun d hd => ⟨(n.2.2 d hd).1, (n.2.2 d hd).2.1,
      fun w hw => ⟨(n.2.2 d hd).2.2 w hw, T w (read_lt h.toFramed K hd hw) ((n.2.2 d hd).2.2 w hw)⟩⟩, fun w _ => ?_⟩⟩
    rw [coin_lasts la c1]
    obtain ⟨a, b, _⟩ := z
    obtain rfl : b = [] := k.factors
    obtain rfl := eg
    obtain rfl := c3 g rfl
    rfl
  · rename_i t3 t4
    cases e
    exact ⟨z, hz, k.factors, k.weights, fun t => k.coin (by rw [at'] at t3; omega), fun t => k.rows (by rw [at'] at t4; omega)⟩

end Refine.SeedEngineFirm.Proof.Bridge
