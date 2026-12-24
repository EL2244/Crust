import Refine.MoulinHelped.Proof.Key.EarlyIs
import Refine.MoulinHelped.Proof.Wire.Back
open Common Refine.Moulin MoulinHelped
/-! # The rounds 4 to 16 of key generation -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {ρ : ℕ} {y : Bytes}
  {s : keygen.KeyGen} {H : Here G} {k : EarlyRest G}

theorem rounds_show (n : ℕ) (h3 : 3 ≤ n) (h : n ≤ 15) : (Task.keygen ρ : MoulinHelped.Task G).rounds.getD n [] =
    [.sum (Task.keygen ρ : MoulinHelped.Task G).dealers [(false, allSteps.getD (n - 3) 0)]] := by interval_cases n <;> rfl
theorem rounds_check (n : ℕ) (h : n < 7) : (Task.keygen ρ : MoulinHelped.Task G).rounds.getD (16 + n) [] = (checkRounds (Task.keygen ρ : MoulinHelped.Task G)).getD n [] := by
  interval_cases n <;> rfl
theorem party_old {e} {c : channel.Channel} (h : Early X role ρ y s H) (hc : ChannelIs role e 0 c H) : H.l.party ∈ H.l.task.partyList := by
  have := mem_partiesOf.1 hc.member
  rw [h.task] at this ⊢
  exact mem_olds.2 (this.resolve_right (by simp [Task.receivers]))
theorem Early.sent_fields (h : Early X role ρ y s H) (S : Outgoing G (PartyState G)) : (H.sent' S).l.fields = H.l.fields := (h.sent S).fields.trans h.fields.symm
/-- A message of sums, deals and empty echoes can leave. -/
theorem Early.staged {e} {c : channel.Channel} (h : Early X role ρ y s H) (hc : ChannelIs role e 0 c H) (hn : H.l.n ≠ 0) (S : Outgoing G (PartyState G))
    (hl : S.lists = false) (ne : H.l.fields ≠ []) (hf : ∀ f ∈ H.l.fields, (∃ a b, f = .sum a b) ∨ (∃ b, f = .deal b) ∨
      ∃ w, f = .echo w H.l.task.partyList H.l.task.partyList [] [] ∧ S.echo = H.l.task.parties) : Staged X role (H.sent' S) := by
  have e := h.sent_fields S
  have old := party_old h hc
  refine ⟨⟨roundOk_session hc.group.sound h.attempts (.inl (show H.l.task.receivers = ∅ by rw [h.task]; rfl)), fun r _ => ⟨hn, h.keyed' hn r⟩, fun f m tg j hj => ?_, fun _ w x m => ?_⟩,
    sized_of_values fun f m => ?_, fun q => ?_, fun _ => back_of_quiet X hl, e ▸ ne⟩
  · rcases hf f (e ▸ m) with ⟨a, b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, q⟩
    · cases tg
    · cases tg
    · exact (show j ∈ S.echo from q ▸ mem_olds.1 (List.mem_filter.1 hj).1)
  · rcases hf _ (e ▸ m) with ⟨a, b, q⟩ | ⟨b, q⟩ | ⟨w, q, -⟩ <;> cases q
  · rcases hf f (e ▸ m) with ⟨a, b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, q⟩ <;> simp
  · obtain ⟨f, m, q⟩ := List.any_eq_true.1 q
    rcases hf f (e ▸ m) with ⟨a, b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, -⟩
    · exact (h.sent S).goes q
    · cases q
    · exact (of_decide_eq_true q).1 old
/-- The abort that the model names after round n. -/
theorem Early.why (h : Early X role ρ y s H) (h3 : 3 ≤ H.l.n) (h16 : H.l.n ≤ 16) {r rs} (hp : H.past = r :: rs) :
    faultOf H.why = if H.l.n = 3 then .NoSquare else refusal H.l.n fun c => (r.sum c).1 := by
  have e : ∃ a b, ((Task.keygen ρ : MoulinHelped.Task G).rounds.getD (H.l.n - 1) []).head? = some (.sum a b) := by
    by_cases c : H.l.n = 3
    · rw [c]; exact ⟨_, _, rfl⟩
    · rw [rounds_show _ (by omega) (by omega)]; exact ⟨_, _, rfl⟩
  obtain ⟨a, b, e⟩ := e
  have t0 : (Task.keygen ρ : MoulinHelped.Task G).attempts = 0 := rfl
  simp only [Here.why, h.attempts, h.task, e, hp, t0, List.headD_cons, ne_eq, not_true, if_false, true_and, refusal]
  split_ifs <;> first | rfl | omega
theorem before_succ (f : List ℕ) {m : ℕ} (h : 4 ≤ m) (h' : m - 4 < f.length) : before f (m + 1) = before f m + f.getD (m - 4) 0 := by
  rw [before, before, show m + 1 - 4 = m - 4 + 1 by omega, List.take_succ_eq_append_getElem h', List.sum_append, List.getD_eq_getElem _ _ h']; simp
theorem prods_landed (c : List (Relation Affine)) (a : Bool → ℕ) (r : Broadcast G) :
    (((lessMasks c a).zip (shownBySum c.length r)).map (·.1.1.length)).sum = prods c := by
  rw [prods]; congr 1
  exact List.ext_getElem (by simp [lessMasks_length, shownBySum]) fun j h1 h2 => by simp [lessMasks]
theorem Cursors.next {D A e pr op td gm m c k' seen a} (h : Cursors m seen a) (p : ProgAt role D A e pr op td gm m c k') (r : Broadcast G) :
    Cursors (m + 1) (seen ++ (lessMasks c a).zip (shownBySum c.length r)) (assign c a).2 := by
  obtain ⟨h4, h16, c1, c2, c3, c4⟩ := p.counts
  have l : m - 4 < 13 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [assign_snd, h.plain, c2, before_succ plainSteps h4 l, Nat.add_assoc]
  · rw [assign_snd, h.kept, c3, before_succ keptSteps h4 l, Nat.add_assoc]
  · rw [List.map_append, List.sum_append, h.products, prods_landed, c4, before_succ productSteps h4 l, Nat.add_assoc]
  · rw [List.length_append, h.count, before_succ allSteps h4 l, Nat.add_assoc, ← c1]; simp [lessMasks_length, shownBySum]
theorem tables (m : ℕ) (h4 : 4 ≤ m) (h : m ≤ 16) : before plainSteps m + plainSteps.getD (m - 4) 0 ≤ 6151 ∧ before keptSteps m + keptSteps.getD (m - 4) 0 ≤ 4482 ∧
    before allSteps m + allSteps.getD (m - 4) 0 ≤ 20000 ∧ keySteps.getD (m - 4) 0 + testSteps.getD (m - 4) 0 = allSteps.getD (m - 4) 0 := by
  interval_cases m <;> decide
/-- The results of claims under kept masks from the start of the round. -/
theorem held_tied {c c' : List (Relation Affine)} (h : ∀ x ∈ c, x.mask = some true) (a : Bool → ℕ) (r : Broadcast G) {j : ℕ} (hj : j < c.length)
    (pts : Bool → ℕ → Moulin.Fp) : heldOf (resultsOf (c ++ c') a r) j pts = pts true (a true + j) + (r.sum j).1 := by
  have l : j < (c ++ c').length := by rw [List.length_append]; omega
  rw [heldOf_results _ _ _ l, maskAt_eq _ _ l, List.getElem_append_left hj, h _ (List.getElem_mem hj), List.take_append_of_le_length hj.le,
    Option.elim, masksIn_all fun x hx => h x (List.mem_of_mem_take hx), if_pos rfl, List.length_take, Nat.min_eq_left hj.le]
  show _ + (r.sum j).1 * 1 = _
  rw [mul_one]; rfl

/-- What follows the tests of a round: the claims, their count and their sum. H has taken the reply, and s holds its channel. -/
theorem writes (h : Early X role ρ y s H) (hc : ChannelIs role true 0 s.ch H) {seen a e r3 f bad} {shown out : Slice U64} (x : PartyState G → MoulinHelped.Message G)
    (hg : EngineAt role s.engine H.l.task H.l.party H.own seen a [] 0 [] false) (cu : Cursors (H.l.n + 1) seen a) (h3 : 3 ≤ H.l.n) (h15 : H.l.n ≤ 15)
    (hb : bad = faultOf H.why) {z} (A : Advances role H.l.task H.l.party H.own e seen a s s.ch.round f bad shown out z) :
    let F := H.l.task.plan.openings H.l.task H.l.party f a seen (H.l.n + 1) x >>= finish H.l.task H.l.party r3
    (∃ b, z.1 = .Err b ∧ EarlyGoes X role kem C ρ y s.ch H F (.Err b, z.2)) ∨ z.1 = .Ok () ∧ ∃ P : engine.Engine × key.Program → Prop,
      engine.Engine.deals_in z.2.engine ⦃ b => (b = true → key.Program.step z.2.program z.2.engine s.ch.round shown out z.2.opened ⦃ w => P (w.2, w.1) ⦄) ∧
        (b = false → P (z.2.engine, z.2.program)) ⦄ ∧
      ∀ w, P w → key.count s.ch.round ⦃ n => engine.Engine.open (X := X.ext) w.1 z.2.ch n ⦃ u =>
        EarlyGoes X role kem C ρ y s.ch H F (.Ok u.1, { z.2 with engine := u.2, program := w.2 }) ⦄ ⦄ := by
  have rd : s.ch.round.val = H.l.n + 1 := by have := hc.round; rw [h.start] at this; omega
  obtain ⟨r, s1⟩ := z
  obtain ⟨⟨op, td, gm, rfl⟩, ⟨rfl, q⟩ | ⟨c, k', U, q, hD, hN⟩⟩ := A
  · exact .inl ⟨bad, q, rfl, rfl, congrArg _ hb, fun u => by omega⟩
  rw [rd] at hD hN
  refine .inr ⟨q, fun w => EngineAt role w.1 H.l.task H.l.party H.own seen a c 0 [] false ∧
    ProgAt role (Deals role H.l.task H.l.party) (atPts H.l.task H.l.party H.own) e w.2 op td gm (H.l.n + 1) c k',
    spec_mono hg.deals_in fun b e => ⟨fun t => hD (of_decide_eq_true (e ▸ t)), fun t => ?_⟩, fun w ⟨w1, w2⟩ => ?_⟩
  · have d := of_decide_eq_false (e ▸ t)
    exact ⟨hg.idly d _ _ _ _, hN d⟩
  obtain ⟨-, -, cl, -⟩ := w2.counts
  have tb := tables (H.l.n + 1) (by omega) (by omega)
  have fl : H.l.fields = [.sum H.l.task.dealers [(false, c.length)]] := by
    rw [h.fields, rounds_show _ h3 h15, cl, h.task, show H.l.n + 1 - 4 = H.l.n - 3 by omega]
  refine spec_mono (count_spec _ (by omega) (by omega)) fun n hn => spec_mono (w1.open_spec hc (h.named (by omega))
    (by rw [h.task]; exact (small_make ρ).kind) (by omega) n (by rw [hn, rd, cl, tb.2.2.2]) (by omega)) fun u ⟨u1, u2⟩ => ⟨rfl, rfl, ?_⟩
  rw [shows_opens _ _ _ U]
  refine ⟨u.1, rfl, (if_neg (by omega)).symm, PartIs.message X ?_, h.staged hc (by omega) _ rfl (by simp [fl]) (by simp [fl]),
    (h.sent _).code rfl rfl rfl rfl h.idle, ?_, .show r3 e c k' a seen w2 cu u1, rfl⟩
  · rw [h.sent_fields, fl]
    exact u2 _ _ rfl rfl (by rw [rd])
  · rw [show keyed (Here.sent' H _).l.n = true from decide_eq_true (show H.l.n ≠ 0 ∧ H.l.n ≠ 22 by omega)]
    exact hc.sending ..

variable (h : EarlyAt X role kem C ρ y s H k) {d : wire.Landed} {x : Cut G} {common : Bytes} (hd : LandedIs role H.l d x common)
  {o : Host} {c : channel.Channel} (hc : ChannelIs role true 0 c (H.afterAt X o x common))
include hd
/-- The values that a round of shows opens. -/
theorem shown_spec {n : ℕ} {by'} (hf : H.l.fields = [.sum by' [(false, n)]]) :
    wire.Landed.values field.Fp.Insts.Moulin_coreFieldScalar d 0#usize 0#usize ⦃ v => Fps v.val n fun j => ((H.landingAt X x common).r.sum j).1 ⦄ :=
  spec_mono (hd.values_sum side_p (n := 0#usize) (v := 0#usize) (by rw [hf]; rfl) rfl (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common)
    fun v q => (holdsIn_p.1 q).fps.congr fun j _ => by simp [MoulinMajority.skip, Form.span, Here.landingAt]
include h hc
/-- Rounds 4 to 16. -/
theorem program_spec (h2 : 2 ≤ H.l.n) (h14 : H.l.n ≤ 14) (lst) : keygen.KeyGen.impl.program (X := X.ext) { s with ch := c } d ⦃
    EarlyGoes X role kem C ρ y c (H.afterAt X o x common) (k (H.landingAt X x common).r lst) ⦄ := by
  obtain ⟨e1, e2, e3, -, e5, -, -, e8⟩ := after_link (X := X) (H := H) o x common
  have k0 : H.l.task.slots = 0 := by rw [h.task]; rfl
  have ow := after_own (X := X) o x common k0 h2
  have E := h.toEarly.after o x common (by omega)
  have rd : c.round.val = H.l.n + 2 := by have := hc.round; rw [e5, h.start, e3] at this; omega
  have why := E.why (by omega) (by omega) e8
  have cnt : (H.l.task.plan.count H.l.task false).1 = 44047 ∧ (H.l.task.plan.count H.l.task true).1 = 13179 := by
    rw [h.task, (count_make ρ).1, (count_make ρ).2]; exact ⟨rfl, rfl⟩
  generalize H.afterAt X o x common = H' at *
  unfold keygen.KeyGen.impl.program
  cases h.stage with
  | square n2 ts hg =>
    have r4 : c.round = 4#usize := usize_eq (by rw [rd, n2]; rfl)
    have fs : H.l.fields[0]? = some (.sum H.l.task.dealers [(false, H.l.task.plan.signs)]) := by rw [h.fields, n2, h.task]; rfl
    have au : #(H.landingAt X x common).r.audited = H.l.task.attempts ∧ (H.landingAt X x common).r.audited ⊆ range (2 * H.l.task.attempts) := by
      have : (H.landingAt X x common).r.audited = ∅ := by
        show (audited _ H.l.task.audits _ _).1 = ∅
        rw [h.task]; rfl
      rw [this, h.task]; exact ⟨rfl, empty_subset _⟩
    dsimp only
    simp only [if_pos r4, bind_tc_ok]
    refine spec_bind (engine_signs (h.task ▸ small_make ρ) hg hd fs (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) ?_
    rintro ⟨r, g⟩ q
    by_cases z : ∀ n < H.l.task.plan.signs, ((H.landingAt X x common).r.sum n).1 ≠ 0 ∧ IsSquare ((H.landingAt X x common).r.sum n).1
    swap
    · obtain rfl : r = _ := (if_neg z).mp q
      simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
      refine (spec_ok _).2 ⟨rfl, rfl, ?_⟩
      rw [afterSquares, if_neg fun u => z u.1, why, if_pos (by omega)]
      exact ⟨rfl, fun u => by omega⟩
    obtain ⟨v, rfl, hv, hg'⟩ := (if_pos z).mp q
    replace hg' : EngineAt role g H.l.task H.l.party H.own (squaresSeen H.l.task (H.landingAt X x common).r) (startAt H.l.task.plan) [] 0 [] false := hg'
    replace hv : if Deals role H.l.task H.l.party then Fps v.val H.l.task.plan.signs fun n => signOf (H.landingAt X x common).r n (ptsOf H.l.task H.l.party H.own)
      else v.val = [] := hv
    have run : H.l.task.plan.program (signOf (H.landingAt X x common).r) (candidateOf H.l.task (H.landingAt X x common).r) =
        keygenProgram row (cell true) (signOf (H.landingAt X x common).r) := by
      rw [h.task]; show keygenProgram (G.params ρ).row _ _ = _
      rw [h.committee.2.2.2.2]
    rw [afterSquares, if_pos ⟨z, au⟩, run]
    have sg : H.l.task.plan.signs = 30984 ∧ H.l.task.plan.firstKeptMask = 5665 := by rw [h.task]; exact ⟨rfl, rfl⟩
    have cu : Cursors (H'.l.n + 1) (squaresSeen H.l.task (H.landingAt X x common).r) (startAt H.l.task.plan) := by
      rw [e3, n2]; refine ⟨sg.1, sg.2, ?_, by rw [squaresSeen, List.length_map, List.length_range, sg.1]; rfl⟩
      rw [squaresSeen, List.map_map, List.map_congr_left (g := fun _ => 1) (by intros; rfl), List.map_const', List.sum_replicate, List.length_range, sg.1]; rfl
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, secret_deref]
    rw [← e1, ← e2, ← ow] at hg' hv
    have sw : ∀ f a z w, H.l.task.plan.openings H.l.task H.l.party f a z 4 w >>= finish H.l.task H.l.party (H.landingAt X x common).r =
        H'.l.task.plan.openings H'.l.task H'.l.party f a z (H'.l.n + 1) w >>= finish H'.l.task H'.l.party (H.landingAt X x common).r := fun _ _ _ _ => by rw [e1, e2, e3, n2]
    rw [sw, ← e1]
    refine spec_bind (advance_first (s := { s with ch := c, engine := g }) hg' (by rw [e1]; omega) (by rw [e1]; have : startAt H.l.task.plan false = 30984 := sg.1; omega)
      ts _ (alloc.vec.Vec.deref v) (fun dl => by rw [if_pos dl, show H'.l.task.plan.signs = 30984 from e1 ▸ sg.1] at hv; simpa using hv) (faultOf H'.why) c.round r4) fun z A => ?_
    rcases writes (s := { s with ch := c, engine := g }) (kem := kem) (C := C) (r3 := (H.landingAt X x common).r) (E.code rfl rfl rfl rfl h.idle) hc
      (fun o => if H'.l.task.attempts = 0 then {} else H'.l.task.plan.audit H'.l.task H.l.party o (H.landingAt X x common).r) hg' (e1 ▸ cu) (by omega) (by omega) rfl A
      with ⟨b, q, w⟩ | ⟨q, P, w1, w2⟩
    · obtain ⟨_, s1⟩ := z; obtain rfl : _ = _ := q
      simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 w
    · obtain ⟨_, s1⟩ := z; obtain rfl : _ = _ := q
      simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
      refine spec_bind w1 fun b ⟨b1, b2⟩ => spec_bind (Pₘ := P) ?_ fun ⟨g1, p⟩ u => spec_bind (w2 _ u) fun n v => spec_bind v fun ⟨m, g2⟩ u => (spec_ok _).2 u
      cases b
      · exact (spec_ok _).2 (b2 rfl)
      · exact spec_bind (b1 rfl) fun ⟨p1, g2⟩ u => (spec_ok _).2 u
  | «show» r3 e cl k' a seen P cu hg =>
    obtain ⟨h4, -, c1, -⟩ := P.counts
    have tb := tables (H.l.n + 1) h4 (by omega); have tb' := tables (H.l.n + 1 + 1) (by omega) (by omega)
    have fl : H.l.fields = [.sum H.l.task.dealers [(false, cl.length)]] := by
      rw [h.fields, rounds_show _ (by omega) (by omega), c1, h.task, show H.l.n + 1 - 4 = H.l.n - 3 by omega]
    have cu' := cu.next P (H.landingAt X x common).r
    have r4 : ¬ c.round = 4#usize := by scalar_tac
    dsimp only
    simp only [if_neg r4]
    refine spec_bind (shown_spec (X := X) hd fl) fun v hv => ?_
    refine spec_bind (hg.land (alloc.vec.Vec.deref v) (H.landingAt X x common).r (by simpa using hv) (by have := cu.count; omega)) ?_
    rintro ⟨out, g⟩ ⟨ho, hg'⟩
    simp only [Std.uncurry_apply_pair, secret_deref, bind_tc_ok, showing]
    rw [← e1, ← e2, ← ow] at hg' ho P
    rw [← e3] at P cu'
    rw [← e1, ← e2, ← e3]
    refine spec_bind (advance (s := { s with ch := c, engine := g }) hg' (by rw [e1]; omega) P c.round (by omega) (by omega)
      (by rw [e1, cu'.plain, e3, show H.l.n + 1 - 3 = H.l.n + 1 + 1 - 4 by omega]; omega) (by rw [cu'.kept, e3, show H.l.n + 1 - 3 = H.l.n + 1 + 1 - 4 by omega]; omega)
      (fun j hj => shownOf_results _ _ _ hj) (resultsOf_length ..) (fun m6 j hj => ?_) (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref out)
      (by simpa using hv) fun dl => by rw [if_pos dl] at ho; simpa using ho) fun z A => ?_
    · have a5 : a true = 5665 := by rw [cu.kept, ← e3, m6]; rfl
      obtain ⟨c1, c2, rfl, l1, mk⟩ := P.at_six m6
      rw [held_tied mk _ _ (by omega), a5]
    rcases writes (s := { s with ch := c, engine := g }) (kem := kem) (C := C) (r3 := r3) (E.code rfl rfl rfl rfl h.idle) hc (fun _ => {}) hg' cu' (by omega) (by omega)
      (by rw [why, if_neg (by omega)]) A with ⟨b, q, w⟩ | ⟨q, P, w1, w2⟩
    · obtain ⟨_, s1⟩ := z; obtain rfl : _ = _ := q
      simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]; exact (spec_ok _).2 w
    · obtain ⟨_, s1⟩ := z; obtain rfl : _ = _ := q
      simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
      refine spec_bind w1 fun b ⟨b1, b2⟩ => spec_bind (Pₘ := P) ?_ fun ⟨g1, p⟩ u => spec_bind (w2 _ u) fun n v => spec_bind v fun ⟨m, g2⟩ u => (spec_ok _).2 u
      cases b
      · exact (spec_ok _).2 (b2 rfl)
      · exact spec_bind (b1 rfl) fun ⟨p1, g2⟩ u => (spec_ok _).2 u
  | _ => omega
end Refine.Helped.Key
