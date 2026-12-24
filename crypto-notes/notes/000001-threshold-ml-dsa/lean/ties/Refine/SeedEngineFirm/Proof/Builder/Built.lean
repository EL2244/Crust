import Refine.SeedEngineFirm.Proof.Builder.Tallying
import Refine.SeedEngineFirm.Proof.Builder.Ripe
import Refine.SeedEngineFirm.Proof.Builder.Begin
/-! # Built programs are sound, and what each call keeps -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (need need_refused)
open Full (Firm Wider Held Own spent fixedOf settle)
variable {c d : Program} {n m z : ℕ} {P : Plan}

/-- The three calls that are treated apart, and the others. -/
theorem call_cases (x : Call) : x = .old .grow ∨ (∃ i π, x = .old (.named i π)) ∨ (∃ u r, x = .tally u r) ∨
    x ≠ .old .grow ∧ (∀ i π, x ≠ .old (.named i π)) ∧ ∀ u r, x ≠ .tally u r := by
  simp only [ne_eq, ← not_exists]; tauto
theorem Sound.next (S : Sound c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (h1 : x.cost c ≤ m) (h2 : n + x.adds c ≤ m)
    (hm : m < 2 ^ 31) : Sound (x.next c) m := by
  rcases call_cases x with rfl | ⟨i, π, rfl⟩ | ⟨u, r, rfl⟩ | no
  · exact S.grow.mono (le_trans (Nat.le_add_right ..) h2) hm
  · exact (S.mono (le_trans (Nat.le_add_right ..) h2) hm).named i π (by simp only [Call.adds] at h2; omega)
  · exact (S.tally u r h2 hm).1
  · obtain ⟨a, b, e, -⟩ := made_next (z := 0) S.firm hm S.modes.2 x hx hc h1 h2 no fun _ _ => Nat.zero_le _
    exact S.turn a hm b e
theorem Built.sound (h : Built c n) : Sound c n := by
  induction h with
  | batch t U m a b d => exact sound_batch a U b d
  | run t U m a b => exact sound_run a U b
  | audit t U m a b => exact sound_audit a U b
  | @call c n m x _ a b d ih => exact ih.next x a (by omega) (by omega) (by have := adds_le c x; omega) d
  | within x _ a b d e f ih => exact ih.next x a b d e f
theorem Built.firm (h : Built c n) : Firm c n ∧ n < 2 ^ 31 := ⟨h.sound.firm, h.sound.small⟩
theorem May.sound {x : Call} (h : May c x) : ∃ n, Sound c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31 :=
  let ⟨n, a, b⟩ := h; ⟨n, a.sound, b⟩

/-- What each call leaves of a program, where the first z wires stand. -/
structure Left (z : ℕ) (c d : Program) : Prop where
  fixed : d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.run = c.plan.run ∧ fixedOf d.plan = fixedOf c.plan
  back : d.refused = false → c.refused = false
  nodes : c.plan.nodes.val.length ≤ d.plan.nodes.val.length ∧ c.plan.nodes.val.take z <+: d.plan.nodes.val ∧
    ∀ w < c.plan.nodes.val.length, node d.plan w = { node c.plan w with output := (node d.plan w).output }
  lists : c.plan.steps.val <+: d.plan.steps.val ∧ c.plan.publics.val <+: d.plan.publics.val ∧ rounds c.plan ≤ rounds d.plan
  fresh : Spares c.plan d.plan
  lines : (bareLines c.plan).take c.growth.covered.val.length <+: bareLines d.plan ∧ c.growth.covered.val.length ≤ d.growth.covered.val.length
  shut : ∀ l, l <+: c.plan.regions.val → (∀ G ∈ l, G.apart = true) → l.length ≤ c.growth.regions.val →
    l <+: d.plan.regions.val ∧ l.length ≤ d.growth.regions.val
  tallies : ∃ l, bareTallies d.plan = bareTallies c.plan ++ l ∧ ∀ k ∈ l, k.wires.1.val = c.plan.nodes.val.length
  edits : Edits c d
  bits : firmBits d.plan = firmBits c.plan ∨ firmBits d.plan = (c.wide.getD 0#usize).val
theorem Turn.left (T : Turn z c d) (E : Edits c d) : Left z c d :=
  let ⟨_, a⟩ := T.marks; let W := a.wider
  ⟨⟨W.terms, W.parties, W.run, W.firm⟩, a.refused, ⟨W.nodes, T.nodes, W.node⟩, ⟨W.steps, W.publics, by unfold rounds; rw [T.calm.rounds.1]⟩,
    a.fresh, ⟨T.lines, a.fixed.2.2.2⟩, fun l x y o => ⟨T.shut l x y, a.fixed.2.1 ▸ o⟩, ⟨[], by simp [T.calm.firm.1]⟩, E, .inl T.calm.firm.2⟩
theorem left_grow (S : Sound c n) : Left z c (grow c).2 ∧ (grow c).2.wide = c.wide := by
  have x := grew S.firm
  have a := (turn_settle (z := z) S.firm).left (edits_of rfl)
  have p := (place_region S.firm.settle).1
  have g := S.firm.grown.2.2.2.1
  have e : (settle c).plan.firm = c.plan.firm ∧ (settle c).wide = c.wide ∧ (settle c).growth.regions = c.growth.regions ∧
    (settle c).plan.regions = c.plan.regions := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨F, eF⟩ := firm_some S.firm
  generalize settle c = s at *
  generalize (grow c).2 = d at *
  obtain ⟨p1, p2, p3⟩ := x.parts
  refine ⟨⟨by rw [p1, x.same]; exact a.fixed, fun ok => a.back (x.back ok), by rw [x.same]; exact a.nodes,
    ⟨by rw [x.same]; exact a.lists.1, by rw [x.same]; exact a.lists.2.1, a.lists.2.2.trans x.rounds⟩, by rw [x.same]; exact a.fresh,
    by rw [x.same]; exact a.lines, fun l y o k => ⟨?_, ?_⟩, ⟨[], by simpa [bareTallies, tallies_same, p2] using congrArg _ (by rw [tallies, e.1]; rfl)⟩,
    edits_of (e.1 ▸ p3), ?_⟩, by rw [x.same]; exact e.2.1⟩
  · rw [x.same]; exact (List.prefix_take_iff.2 ⟨e.2.2.2 ▸ y, e.2.2.1 ▸ k⟩).trans p
  · rcases x.marks with ⟨-, q⟩ | ⟨-, -, -, q, -⟩ <;> rw [q]
    exacts [e.2.2.1 ▸ k, e.2.2.2 ▸ y.length_le]
  · rcases x.firm with ⟨q, -⟩ | ⟨q, -⟩ <;> simp [firmBits, q, e.1, e.2.1, eF]
theorem left_next (S : Sound c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (ho : ∀ w, x = .old (.first (.output w)) → z ≤ w.val) :
    Left z c (x.next c) ∧ ((∀ b, x ≠ .old (.first (.checkRing b))) → (x.next c).wide = c.wide) := by
  have le := adds_le c x
  rcases call_cases x with rfl | ⟨i, π, rfl⟩ | ⟨u, r, rfl⟩ | no
  · exact ⟨(left_grow S).1, fun _ => (left_grow (z := z) S).2⟩
  · have a := ((turn_need (z := z) S.firm (c.plan.run ∧ π.val < 2 ^ 16)).trans (turn_settle (S.firm.need _))).left (edits_of rfl)
    exact ⟨{ a with edits := edits_of rfl }, fun _ => rfl⟩
  · have a := (S.tally u r le_rfl hc).2
    obtain ⟨s1, s2, s3, s4, s5⟩ := a.same
    obtain ⟨k, e, y⟩ := a.tallies
    have W := a.wider
    exact ⟨⟨⟨W.terms, W.parties, W.run, W.firm⟩, a.back, ⟨W.nodes, (List.take_prefix ..).trans a.nodes, W.node⟩,
      ⟨W.steps, W.publics, le_of_eq (congrArg (·.val.length) s3.symm)⟩, a.fresh, a.lines, fun l x y o => ⟨a.shut l x y, s2 ▸ o⟩,
      ⟨[{ k with rule := 0#u64 }], (congrArg (List.map _) e).trans (List.map_append ..), by simpa using y⟩, edits_of s5, .inl s4⟩, fun _ => s1⟩
  · obtain ⟨-, b, e, w⟩ := made_next S.firm hc S.modes.2 x hx hc (Nat.le_add_left ..) (by omega) no ho
    exact ⟨b.left e, w⟩
theorem Left.has (a : Left z c d) (h : Firm d m) {w : ℕ} (x : Has c w) : Has d w := by
  obtain ⟨x1, x2, -⟩ := Full.has_iff.1 x.1.1
  obtain ⟨F, e⟩ := firm_some h
  obtain ⟨l, y1, y2⟩ := a.tallies
  refine ⟨⟨Full.has_iff.2 ⟨x1.trans_le a.nodes.1, fun s hs => (a.fresh s hs).elim (x2 s) fun o => Full.not_spent fun b hb => ?_,
    by simp [(h.extra F e).modes.2.1]⟩, fun k hk => ?_⟩, by rw [a.nodes.2.2 w x1]; exact x.2⟩
  · have := o b hb; omega
  · have m : { k with rule := 0#u64 } ∈ bareTallies d.plan := List.mem_map_of_mem (f := fun c : firm.Tallied => { c with rule := 0#u64 }) hk
    rcases List.mem_append.1 (y1 ▸ m) with o | o
    · obtain ⟨j, hj, q⟩ := List.mem_map.1 o
      have q := congrArg firm.Tallied.wires q
      exact (show j.wires = k.wires from q) ▸ x.1.2 j hj
    · exact .inl (x1.trans_eq (y2 _ o).symm)
theorem keeps : Keeps := fun c x h => by
  obtain ⟨n, S, hx, hc⟩ := h.sound
  obtain ⟨a, w⟩ := left_next (z := 0) S x hx hc fun _ _ => Nat.zero_le _
  have le := adds_le c x
  have S' := S.next x hx hc (Nat.le_add_left ..) (by omega) hc
  obtain ⟨e1, e2, -⟩ := fixed_parts a.fixed.2.2.2
  refine ⟨⟨a.fixed.1, a.fixed.2.1, a.fixed.2.2.1, e2, e1, fun y => Bool.eq_true_of_not_eq_false fun o => by simp [a.back o] at y, w⟩,
    fun v hv => ⟨hv.trans_le a.nodes.1, a.nodes.2.2 v hv, a.has S'.firm⟩, ⟨a.lists.1, a.lists.2.1⟩, ?_⟩
  rintro P i t rfl
  exact (made_copy (z := 0) S.firm hc S.modes.2 hx (Nat.le_add_left ..) (by omega)).2 fun ok => (S'.ruled ok).1

/-! ## What later programs keep of a plan -/
structure Past (P : Plan) (c : Program) : Prop where
  runs : c.plan.run = true ∧ P.run = true ∧ c.plan.terms = P.terms ∧ c.plan.parties = P.parties ∧ rounds P ≤ rounds c.plan
  earlier : P.nodes.val <+: c.plan.nodes.val ∧ P.steps.val <+: c.plan.steps.val ∧ P.publics.val <+: c.plan.publics.val ∧
    P.regions.val <+: c.plan.regions.val ∧ bareLines P <+: bareLines c.plan
  shut : (∀ G ∈ P.regions.val, G.apart = true) ∧ P.regions.val.length ≤ c.growth.regions.val ∧ P.lines.val.length ≤ c.growth.covered.val.length
  plain : P.checks.val = [] ∧ P.seals = none ∧ P.firm.isSome ∧ fixedOf c.plan = fixedOf P
  tallies : bareTallies P <+: bareTallies c.plan
  bare : ∀ p < P.steps.val.length, IsBare c.plan p ↔ IsBare P p
  bits : firmBits P = 0 ∨ firmBits c.plan = firmBits P ∧ firmBits P = (c.wide.getD 0#usize).val
  appended : c.refused = false → ∀ a ∈ c.plan.firm, ∀ b ∈ P.firm, a.appended = b.appended ∨ b.appended.2.val = 0 ∧ 0 < a.appended.1.val
theorem Past.left (p : Past P c) (h : Firm c n) (a : Left P.nodes.val.length c d) (w : d.wide = c.wide) : Past P d := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := p.earlier
  obtain ⟨a1, a2, a3, a4⟩ := a.fixed
  obtain ⟨l, t, -⟩ := a.tallies
  have r := a.shut _ e4 p.shut.1 p.shut.2.1
  refine ⟨⟨a3 ▸ p.runs.1, p.runs.2.1, a1 ▸ p.runs.2.2.1, a2 ▸ p.runs.2.2.2.1, p.runs.2.2.2.2.trans a.lists.2.2⟩,
    ⟨(List.prefix_take_iff.2 ⟨e1, le_rfl⟩).trans a.nodes.2.1, e2.trans a.lists.1, e3.trans a.lists.2.1, r.1,
      (List.prefix_take_iff.2 ⟨e5, by simpa [bareLines] using p.shut.2.2⟩).trans a.lines.1⟩, ⟨p.shut.1, r.2, p.shut.2.2.trans a.lines.2⟩,
    ⟨p.plain.1, p.plain.2.1, p.plain.2.2.1, a4.trans p.plain.2.2.2⟩, t ▸ p.tallies.trans (List.prefix_append ..),
    fun q hq => Iff.trans ⟨fun y => (a.edits.bare.2 q y).resolve_right fun o => by have := e2.length_le; omega, a.edits.bare.1 q⟩ (p.bare q hq),
    p.bits.imp id fun y => ⟨a.bits.elim (·.trans y.1) (·.trans y.2.symm), w ▸ y.2⟩, fun ok x hx b hb => ?_⟩
  obtain ⟨F, e⟩ := firm_some h
  rcases a.edits.appended ok x hx F e with y | y <;> rcases p.appended (a.back ok) F e b hb with o | o
  · exact .inl (y.trans o)
  · exact .inr (y ▸ o)
  · exact .inr ⟨by rw [← o, y.1]; rfl, y.2.1⟩
  · exact .inr ⟨o.1, y.2.1⟩
theorem grow_some (h : (grow c).1 = some P) : (grow c).2.plan = P ∧ (grow c).2.refused = false := by
  rcases grow_cases c with ⟨-, e⟩ | ⟨a, e⟩ <;> rw [e] at h ⊢
  · cases h
  · exact ⟨Option.some.inj h, a⟩
theorem plain_of (S : Sound c n) : c.plan.checks.val = [] ∧ c.plan.seals = none :=
  let ⟨F, e⟩ := firm_some S.firm
  ⟨(S.firm.extra F e).modes.2.1, Option.map_eq_none_iff.1 S.even.kind⟩
theorem Since.past (h : Since P c n) : Built c n ∧ Past P c := by
  induction h with
  | @start c n m b hn b' hP =>
    refine ⟨b', ?_⟩
    obtain ⟨e, ok⟩ := grow_some hP
    have x := grew b.sound.firm
    have S := b'.sound
    have l := b.sound.firm.settle_lengths
    have y := (x.settles b.sound.settle ok).1
    obtain ⟨-, -, run, e0, -⟩ := x.marks.resolve_left (by simp [ok])
    obtain ⟨F, eF⟩ := firm_some b.sound.firm.settle
    rw [← e]
    refine ⟨⟨y.wider.run.trans run, y.wider.run.trans run, rfl, rfl, le_rfl⟩,
      ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩,
      ⟨fun G hG => S.shut G (by rwa [e0, ← y.same.2.2.2.2, List.take_length]), by rw [e0, y.same.2.2.2.2], ?_⟩,
      ⟨(plain_of S).1, (plain_of S).2, S.firm.mode, rfl⟩, List.prefix_rfl, fun _ _ => Iff.rfl, ?_, fun _ a ha b hb => .inl ?_⟩
    · rw [y.same.2.2.2.1, x.same, l.1]; exact l.2.ge
    · rcases x.firm with ⟨q, o⟩ | ⟨q, -⟩
      · exact .inl (S.unwide (y.same.1 ▸ o))
      · exact .inr ⟨rfl, by rw [(left_grow (z := 0) b.sound).2]; simp [firmBits, q, eF]; rfl⟩
    · rw [Option.mem_unique ha hb]
  | call x _ a b g d e ih =>
    obtain ⟨y, w⟩ := left_next ih.1.sound x a d b
    exact ⟨e, ih.2.left ih.1.sound.firm y (w g)⟩
/-- The second half of Grown. -/
theorem grown_later (P c n) (h : Since P c n) : ∀ P' ∈ (grow c).1, Extends P' P 0 := by
  intro P' hP
  obtain ⟨b, p⟩ := h.past
  have q := p.left b.sound.firm (left_grow b.sound).1 (left_grow (z := 0) b.sound).2
  have S := b.sound.grow
  obtain ⟨e, ok⟩ := grow_some hP
  rw [← e]
  obtain ⟨e1, e2, e3, e4, e5⟩ := q.earlier
  obtain ⟨F, eF⟩ := firm_some S.firm
  obtain ⟨G, eG⟩ := Option.isSome_iff_exists.1 q.plain.2.2.1
  have fx := q.plain.2.2.2
  have bits := q.bits
  simp only [fixedOf, firmBits, eF, eG, Option.map_some, Option.elim_some, Option.some.injEq, Prod.mk.injEq] at fx bits
  refine ⟨q.runs, ⟨e1, e2, e3, e4, e5, by simp [bareChecks, q.plain.1]⟩, fun s hs => (S.firm.steps s (List.mem_of_mem_drop hs)).2.2.2.1 ok,
    fun _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _,
    ⟨by simp [eF, eG, fx], ⟨q.tallies, fun _ _ _ _ => Nat.zero_le _⟩, q.bare, fun a ha b hb => ?_⟩,
    by simp [ExtendsSeals, q.plain.2.1, (plain_of S).2]⟩
  have ap := q.appended ok a ha b hb
  obtain rfl := Option.mem_unique ha eF
  obtain rfl := Option.mem_unique hb eG
  exact ⟨fx.1, bits.symm.imp (fun y => UScalar.eq_of_val_eq y.1) id, ap⟩

end Refine.SeedEngineFirm.Builder
