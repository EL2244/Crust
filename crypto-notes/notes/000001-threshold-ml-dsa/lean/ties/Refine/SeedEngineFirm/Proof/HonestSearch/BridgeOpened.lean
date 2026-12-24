import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeRipe
import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Proof.Slots.Rings
import Refine.SeedEngineFirm.Proof.Slots.Lam
/-! # A party that can be searched meets the premises of its claims -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys}
open Dispute

theorem mem_given {a : ℕ × ℕ × ℕ} : a ∈ given P ↔ ∃ p < P.steps.val.length, ∃ b ∈ moves (step P p), ∃ u ∈ (step P p).public, a = (b.1.val, b.2.val, u.val) := by
  have one (s : Step) : a ∈ ((Dispute.masked s).toList.flatMap fun a => a :: s.also.val.map fun b => (b.1.val, b.2.val, a.2.2)) ↔
      ∃ b ∈ moves s, ∃ u ∈ s.public, a = (b.1.val, b.2.val, u.val) := by
    unfold Dispute.masked moves
    cases s.mask <;> cases s.out <;> cases s.public <;> simp [eq_comm]
  simp only [given, List.mem_flatMap (l := P.steps.val), one]
  exact ⟨fun ⟨s, hs, t⟩ => let ⟨p, hp, e⟩ := exists_step hs; ⟨p, hp, e ▸ t⟩, fun ⟨p, hp, t⟩ => ⟨_, step_mem hp, t⟩⟩
theorem blind_left (h : FirmOk P) (b : P.run = false) {w} (k : DrawnFrom P w .Blind) (d : ℕ) : Left P d w := by
  rintro p hp a ha rfl
  obtain ⟨G, i, e, u⟩ := k
  rcases ((flows h).wires p hp a ha).2.2.2.2 with t | t
  · simp only [SeedEngineFirm.Proof.Safe.Early, b, Bool.false_eq_true, if_false] at t
    rcases t with ⟨G', i', e', u'⟩ | ⟨G', i', e', u'⟩ <;> rcases e with e | e <;> rcases e' with e' | e' <;> rw [e] at e' <;> cases e' <;>
      rw [u] at u' <;> cases u'
  · rcases e with e | e <;> simp [e, Local] at t
theorem reads_row {L : Line} {i : ℕ} {a} (h : a ∈ Dispute.reads P L i) : a.1 ∈ rowWires L := by
  simp only [Dispute.reads, pairs, Dispute.linear, rowWires, Batch.reads, formWires, nats, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ⟨_, ⟨p, hp, rfl⟩ | ⟨d, hd, _, -, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, rfl⟩, rfl | rfl⟩ |
    ⟨_, (⟨u, hu, _, -, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩, rfl⟩
  exacts [.inl (.inl (.inl ⟨p, hp, .inl rfl⟩)), .inl (.inl (.inl ⟨p, hp, .inr rfl⟩)), .inr ⟨_, .inr ⟨d, hd, .inl rfl⟩, rfl⟩,
    .inr ⟨_, .inr ⟨d, hd, .inr rfl⟩, rfl⟩, .inl (.inl (.inr ⟨u, hu, rfl⟩)), .inr ⟨u, .inl (.inr hu), rfl⟩, .inr ⟨u, .inl (.inl hu), rfl⟩]
section
variable (h : FirmOk x.plan) (b : x.plan.run = false) (R : Ripe x) (S : ∀ u < x.plan.publics.val.length, (x.mem.publics u).There)
include h b R
theorem Ripe.free {w} (f : SeedEngineFirm.Proof.Safe.Free x.plan w) : (x.mem.points w).There := R.points w f.1 (f.2.1 _) fun d => .inl (f.2.2 d)
theorem Ripe.shown {p} (hp : p < x.plan.steps.val.length) {a} (ha : a ∈ moves (step x.plan p)) : (x.mem.points a.2.val).There :=
  let ⟨_, w, e, _⟩ := (flows h).wires p hp a ha
  R.points _ w.1 ((flows h).left_shown e _) fun ⟨_, _, d⟩ => by rcases d with d | d <;> simp [e] at d
theorem Ripe.blind {c a s} (k : IsBlind x.plan c a s) (lt : a.val < x.plan.nodes.val.length) : (x.mem.points a.val).There := by
  obtain ⟨-, G, i, e, u⟩ := k
  have d : DrawnFrom x.plan a.val .Blind := ⟨G, i, .inl e, by simpa [b] using u.2.2.1⟩
  exact R.points _ lt (blind_left h b d _) fun _ => .inr d
theorem Ripe.all (st : ∀ G ∈ x.plan.regions.val, G.stream = .Source ∨ G.stream = .Mask ∨ G.stream = .Blind) {w} (hw : w < x.plan.nodes.val.length) :
    (x.mem.points ((Dispute.maskOf x.plan w).elim w (·.1))).There := by
  cases e : Dispute.maskOf x.plan w with
  | some a =>
    obtain ⟨c, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨p, hp, u, hu, _, -, rfl⟩ := mem_given.1 (List.mem_filter.1 (List.mem_of_getLast? e')).1
    exact R.shown h b hp hu
  | none =>
    refine R.points w hw (fun p hp a ha q => ?_) fun ⟨G, i, d⟩ => ?_
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (has_public h hp)
      rw [Dispute.maskOf, Option.map_eq_none_iff, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at e
      exact absurd (by simpa using q) (e _ (mem_given.2 ⟨p, hp, a, ha, u, hu, rfl⟩))
    · have N := (h.nodes w hw).2.2.2.2
      have lt : G.val < x.plan.regions.val.length := by rcases d with d | d <;> rw [d] at N <;> exact N.1
      rcases st _ (region_eq lt ▸ List.getElem_mem lt) with t | t | t
      exacts [.inl (early_batch b (.inl ⟨G, i, d, t⟩)), .inl (early_batch b (.inr ⟨G, i, d, t⟩)), .inr ⟨G, i, d, t⟩]
include S
omit b R in
theorem reply_all {p} (hp : p < x.plan.steps.val.length) : (Check.shownAt x.plan x.mem p).There := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (has_public h hp)
  simpa [Check.shownAt, hu] using S _ (public_in (h.steps p hp) u hu).1.1
theorem Ripe.gap : ∀ y ∈ x.link, GapNeeds x.plan y x.mem := fun y hy => by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (R.link y hy).1
  have F := (batch_of h b).flow.link l hl
  exact ⟨(R.link y hy).2, fun D hD u hu => ⟨R.free h b (free_stands b ((F.2.2.2.2 D hD).1 _ (List.mem_map_of_mem hu)).1),
    reply_all h S (((link_ok h hl).dealers D hD).sums u hu).2.1.1⟩, fun i hi w hw => R.free h b (free_stands b (F.2.2.2.1 i hi w hw))⟩
variable {i : ℕ} (r : IsRing x.plan (0, i))
include r
omit S in
theorem Ripe.row {j} (hj : j ∈ Slots.order (testAt x.plan 0 i)) {w} (hw : w ∈ rowWires (line x.plan j)) : (x.mem.points w).There :=
  R.free h b (free_line h (line_mem ((test_facts (r.test h)).1 j hj)) hw)
theorem Ripe.blinds : Slots.BlindsThere x.plan (testAt x.plan 0 i) x.mem := by
  have T := r.test h
  have lt {a : Wire} (m : a ∈ ((nats (testAt x.plan 0 i).levels.val).flatMap fun p => (step x.plan p).mask.toList ++ (step x.plan p).out.toList) ++
      ((testAt x.plan 0 i).lasts.val.flatMap fun a => [a.mask, a.blind]) ++ ((testAt x.plan 0 i).rows.val ++ (testAt x.plan 0 i).gap.val).filterMap id) :
      a.val < x.plan.nodes.val.length := (T.inside a m).2.trans_le (tally_ok h r.1).ranges.2.2.1
  refine ⟨fun a ha => ?_, fun a ha => (is_blind T ha).elim fun _ k => R.blind h b k (lt (List.mem_append_right _ (List.mem_filterMap.2 ⟨_, ha, rfl⟩)))⟩
  obtain ⟨p, -, -, -, -, -, k⟩ := T.lasts a ha
  exact ⟨reply_all h S p.1.1, R.blind h b k (lt (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩))))⟩
theorem Ripe.rows (V : ∀ L ∈ x.plan.lines.val, ∀ u ∈ L.public, ∀ l, x.mem.publics u.val ≠ .lanes l) : Slots.RowsThere x.plan (testAt x.plan 0 i) x.mem := by
  have T := r.test h
  have near {j} (hj) (a) (ha : a ∈ (line x.plan j).wire.toList ++ (line x.plan j).parts.val ++ (line x.plan j).dot.toList.flatMap fun d =>
    [d.left.wire, d.right.wire]) := R.row h b r (j := j) hj (List.mem_append_right _ (List.mem_map_of_mem ha))
  refine ⟨fun a ha => ?_, fun j hj => ⟨fun w hw => ?_, fun a ha => near hj a (by simp [show _ = some a from ha]), fun u hu => ?_,
    fun y hy a ha e => ?_, fun D hD => ⟨near hj _ (by simp [show _ = some D from hD]), near hj _ (by simp [show _ = some D from hD])⟩⟩⟩
  · obtain ⟨-, -, -, -, u, n, -⟩ := T.lasts a ha
    exact R.points _ ((test_facts T).2.2.1 a ha) (fun p hp c hc e => absurd (UScalar.eq_of_val_eq e ▸ moves_spent hc) (n _ (step_mem hp)))
      fun _ => .inl (early_mask u)
  · rcases List.mem_append.1 hw with hw | hw
    · exact R.row h b r hj (List.mem_append_left _ hw)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
      exact near hj a (by simp [ha])
  · have m := line_mem ((test_facts T).1 j hj)
    exact ⟨S _ ((h.size.2.2.2.lines _ m).2.2 u hu), V _ m u hu⟩
  · rw [(batch_of h b).search.plain.2.1 _ (line_mem ((test_facts T).1 j hj))] at ha; cases ha
omit S in
theorem Ripe.kept {l} (hl : l < (testAt x.plan 0 i).levels.val.length) : Slots.KeptThere x.plan (testAt x.plan 0 i) x.mem l := by
  have T := r.test h
  obtain ⟨⟨q, -⟩, -⟩ := T.levels l ((test_facts T).2.1 ▸ hl)
  obtain ⟨_, o, -, eo⟩ := masked_of (h.steps _ q.1) (.inl q.2.1)
  obtain ⟨a, ha, rfl⟩ := out_moves (h.steps _ q.1) eo
  rw [Slots.KeptThere, Check.keptAt, eo]
  exact R.shown h b q.1 ha
end

/-- In one ring, where InRing reads this ring and a draw of one element gives one. -/
theorem passes {R T : Type} [CommRing R] (C : Dead R T) {d : Dying} (h : FirmOk d.x.plan) (b : d.x.plan.run = false) (p : Ripe d.x) (s : d.Searched)
    (o : Owed d) (ring : ∀ (t : Test) (Q : ∀ {R T : Type} [CommRing R], Field R T → Prop), t.ring = C.whole → InRing d.x.plan t Q → Q C.toField)
    (one : ∀ τ l j, C.draw τ 1 0 = some (l, j) → l.length = 1) : Passes C d := by
  obtain ⟨x, k, kid, views, ⟨P, m, rid, vs, lk, rd⟩⟩ := d
  obtain ⟨⟨q1, q2, -, ev, es, -⟩, -, -, -, V, -⟩ := o
  dsimp only at *
  subst q1 q2
  intro i hi e
  obtain ⟨e1, e2, -⟩ := batch_tally h b
  have r : IsRing x.plan (0, i) := ⟨by omega, hi⟩
  have S := s.2.2.2.2
  have I := r.test h
  have w := I.weighed.1
  have cnt := (test_facts I).2.1
  have et : (testAt x.plan 0 i).ring = C.whole := by
    rw [← e, ringsOf, bang (by simpa [ringsOf] using hi), List.getElem_map, testAt, bang]
  have lv : views.val.length = x.views.length := by rw [← ev]; simp
  have at' (n) (hn : n < rounds x.plan) : Slots.view views n = x.views[n]! := by
    have := p.views.1
    rw [← ev, Slots.view, bang (by simp; omega), bang (by simp; omega)]; simp
  have sn (n) (hn : n < rounds x.plan) : vs n = x.views[n]! := (es n (by have := p.views.1; omega)).trans (at' n hn)
  dsimp only at w cnt
  have W := ring _ _ et (p.views.2.weighed _ r (by dsimp only; omega))
  have F (l) (hl : l < (testAt x.plan 0 i).levels.val.length) := ring _ _ et (p.views.2.folded _ r l hl (by dsimp only; omega))
  dsimp only at W F
  have co (n) (hn : n ≤ (testAt x.plan 0 i).levels.val.length) : Slots.coins (testAt x.plan 0 i) views 0 n =
      coinsOf x.views[(testAt x.plan 0 i).weighed.val + n]! 0 (testAt x.plan 0 i).ring := by rw [Slots.coins, at' _ (by omega)]
  refine ⟨⟨show i < (tallies x.plan)[0]!.tests.val.length by simpa only [ringsOf, List.length_map] using hi, et, ?_, fun l hl => ?_⟩, ⟨fun j hj n _ a ha => p.row h b r hj (reads_row ha), fun j hj D hD => ?_,
    p.blinds h b S r⟩, p.rows h b S r V, fun l hl a q => ?_, fun l => p.kept h b r, fun l hl => ?_⟩
  · obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 W
    show ∃ j, Slots.weights C.toField x.plan (testAt x.plan 0 i) (coinsOf (vs (testAt x.plan 0 i).weighed.val) 0 C.whole) 0 = some (Option.elim
      (Slots.weights C.toField x.plan (testAt x.plan 0 i) (coinsOf (vs (testAt x.plan 0 i).weighed.val) 0 C.whole) 0) [] (·.1), j)
    rw [sn _ (by omega), ← et, ea]
    exact ⟨a.2, rfl⟩
  · obtain ⟨⟨z, j⟩, ea, -⟩ := F l hl
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (one _ _ _ ea)
    show ∃ j, C.draw (coinsOf (vs ((testAt x.plan 0 i).weighed.val + (l + 1))) 0 C.whole) 1 0 = some ([Option.elim
      (C.draw (coinsOf (vs ((testAt x.plan 0 i).weighed.val + (l + 1))) 0 C.whole) 1 0) 0 (·.1.getD 0 0)], j)
    have hl : l < (testAt x.plan 0 i).levels.val.length := hl
    rw [sn _ (by omega), ← et, Option.mem_def.1 ea]
    exact ⟨j, rfl⟩
  · exact ((p.rows h b S r V).2 j hj).2.2.2.2 D hD
  · obtain ⟨a', ea, n⟩ := F l hl
    rw [co (l + 1) hl, Option.mem_def.1 ea] at q
    exact Option.some.inj q ▸ n
  · induction l with
    | zero => simpa [Slots.after, Slots.first, co 0 hl] using W
    | succ l ih =>
      obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (ih (by omega))
      obtain ⟨a, ea, -⟩ := F l hl
      rw [Slots.after, eσ, Option.bind_some, Slots.fold, co _ hl, Option.mem_def.1 ea]; rfl
theorem opened : Opened := fun W _ aes _ _ d r e s o => by
  have G := reached_good r
  have H := reached_held r
  obtain ⟨ns, ph⟩ := now_eq s.2.1 nofun
  have b := H.1 ph
  have R := (H.2 ns b).2.2 (.inr (.inr ph)) s.2.2.2.1
  have p : Ripe d.x := ⟨R.views, R.points, R.shaped, R.link⟩
  have h : FirmOk d.x.plan := G.1.1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := o.seen
  have l1 {R T : Type} [CommRing R] {C : Field R T} {B} (L : Slots.Levels C B) (τ l j) (q : C.draw τ 1 0 = some (l, j)) : l.length = 1 :=
    (L.whole.draws τ 1 0 0 l j q).1
  refine ⟨⟨⟨e1, e2, e3, e4, e5⟩, ⟨e, o.keys⟩, ⟨⟨⟨e1 ▸ h, e1 ▸ b, ?_, o.sizes.1⟩, o.values, ?_, o.reads⟩, fun w hw => ?_⟩, ?_⟩,
    passes _ h b p s o (fun t Q q i => by unfold InRing at i; rw [q] at i; exact i) (l1 (Slots.levelsK W)),
    passes _ h b p s o (fun t Q q i => by unfold InRing at i; rw [q] at i; exact i) (l1 (Slots.levelsF W)),
    passes _ h b p s o (fun t Q q i => by unfold InRing at i; rw [q] at i; exact i) (l1 (Slots.levelsP W)),
    passes _ h b p s o (fun t Q q i => ?_) (l1 (Slots.levelsL W _ (by decide) (by decide)))⟩
  · rw [e1, ← List.length_map (bytes ·.val), e4]; exact p.views.1
  · split
    · exact ⟨o.sizes.2 ‹_›, by rw [e6, if_pos ‹_›]⟩
    · rw [e6, if_neg ‹_›]
  · rw [e1] at hw; rw [e1, e2]; exact p.all h b (e1 ▸ o.streams) hw
  · rw [e1, e2]; exact p.gap h b s.2.2.2.2
  · unfold InRing at i
    rw [q] at i
    have n : (⟨.ofNat _ 22⟩ : Usize).val = 22 := by
      show 22 % 2 ^ System.Platform.numBits = 22
      rcases System.Platform.numBits_eq with h | h <;> rw [h]
    have key : ∀ n, n = 22 → Q (fieldL (deg d.x.plan) n) → Q (fieldL (deg d.b.P) 22) := by rintro _ rfl a; exact e1 ▸ a
    exact key _ n i

end Refine.SeedEngineFirm.Proof.Bridge
