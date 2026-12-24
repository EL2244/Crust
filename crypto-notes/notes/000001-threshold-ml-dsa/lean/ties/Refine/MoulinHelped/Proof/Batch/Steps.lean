import Refine.MoulinHelped.Proof.Batch.At
import Refine.MoulinHelped.Proof.Rounding.Round
import Refine.MoulinHelped.Proof.Wire.Back
open Common Refine.Moulin MoulinHelped
/-! # Rounds 2 to 4 of a plain batch -/
noncomputable section
namespace Refine.Helped.Plain
open Rust hiding le span_loop slice_eq array_eq Span nextOf
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {CA : engine.Engine → Here G → ℕ → CheckRest G → Prop} {K : ℕ}
  {H H' : Here G} {x : Cut G} {common : Bytes} {e : prepare.Early} {p : plain.Plain} {d : wire.Landed}

theorem fields_before (hT : Took X H x common H') (he : EarlyIs X role e H') : H.l.fields = H'.l.task.rounds.getD H.l.n [] := by
  have : H'.l.attempts = H.l.attempts := by rw [hT.link]; rfl
  rw [Link.fields, if_pos (this ▸ he.early.2.1), hT.t]
theorem word_spec {g : group.Group} {l : Link G} (hg : GroupIs g l.task) {f : MoulinHelped.Field G} (hf : f matches .word _ | .image _) {v : pack.Vector}
    (hv : ∀ j, entryShape l.task l.n j f = [(entryShape l.task l.n j f).headD (.inr 0)] ∧ ShapeIs v ((entryShape l.task l.n j f).headD (.inr 0))) :
    wire.Field.plain g .Word (Std.Array.empty Usize).to_slice (Array.make 1#usize [v]).to_slice ⦃ c => FieldIs l c f ⦄ :=
  plain_spec hg (by cases f <;> simp_all [routeOf]) (by cases f <;> simp_all) (by cases f <;> simp_all [Field.senders, placesOf, nats, Std.Array.empty])
    fun j _ => by rw [one_slice, (hv j).1]; exact .cons (hv j).2 .nil
variable (hp : IsPlain H'.l.task K) (hT : Took X H x common H') (he : EarlyIs X role e H')
include hp hT he
/-- Round 2: the deal. -/
theorem deal_step (hn : H.l.n = 0) (h : Undealt p.engine H'.l.task.plan) (hb : Blank p.outputs) :
    plain.Plain.step (X := X.ext) p e d ⦃ Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H' (afterFirst H'.l.task H'.l.party) ⦄ := by
  have n1 : H'.l.n = 1 := by rw [hT.n, hn]
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := sent_l H' (s := dealSent H'.l.task H'.l.party) rfl
  have fl : H'.l.fields = [.deal false, .deal true, .octets H'.l.task.partyList, .word 64] := by rw [fields_at he, hp.rounds, n1]; rfl
  unfold plain.Plain.step
  simp only [round_at he, n1, Nat.reduceAdd]
  refine spec_bind (engine_deal he.ch (fun _ => he.named (by omega)) hp.small h) fun ⟨m, e1⟩ ⟨h1, ⟨o0, o1, eo, q0, q1⟩, h3⟩ => (spec_ok _).2 ?_
  rw [afterFirst_eq _ _ hp.k hp.new]
  refine goes_send rfl ?_ rfl (not_last he hp (by omega) rfl) (fun _ => back_of_quiet X rfl) (by simp [fl, isTagged])
    ⟨a1, .dealt (a3.trans n1) h1 ⟨o0, o1, eo, q0.congr a1 a2 rfl, q1.congr a1 a2 rfl⟩ hb⟩
  rw [programFields, if_pos n1, fl]; exact h3 _ _ a1 a2 a4 rfl
theorem kept_for {g : engine.Engine} (hg : Dealt role g H'.l.task H'.l.party H'.own) {k1 k2} (ek : g.kept = (k1, k2)) (hr : role ≠ .follower) :
    HoldsP (alloc.vec.Vec.deref k1).val (6130 * K + 2824 + H'.l.task.macCount.1) (H'.l.task.plan.points H'.l.task H'.l.party H'.own true) ∧
    HoldsQ (alloc.vec.Vec.deref k2).val (5632 * K + 16 + H'.l.task.macCount.2) (H'.l.task.plan.points H'.l.task H'.l.party H'.own true) ∧
    H'.l.task.plan.nonceMask H'.l.task H'.l.party H'.own = H'.l.task.plan.points H'.l.task H'.l.party H'.own true := by
  have := hg.kept; rw [if_pos hr, hp.counts.2, ek] at this
  rw [deref_val, deref_val]; exact ⟨this.1, this.2, if_pos hp.k⟩
/-- Round 3: the squares, the echo and the rounded candidates. -/
theorem square_step (hn : H.l.n = 1) (hl : LandedIs role H.l d x common) (h : Undealt p.engine H'.l.task.plan) (ho : OwnsAt role p.engine H)
    (hb : Blank p.outputs) : plain.Plain.step (X := X.ext) p e d ⦃
      Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H' (H'.l.task.plan.engine H'.l.task H'.l.party) ⦄ := by
  have n1 : H'.l.n = 2 := by rw [hT.n, hn]
  have sz := hp.size; have at' : e.task.attempts.val = K := he.task.attempts.trans hp.attempts
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := sent_l H' (s := squareSent H'.l.task H'.l.party) rfl
  have fl : H'.l.fields = [.sum H'.l.task.dealers [(false, H'.l.task.plan.signs)], .echo "dealt" H'.l.task.partyList H'.l.task.partyList,
      .toCoordinator (H'.l.task.rounders.sort (· ≤ ·)) [(true, 2816 * H'.l.task.candidates)], .word 64] := by
    rw [fields_at he, hp.rounds, n1, hp.sizes.1, hp.cands, show 2816 * (2 * K) = 5632 * K by ring]; rfl
  have f0 : H.l.fields = [.deal false, .deal true, .octets H'.l.task.partyList, .word 64] := by rw [fields_before hT he, hp.rounds, hn]; rfl
  obtain ⟨o0, o1, eo, q0, q1⟩ := ho
  have nm := (hT.kept (by omega)).1
  unfold plain.Plain.step plain.Plain.third
  simp only [round_at he, n1, Nat.reduceAdd, bind_assoc_eq]
  refine spec_bind (engine_squares he.ch (fun _ => he.named (by omega)) hp.small (by rw [round_at he, n1]) h
    ⟨o0, o1, eo, q0.congr hT.t hT.party nm, q1.congr hT.t hT.party nm⟩ hl hT.t.symm hT.party.symm (by rw [f0]; exact ⟨rfl, rfl⟩) fun b j _ => by
      rw [hT.handed, Task.receives, if_pos (hT.t ▸ hp.k), if_pos hn]; rfl) fun ⟨⟨fields, entries⟩, e1⟩ ⟨h1, h2⟩ => ?_
  have P0 := h2 _ ((squareSent H'.l.task H'.l.party).body H'.own) a1 a2 a4 rfl
  have ln := P0.lengths
  simp only [bind_assoc_eq, Moulin.secret_deref, bind_tc_ok, Std.lift, empty_eq]
  step as ⟨c, hc⟩
  rcases ek : e1.kept with ⟨kp, kq⟩
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind (Audit.round_spec X he (by omega) H'.l.task.plan (l := (H'.sent' (squareSent H'.l.task H'.l.party)).l) a1 (deref_val _)
    (fun r _ => let k := kept_for hp hT he h1.toDealt ek r; ⟨k.1, k.2.1, by rw [hp.cands]; omega, by rw [hp.cands]; omega, fun _ _ => by
      rw [k.2.2]; exact ⟨rfl, rfl⟩⟩) (by rw [hc, at', hp.cands])) fun ⟨f, y⟩ ⟨g1, g2⟩ => ?_
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind (push_eq _ _ (by simp [ln.1])) fun v1 k1 => spec_bind (push_eq _ _ (by simp [ln.2])) fun w1 j1 => ?_
  step as ⟨v3, h3⟩
  refine spec_bind (word_spec (l := (H'.sent' (squareSent H'.l.task H'.l.party)).l) he.ch.group (f := .word 64) rfl fun _ => ⟨rfl, h3⟩) fun f2 g3 =>
    spec_bind (push_eq _ _ (by simp [k1, ln.1])) fun v2 k2 => spec_bind (push_eq _ _ (by simp [j1, ln.2])) fun w2 j2 => (spec_ok _).2 ?_
  rw [engine_eq]
  refine goes_send rfl ?_ rfl (not_last he hp (by omega) rfl) (fun _ => back_of_quiet X rfl) (fun f hf ht j hj => ?_)
    ⟨a1, .squared (a3.trans n1) h1 hb⟩
  · rw [program_fields (by omega), fl]
    exact (P0.push g1 (fun r m => g2 r ((mem_sort _).1 m)) (m' := (v1, w1)) k1 j1).push g3 (fun _ m => by simp [Field.senders] at m) (m' := (v2, w2)) k2 j2
  · rw [fl] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [isTagged] at ht
    exact mem_olds.1 (List.mem_filter.1 hj).1
theorem steps_spec (s : Usize) (hs : s.val < 6) : Array.index_usize coins.STEPS s ⦃ r => r.val = coinCount s.val ⦄ := by
  step as ⟨r, e⟩
  rw [e]; unfold coins.STEPS
  obtain ⟨n, hn⟩ : ∃ n, s.val = n := ⟨_, rfl⟩
  simp only [hn] at hs ⊢
  interval_cases n <;> rfl
/-- Round 4: the signs, the first products, and the answer to the audit. -/
theorem sign_step (hn : H.l.n = 2) (hl : LandedIs role H.l d x common)
    (h : EngineAt role p.engine H'.l.task H'.l.party H.own [] (startAt H'.l.task.plan) (squareClaims H'.l.task.plan) 0 [] true)
    (hb : Blank p.outputs) (lst) : plain.Plain.step (X := X.ext) p e d ⦃
      Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H' (afterSquares H'.l.task H'.l.party (H.landingAt X x common).r lst) ⦄ := by
  have n1 : H'.l.n = 3 := by rw [hT.n, hn]
  have sz := hp.size; have at' : e.task.attempts.val = K := he.task.attempts.trans hp.attempts; have cd := coords
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.sizes
  obtain ⟨c1, c2⟩ := hp.counts
  have r3 : H'.reply 3 = (H.landingAt X x common).r := by have := (reply_took hT he.early.2.2.2).2; rwa [hn] at this
  obtain ⟨hA, hA'⟩ := he.audit (by omega)
  have f0 : H.l.fields[0]? = some (.sum H'.l.task.dealers [(false, H'.l.task.plan.signs)]) := by rw [fields_before hT he, hp.rounds, hn, s1]; rfl
  have ow := own_took hT (hT.t ▸ hp.k) (by omega) (by omega)
  have sg : let r := (H.landingAt X x common).r
      engine.Engine.signs p.engine d ⦃ z => if ∀ n < H'.l.task.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1 then
      ∃ v : alloc.vec.Vec U64, z.1 = .Ok v ∧ (if Deals role H'.l.task H'.l.party then Fps v.val H'.l.task.plan.signs
        fun n => signOf r n (ptsOf H'.l.task H'.l.party H'.own) else v.val = []) ∧
        EngineAt role z.2 H'.l.task H'.l.party H'.own (firstSeen H'.l.task r) (startAt H'.l.task.plan) [] 0 [] false else z.1 = .Err .NoSquare ⦄ :=
    engine_signs hp.small (h.congr ow.1 ow.2) hl f0 (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common
  dsimp only at sg
  have why : H'.why = .noSquare := by simp only [Here.why, he.early.2.1, n1, hp.rounds]; rfl
  rw [← r3] at sg ⊢
  generalize er : H'.reply 3 = r at *
  unfold plain.Plain.step plain.Plain.fourth afterSquares
  simp only [round_at he, n1, Nat.reduceAdd, bind_assoc_eq]
  refine spec_bind sg fun ⟨res, e1⟩ q => ?_
  by_cases sq : ∀ n < H'.l.task.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1
  swap
  · rw [if_neg sq] at q; dsimp only at q; subst q
    rw [if_neg fun c => sq c.1]
    simp only [Std.uncurry_apply_pair, bind_assoc_eq, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 (by rw [Goes, why]; rfl)
  rw [if_pos sq] at q
  obtain ⟨v, q, hv, h1⟩ := q
  dsimp only at q h1; subst q
  rw [if_pos ⟨sq, by have := hA.card; rwa [hp.audits, hp.cands, ← hp.attempts] at this⟩, hp.run, batching_eq]
  let D : Data := ⟨0, 0, 0, [], 0⟩
  have un := unrolls_at H'.l.task.row (signOf r) (candidateOf H'.l.task r) D sz (s := 0) (by omega) (by omega)
  obtain ⟨n1', -, -, -⟩ := claim_counts H'.l.task.row (signOf r) (candidateOf H'.l.task r) D sz (s := 0) (by omega) (by omega)
  have ep : beside (cell true) K (nonces4 H'.l.task.row (cell true) (signOf r) K (candidateOf H'.l.task r)) (noiseAndMasks K (coinBits (signOf r) K)) =
      progAt H'.l.task.row (signOf r) K (candidateOf H'.l.task r) D 0 := by simp only [progAt, noncesAt, coinsAt, if_true]
  rw [ep, shows_send _ _ _ un]
  generalize ec : claimsAt H'.l.task.row (signOf r) K (candidateOf H'.l.task r) D 0 = c at *
  have ec' : c = madeClaims (signOf r) K ++ coinPairClaims K (coinBits (signOf r) K) := by rw [← ec]; simp only [claimsAt, leadAt, coinAt, if_true]
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok, bind_assoc_eq, Moulin.secret_deref]
  refine spec_bind h1.deals_in fun b hb' => ?_
  let ev (y : Affine) := y (ptsOf H'.l.task H'.l.party H'.own)
  have E : Evals ev := evals_at _
  have st : startAt H'.l.task.plan false = 62716 * K := s1
  refine spec_bind (Pₘ := fun i : Usize => i.val = if Deals role H'.l.task H'.l.party then K / 4 else 0) ?_ fun i hi =>
    spec_bind (Pₘ := fun e2 => EngineAt role e2 H'.l.task H'.l.party H'.own (firstSeen H'.l.task r) (startAt H'.l.task.plan) (madeClaims (signOf r) K) 0 [] false)
      ?_ fun e2 h2 => ?_
  · rw [hb']
    by_cases dl : Deals role H'.l.task H'.l.party
    · rw [if_pos (by simpa using dl)]; step as ⟨i1, g1⟩; step as ⟨i2, g2⟩; rw [if_pos dl, g2, g1, at']
    · rw [if_neg (by simpa using dl)]; simp [dl]
  · by_cases dl : Deals role H'.l.task H'.l.party
    · rw [if_pos dl] at hi hv
      exact fourth_writes dl sz.2.1 _ h1 (fun _ => rfl) (by omega) v (s1 ▸ hv) i hi
    · rw [if_neg dl] at hi
      unfold plain.Plain.fourth_loop0
      refine span_loop _ (fun _ e' => e' = e1) _ _ _ _ (by simp) rfl (fun n _ _ _ _ hn => absurd hn (by omega)) fun it it' e' en I => ?_
      unfold plain.Plain.fourth_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I ▸ h1.idly dl _ _ _ _⟩
  step as ⟨i2, g2⟩; step as ⟨i3, g3⟩; step as ⟨i4, g4⟩; step as ⟨i5, g5⟩
  rw [g3, g2, cd, at'] at g4
  let K' := if Deals role H'.l.task H'.l.party then K else 0
  have hv' : Fps v.val (62716 * K') fun n => ev (signOf r n) := by
    by_cases dl : Deals role H'.l.task H'.l.party
    · rw [if_pos dl, s1] at hv; simpa only [K', if_pos dl] using hv
    · rw [if_neg dl] at hv; simpa only [K', if_neg dl, hv] using Fps.nil _
  have e5 : i5.val = 61952 * K' := by
    have := hv'.1; rw [g5]; by_cases dl : Deals role H'.l.task H'.l.party <;> simp only [K', dl, if_true, if_false] at this ⊢ <;> scalar_tac
  have kk : K' ≤ K := by simp only [K']; split <;> omega
  refine spec_bind (vec_from v i5 (by rw [hv'.1]; omega)) fun s hs => ?_
  have hs' : Fps s.val (764 * K') fun n => ev (signOf r (61952 * K' + n)) := by rw [hs, e5]; exact (hv'.drop _).cast (by omega)
  refine spec_bind (Key.bits_spec s hs' (by omega)) fun bits hbits => spec_bind (coins_new (a := ev) (K := K') (b := coinBits (signOf r) K') (M := 0) bits
    (by omega) (hbits.congr fun n _ => by rw [coinBits, E.bit, Nat.add_assoc, Nat.div_add_mod])) fun cn hcn => ?_
  refine spec_bind (Pₘ := fun w => EngineAt role { e2 with work := w } H'.l.task H'.l.party H'.own (firstSeen H'.l.task r) (startAt H'.l.task.plan) c 0 [] false)
    ?_ fun w h3 => ?_
  · by_cases dl : Deals role H'.l.task H'.l.party
    · simp only [K', if_pos dl] at hcn
      have lm := madeClaims_length (K := K) (signOf r); have mm := masksIn_le false (madeClaims (signOf r) K)
      exact spec_mono (coins_open_first (engine_timing (a := startAt H'.l.task.plan) (μ := 0) dl e2 (madeClaims (signOf r) K) (cap := 320 * K) (by omega) (by omega) fun _ _ => rfl) hcn
        (l := []) (by simpa using h2) (by simp)) fun w hw => by rw [ec']; simpa using hw
    · simp only [K', if_neg dl] at hcn
      exact spec_mono (coins_open_first (W := fun w _ => w = e2.work) (cap := 0) ⟨fun _ _ _ _ _ _ _ h => absurd h (by simp)⟩ hcn (l := []) rfl (by simp))
        fun w hw => hw ▸ h2.idly dl _ _ _ _
  refine spec_bind (steps_spec hp hT he 0#usize (by simp)) fun i6 g6 => ?_
  have g6' : i6.val = 320 := g6
  step as ⟨i7, g7⟩
  rw [g6', cd] at g7
  step as ⟨i8, g8⟩
  have lc : c.length = 3136 * K := n1'
  refine spec_bind (EngineAt.open_spec he.ch (fun _ => he.named (by omega)) hp.kind (by rw [round_at he]; omega) h3 i8
    (by rw [g8, g7, at', lc]) (by omega)) fun ⟨m, e3⟩ ⟨h4, h5⟩ => ?_
  let S := showSent H'.l.task H'.l.party 4 c (startAt H'.l.task.plan) fun o => if H'.l.task.attempts = 0 then {} else H'.l.task.plan.audit H'.l.task H'.l.party o r
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := sent_l H' (s := S) rfl
  have P0 := h5 (H'.sent' S) (S.body H'.own) a1 a2 (by rw [round_at he, n1]; rfl)
  have ln := P0.lengths
  rcases ek : e3.kept with ⟨kp, kq⟩
  simp only [Std.uncurry_apply_pair, ek, bind_assoc_eq, Moulin.secret_deref, bind_tc_ok, Std.lift, empty_eq]
  refine spec_bind (Audit.answer_spec X he (by omega) H'.l.task.plan (l := (H'.sent' S).l) a1 (by omega) (deref_val _)
    (fun r _ => let k := kept_for hp hT he h4.toDealt ek r; ⟨k.1, k.2.1, by rw [hp.cands]; omega, by rw [hp.cands]; omega, fun _ _ => by
      rw [k.2.2]; exact ⟨rfl, rfl⟩⟩) m (by simp [ln])) fun ⟨v5, v6⟩ ⟨f1, f2, y1, y2, k1, k2, k3, k4, k5, k6⟩ => ?_
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind Key.len_k fun i9 g9 => ?_
  step as ⟨i10, g10⟩; step as ⟨v7, g11⟩
  rw [g10, g9, at'] at g11
  refine spec_bind (word_spec (l := (H'.sent' S).l) he.ch.group (f := .image (1536 * K)) rfl fun _ => ⟨rfl, g11⟩) fun f3 k7 =>
    spec_bind (push_eq _ _ (by simp at k1; simp [k1, ln.1])) fun v8 k8 => spec_bind (push_eq _ _ (by simp at k2; simp [k2, ln.2])) fun v9 k9 => ?_
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  have fl : H'.l.fields = [.sum H'.l.task.dealers [(false, c.length)], .octets (H'.l.task.rounders.sort (· ≤ ·)),
      .toCoordinator (H'.l.task.holders.sort (· ≤ ·)) [(false, 40), (true, 40)], .image (1536 * K)] := by
    rw [fields_at he, hp.rounds, n1, lc, hp.keepers]; rfl
  refine (spec_ok _).2 (goes_send rfl ?_ rfl (not_last he hp (by omega) rfl) (fun _ => back_of_quiet X rfl) (by simp [fl, isTagged]) ⟨a1, ?_⟩)
  · rw [program_fields (by omega), fl]
    refine ⟨?_, ?_⟩
    · show List.Forall₂ _ v8.val _
      rw [k8, k1]; exact List.rel_append (List.rel_append P0.fields (.cons k3 (.cons k4 .nil))) (.cons k7 .nil)
    · show List.Forall₂ _ v9.val _
      rw [k9, k2]
      refine List.rel_append (List.rel_append P0.entries (.cons (fun r m => ?_) (.cons (fun r m => ?_) .nil))) (.cons (fun _ m => by simp [Field.senders] at m) .nil)
      · rw [k5 r ((mem_sort _).1 m), Here.entryAt, a3, n1]; rfl
      · rw [k6 r ((mem_sort _).1 m), er]; simp only [Here.entryAt, S, showSent, if_neg (show H'.l.task.attempts ≠ 0 by rw [hp.attempts]; omega)]
  · have := Phase.shows (role := role) (CA := CA) (K := K) (p := { p with engine := e3, signs := v, coins := cn }) (H := H'.sent' S) 0 D
      (startAt H'.l.task.plan) (firstSeen H'.l.task r) (by omega) (a3.trans n1) ⟨by rw [a9, er, a1, a2, a6, ec]; exact h4,
        ⟨by omega, by omega, by omega, hb⟩, fun dl => ?_, ⟨by omega, by simpa [plainBefore] using st, by simpa [startAt] using s6,
          by simp [firstSeen, s1], by simp [seenProducts, firstSeen, s1, productsBefore, Function.comp_def]⟩⟩
    · rw [a9, er, a1, a2, ec] at this; exact this
    · have dl' : Deals role H'.l.task H'.l.party := dl
      simp only [K', if_pos dl'] at hcn hv'
      rw [a9, er]; exact (if_pos rfl).mpr ⟨⟨0, hcn⟩, hv'⟩
end Refine.Helped.Plain
