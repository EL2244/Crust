import Refine.MoulinHelped.Proof.Batch.Program
import Refine.MoulinHelped.Proof.Engine.CheckSpec
open Common Refine.Moulin MoulinHelped
/-! # A plain batch meets the steps of its task from the deal to the check -/
noncomputable section
namespace Refine.Helped.Plain
open Rust hiding le span_loop slice_eq array_eq Span nextOf
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {CA : engine.Engine → Here G → ℕ → CheckRest G → Prop} {K : ℕ}
  {e : prepare.Early} {p : plain.Plain} {d : wire.Landed} {H H' : Here G} {x : Cut G} {common : Bytes}

theorem end_masks (hK : 4 ≤ K ∧ K ≤ 32 ∧ K % 4 = 0) {row sg lv D} {a : Bool → ℕ} (hL : Segs K 6 D.L) (y : Broadcast G) {j : ℕ} (hj : j < 242 * K) :
    heldOf (resultsOf (claimsAt row sg K lv D 6) a y) (2 * K + j) = cell true (a true + j) + (y.sum (2 * K + j)).1 • (1 : Affine) := by
  have lc := (claim_counts row sg lv D hK (s := 6) le_rfl fun _ => hL).1
  rw [heldOf_results _ _ _ (by rw [lc]; show _ < 244 * K; omega)]
  have e : claimsAt row sg K lv D 6 = claimList none (2 * K) [] (fun k => ltOf D (15 * (k / 2) + 13 + k % 2)) ++
    (List.range (2 * K)).flatMap fun k => claimList (some true) 121 [] (tiedOf (coinBits sg K) (ltOf D) (hotOf K D) k) := rfl
  have := maskAt_right (claimList none (2 * K) [] fun k => ltOf D (15 * (k / 2) + 13 + k % 2))
    ((List.range (2 * K)).flatMap fun k => claimList (some true) 121 [] (tiedOf (coinBits sg K) (ltOf D) (hotOf K D) k)) a j
  rw [claimList_length] at this
  rw [e, this, maskAt_same (m := some true) (fun c hc => (all_of_lists (w := 0) (fun _ => rfl) c hc).1) _
    (by rw [length_flatMap_same (m := 121) fun _ _ => claimList_length ..]; omega), Option.elim, assign_snd, masksIn_claimList]
  simp
theorem guard_p {t : MoulinHelped.Task G} {i o l r D z} (hp : IsPlain t K) (h : PointsP role l t.macCount.1 fun k => t.plan.points t i o true (6130 * K + 2816 + k)) :
    PointsP role l t.macCount.1 ((keptOf t r (lastOuts K (candidateOf t r) D z)).out i o .macKeys) := by
  unfold PointsP at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact (h.fps.congr fun k hk => by simp only [keptOf, lastOuts, outsOf, below, if_pos (hp.guards.1 ▸ hk), held_eq, after]; rfl).holds
theorem guard_q {t : MoulinHelped.Task G} {i o l r out} (hp : IsPlain t K) (h : PointsQ role l t.macCount.2 fun k => t.plan.points t i o true (5632 * K + k)) :
    PointsQ role l t.macCount.2 ((keptOf t r out).out i o .macKeys) := by
  have := hp.size
  unfold PointsQ at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact h.trans (List.map_congr_left fun k hk => by
      simp only [keptOf, hp.attempts, if_neg (show K ≠ 0 by omega), if_pos (List.mem_range.1 hk)])
theorem pad_zero (t : MoulinHelped.Task G) (i o r live D z) : (keptOf t r (lastOuts K live D z)).out i o .pad = 0 :=
  funext fun _ => Prod.ext (evals_at (ptsOf t i o)).zero rfl
theorem void_zero (t : MoulinHelped.Task G) (i o r live D z) (τ : ℕ) (h : (lastOuts K live D z).revealed τ = none) : let out := (keptOf t r (lastOuts K live D z)).out i o
    out (.nonce τ) = 0 ∧ out (.cross τ) = 0 ∧ out (.noise τ) = 0 := by
  have c : coinsOf K z τ = none := by simpa [lastOuts, outsOf] using h
  refine ⟨funext fun _ => Prod.ext ?_ ?_, funext fun _ => Prod.ext ?_ rfl, funext fun _ => Prod.ext ?_ rfl⟩ <;>
    simp only [keptOf, lastOuts, outsOf, c, Option.elim, Option.getD, Option.map, Option.isSome, Bool.false_eq_true, false_and, if_false] <;> rfl
variable (hp : IsPlain H'.l.task K) (hT : Took X H x common H') (he : EarlyIs X role e H')
include hp he
/-- A message of the check goes out. -/
theorem check_goes {j s kc out r₃} {p' : plain.Plain} {m} (hj : 1 ≤ j ∧ j ≤ 6) (hn : H'.l.n = 9 + j) (h : CheckSends X role CA H' j s kc p'.engine m)
    (er : H'.reply 3 = r₃) (ho : OutputsAre role p'.outputs K H'.l.task.macCount ((keptOf H'.l.task r₃ out).out H'.l.party H'.own) (H'.reply 4).word out.revealed) :
    Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H' (PartySteps.send s kc >>= closing H'.l.task r₃ out) (.Ok (some m), p') := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := sent_l H' c1
  refine goes_send c1 (by rw [program_fields (by omega), ← a5]; exact c3.part) c2 (not_last he hp (by omega) c1) c5
    (fun f hf ht j hj => c4.echoes f (a5 ▸ hf) ht j (by rw [a1, a2]; exact hj)) ⟨a1, ?_⟩
  have := Phase.checks (role := role) (CA := CA) (K := K) (p := p') (H := H'.sent' s) j kc out hj (a3.trans hn) c6 (by rw [a9, a9, a1, a2, a6, er]; exact ho)
  rw [a9, a1, er] at this; exact this
include hT
/-- Round 11: the outputs, and the first message of the check. -/
theorem keep_step (hC : Checks X role CA) (hl : LandedIs role H.l d x common) {D a seen} (hn : H.l.n = 3 + 6) (h : Showing role p H K 6 D a seen) (lst) :
    plain.Plain.step (X := X.ext) p e d ⦃ Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H'
      (afterShows H'.l.task H'.l.party (H'.reply 3) (claimsAt H'.l.task.row (signOf (H'.reply 3)) K (candidateOf H'.l.task (H'.reply 3)) D 6)
        (restAt H'.l.task.row (signOf (H'.reply 3)) K (candidateOf H'.l.task (H'.reply 3)) D 6) a seen (5 + 6) (H.landingAt X x common).r lst) ⦄ := by
  have n1 : H'.l.n = 10 := by rw [hT.n, hn]
  have sz := hp.size; have at' : e.task.attempts.val = K := he.task.attempts.trans hp.attempts; have cd := coords
  obtain ⟨-, h1, h2, -⟩ := h.took hp hT he hn
  have op := opened_spec hp hT he hl le_rfl hn
  generalize (H.landingAt X x common).r = y at *
  obtain ⟨hA, -⟩ := he.audit (by omega)
  generalize er : H'.reply 3 = r₃ at *
  have cn := h.counts
  obtain ⟨lc, pc, -⟩ := claim_counts H'.l.task.row (signOf r₃) (candidateOf H'.l.task r₃) D sz (s := 6) le_rfl cn.segs
  have em := fun j => end_masks sz (row := H'.l.task.row) (sg := signOf r₃) (lv := candidateOf H'.l.task r₃) (a := a) (j := j) (cn.segs (by omega)) y
  obtain ⟨s1, s2⟩ := seen_step seen (claimsAt H'.l.task.row (signOf r₃) K (candidateOf H'.l.task r₃) D 6) a y
  rw [afterShows, restAt, if_neg (by omega)]
  generalize claimsAt H'.l.task.row (signOf r₃) K (candidateOf H'.l.task r₃) D 6 = c at *
  have lc' : c.length = 244 * K := lc
  have sh : ∀ n < 2 * K, shownOf (resultsOf c a y) n = (y.sum n).1 := fun n hn => shownOf_results c a y (by omega)
  generalize resultsOf c a y = z at em sh ⊢
  have why : H'.why = .noBit := by
    have : H'.l.task.attempts ≠ 0 := by rw [hp.attempts]; omega
    simp only [Here.why, he.early.2.1, n1, hp.rounds]; simp [this]
  obtain ⟨c1, c2⟩ := hp.counts
  unfold plain.Plain.step plain.Plain.keep
  simp only [round_at he, n1, Nat.reduceAdd, bind_assoc_eq]
  refine spec_bind op fun opened ho => ?_
  have ho : Fps opened.val (244 * K) fun j => (y.sum j).1 := ho
  step as ⟨i, hi⟩
  refine spec_bind (vec_to opened i (by rw [ho.1]; omega)) fun s hs => spec_bind (are_bits_spec s (n := 2 * K) (f := fun j => (y.sum j).1)
    (by rw [hs, hi, at']; exact ho.take (by omega))) fun b hb => ?_
  rw [require_eq]
  cases b
  · have no : ¬ ∀ i < 2 * K, shownOf z i = 0 ∨ shownOf z i = 1 := fun c => by simpa using hb.2 fun j hj => sh j hj ▸ c j hj
    rw [if_neg no]
    simp only [Bool.false_eq_true, if_false, Std.uncurry_apply_pair, bind_assoc_eq, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 (show core.result.Result.Err Abort.NoBit = .Err (faultOf H'.why) by rw [why]; rfl)
  have yes : ∀ i < 2 * K, shownOf z i = 0 ∨ shownOf z i = 1 := fun j hj => sh j hj ▸ hb.1 rfl j hj
  rw [if_pos yes]
  simp only [if_true, try_ok, bind_tc_ok, bind_assoc_eq]
  have sn := cn.seen
  have b2 : (62716 + 3200 * 6) * K ≤ (62716 + 3200 * 6) * 32 := Nat.mul_le_mul_left _ sz.2.1
  refine spec_bind (h1.land _ y (by rw [deref_val, lc']; exact ho) (by omega)) fun ⟨o', g⟩ ⟨_, q2⟩ => ?_
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  step as ⟨i1, g1⟩; step as ⟨i2, g2⟩; step as ⟨first, gf⟩
  have kl := keep_loop_spec hp h2 e at' hA q2.toDealt opened z ho sh (fun j hj => by rw [em j hj, cn.kept]; rfl) first (by rw [gf, g2, g1, at', cd]; ring)
  have dk := q2.toDealt
  rcases ek : g.kept with ⟨k1, k2⟩
  simp only [ek] at kl
  simp only [Std.uncurry_apply_pair, bind_assoc_eq, Moulin.secret_deref, Moulin.secret_new, bind_tc_ok]
  step as ⟨i3, g3⟩
  refine spec_bind (Pₘ := fun s5 => PointsP role s5.val 2816 ((keptOf H'.l.task r₃ (lastOuts K (candidateOf H'.l.task r₃) D z)).out H'.l.party H'.own .keyMask)) ?_
    fun s5 h5 => spec_bind (fp_to_vec s5) fun v1 e1 => ?_
  · unfold PointsP
    split
    · next c => subst c; exact candidate_nil (by rw [deref_val]; have := dk.kept_nil.1; rwa [ek] at this) _
    · next c =>
      have kp := dk.keptP c; rw [ek, c2] at kp
      refine spec_mono (candidate_spec (by rw [deref_val]; exact kp) i3 (by dsimp only; omega)) fun s5 h5 => (h5.congr fun k hk => ?_).holds
      simp only [keptOf, lastOuts, outsOf, below, if_pos hk, held_eq, after]
      rw [show 2816 * i3.val = 5632 * K by omega]; rfl
  step as ⟨b1, hb1⟩
  refine spec_bind (Pₘ := fun ex : alloc.vec.Vec U64 × alloc.vec.Vec U32 =>
      PointsP role ex.1.val H'.l.task.macCount.1 (fun k => H'.l.task.plan.points H'.l.task H'.l.party H'.own true (6130 * K + 2816 + k)) ∧
      PointsQ role ex.2.val H'.l.task.macCount.2 fun k => H'.l.task.plan.points H'.l.task H'.l.party H'.own true (5632 * K + k)) ?_
    fun ex hex => spec_bind kl fun v3 ⟨l3, h3⟩ => ?_
  · have gd := hp.guards
    split
    · next c =>
      have fo : role = .follower := by
        by_contra r
        have := (dk.keptP r).1; rw [ek, c2, show k1.val = [] from List.isEmpty_iff.1 (hb1 ▸ c)] at this; simp at this
      exact (spec_ok _).2 ⟨(if_pos fo).mpr h.told.blank.2.1, (if_pos fo).mpr h.told.blank.2.2⟩
    · next c =>
      have fo : role ≠ .follower := fun r => c (by subst r; have := dk.kept_nil.1; rw [ek] at this; rw [hb1]; exact List.isEmpty_iff.2 this)
      have l1 := (dk.keptP fo).1; have l2 := holdsQ_length (dk.keptQ fo)
      rw [ek, c2] at l1 l2
      obtain ⟨⟨u, v, euv⟩⟩ : Nonempty (∃ x y, e.task.extra.val = [x, y]) := ⟨List.length_eq_two.1 e.task.extra.property⟩
      have ex := he.task.extra; rw [euv] at ex
      obtain ⟨hu, hv⟩ : u.val = H'.l.task.macCount.1 ∧ v.val = H'.l.task.macCount.2 := by simpa [nats] using ex
      have kp := dk.keptP fo; have kq := dk.keptQ fo
      rw [ek, c2] at kp kq
      simp only [(two_index euv).1, (two_index euv).2, bind_tc_ok]
      step as ⟨i4, g4⟩; step as ⟨p1, g5⟩; step as ⟨i5, g6⟩; step as ⟨q, g7⟩; step as ⟨i6, g8⟩
      rw [g6, cd] at g7
      refine spec_bind (fps_vec_range kp p1 i6 H'.l.task.macCount.1 (by omega) (by dsimp only; omega)) fun s7 h7 => spec_bind (fp_to_vec s7) fun w7 e7 => ?_
      step as ⟨i7, g9⟩
      exact spec_bind (vec_range k2 q i7 (by omega) (by dsimp only at l2; omega)) fun s9 e9 => spec_bind (to_vec_q s9) fun w9 e9' => (spec_ok _).2
        ⟨(if_neg fo).mpr (show Fps w7.val _ _ by rw [e7, ← show p1.val = 6130 * K + 2816 by omega]; exact h7).holds, (if_neg fo).mpr (by
          rw [e9', e9, show i7.val = q.val + H'.l.task.macCount.2 by omega, show q.val = 5632 * K by omega]
          exact holdsQ_piece kq (by dsimp only; omega) fun _ _ => rfl)⟩
  simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
  have eg : ({ g with kept := (k1, k2) } : engine.Engine) = g := by rw [← ek]
  refine spec_bind (hC.start he.ch (fun _ => he.named (by omega)) he.keyed hp.small ⟨he.early.2.1, he.early.1, by omega, by omega, fun k hk => by
      rw [n1, hp.rounds]; interval_cases k <;> rfl⟩ q2 (by
      have : seenProducts _ = _ := s2
      rw [sn.2, pc] at this; exact this.le.trans (by rw [hp.sizes.2.2.2.2.1]; simp [productsBefore, productCount])))
    fun m ⟨s', kc, ef, hm⟩ => (spec_ok _).2 ?_
  show Goes _ _ _ _ _ (H'.l.task.plan.check _ _ _ 11 >>= _) _
  rw [n1] at ef; rw [ef]
  exact check_goes hp he (by omega) n1 (p' := { p with engine := g, outputs := ⟨v1, v3, ex⟩ }) hm er
    ⟨e1 ▸ h5, guard_p hp hex.1, guard_q hp hex.2, pad_zero .., void_zero _ _ _ _ _ _ _, l3, fun τ hτ => by simp [lastOuts, outsOf, coinsOf, show ¬ τ < K by omega], h3⟩
/-- Rounds 12 to 17: the check, and the commit point. -/
theorem check_step (hC : Checks X role CA) (hl : LandedIs role H.l d x common) {j kc out} (hj : 1 ≤ j ∧ j ≤ 6) (hn : H.l.n = 9 + j)
    (h : CA p.engine H j kc) (ho : OutputsAre role p.outputs K H.l.task.macCount ((keptOf H.l.task (H.reply 3) out).out H.l.party H.own) (H.reply 4).word out.revealed) :
    plain.Plain.step (X := X.ext) p e d ⦃ Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H'
      (kc (H.landingAt X x common).r (H.landingAt X x common).lst >>= closing H'.l.task (H'.reply 3) out) ⦄ := by
  have n1 : H'.l.n = 10 + j := by rw [hT.n, hn]; omega
  have rd := round_at he
  have ow := own_took hT (hT.t ▸ hp.k) (by omega) (by omega)
  have rp := (reply_took hT he.early.2.2.2).1
  have ho' : OutputsAre role p.outputs K H'.l.task.macCount ((keptOf H'.l.task (H'.reply 3) out).out H'.l.party H'.own) (H'.reply 4).word out.revealed := by
    rw [rp 3 (by omega) (by omega), rp 4 (by omega) (by omega), kept_congr _ _ _ _ ow.1 ow.2, hT.t, hT.party]; exact ho
  have e1 : plain.Plain.step (X := X.ext) p e d = (do
      let i ← e.ch.round - 11#usize; let (r, e1) ← engine.Engine.check (X := X.ext) p.engine e.ch d i; ok (r, { p with engine := e1 })) := by
    unfold plain.Plain.step
    have b : ¬ e.ch.round ≤ 10#usize := by scalar_tac
    split <;> first | omega | (split <;> first | rfl | rw [if_neg b])
  rw [e1]
  step as ⟨i, hi⟩
  have ei : i.val = j := by omega
  obtain ⟨o, eo⟩ := hT.later (by omega)
  refine spec_bind (hC.step (o := o) i (ei ▸ h) hl (eo ▸ he.ch)) fun ⟨r, g⟩ q => (spec_ok _).2 ?_
  rw [← eo, ei] at q
  cases ek : kc (H.landingAt X x common).r (H.landingAt X x common).lst with
  | fail => rw [ek] at q; exact q
  | ask y _ => exact y.elim
  | send s k' =>
    rw [ek] at q
    obtain ⟨lt, m, rfl, hm⟩ := q
    exact check_goes hp he (by omega) (by omega) (p' := { p with engine := g }) hm rfl ho'
  | done u =>
    rw [ek] at q
    obtain ⟨rfl, rfl⟩ := q
    show Goes X role _ _ H' (.send (lockSent H'.l.task) fun _ _ => .done (keptOf H'.l.task (H'.reply 3) out)) (.Ok none, _)
    unfold Goes
    dsimp only
    rw [if_pos (by rfl)]
    refine ⟨rfl, by rw [fields_at he, n1, hp.rounds, hp.keepers]; rfl, rfl, rfl, fun c => absurd hp.k c, fun _ => n1,
      (spec_ok _).2 fun _ => ⟨rfl, _, fun _ _ => rfl, ?_⟩⟩
    rw [hp.attempts, Here.images, if_pos hp.k]; exact ho'
omit hp hT he in
/-- The program of a plain batch meets the steps of its task. -/
theorem plain_programs (X : Tables) (role : Role) {t : MoulinHelped.Task G} (hp : IsPlain t K) :
    ∃ At, Programs X role t plain.Plain.new (plain.Plain.step (X := X.ext)) plain.Plain.impl.outputs At ∧ ∀ p H k, At p H k → H.l.n < 16 := by
  obtain ⟨CA, hC⟩ := checks (G := G) X role
  refine ⟨At role CA K t, ⟨fun c parts hc => ?_, fun p H k h => ⟨h.1, by cases h.2 <;> omega⟩, fun p H k e d x common H' ⟨ht, h⟩ hl hT he => ?_⟩,
    fun p H k h => by cases h.2 <;> omega⟩
  · have sz := hp.size; have at' : c.attempts.val = K := hc.attempts.trans hp.attempts; have cd := coords
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.sizes
    obtain ⟨⟨u, v, euv⟩⟩ : Nonempty (∃ x y, c.extra.val = [x, y]) := ⟨List.length_eq_two.1 c.extra.property⟩
    have ex := hc.extra; rw [euv] at ex
    obtain ⟨hu, hv⟩ : u.val = t.macCount.1 ∧ v.val = t.macCount.2 := by simpa [nats] using ex
    have gd := hp.guards
    obtain ⟨cn, ec⟩ := coins_default
    unfold plain.Plain.new
    simp only [(two_index euv).1, (two_index euv).2, bind_tc_ok, Moulin.secret_new, ec]
    step as ⟨i, g0⟩; step as ⟨i1, g1⟩; step as ⟨i3, g3⟩; step as ⟨i4, g4⟩; step as ⟨i5, g5⟩
    rw [g4, cd] at g5
    step as ⟨i7, g7⟩; step as ⟨i8, g8⟩; step as ⟨i9, g9⟩; step as ⟨i10, g10⟩; step as ⟨i11, g11⟩; step as ⟨i12, g12⟩
    rw [cd] at g12
    step as ⟨i13, g13⟩
    refine spec_bind (Pₘ := Blank) (by
      simp [Blank, prepare.Outputs.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default, Pair.Insts.CoreDefaultDefault.default]) fun o ho => ?_
    refine spec_bind (engine_new _ (P := t.plan) ⟨by simp; omega, by simp; omega, ?_, by simp; omega, by simp; omega⟩) fun g hg =>
      (spec_ok _).2 fun H ht hn _ => ⟨ht, ?_⟩
    · show [i3.val, i7.val] = _; simp only [List.cons.injEq, and_true]; omega
    · subst ht; exact .first hn hg ho
  · subst ht
    rw [← hT.t] at hp
    cases h with
    | first hn h hb => rw [← hT.party, ← hT.t]; exact deal_step hp hT he hn (hT.t ▸ h) hb
    | dealt hn h ho hb => rw [← hT.party, ← hT.t]; exact square_step hp hT he hn hl (hT.t ▸ h) ho hb
    | squared hn h hb => rw [← hT.party, ← hT.t]; exact sign_step hp hT he hn hl (by rw [hT.t, hT.party]; exact h) hb _
    | shows s D a seen hs hn h =>
      rw [← hT.party, ← hT.t, ← (h.took hp hT he hn).1]
      rcases (by omega : s ≤ 5 ∨ s = 6) with c | rfl
      · exact show_step hp hT he hl c hn h _
      · exact keep_step hp hT he hC hl hn h _
    | checks j kc out hj hn h ho =>
      rw [← (reply_took hT he.early.2.2.2).1 3 (by omega) (by omega), ← hT.t]
      exact check_step hp hT he hC hl hj hn h ho
end Refine.Helped.Plain
