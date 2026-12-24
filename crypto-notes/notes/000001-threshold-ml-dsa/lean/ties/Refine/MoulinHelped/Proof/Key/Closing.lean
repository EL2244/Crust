import Refine.MoulinHelped.Proof.Key.Shows
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The rounds 17 to 23 of key generation: the kept points, the check and the lock -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {kem : Dig} {C : engine.Engine → Here G → ℕ → CheckRest G → Prop} {ρ : ℕ} {y : Bytes}
  {s : keygen.KeyGen} {H : Here G} {k : EarlyRest G}

theorem sizes_spec : key.SIZES ⦃ r => SizesAre r { (Task.keygen ρ : MoulinHelped.Task G).plan with kept := 10147, keptModQ := 1301 } ⦄ := by
  have := quotient_val; have := cands_val; have := cand_bits
  unfold key.SIZES
  refine spec_bind len_k fun i hi => ?_
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  refine spec_bind trits_spec fun i4 e4 => ?_
  step as ⟨i5, e5⟩
  refine spec_bind first_spec fun i6 e6 => spec_bind tied_spec fun i7 e7 => ?_
  step as ⟨i8, e8⟩
  refine spec_bind gram_len fun i9 e9 => ?_
  step as ⟨i10, e10⟩; step as ⟨i11, e11⟩
  refine spec_bind wide_spec fun i12 e12 => spec_bind first_spec fun i13 e13 => (spec_ok _).2 ⟨?_, ?_, ?_, e13, rfl⟩
  · show i3.val = 30984; scalar_tac
  · show i5.val = 6151; omega
  · show [i11.val, i12.val] = [10147, 1301]; rw [e12, show i11.val = 10147 by omega]
theorem form_eq (c : committee.Committee) : committee.Committee.impl.form c = ok c.form := rfl
theorem pair_at {a : Array Usize 2#usize} {u v : ℕ} (h : nats a.val = [u, v]) :
    (Array.index_usize a 0#usize ⦃ r => r.val = u ⦄) ∧ Array.index_usize a 1#usize ⦃ r => r.val = v ⦄ := by
  obtain ⟨p, q, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  simp only [e, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  constructor <;> (step as ⟨r, hr⟩; simp [hr, e, h])
/-- The counts of further kept values. -/
theorem extra_spec {f : committee.Form} {t : ℕ} (h : OwnForm f t) : Array.index_usize f.key_extra 0#usize ⦃ a => nats a.val = [3024, 1440] ⦄ := by
  step as ⟨a, e⟩
  have := congrArg (·.getD 0 []) h.2.2.2.2.2
  have l : f.key_extra.val.length = 2 := by simp
  simp [List.getD_eq_getElem?_getD, l] at this
  simp only [e, this]
theorem program_default : key.Program.Insts.CoreDefaultDefault.default ⦃ p => p.tested.val = [] ⦄ := by
  simp [key.Program.Insts.CoreDefaultDefault.default, coins.Comparisons.Insts.CoreDefaultDefault.default,
    secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
/-- The rounds of the check have values alone, and none is the last. -/
theorem Early.checked {e} {c : channel.Channel} (h : Early X role ρ y s H) (hc : ChannelIs role e 0 c H) (h16 : 16 ≤ H.l.n) (h21 : H.l.n ≤ 21)
    {S k' g m j} (q : CheckSends X role C H j S k' g m) : Staged X role (H.sent' S) := by
  have e := h.sent_fields S
  have old := party_old h hc
  have f : H.l.fields = (checkRounds H.l.task).getD (H.l.n - 16) [] := by
    rw [h.fields, h.task, ← rounds_check _ (by omega), show 16 + (H.l.n - 16) = H.l.n by omega]
  have lt : H.l.n - 16 < 6 := by omega
  generalize H.l.n - 16 = n at f lt
  refine ⟨q.2.2.2.1, sized_of_values ?_, ?_, q.2.2.2.2.1, ?_⟩
  · rw [e, f]; interval_cases n <;> simp [checkRounds]
  · have g := (h.sent S).goes
    rw [Here.IsLast, e, f]; interval_cases n <;> simp only [checkRounds, List.getD_cons_succ, List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false,
      decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true] <;> first | exact g | exact fun u => u.1 old
  · rw [e, f]; interval_cases n <;> simp [checkRounds]
theorem Keeps.congr {s' : keygen.KeyGen} {H' : Here G} {r out} (h : Keeps role s H r out) (e1 : H'.l.task = H.l.task) (e2 : H'.l.party = H.l.party) (e3 : H'.own = H.own)
    (a : s'.tied = s.tied) (b : s'.gram = s.gram) (c : s'.bits = s.bits) (d : s'.masks = s.masks) (e : s'.masks_q = s.masks_q) (f : s'.extra = s.extra) :
    Keeps role s' H' r out := by
  rw [Keeps, e1, e2, e3]
  exact ⟨h.1.congr a b c d e f, h.2⟩
theorem pointsP_of {l : List U64} {n : ℕ} {x : Vals} (h : if role = .follower then l = [] else Fps l n fun i => (x i).1) : PointsP role l n x := by
  unfold PointsP; split_ifs at h ⊢; exacts [h, h.holds]

variable (K : Checks X role C) (h : EarlyAt X role kem C ρ y s H k) {d : wire.Landed} {x : Cut G} {common : Bytes} (hd : LandedIs role H.l d x common)
  {o : Host} {c : channel.Channel} (hc : ChannelIs role true 0 c (H.afterAt X o x common))
include K h hd hc
/-- Round 17. -/
theorem keep_spec (hn : H.l.n = 15) (lst) : keygen.KeyGen.keep { s with ch := c } d ⦃ r =>
    EarlyGoes X role kem C ρ y c (H.afterAt X o x common) (k (H.landingAt X x common).r lst) (.Ok r.1, r.2) ⦄ := by
  obtain ⟨e1, e2, e3, -, e5, -, -, e8⟩ := after_link (X := X) (H := H) o x common
  have ow := after_own (X := X) o x common (by rw [h.task]; rfl) (by omega)
  have E := h.toEarly.after o x common (by omega)
  have cnt : H.l.task.plan.count H.l.task true = (13179, 2757) := by rw [h.task, (count_make ρ).2]
  have rv := rows_val; have sv := seeds_val
  generalize H.afterAt X o x common = H' at *
  cases h.stage with
  | «show» r3 e cl k' a seen P cu hg =>
    have cu' := cu.next P (H.landingAt X x common).r
    have a5 : a true = 10145 := by rw [cu.kept, hn]; rfl
    have sn := cu.count
    rw [hn] at sn
    obtain ⟨z, op, L, T, rfl, rfl⟩ := P.at_sixteen (by omega)
    have fl : H.l.fields = [.sum H.l.task.dealers [(false, 2)]] := by rw [h.fields, hn, h.task]; rfl
    generalize hr : (H.landingAt X x common).r = r at *
    unfold keygen.KeyGen.keep
    refine spec_bind (shown_spec (X := X) hd fl) fun v hv => ?_
    rw [hr] at hv
    refine spec_bind (hg.land (alloc.vec.Vec.deref v) r (by simpa using hv) (by rw [sn, claimList_length]; decide)) ?_
    rintro ⟨_, g⟩ ⟨-, hg'⟩
    simp only [Std.uncurry_apply_pair, secret_deref, secret_new, bind_tc_ok, showing]
    refine spec_bind first_spec fun i hi => spec_bind tied_spec fun i1 h1 => ?_
    step as ⟨i2, h2⟩
    refine spec_bind gram_len fun i3 h3 => ?_
    step as ⟨i4, h4⟩
    refine spec_bind (hg'.unmasked i4 _ (n := 2) (by simpa using hv) (by rw [cnt]; omega)) fun b hb => spec_bind hc.is_party fun p hp => ?_
    refine spec_bind (Pₘ := fun w => w.2.2.2 = g ∧ (if role = .follower then w.1.val = [] else Fps w.1.val 33 (ptsOf H.l.task H.l.party H.own true)) ∧
      PointsQ role w.2.1.val 1301 (H.l.task.plan.points H.l.task H.l.party H.own true) ∧
      (if role = .follower then w.2.2.1.1.val = [] else Fps w.2.2.1.1.val 3024 (after 10147 (ptsOf H.l.task H.l.party H.own true))) ∧
      PointsQ role w.2.2.1.2.val 1440 (after 1301 (H.l.task.plan.points H.l.task H.l.party H.own true))) ?_ ?_
    · by_cases f : role = .follower
      · rw [hp, if_neg (by simp [f])]
        exact (spec_ok _).2 ⟨rfl, by rw [if_pos f]; exact (h.idle f).1, by rw [PointsQ, if_pos f]; exact (h.idle f).2,
          by rw [if_pos f]; exact (h.extra hn.le).1, by rw [PointsQ, if_pos f]; exact (h.extra hn.le).2⟩
      have kp := hg'.keptP f; have kq := hg'.keptQ f
      rw [cnt] at kp kq
      have lq : g.kept.2.val.length = 2757 := by simpa [nats] using congrArg List.length kq
      rw [hp, if_pos (by simp [f]), form_eq]
      refine spec_bind (sizes_spec (G := G) (ρ := ρ)) fun sz hz => spec_bind ((spec_ok _).2 rfl) fun fm hf => ?_
      subst hf
      refine spec_bind (extra_spec h.committee.2.2.2.1) fun ex he => spec_bind (pair_at hz.kept).1 fun p1 q1 =>
        spec_bind (pair_at hz.kept).2 fun p2 q2 => spec_bind (pair_at he).1 fun x1 w1 => spec_bind (pair_at he).2 fun x2 w2 => ?_
      have q1 : p1.val = 10147 := q1; have q2 : p2.val = 1301 := q2
      rcases ek : g.kept with ⟨k1, k2⟩
      rcases ex' : s.extra with ⟨t1, t2⟩
      rw [ek] at kp kq lq
      have x0 := h.extra hn.le
      rw [ex'] at x0
      dsimp only at x0
      simp only [Std.uncurry_apply_pair]
      step as ⟨i5, h5⟩
      refine spec_bind (vec_to k1 i5 (by rw [kp.1]; omega)) fun u hu => spec_bind (fp_to_vec u) fun m hm => spec_bind wide_spec fun i6 h6 =>
        spec_bind (vec_to k2 i6 (by rw [lq]; omega)) fun u' hu' => spec_bind (to_vec_q u') fun mq hq => ?_
      step as ⟨i7, h7⟩
      refine spec_bind (vec_range k1 p1 i7 (by omega) (by rw [kp.1]; omega)) fun z1 hz1 =>
        spec_bind (secret_extend _ (fun _ => rfl) t1 z1 (by simp [x0.1])) fun y1 g1 => ?_
      step as ⟨i8, h8⟩
      refine spec_bind (vec_range k2 p2 i8 (by omega) (by rw [lq]; omega)) fun z2 hz2 =>
        spec_bind (secret_extend _ (fun _ => rfl) t2 z2 (by simp [x0.2])) fun y2 g2 => (spec_ok _).2 ⟨rfl, ?_, ?_, ?_, ?_⟩
      · rw [if_neg f, hm, hu, show i5.val = 33 by omega]; exact kp.take (by omega)
      · rw [PointsQ, if_neg f, hq, hu', h6, HoldsQ, nats, List.map_take]
        rw [HoldsQ, nats] at kq
        rw [kq, ← List.map_take, List.take_range]; rfl
      · rw [if_neg f, show alloc.vec.Vec.val y1 = _ from g1, x0.1, hz1, List.nil_append, List.slice, q1, show i7.val - 10147 = 3024 by omega]
        exact (row_p.2 (((row_p.1 kp.holds).drop 10147).take (by omega))).fps
      · rw [PointsQ, if_neg f, show alloc.vec.Vec.val y2 = _ from g2, x0.2, hz2, List.nil_append, List.slice, q2, show i8.val - 1301 = 1440 by omega]
        exact row_q.2 (((row_q.1 kq).drop 1301).take (by omega))
    rintro ⟨m, mq, ex, _⟩ ⟨rfl, hm, hq, xp, xq⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind program_default fun pr _ => ?_
    rw [← e1, ← e2, ← ow] at hg'
    have ic : InCheck H' 0 := ⟨E.attempts, E.start, by omega, by omega, fun j hj => by rw [E.task, e3, hn]; exact rounds_check j hj⟩
    refine spec_bind (K.start hc (E.named (by omega)) (E.keyed' (by omega)) (E.task ▸ small_make ρ) ic hg'
      (by rw [cu'.products, hn, E.task, (plan_make ρ).2.2.2.2.1]; decide)) ?_
    rintro msg ⟨S, k2, q, w⟩
    rw [e1, e2, e3] at q
    have F : ∀ z a', H.l.task.plan.openings H.l.task H.l.party (.done z) a' _ (H.l.n + 1 + 1) (fun _ => {}) >>= finish H.l.task H.l.party r3 =
        .send S fun x l => k2 x l >>= fun _ => locking H.l.task r3 z := fun z _ => congrArg (· >>= fun _ => locking H.l.task r3 z) q
    rw [F]
    refine (spec_ok _).2 ⟨rfl, rfl, ?_⟩
    have kz : keyed (H'.sent' S).l.n = true := decide_eq_true (show H'.l.n ≠ 0 ∧ H'.l.n ≠ 22 by omega)
    refine ⟨msg, rfl, w.1.trans (if_neg (by omega)).symm, w.2.2.1, E.checked hc (by omega) (by omega) w,
      ⟨E.runs, E.laid, E.task, E.attempts, E.start, E.taskIs, E.committee, fun a => absurd (show H'.l.n ≤ 15 from a) (by omega), E.weights,
        fun f => ⟨by rw [if_pos f] at hm; exact hm, by rw [PointsQ, if_pos f] at hq; exact hq⟩, (E.sent S).named, E.keys, E.past, E.rid, E.long⟩, kz ▸ hc.sending .., ?_, w.2.1⟩
    rw [← e1]
    refine .check r3 _ k2 (show 16 ≤ H'.l.n by omega) (show H'.l.n ≤ 21 by omega) (by rw [show (H'.sent' S).l.n - 15 = 1 by show H'.l.n - 15 = 1; omega]; exact w.2.2.2.2.2) ?_
    refine Keeps.congr (H := H) (s := { s with bits := b, masks := m, masks_q := mq, extra := ex })
      ⟨⟨pointsP_of ?_, pointsP_of ?_, pointsP_of ?_, pointsP_of ?_, ?_, ?_, pointsP_of ?_, ?_⟩, rfl, rfl⟩
      e1 e2 ow rfl rfl rfl rfl rfl rfl
    · unfold TiedIs at T; split_ifs at T ⊢
      exacts [T.1, T.1.congr fun j hj => by
        by_cases u : j < 2816
        · simp only [if_pos u, keptOf, outs]; rfl
        · simp only [if_neg u, keptOf, outs, after, Nat.add_sub_cancel' (not_lt.1 u)]; rfl]
    · unfold TiedIs at T; split_ifs at T ⊢
      exacts [T.2, T.2.congr fun j hj => by simp only [keptOf, outs, after, if_neg (show ¬ 2816 + j < 2816 by omega), Nat.add_sub_cancel_left]; rfl]
    · split_ifs at hb ⊢
      exacts [hb, hb.congr fun j hj => by
        have := held_tied (c' := []) (claimList_mask true 2 (capPairs L) (capVal row L op)) a r (j := j) (by simpa using hj) (ptsOf H.l.task H.l.party H.own)
        rw [List.append_nil, a5] at this
        rw [show i4.val = 10145 by omega, ← this]; rfl]
    · split_ifs at hm ⊢
      exacts [hm, hm.congr fun j hj => by
        by_cases u : j < 21
        · simp only [if_pos u, keptOf, outs, below]; rfl
        · simp only [if_neg u, keptOf, outs, below, after, if_pos (show j - 21 < 12 by omega), Nat.add_sub_cancel' (not_lt.1 u)]; rfl]
    · unfold PointsQ at hq ⊢; split_ifs at hq ⊢
      exacts [hq, hq.trans (List.map_congr_left fun j hj => by
        simp only [keptOf]; rw [if_pos ⟨by rw [h.task]; rfl, List.mem_range.1 hj⟩])]
    · funext j
      simp only [keptOf, outs, below, cut]
      split_ifs <;> rfl
    · split_ifs at xp ⊢
      exacts [xp, xp.congr fun j hj => by
        by_cases u : j < 2968
        · simp only [if_pos u, keptOf, outs, below, after]; rfl
        · simp only [if_neg u, keptOf, outs, below, after, if_pos (show j - 2968 < 56 by omega), show 13115 + (j - 2968) = 10147 + j by omega]; rfl]
    · have t0 : H.l.task.attempts = 0 := by rw [h.task]; rfl
      unfold PointsQ at xq ⊢; split_ifs at xq ⊢
      exacts [xq, xq.trans (List.map_congr_left fun j hj => by
        have := List.mem_range.1 hj
        by_cases u : j < 1328
        · simp only [if_pos u, keptOf, t0, if_true, after]
        · simp only [if_neg u, keptOf, t0, true_and, after, if_pos (show j - 1328 < 112 by omega), show 2629 + (j - 1328) = 1301 + j by omega])]
  | _ => omega
/-- Rounds 18 to 23. -/
theorem check_spec (h16 : 16 ≤ H.l.n) (h21 : H.l.n ≤ 21) : keygen.KeyGen.check (X := X.ext) { s with ch := c } d ⦃
    EarlyGoes X role kem C ρ y c (H.afterAt X o x common) (k (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
  obtain ⟨e1, e2, e3, -, e5, -, -, e8⟩ := after_link (X := X) (H := H) o x common
  have ow := after_own (X := X) o x common (by rw [h.task]; rfl) (by omega)
  have E := h.toEarly.after o x common (by omega)
  have rd : c.round.val = H.l.n + 2 := by have := hc.round; rw [e5, h.start, e3] at this; omega
  cases h.stage with
  | check r3 out k' _ _ hC hK =>
    unfold keygen.KeyGen.check
    step as ⟨j, hj⟩
    have hj : j.val = H.l.n - 15 := by omega
    refine spec_bind (K.step j (hj ▸ hC) hd hc) ?_
    rintro ⟨r, g⟩ q
    generalize H.afterAt X o x common = H' at *
    simp only [Std.uncurry_apply_pair]
    generalize k' (H.landingAt X x common).r (H.landingAt X x common).lst = f at q ⊢
    cases f with
    | ask z => exact z.elim
    | fail =>
      obtain rfl : r = _ := q
      simp only [try_err, try_back, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl, rfl, fun _ => .of hc h.runs hK.1.congr⟩
    | send S k2 =>
      obtain ⟨j6, m, rfl, w⟩ := q
      simp only [try_ok, bind_tc_ok]
      have kz : keyed (H'.sent' S).l.n = true := decide_eq_true (show H'.l.n ≠ 0 ∧ H'.l.n ≠ 22 by omega)
      refine (spec_ok _).2 ⟨rfl, rfl, m, rfl, w.1.trans (if_neg (by omega)).symm, w.2.2.1, E.checked hc (by omega) (by omega) w,
        (E.sent _).code rfl rfl rfl rfl h.idle, kz ▸ hc.sending .., ?_, w.2.1⟩
      rw [← e1]
      exact .check r3 out k2 (show 16 ≤ H'.l.n by omega) (show H'.l.n ≤ 21 by omega)
        (by rw [show (H'.sent' S).l.n - 15 = j.val + 1 by show H'.l.n - 15 = _; omega]; exact w.2.2.2.2.2) (hK.congr e1 e2 ow rfl rfl rfl rfl rfl rfl)
    | done _ =>
      obtain ⟨j6, rfl⟩ := q
      have fl : H'.l.fields = [.echo "locked" H'.l.task.partyList H'.l.task.partyList [] []] := by rw [E.fields, e3, show H.l.n = 21 by omega, E.task]; rfl
      simp only [try_ok, bind_tc_ok, erase_eq, empty_eq, Std.lift]
      refine spec_bind (sizes_spec (G := G) (ρ := ρ)) fun sz hz => spec_bind (engine_new sz hz) fun g1 _ => ?_
      let S : Outgoing G (PartyState G) := { echo := H'.l.task.parties, step := .commit }
      refine spec_bind (echo_spec (l := (H'.sent' S).l) hc.group (w := "locked") (F := []) (by rfl) (by exact List.Forall₂.nil)) fun f hf => ?_
      step as ⟨m, m1, m2⟩
      have kz : keyed (H'.sent' S).l.n = false := decide_eq_false (show ¬ (H'.l.n ≠ 0 ∧ H'.l.n ≠ 22) by omega)
      have kp : (H'.sent' S).l.task.holders.sort (· ≤ ·) = H'.l.task.partyList := by show H'.l.task.holders.sort _ = _; rw [E.task]; rfl
      rw [← e1]
      refine ⟨rfl, rfl, m, rfl, (if_pos (by omega)).symm, ⟨?_, ?_⟩, E.staged hc (by omega) S rfl (by simp [fl]) (by simp [fl, S]),
        (E.sent _).code rfl rfl rfl rfl h.idle, kz ▸ hc.erase.sending .., .lock r3 out (show H'.l.n = 22 by omega)
          (hK.congr e1 e2 ow rfl rfl rfl rfl rfl rfl), rfl⟩
      · rw [FieldsAre, E.sent_fields, fl, m1]; rw [kp] at hf; exact .cons hf .nil
      · rw [E.sent_fields, fl, m2]; exact .cons (fun _ _ => by simp [Here.entryAt, Field.entry, MoulinHelped.pack]) .nil
  | «show» _ _ _ _ _ _ P => have := P.counts; omega
  | _ => omega
end Refine.Helped.Key
