import MoulinHelped.Sealed.Keys.Witness.FurtherStatement
import MoulinHelped.Sealed.Keys.Witness.Quantum
import MoulinHelped.Sealed.Keys.Secret.Falls
/-! # The further witnesses and controls hold -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Further
open MoulinMajority Classical Finset Common Common.Threshold Common.Hop Moulin.Proof
variable {G : Setup} {W : Wire G} {α β : Type}

abbrev wideSet : Setup := { broad with maxKeys := 2 ^ 23, maxReshares := 2 ^ 64 }
set_option exponentiation.threshold 1024 in
theorem whole_bound : WholeBound := by
  refine ⟨wideSet, rfl, rfl, rfl, ⟨⟨broad_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, broad]⟩, ?_⟩
  intro M c
  have p : (0 + fixedPoint c (moves M)) ^ (511 / 512 : ℝ) ≤ 1 / 2 ^ 150 := by
    have h0 : 0 ≤ 0 + fixedPoint c (moves M) := by unfold fixedPoint; positivity
    have h1 : 0 + fixedPoint c (moves M) ≤ (1 / 2 ^ 150) ^ 2 := by simp only [fixedPoint, c, M, moves, own, broad]; norm_num
    calc _ ≤ ((1 / 2 ^ 150 : ℝ) ^ 2) ^ (511 / 512 : ℝ) := Real.rpow_le_rpow h0 h1 (by norm_num)
      _ ≤ ((1 / 2 ^ 150 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have l : loss wideSet (fun _ => 0 + fixedPoint c (moves M)) ≤ 2 ^ 62 / 2 ^ 329 + 2 ^ 62 / 2 ^ 169 + 2 ^ 23 * (1.07 * (1 / 2 ^ 150) + 1 / 2 ^ 133) := by
    unfold loss
    have e : (wideSet.maxRuns : ℝ) = 2 ^ 62 := by simp only [broad]; norm_num
    have k : (wideSet.maxKeys : ℝ) = 2 ^ 23 := by norm_num
    rw [e, sum_const, card_range, nsmul_eq_mul, k]; gcongr
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl l) le_rfl) le_rfl) ?_
  simp only [collision, addedTerm, Gains.counted, c, M, moves, own, secrets, broad]
  norm_num
theorem won {o} {p : Net W α} {a : Claim} {y} (my : y ∈ (fixed o ((model W).play G.corrupt fun _ => p)).support)
    (f : fixed o (forged a y.2) = .pure True) : 0 < forgery W fun _ => (fun _ => a) <$> p := by
  rw [forgery, Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full o) (MoulinHelped.Witness.walk_of_mem_fixed o _ ?_) _ nofun))
    (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, fixed_bind] at my ⊢
    obtain ⟨z, mz, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨z, mz, ?_⟩
    dsimp only at my ⊢
    rw [Common.serve_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · dsimp only
    rw [f]
    exact (PMF.mem_support_pure_iff ..).2 rfl
theorem wins : Wins := by
  obtain ⟨G, W, dec, o, key, K, N, N', extra, j, p, r, ok, none, u, -, -, -, h⟩ := Witness.Main.signs
  obtain ⟨y, my, σ, -, -, -, -, -, -, -, msg, f⟩ := h o fun _ _ => rfl
  exact ⟨G, W, dec, key, K, N, N', extra, j, p, r, _, ok, none, u, won my f⟩
section Counts
variable {u : Threshold.Move (layered W) → ℕ} (h : ∀ x, u x ≤ 1) (dec : Bytes → Inner G)
include h
theorem pay_all (s x) : Pay u (toEach W s x) (G.n * 1) fun _ => True := .each fun i => by
  split_ifs; exacts [.ask _ _ (h _) fun _ => trivial, .ret trivial]
theorem pay_hashed (x) : Pay u (hashed W x) 1 fun _ => True := .ask _ id (h _) fun _ => trivial
theorem pay_meet (p t) : Pay u (meetOn W p t) (G.n * 1 + (G.n * 1 + (1 + (1 + (G.n * 1 + 0))))) fun _ => True :=
  (pay_all h ..).bind fun _ _ => (Pay.each fun i => by exact ⟨h _, fun _ => trivial⟩).bind fun _ _ => (pay_hashed h _).bind fun _ _ => (pay_hashed h _).bind fun _ _ =>
    (pay_all h _ _).bind fun _ _ => .ret trivial
theorem pay_reply (t s sp x aux) : Pay u (replyOn W dec t s sp x aux) (G.n * 1 + (G.n * 1 + (1 + 0))) fun _ => True := by
  refine (Pay.each fun i => ?_).bind fun _ _ => (Pay.each fun _ => pay_hashed h _).bind fun _ _ => (pay_hashed h _).bind fun _ _ => .ret trivial
  unfold openIn; split
  exacts [.ret trivial, .ask _ _ (h _) fun _ => trivial, .ret trivial]
theorem pay_round (p t sp x) : Pay u (roundOn W dec p t sp x) (3 * G.n + 1) fun _ => True :=
  ((pay_reply h dec t _ sp x []).bind fun _ _ => (pay_all h _ _).bind (m := 0) fun _ _ => .ret trivial).up (by omega)
theorem pay_rounds (p t) : ∀ k x, Pay u (roundsOn W dec p t k x) (k * (3 * G.n + 1)) fun _ => True
  | 0, _ => .ret trivial
  | k + 1, x => ((pay_rounds p t k x).bind fun y _ => pay_round h dec p t false y).up (Nat.succ_mul ..).ge
theorem pay_closing (t x p) : Pay u (closing W dec t x p) (3 * (3 * G.n + 1)) fun _ => True :=
  ((pay_reply h dec t _ _ x _).bind fun _ _ => (pay_all h _ _).bind fun _ _ => (pay_reply h dec t _ _ _ _).bind fun _ _ => (pay_all h _ _).bind fun _ _ =>
    (pay_reply h dec t _ _ _ _).bind fun _ _ => pay_all h _ _).up (by omega)
theorem pay_moving (N S) : Pay u (moving W dec N S) ((N + 21) * (3 * G.n + 2)) fun _ => True := by
  refine (Pay.bind (m := 13 * (3 * G.n + 2)) ((((pay_meet h 0 _).bind fun x _ => pay_rounds h dec 0 _ (N + 1) x).bind fun x _ => pay_round h dec 0 _ true x).bind
    fun x _ => pay_rounds h dec 0 _ 5 x) fun made _ => ?_).up (by nlinarith)
  split
  · exact (((pay_meet h 1 _).bind fun x _ => pay_rounds h dec 1 _ 4 x).bind fun _ _ => (pay_all h _ _).bind fun _ _ => (pay_closing h dec _ _ 1).bind fun _ _ =>
      (pay_closing h dec _ _ 2).bind (m := 0) fun _ _ => .ret trivial).up (by omega)
  · exact .ret trivial
end Counts
set_option exponentiation.threshold 1024 in
open MoulinHelped.Witness Seen Shared.Games in
theorem wins_within : WinsWithin := by
  obtain ⟨W, dec, T, N, key, key', c, c', len, ok, -, -, -, -, -, h₁, -, -, run⟩ := Seen.moved
  obtain ⟨y, my, b, cap, -, st, -⟩ := run _ fun _ _ => rfl
  let r : Row := Class.c32.row
  let σ := Correct.assemble (key'.pk 0) (enc' 14 0) ⟨least r 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least r 0 (enc' 14 0) 0))
  obtain ⟨msg, new⟩ := Infinite.exists_notMem_finset (y.2.log.events.filterMap fun | .step _ _ (.inl (.sign r)) _ _ => some r.msg | _ => none).toFinset
  have pay (c : Threshold.Move (layered W) → Bool) : Law.Calls c ((fun _ => (key', msg, σ)) <$> moving W dec N olds) (2 ^ 12) :=
    (Pay.map (T := fun _ => True) _ ((pay_moving (fun x => Bool.toNat_le _) dec N olds).up (show (N + 21) * 20 ≤ _ by omega))).calls
  refine ⟨six, W, dec, N, olds, (key', msg, σ), 2 ^ 12, 2 ^ 12, ⟨⟨ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩,
    by norm_num [own]⟩, fun _ => pay _, fun _ => pay _, h₁, won my ?_⟩
  have acc : fixed Chain.table (KeyOnly.accepts hash 55 (key'.pk 0) msg σ) = .pure True := More.accepted_zero key' _ msg _ fun _ => rfl
  show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
  rw [fixed_bind, Seen.lifted]
  erw [acc]
  rw [PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, st, fun ⟨k, S, ts, _, _, _, _, _, big, ap⟩ => ?_, b, cap⟩)
  obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) big.ge)
  obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
  exact new (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, rfl⟩))
variable {s : Finset (Party G)} {f n m : ℕ}
/-- The steps send n messages and store nothing, or fail. -/
inductive Quiet : ℕ → PostCommit G α → Prop
  | ask {c : ℕ} {x k} : ¬ Writes x → (∀ y, Quiet c (k y)) → Quiet c (.ask x k)
  | send {c : ℕ} {x k} : (∀ r l, Quiet c (k r l)) → Quiet (c + 1) (.send x k)
  | fail {c : ℕ} : Quiet c .fail
  | done (a : α) : Quiet 0 (.done a)
theorem ends_fail : EndsUnlessZero s f n (.fail : PostCommit G α) := by cases n <;> trivial
theorem ends_ask {x} {k : _ → PostCommit G α} : EndsUnlessZero s f n (.ask x k) ↔ ¬ Writes x ∧ ∀ y, EndsUnlessZero s f n (k y) := by cases n <;> rfl
theorem Quiet.bind {p : PostCommit G α} {k : α → PostCommit G β} (h : Quiet n p) (h' : ∀ a, Quiet m (k a)) : Quiet (m + n) (p >>= k) := by
  induction h with
  | ask hx _ ih => exact .ask hx ih
  | send _ ih => exact .send ih
  | fail => exact .fail
  | done a => exact h' a
theorem Quiet.ends {p : PostCommit G α} {k : α → PostCommit G β} (h : Quiet n p) (h' : ∀ a, EndsUnlessZero s f m (k a)) : EndsUnlessZero s f (m + n) (p >>= k) := by
  induction h with
  | ask hx _ ih => exact ends_ask.2 ⟨hx, ih⟩
  | send _ ih => exact ih
  | fail => exact ends_fail
  | done a => exact h' a
theorem quiet_fitted (s' f' l) : Quiet 0 (fitted s' f' l : PostCommit G _) := by unfold fitted; cases fit G.point s' f' l; exacts [.fail, .done _]
theorem quiet_require (p : Prop) : Quiet 0 (require p : PostCommit G _) := by unfold require; split; exacts [.done _, .fail]
theorem quiet_exchange (x) : Quiet 1 (exchange x : PostCommit G _) := .send fun _ _ => .done _
theorem quiet_listing (i s' e x st) : Quiet 1 (listing i s' e x st : PostCommit G _) := .send fun _ _ => .done _
theorem quiet_ask {x : Ask} (hx : ¬ Writes x) : Quiet 0 (MoulinHelped.ask x : PostCommit G _) := .ask hx fun _ => .done _
theorem quiet_list (i s' e x st s'' f') : Quiet 1 (do pure ((← fitted s'' f' (← listing i s' e x st)) 0) : PostCommit G Vals) :=
  (quiet_listing ..).bind (m := 0) fun _ => (quiet_fitted ..).bind (m := 0) fun _ => .done _
theorem ends_bind {p : PostCommit G α} (k : α → PostCommit G β) (h : EndsUnlessZero s f n p) : EndsUnlessZero s f n (p >>= k) := by
  induction p generalizing n with
  | done a => cases n <;> exact h.elim
  | fail => exact ends_fail
  | send x q ih => cases n; exacts [fun r l u => congrArg (· >>= k) (h r l u), fun r l => ih r l (h r l)]
  | ask x q ih => exact ends_ask.2 ⟨(ends_ask.1 h).1, fun y => ih y ((ends_ask.1 h).2 y)⟩
theorem ends_test (t : Task G) (i of m x v more) : EndsUnlessZero t.testers (t.degree true) 3 (tagTest t i of m x v more) := by
  refine (quiet_list ..).ends (m := 2) fun _ => (quiet_list ..).ends (m := 1) fun _ => (quiet_list ..).ends (m := 0) fun _ => fun r l h => ?_
  show ((fitted t.testers (t.degree true) l >>= fun c => pure (c 0)) >>= fun z => require (wide z = 0) : PostCommit G Unit) = _
  unfold fitted
  cases e : fit G.point t.testers (t.degree true) l with
  | none => rfl
  | some c => exact if_neg (h c e)
open MoulinHelped.Witness in
theorem refuses : Refuses := by
  refine ⟨fun G ρ i sid no of => ?_, fun G S key ρ i no => ?_, ?_⟩
  · refine (quiet_exchange _).ends (m := 6) fun _ => (quiet_list ..).ends (m := 5) fun _ => (quiet_ask id).ends fun _ => (quiet_ask id).ends fun _ =>
      Quiet.ends (n := 2) (m := 3) ?_ fun _ => (quiet_require _).ends fun _ => (quiet_require _).ends fun _ => ends_bind _ (ends_test _ _ _ _ _ _ _)
    exact (quiet_exchange _).bind (m := 1) fun _ => (quiet_fitted ..).bind fun _ => (quiet_listing ..).bind (m := 0) fun _ => (quiet_fitted ..).bind (m := 0) fun _ => .done _
  · exact (quiet_exchange _).ends (m := 3) fun _ => (quiet_require _).ends fun _ => ends_bind _ (ends_test _ _ _ _ _ _ _)
  · let key : KeyInfo := ⟨0, 0, 0, 0, 0⟩
    obtain ⟨c, e, c0⟩ := fit_const_at (trio 2).point ((trio 2).members 1) (trio2_inj 1) (trio2_le 1) 1 (by decide) (l := fun _ => narrow 1) fun _ _ => rfl
    refine ⟨trio 2, _, key, fun _ => narrow 1, trio_ok 2, More.th_ok rfl, c, (congrArg (fit _ · _ _) (testers_th key)).trans e, ?_⟩
    rw [c0, wide_narrow]; exact one_ne_zero
end MoulinHelped.Sealed.Keys.Further
