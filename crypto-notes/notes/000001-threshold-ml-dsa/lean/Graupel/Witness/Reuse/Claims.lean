import Graupel.Proof.SignWitKey
import Graupel.Witness.Reuse.Count
import Graupel.Witness.Reuse.Twice
open Common Common.Spectral Graupel.Proof Graupel.Proof.Sign
/-! # Graupel: an example in which one attempt opens twice, on a key that the vector 0 does not open -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Graupel.Proof.Two.Actual.Wit (clear gives)
open Graupel.Proof.Up.Sums.Wit (small_le q6_big within_zero)
open Graupel.Proof.Plan.Wit (mem_each given_mem)
open Graupel.Proof.Sign.Wit (unit)
set_option maxRecDepth 100000

/-! ## A second good challenge, which differs from the first in one sign -/
def otherStream : Out := fun i => .ofNat 256 (if i.val < 8 then (Ball.word - 1) / 256 ^ i.val else if i.val < 57 then 199 + i.val else 0)
def other : Challenge := fun k => if k.val = 207 then 1 else Ball.chal k
theorem other_sampled : sampleInBall otherStream = other := funext (by decide +kernel)
theorem other_count : #{k | other k ≠ 0} = 49 := by decide +kernel
def otherFew (m : Fin 256) : ℤ := ∑ e : Fin 50, let e : Fin 256 := e.castLE (by decide)
  (if e ≤ m then other (m - e) else -other (m - e)) * polyConj other e
theorem other_times : polyMul other (polyConj other) = otherFew := funext fun m => by
  have z : ∀ e : Fin 256, 50 ≤ e.val → polyConj other e = 0 := by decide +kernel
  have l : 50 ≤ 256 := by decide
  refine (Fintype.sum_of_injective (Fin.castLE l) (Fin.castLE_injective l) _ _ (fun e h => ?_) fun _ => rfl).symm
  rw [z e (not_lt.1 fun l => h ⟨⟨e, l⟩, rfl⟩), mul_zero]
open Graupel.Proof.Games.Pass in
theorem other_good : GoodChallenge other := by
  refine ⟨⟨_, other_sampled.symm⟩, by unfold SumFilter; rw [other_times]; decide +kernel,
    by unfold autocorrelation; rw [other_times]; decide +kernel, fun j => ?_, other_count⟩
  have sizes : ∑ m, |polyMul other (polyConj other) m| = 285 := by rw [other_times]; decide +kernel
  have a := approx_near_c (fun k => by unfold other; split_ifs; exacts [.inr (.inr rfl), Sign.Ball.trit k]) other_count.le j
  have b : ‖ev (toR other) (zz j)‖ ≤ 17 := by
    refine (abs_le_of_sq_le_sq' ((Sign.Ball.ev_sq other j).trans ?_) (by norm_num)).2
    rw [sizes]; norm_num
  have c : ‖approx j other‖ ≤ 2 ^ 24 * 17 + 35 := by
    have := norm_sub_norm_le (approx j other) (2 ^ 24 * ev (toR other) (zz j))
    rw [norm_two_pow] at this; linarith
  have d : (squareAtRoot j other : ℝ) ≤ 392 * 2 ^ 48 := by
    rw [fr₁_cast]; exact (pow_le_pow_left₀ (norm_nonneg _) c 2).trans (by norm_num)
  exact_mod_cast d
theorem differ : UnitQ (Ball.chal - other) := by
  rw [show Ball.chal - other = Pi.single 207 (-2) from funext (by decide +kernel)]
  exact unitQ_single _ (by decide +kernel)

/-! ## The key and the evaluator -/
/-- A value of the rounded autocorrelation for the key with one coefficient 1. -/
def gamma : Gamma := fun k => if k = 0 then 207 else 0
theorem gamma_mem : gamma ∈ (roundedGamma (gammaCentre unit)).support := by
  have c (j : Fin 5) : polyConj (part unit.1 j) = part unit.1 j := funext fun m => by
    simp only [polyConj, Sign.Wit.part_unit]; by_cases h : m = 0 <;> simp [h]
  have p (k) : correlation 1 36 unit unit k = if k = 0 then 1 else 0 := by
    have z (j : Fin 6) : polyMul (part unit.2 j) (polyConj (part unit.2 j)) k = 0 := by simp [polyMul, part, unit]
    simp [correlation, c, Sign.Wit.times_unit, z, Sign.Wit.part_unit]
  refine mem_each fun k => given_mem ?_ (by
    have := Gauss.theta_pos two_pos (gammaCentre unit k)
    rw [Gauss.gauss_apply two_ne_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le, Gauss.rho]; positivity)
  simp only [gamma, gammaCentre, gammaCentre, p]
  by_cases h : k = 0
  · subst h
    norm_num [gammaFactor, P4, P, q, abs_le]
  · have : ¬ (k.castLE (by decide) : Fin 256) = 0 := fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
    simp [h, this]
theorem accepts_unit (k c) : (rejectionTest Live.plain k c unit gamma).2 (rangeOf (rejectionTest Live.plain k c unit gamma).1) := by
  have t : logRatio 0 c unit gamma = -207 := by
    simp [logRatio, correlation, polyMul, part, gamma, autocorrelation]
  have s (x) : signs Live.plain 3 x = 1 := prod_eq_one fun z _ => by simp only [entry_eq]; revert z; decide +kernel
  have i : maskBits Live.plain k = 0 := by simp [maskBits, s]
  simp only [rejectionTest, rejectionTest, show nonce Live.plain k = 0 from nonce_eq k, t, i, exponentialNoise, pv_eq]
  decide +kernel
/-- As inClear, for the key with one coefficient 1. -/
def clearUnit : Evaluator := { inClear with
  ctValue := fun _ _ k c => clear ((rejectionTest Live.plain k c unit gamma).1.val / P4)
  valueAt := fun _ _ _ k c => clear ((rejectionTest Live.plain k c unit gamma).1.val / P4) }
theorem clearUnit_alike : clearUnit.Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem clearUnit_correct : clearUnit.Correct (2 ^ (-256 : ℝ)) := by
  refine le_trans (MeasureTheory.measure_mono (t := (fun κ : Keys => κ.table.ρ) ⁻¹' {0}) fun κ bad => by_contra fun ne =>
    bad ⟨fun _ _ p => (ne p.1).elim, fun _ _ _ _ p => (ne p.1).elim, fun _ _ _ _ _ _ p => (ne p.1).elim⟩) ?_
  rw [← PMF.toOuterMeasure_map_apply, rho_law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity), show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show 256 ^ 32 = 2 ^ 256 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
theorem clearUnit_right {κ : Keys} (h : seedOf κ.sk = seed) (hs : κ.s = unit) (hΓ : κ.Γ = gamma) : clearUnit.Right κ := by
  refine ⟨fun α k p => (inClear_right (κ := { κ with s := 0, Γ := 0 }) h rfl rfl).nonce α k p, fun α k c _ p _ => ?_,
    clearUnit_alike.products κ⟩
  rw [h, hs, hΓ, q6]
  obtain rfl := p.2
  rw [generate_eq]
  refine ⟨gives _ _ ?_ ?_, fun g => gives _ _ ?_ ?_⟩
  · have := small_le (x := -101.49) 102 (by norm_num)
    have := one_div_le_one_div_of_le (by positivity) q6_big
    linarith
  · linarith [small_le (x := -118.55) 119 (by norm_num)]
  · linarith [small_le (x := -123) 123 (by norm_num)]
  · linarith [small_le (x := -123.9) 124 (by norm_num)]

/-! ## The answers of the oracles -/
/-- A matrix with one entry 2 ^ 22, so that t1 is not 0. -/
def matrix : Mat := fun r j k => if r = 0 ∧ j = 0 ∧ k = 0 then 2 ^ 22 else 0
/-- The hash reads the first byte of its input, so that m2 leads to the second challenge and all other messages to the
first. -/
def hashes (m2 x : Bytes) : Out :=
  if x.head? = some 0 then fun _ => 1 else if x.head? = some 20 ∨ x = take 64 (fun _ => 1) ++ m2 then otherStream else Ball.stream
def replies (m2 : Bytes) : (z : Oracle) → z.Ans
  | .H x => hashes m2 x
  | .streams _ => streams
  | .expandA _ => matrix
  | z => (Oracle.dist z).support_nonempty.some
theorem head_take (n : ℕ) (o : Out) (x : Bytes) : (take (n + 1) o ++ x).head? = some (o 0) := by
  rw [take, List.ofFn_succ]; rfl
theorem hashes_first (m2 n x) : hashes m2 (take (n + 1) Ball.stream ++ x) = Ball.stream := by
  have e := head_take n Ball.stream x
  rw [hashes, if_neg (by rw [e]; decide +kernel), if_neg]
  rintro (u | u)
  · exact absurd (e.symm.trans u) (by decide +kernel)
  · exact absurd (e.symm.trans ((congrArg List.head? u).trans (head_take 63 ..))) (by decide +kernel)
theorem hashes_other (m2 n x) : hashes m2 (take (n + 1) otherStream ++ x) = otherStream := by
  have e := head_take n otherStream x
  rw [hashes, if_neg (by rw [e]; decide +kernel), if_pos (.inl (e.trans (by decide +kernel)))]
theorem digest_eq {pk : PK} (h : pk.rho = 0) (m2 m) :
    digestOf (replies m2) pk m = take 64 (if m = m2 then otherStream else Ball.stream) := by
  have tr : hashes m2 pk.encode = fun _ => 1 := if_pos (by rw [PK.encode_form, h, List.ofFn_succ]; rfl)
  have e := head_take 63 (fun _ => 1) m
  show take 64 (hashes m2 (take 64 (hashes m2 pk.encode) ++ m)) = _
  rw [tr, hashes, if_neg (by rw [e]; decide +kernel)]
  simp only [e, List.append_cancel_left_eq, show ¬ (some (1 : Fin 256) = some 20) by decide +kernel, false_or]
/-- The dealer can draw the key with one coefficient 1, with the seed of the example and short errors. -/
theorem unit_keys (m2) : ∃ κ, May (replies m2) keyGen (· = κ) ∧ κ.table.ρ = 0 ∧ ¬ Opens κ.table.pk 0 ∧ κ.s = unit ∧
    κ.Γ = gamma ∧ seedOf κ.sk = seed ∧ ∀ T N C, Two.Up.Setup.Exact (setup clearUnit T N C) κ.below := by
  obtain ⟨x, hx, key⟩ := seed_mem
  obtain ⟨e, he⟩ := Two.Actual.Wit.small_mem 0 0 0
  obtain ⟨b, hb⟩ := (rowsSk.body (replies m2 (.halvesSk 0)) x (payloadSk x unit gamma)).support_nonempty
  have hD : 0 ∈ Lock.secrets.support := mem_each fun _ => Two.Actual.Wit.lane_mem fun _ => .inl rfl
  have hy : 0 ∈ rowsOk.secret.support := mem_each fun _ => Two.Actual.Wit.trit_mem (.inl rfl)
  have may := may_keyGen (replies m2) 0 0 Sign.Wit.unit_keyed gamma_mem hD hx hy hb
    ((PMF.mem_support_map_iff ..).2 ⟨_, he, rfl⟩)
  generalize hκ : Keys.mk .. = κ at may
  replace hκ := hκ.symm
  have es : κ.s = unit := by rw [hκ]
  have eΓ : κ.Γ = gamma := by rw [hκ]
  have eD : κ.g = 0 := by rw [hκ]
  have ex : κ.sk = x := by rw [hκ]
  have ey : κ.ok = 0 := by rw [hκ]
  have pk : κ.table.pk = ⟨0, matrix, high (_root_.Common.image matrix unit)⟩ := by rw [hκ]; rfl
  have err : Two.Up.Held.error κ.below κ.below.table = (e, ringElement 0, fun r => ringElement ((0 : Fin 3 → _) r),
      fun r => LockRing.element ((0 : Fin 20 → _) r)) := by
    have back {R : Type} [CommRing R] (a e m : R) : -a + e + m + a - m = e := by ring
    rw [hκ]; exact back ..
  have zero : Up.Held.added κ.below.table 0 = κ.below.table := by simp only [Up.Held.added, add_zero]
  have same : { κ.below with table := Up.Held.added κ.below.table 0 } = κ.below := by rw [zero]
  refine ⟨κ, may, by rw [hκ], ?_, es, eΓ, ex ▸ key, fun T N C => same ▸ Two.Actual.exact_of
    ⟨(es ▸ Sign.Wit.unit_keyed : κ.s ∈ _), (eD ▸ hD : κ.g ∈ _), (ey ▸ hy : κ.ok ∈ _)⟩ (fun k => ?_) ?_ rfl
    (Two.Actual.Wit.locks_zero ?_) (same.symm ▸ (clearUnit_right (ex ▸ key) es eΓ).promises)
    (same.symm ▸ (clearUnit_right (ex ▸ key) es eΓ).products)⟩
  · rw [pk]
    exact fun u => absurd ((le_sup (f := fun i => (centred (matrix.app 0 - fun i =>
      ((high (_root_.Common.image matrix unit) i).val * 2 ^ 13 : Fq)) i).natAbs) (mem_univ 0)).trans u.2) (by decide +kernel)
  · show ∑ i, κ.g k i ^ 2 ≤ 729
    rw [eD]; simp
  · rw [err]; exact not_lt.2 ((Keep.norm_centre 0).trans (by simp [Bind.norm]))
  · rw [zero, err]; exact funext fun _ => Two.Rows.cut8_zero

/-! ## The run -/
/-- A run opens if the hash leads its message to one good challenge, and the test accepts with quiet noise. -/
theorem Heard.opens {E : Evaluator} {F : Primitives E} {g T N ρ κ a₀ K t a msg r after} {c : Challenge}
    (h : Heard F T N g κ a₀ K ρ t a msg r after) (good : GoodChallenge c)
    (ball : ∀ x, sampleInBall (g (.H (take 48 (g (.H (digestOf g κ.table.pk msg ++ x)))))) = c)
    (fine : ∀ (s : Scene E) id, s.κ = κ → s.α = g (.streams id) → s.Accepted ∧ s.Quiet F) :
    OpensAt F g κ t r after ρ a ∧ ∃ p ∈ r.picks a, p.2.2.2 = c := by
  obtain ⟨rid, blocks, u, before, view, id, told, secrets, eb⟩ := h
  obtain rfl := told.named
  have picks := told.picks a (mem_singleton_self a) _ eb
  dsimp only at picks
  rw [show (dealtBy F T N κ a₀ K).table = κ.table from rfl] at picks
  obtain ⟨y, pick⟩ : ∃ y, r.picks a = some y := by
    refine Option.isSome_iff_exists.1 ?_
    rw [picks, Option.isSome_map, offsetOf, Option.isSome_map]
    exact firstGood_some ((ball _).symm ▸ good)
  obtain ⟨v', value⟩ : ∃ v', r.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
  obtain ⟨⟨k, ct, c'⟩, found, ey⟩ := Option.map_eq_some_iff.1 (picks.symm.trans pick)
  obtain ⟨-, hash, chal⟩ := offsetOf_spec found
  refine ⟨⟨y, pick, v', value, fun j => keptOf F ((dealtBy F T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a
    (E.eval κ.table (g (.streams id))),
    g (.streams id), view, fun j m => ⟨rfl, _, (congrArg (State.run · ρ) (told.state j m)).trans (update_self ..), ?_⟩,
    fine _ id rfl rfl⟩, y, pick, ?_⟩
  · dsimp only
    rw [if_pos (mem_singleton_self a), made, eb, Option.map_some, Option.map_some, committed_kept, pick, Option.bind_some, Option.map_some]
  · rw [hash, ball] at chal
    exact (congrArg (·.2.2.2) ey).symm.trans chal
theorem ball_eq {m2 pk msg} {o : Out} (μ : digestOf (replies m2) pk msg = take 64 o)
    (fixed : ∀ n x, hashes m2 (take (n + 1) o ++ x) = o) (x) :
    sampleInBall (replies m2 (.H (take 48 (replies m2 (.H (digestOf (replies m2) pk msg ++ x)))))) = sampleInBall o := by
  rw [μ]
  exact congrArg sampleInBall ((congrArg (fun v => hashes m2 (take 48 v)) (fixed 63 x)).trans
    ((congrArg (hashes m2) (List.append_nil _).symm).trans (fixed 47 [])))
theorem reached : Reached := by
  refine ⟨clearUnit, silentPrimitives _, clearUnit_correct, clearUnit_alike, fun T N C t a m1 m2 h most ne => ?_⟩
  obtain ⟨κ, draw, eρ, shut, es, eΓ, key, exact⟩ := unit_keys m2
  have fine (s : Scene clearUnit) id (eκ : s.κ = κ) (eα : s.α = replies m2 (.streams id)) :
      s.Accepted ∧ s.Quiet (silentPrimitives clearUnit) := by
    refine ⟨?_, quiet s⟩
    rw [Scene.Accepted, eκ, key, show s.α = streams from eα, es, eΓ, generate_eq]
    exact accepts_unit ..
  have path {f : Keys → Front (silentPrimitives clearUnit) T N → Prog Oracle Oracle.Ans Prop} (hf : ∀ y,
      Sure (replies m2) (both _ t a κ y) id → Sure (replies m2) (finish _ t a (fun κ => ¬ Opens κ.table.pk 0) κ y) id →
      Sure (replies m2) (f κ y) id) : May (replies m2) (dealer (silentPrimitives clearUnit) T N stepCut C >>= fun d =>
      front _ T N t a m1 m2 d.1.table.pk d.2 >>= f d.1) id := by
    rw [dealer, LawfulMonad.bind_assoc]
    refine draw.next ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, Sure.may
      ((sure_front (a₀ := 0) (K := 0) h most clearUnit_alike).bind ?_)⟩
    rintro y (⟨⟨_, fails⟩, -⟩ | ⟨heard, next⟩)
    · exact (fails ⟨eρ, rfl⟩).elim
    obtain ⟨one, p, pick, c⟩ := heard.opens Sign.cok_chal (fun x => (ball_eq
      ((digest_eq eρ m2 m1).trans (by rw [if_neg ne])) (hashes_first m2) x).trans Sign.Ball.sampled) fine
    obtain ⟨heard', last⟩ := next (exact T N C) one
    obtain ⟨two, p', pick', c'⟩ := heard'.opens other_good (fun x => (ball_eq
      ((digest_eq eρ m2 m2).trans (by rw [if_pos rfl])) (hashes_other m2) x).trans other_sampled) fine
    have unit : ∃ p ∈ y.1.1.2.picks a, ∃ p' ∈ y.2.2.1.2.picks a, UnitQ (p.2.2.2 - p'.2.2.2) :=
      ⟨p, pick, p', pick', by rw [c, c']; exact differ⟩
    exact hf y ((sure_both y).mono fun _ u => u.2 ⟨one, two, unit⟩) (last two unit _ shut)
  exact ⟨twice_eq ▸ chance_pos _ (law_full _) (path fun _ u _ => u), recovers_eq ▸ chance_pos _ (law_full _) (path fun _ _ u => u)⟩
theorem claims : Claims := ⟨recovered, forges, reached, refused, short⟩
end Graupel.Reuse
