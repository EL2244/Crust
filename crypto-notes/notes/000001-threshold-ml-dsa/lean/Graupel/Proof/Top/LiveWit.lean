import Graupel.Proof.Top.LivePlan
import Graupel.Proof.Top.LiveWitPlain
import Graupel.Proof.TwoRealWitHost
import Graupel.Proof.TwoRealWitRing
import Graupel.Witness.RunBase
open Common Graupel.Proof
/-! # Graupel: an evaluator, a key and answers of the oracles at which each honest attempt is lucky -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Graupel.Control
open Graupel.Proof.Two.Actual.Wit (clear gives)
open Graupel.Proof.Up.Sums.Wit (small_le q6_big within_zero)
open Graupel.Proof.Plan.Wit (mem_each)
set_option maxRecDepth 100000

/-! ## The evaluator -/
/-- A block passes only if the seed of A is 0 and the streams are those of the example. The ciphertexts hold the
plaintexts of the example in the clear. -/
def inClear : Evaluator where
  Block := Prop
  eval T α := T.ρ = 0 ∧ α = streams
  passes b := b
  ctNonce _ _ := 0
  ctValue _ _ k c := clear ((rejectionTest plain k c 0 0).1.val / P4)
  ctReject _ _ k j := clear ((if window (maskBits plain k) j then 0 else 1) / P)
  scaled k m x := (x.val * (m * 2 ^ k) / Q : ℕ)
  scaled_near k m x := ⟨0, by simpa only [q6, Int.cast_zero, add_zero] using Actual.Wit.cut_near k m x⟩
theorem inClear_alike : inClear.Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- The seed of A is uniform. -/
theorem rho_law : keyGenDist.map (·.table.ρ) = unif Key := by
  unfold keyGenDist keyGen
  rw [lazy_sample, PMF.map_bind]
  refine Eq.trans (congrArg _ (funext fun ρ => ?_)) (PMF.bind_pure _)
  rw [lazy_sample, PMF.map_bind]
  refine Eq.trans (congrArg _ (funext fun seed => ?_)) (PMF.bind_const ..)
  refine (congrArg _ (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _
    nofun nofun nofun)).trans ?_
  simp only [lazy_sample, lazy_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
theorem inClear_correct : inClear.Correct (2 ^ (-256 : ℝ)) := by
  refine le_trans (MeasureTheory.measure_mono (t := (fun κ : Keys => κ.table.ρ) ⁻¹' {0}) fun κ bad => by_contra fun ne =>
    bad ⟨fun _ _ p => (ne p.1).elim, fun _ _ _ _ p => (ne p.1).elim, fun _ _ _ _ _ _ p => (ne p.1).elim⟩) ?_
  rw [← PMF.toOuterMeasure_map_apply, rho_law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity), show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show 256 ^ 32 = 2 ^ 256 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
theorem inClear_right {κ : Keys} (h : seedOf κ.sk = seed) (hs : κ.s = 0) (hΓ : κ.Γ = 0) : inClear.Right κ := by
  refine ⟨fun α k p => ?_, fun α k c _ p _ => ?_, inClear_alike.products κ⟩
  · have e : ∀ i, Fin.append (scaledNonce 0).1 (scaledNonce 0).2 i / (q : ℝ) = 0 := Fin.addCases
      (fun i => by simp [scaledNonce]) fun i => by simp [scaledNonce]
    show Within (readNonce k fun _ => 0 + 0 * ringElement κ.ok)
      (Fin.append (scaledNonce (nonce _ k)).1 (scaledNonce (nonce _ k)).2 · / q) _
    rw [h, p.2, generate_eq, nonce_eq, funext e, zero_mul, add_zero, show readNonce k (fun _ => 0) = 0 from map_zero _]
    exact within_zero
  · rw [h, hs, hΓ, q6]
    obtain rfl := p.2
    rw [generate_eq]
    refine ⟨gives _ _ ?_ ?_, fun g => gives _ _ ?_ ?_⟩
    · have := small_le (x := -101.49) 102 (by norm_num)
      have := one_div_le_one_div_of_le (by positivity) q6_big
      linarith
    · linarith [small_le (x := -118.55) 119 (by norm_num)]
    · linarith [small_le (x := -123) 123 (by norm_num)]
    · linarith [small_le (x := -123.9) 124 (by norm_num)]

/-! ## The keys -/
theorem may_sample {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {p : PMF β} {f : β → Prog Z V α} {P : α → Prop} {b}
    (m : b ∈ p.support) (h : May g (f b) P) : May g (sample p >>= f) P := ⟨b, m, h⟩
theorem may_call {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {z} {f : V z → Prog Z V α} {P : α → Prop}
    (h : May g (f (g z)) P) : May g (call z >>= f) P := h
/-- The dealer can draw all values in the supports of their distributions. -/
theorem may_keyGen (g : (z : Oracle) → z.Ans) (ρ seed) {s Γ D sk ok b b'} (hs : s ∈ testedKey.support)
    (hΓ : Γ ∈ (roundedGamma (gammaCentre s)).support) (hD : D ∈ (each 5 fun _ => lockSecret).support)
    (hsk : sk ∈ rowsSk.secret.support) (hok : ok ∈ rowsOk.secret.support)
    (hb : b ∈ (rowsSk.body (g (.halvesSk seed)) sk (payloadSk sk s Γ)).support)
    (hb' : b' ∈ (rowsOk.body (g (.halvesOk seed)) ok (payloadOk sk s.1 D ok)).support) :
    May g keyGen (· = ⟨⟨⟨ρ, _root_.Common.image (g (.expandA ρ)) s, seed, b, b'⟩, g (.expandA ρ), g (.halvesSk seed), g (.halvesOk seed)⟩,
      s, Γ, D, sk, ok⟩) :=
  may_sample (PMF.mem_support_uniformOfFintype ρ) <| may_sample (PMF.mem_support_uniformOfFintype seed) <|
    may_call <| may_call <| may_call <| may_sample hs <| may_sample hΓ <| may_sample hD <| may_sample hsk <| may_sample hok <|
    may_sample hb <| may_sample hb' rfl
/-- The hash gives o, the streams are those of the example, and A is 0. -/
def answers (o : Out) : (z : Oracle) → z.Ans
  | .H _ => o
  | .streams _ => streams
  | .expandA _ => 0
  | z => (Oracle.dist z).support_nonempty.some
/-- The dealer can draw the key 0 with the seed of the example and short errors. -/
theorem example_keys (o) : ∃ κ, May (answers o) keyGen (· = κ) ∧ κ.table.ρ = 0 ∧ κ.table.A = 0 ∧ κ.table.t = 0 ∧ κ.s = 0 ∧
    κ.Γ = 0 ∧ seedOf κ.sk = seed ∧ ∀ T N C, Two.Up.Setup.Exact (setup inClear T N C) κ.below := by
  obtain ⟨x, hx, key⟩ := seed_mem
  obtain ⟨e, he⟩ := Two.Actual.Wit.small_mem 0 0 0
  obtain ⟨b, hb⟩ := (rowsSk.body (answers o (.halvesSk 0)) x (payloadSk x 0 0)).support_nonempty
  have hD : 0 ∈ Lock.secrets.support := mem_each fun _ => Two.Actual.Wit.lane_mem fun _ => .inl rfl
  have hy : 0 ∈ rowsOk.secret.support := mem_each fun _ => Two.Actual.Wit.trit_mem (.inl rfl)
  have may := may_keyGen (answers o) 0 0 Plan.Wit.zero_keyed Plan.Wit.zero_rounded hD hx hy hb
    ((PMF.mem_support_map_iff ..).2 ⟨_, he, rfl⟩)
  generalize hκ : Keys.mk .. = κ at may
  replace hκ := hκ.symm
  have es : κ.s = 0 := by rw [hκ]
  have eΓ : κ.Γ = 0 := by rw [hκ]
  have eD : κ.g = 0 := by rw [hκ]
  have ex : κ.sk = x := by rw [hκ]
  have ey : κ.ok = 0 := by rw [hκ]
  have err : Two.Up.Held.error κ.below κ.below.table = (e, ringElement 0, fun r => ringElement ((0 : Fin 3 → _) r),
      fun r => LockRing.element ((0 : Fin 20 → _) r)) := by
    have back {R : Type} [CommRing R] (a e m : R) : -a + e + m + a - m = e := by ring
    rw [hκ]; exact back ..
  have zero : Up.Held.added κ.below.table 0 = κ.below.table := by simp only [Up.Held.added, add_zero]
  have same : { κ.below with table := Up.Held.added κ.below.table 0 } = κ.below := by rw [zero]
  refine ⟨κ, may, by rw [hκ], by rw [hκ]; rfl, ?_, es, eΓ, ex ▸ key, fun T N C => same ▸ Two.Actual.exact_of
    ⟨(es ▸ Plan.Wit.zero_keyed : κ.s ∈ _), (eD ▸ hD : κ.g ∈ _), (ey ▸ hy : κ.ok ∈ _)⟩ (fun k => ?_) ?_ rfl
    (Two.Actual.Wit.locks_zero ?_) (same.symm ▸ (inClear_right (ex ▸ key) es eΓ).promises)
    (same.symm ▸ (inClear_right (ex ▸ key) es eΓ).products)⟩
  · rw [hκ]
    exact (congrArg₂ (· + ·) (app_zero _) modq_zero).trans (add_zero _)
  · show ∑ i, κ.g k i ^ 2 ≤ 729
    rw [eD]; simp
  · rw [err]; exact not_lt.2 ((Keep.norm_centre 0).trans (by simp [Bind.norm]))
  · rw [zero, err]; exact funext fun _ => Two.Rows.cut8_zero

/-! ## The attempts -/
def silentCoins : (u : Use) → u.Coins
  | .coinOpener | .wOpener | .unlock => 0
  | .wideNoise | .narrowNoise | .valueNoise | .lockNoise | .responseNoise => fun _ => silent
/-- The pads are 0, and the coins give no noise. -/
def silentPrimitives (E : Evaluator) : Primitives E where
  hash _ := 0
  prf _ | .pad .. => 0 | .gate .. => 0 | .coins _ _ u _ => silentCoins u
variable {E : Evaluator} (s : Scene E)
theorem quiet : s.Quiet (silentPrimitives E) := by
  have most : (#s.S : ℝ) ≤ 128 := by exact_mod_cast (card_le_univ s.S).trans_eq (Fintype.card_fin 128)
  refine ⟨(sum_added_le ..).trans (by linarith), fun π _ => (sum_added_le ..).trans ?_, fun i => (sum_added_le ..).trans (by linarith)⟩
  unfold symbolBits
  split_ifs with a b
  · have : (#s.S : ℝ) ≤ 8 := by exact_mod_cast a
    norm_num; linarith
  · have : (#s.S : ℝ) ≤ 32 := by exact_mod_cast b
    norm_num; linarith
  · norm_num; linarith
theorem fits {T N} (h : s.Formed (silentPrimitives E) T N) (exact : ∀ k m, E.scaled k m 0 = 0) (ct : ∀ b g, E.ctNonce b g = 0)
    (eA : s.κ.table.A = 0) (et : s.κ.table.t = 0) (es : s.κ.s = 0) : s.Fits (silentPrimitives E) := by
  have read (j) : (readNonce s.a.position fun g => phaseShare (s.p j) s.S (E.ctNonce s.block g)) = 0 := by
    rw [← map_zero (readNonce s.a.position)]
    exact congrArg _ (funext fun g => by rw [ct, phaseShare, Prod.snd_zero, zero_mul, Prod.fst_zero, ite_self, add_zero]; rfl)
  have wide (j) : s.wide (silentPrimitives E) j = 0 := funext fun i => by
    rw [Scene.wide, read]; exact (congrArg _ (smudge_zero exact ..)).trans Int.cast_zero
  have narrow (j) : s.narrow (silentPrimitives E) j = 0 := funext fun i => by
    rw [Scene.narrow, read]; exact (congrArg _ (smudge_zero exact ..)).trans Int.cast_zero
  have y : ∑ j ∈ s.S, (s.kept j).y = 0 := sum_eq_zero fun j m => (h.wide j m).trans (wide j)
  have pad (j x) : padValue (silentPrimitives E) (s.p j) s.S .w x = 0 := sum_eq_zero fun i _ => by simp [silentPrimitives]
  have w : s.w = 0 := h.w.trans (sum_eq_zero fun j _ => by rw [eA, app_zero, narrow, pad, add_zero, add_zero, round_zero])
  have t1 : (fun i => ((high (0 : Vec 6 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by simp [high_zero]
  simp only [Scene.Fits, Table.pk, y, narrow, es, eA, et, w, t1, Prod.fst_zero, Prod.snd_zero, modq_zero, scale_zero, zero_add,
    sum_const_zero, sub_zero, highPart_zero]
  refine ⟨(offset_short _).trans_lt (by norm_num), Finset.sup_le fun i _ => by simp [centred], ?_⟩
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_)).trans_le (Nat.zero_le _)
  simp only [hint, t1, app_zero, scale_zero, sub_zero, Pi.zero_apply]
  decide +kernel

/-- The dealer can draw κ when g answers the oracles. All streams give one block, which passes, and each value of the hash
gives a good challenge. With the polynomial of degree 0, each attempt is lucky. -/
theorem example_scene : ∃ (E : Evaluator) (F : Primitives E) (κ : Keys) (g : (z : Oracle) → z.Ans) (α : Streams),
    E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧ May g keyGen (· = κ) ∧ (∀ id, g (.streams id) = α) ∧ E.passes (E.eval κ.table α) ∧
    (∀ x, GoodChallenge (sampleInBall (g (.H x)))) ∧ (∀ T N C, Two.Up.Setup.Exact (setup E T N C) κ.below) ∧
    ∀ T N K (s : Scene E), s.κ = κ → s.α = α → (∀ j ∈ s.S, s.p j = dealt F T N κ 0 K j) → s.Formed F T N →
      GoodChallenge s.c → s.Accepted ∧ s.Quiet F ∧ s.Fits F := by
  obtain ⟨o, ho⟩ := Sign.cok_chal.1
  obtain ⟨κ, may, eρ, eA, et, es, eΓ, key, exact⟩ := example_keys o
  refine ⟨inClear, silentPrimitives _, κ, answers o, streams, inClear_correct, inClear_alike, may, fun _ => rfl, ⟨eρ, rfl⟩,
    fun _ => (ho ▸ Sign.cok_chal : GoodChallenge (sampleInBall o)), exact, fun T N K s hκ hα _ formed _ => ?_⟩
  subst hκ
  refine ⟨?_, quiet s, fits s formed (fun k m => by simp [inClear]) (fun _ _ => rfl) eA et es⟩
  rw [Scene.Accepted, key, hα, es, eΓ, generate_eq]
  exact accepts_plain ..
end Graupel.Live
