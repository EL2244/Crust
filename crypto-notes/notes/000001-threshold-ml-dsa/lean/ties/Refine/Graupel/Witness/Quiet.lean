import Graupel.Proof.Top.LiveTop
open Common Graupel.Proof
/-! # The example of Graupel.Live.Delivered, for any hash and any evaluator that agrees with it -/
noncomputable section
namespace Refine.Graupel.Witness.Quiet
open Classical Finset Function Common Common.Threshold _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
set_option maxRecDepth 100000
variable {E : Evaluator} (H : HashInput E → Digest)

/-- The PRF that gives no pads and no noise, beside the hash H. -/
def silentWith : Primitives E := ⟨H, (silentPrimitives E).prf⟩
theorem quiet' (s : Scene E) : s.Quiet (silentWith H) := by
  have most : (#s.S : ℝ) ≤ 128 := by exact_mod_cast (card_le_univ s.S).trans_eq (Fintype.card_fin 128)
  refine ⟨(sum_added_le ..).trans (by linarith), fun π _ => (sum_added_le ..).trans ?_, fun i => (sum_added_le ..).trans (by linarith)⟩
  unfold symbolBits
  split_ifs with a b
  · have : (#s.S : ℝ) ≤ 8 := by exact_mod_cast a
    norm_num; linarith
  · have : (#s.S : ℝ) ≤ 32 := by exact_mod_cast b
    norm_num; linarith
  · norm_num; linarith
theorem fits' (s : Scene E) {T N} (h : s.Formed (silentWith H) T N) (exact : ∀ k m, E.scaled k m 0 = 0)
    (ct : ∀ b g, E.ctNonce b g = 0) (eA : s.κ.table.A = 0) (et : s.κ.table.t = 0) (es : s.κ.s = 0) : s.Fits (silentWith H) := by
  have read (j) : (readNonce s.a.position fun g => phaseShare (s.p j) s.S (E.ctNonce s.block g)) = 0 := by
    rw [← map_zero (readNonce s.a.position)]
    exact congrArg _ (funext fun g => by rw [ct, phaseShare, Prod.snd_zero, zero_mul, Prod.fst_zero, ite_self, add_zero]; rfl)
  have wide (j) : s.wide (silentWith H) j = 0 := funext fun i => by
    rw [Scene.wide, read]; exact (congrArg _ (smudge_zero exact ..)).trans Int.cast_zero
  have narrow (j) : s.narrow (silentWith H) j = 0 := funext fun i => by
    rw [Scene.narrow, read]; exact (congrArg _ (smudge_zero exact ..)).trans Int.cast_zero
  have y : ∑ j ∈ s.S, (s.kept j).y = 0 := sum_eq_zero fun j m => (h.wide j m).trans (wide j)
  have pad (j x) : padValue (silentWith H) (s.p j) s.S .w x = 0 :=
    sum_eq_zero fun i _ => by simp [silentWith, silentPrimitives]
  have w : s.w = 0 := h.w.trans (sum_eq_zero fun j _ => by rw [eA, Live.app_zero, narrow, pad, add_zero, add_zero, round_zero])
  have t1 : (fun i => ((high (0 : Vec 6 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by simp [Live.high_zero]
  simp only [Scene.Fits, Table.pk, y, narrow, es, eA, et, w, t1, Prod.fst_zero, Prod.snd_zero, Live.modq_zero, Live.scale_zero, zero_add,
    sum_const_zero, sub_zero, highPart_zero]
  refine ⟨(offset_short _).trans_lt (by norm_num), Finset.sup_le fun i _ => by simp [centred], ?_⟩
  refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_)).trans_le (Nat.zero_le _)
  simp only [hint, t1, Live.app_zero, Live.scale_zero, sub_zero, Pi.zero_apply]
  decide +kernel

variable (right : ∀ κ : _root_.Graupel.Keys, inClear.Right κ → E.Right κ)
include right in
theorem keys (o) : ∃ κ, May (Live.answers o) keyGen (· = κ) ∧ κ.table.ρ = 0 ∧ κ.table.A = 0 ∧ κ.table.t = 0 ∧ κ.s = 0 ∧
    κ.Γ = 0 ∧ seedOf κ.sk = seed ∧ ∀ T N C, Two.Up.Setup.Exact (setup E T N C) κ.below := by
  obtain ⟨x, hx, key⟩ := seed_mem
  obtain ⟨e, he⟩ := Two.Actual.Wit.small_mem 0 0 0
  obtain ⟨b, hb⟩ := (rowsSk.body (Live.answers o (.halvesSk 0)) x (payloadSk x 0 0)).support_nonempty
  have hD : 0 ∈ Lock.secrets.support := Plan.Wit.mem_each fun _ => Two.Actual.Wit.lane_mem fun _ => .inl rfl
  have hy : 0 ∈ rowsOk.secret.support := Plan.Wit.mem_each fun _ => Two.Actual.Wit.trit_mem (.inl rfl)
  have may := may_keyGen (Live.answers o) 0 0 Plan.Wit.zero_keyed Plan.Wit.zero_rounded hD hx hy hb
    ((PMF.mem_support_map_iff ..).2 ⟨_, he, rfl⟩)
  generalize hκ : _root_.Graupel.Keys.mk .. = κ at may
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
    (Two.Actual.Wit.locks_zero ?_) (same.symm ▸ (right κ (inClear_right (ex ▸ key) es eΓ)).promises)
    (same.symm ▸ (right κ (inClear_right (ex ▸ key) es eΓ)).products)⟩
  · rw [hκ]
    exact (congrArg₂ (· + ·) (Live.app_zero _) Live.modq_zero).trans (add_zero _)
  · show ∑ i, κ.g k i ^ 2 ≤ 729
    rw [eD]; simp
  · rw [err]; exact not_lt.2 ((Keep.norm_centre 0).trans (by simp [Bind.norm]))
  · rw [zero, err]; exact funext fun _ => Two.Rows.cut8_zero

variable (passes : ∀ T : Table, T.ρ = 0 → E.passes (E.eval T streams)) (exact : ∀ k m, E.scaled k m 0 = 0)
  (ct : ∀ b g, E.ctNonce b g = 0)
include right passes exact ct in
/-- At the table whose hash gives o, some key of the dealer is exact, and each honest run from it is lucky. -/
theorem lucky_at {o} (ho : GoodChallenge (sampleInBall o)) {T N : ℕ} {C : Finset Party} {t : Task} {I : Finset Attempt} {msg : Bytes}
    (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    ∃ κ, May (Live.answers o) keyGen (· = κ) ∧ E.Right κ ∧ Two.Up.Setup.Exact (setup E T N C) κ.below ∧
      Plays (Live.answers o) (firstRounds (silentWith H) T N κ.table.pk t I msg) ((dealtBy (silentWith H) T N κ 0 0).start _ C)
        fun r => ∃ a, Lucky (silentWith H) (Live.answers o) κ t r.1 r.2 a := by
  obtain ⟨κ, draw, eρ, eA, et, es, eΓ, key, sound⟩ := keys right o
  have hashes (x) : GoodChallenge (sampleInBall (Live.answers o (.H x))) := ho
  have scene (s : Scene E) (hκ : s.κ = κ) (hα : s.α = streams) (formed : s.Formed (silentWith H) T N) :
      s.Accepted ∧ s.Quiet (silentWith H) ∧ s.Fits (silentWith H) := by
    subst hκ
    refine ⟨?_, quiet' H s, fits' H s formed exact ct eA et es⟩
    rw [Scene.Accepted, key, hα, es, eΓ, generate_eq]
    exact accepts_plain ..
  obtain ⟨a, inside⟩ := any
  refine ⟨κ, draw, right κ (inClear_right key es eΓ), sound T N C,
    Sure.mono (plays_first (dealtBy (silentWith H) T N _ 0 0) few many good ⟨a, inside⟩ has) ?_⟩
  rintro ⟨r, w⟩ (⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩)
  · exact (fails (passes _ eρ)).elim
  refine ⟨a, ?_⟩
  obtain ⟨b, u, -, ⟨id, eb⟩, made, picks⟩ := told.made a inside
  obtain ⟨y, pick⟩ : ∃ y, r.picks a = some y := by
    refine Option.isSome_iff_exists.1 ?_
    rw [show r.picks a = _ from picks, Option.isSome_map, offsetOf, Option.isSome_map]
    exact firstGood_some (hashes _)
  obtain ⟨v', value⟩ : ∃ v', r.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
  obtain ⟨formed, p, found, -⟩ := told.scene (v' := v') (α := streams) many good pick fun j m => ⟨made j m, eb⟩
  refine ⟨y, pick, v', value, _, streams, view, fun j m => ⟨eb, _, told.run j m, ?_⟩, scene _ rfl rfl formed⟩
  dsimp only
  rw [made j m, pick]
  rfl
end Refine.Graupel.Witness.Quiet
