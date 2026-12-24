import Ml87.Glaze.Centred.Game.Proof.Engine.SignsRun
import Ml87.Glaze.Centred.Game.Proof.Honest.Whole
-- A copy of `Glaze.Centred.Game.Proof.Engine.SignsGlaze` at the constants of ML-DSA-87.
/-! # The honest run on stored coins signs -/
noncomputable section
namespace Glaze.Game.OnEngine.Stored
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Game.Run Prem Game.Path
open Finset hiding image pi
variable {Γ : Setting} {J : Job Γ}

/-- A signature that one plain attempt can give under a table can come from the pool with no parties, whatever the shares are. -/
theorem signed_any (K : 0 < J.B.K) (B : 0 < J.B.blocks) {k d σ} {g : Table Γ} (hg : ∀ y, g y ∈ (laws y).support)
    (h : ∀ m, (True, some (some σ)) ∈ (fixed g (plainAttempt J.S J.B k d m)).support) :
    ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ Works G.three ∧ G.two.low = g ∧ ∃ x ∈ (each J.B.size fun _ => (Γ.row J.B.row).values).support,
      ∀ coins : Party Γ.ρ → ℕ → Coin, some σ ∈ ((pi fun i : J.S => draws₃ G J d (coins i) i).bind
        fun a => afterDraws J k d G.two 0 x fun i => rooted (a i)).support := by
  replace h := h (muAt g.H k.pk J.M)
  simp only [fixed_plainAttempt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq, eq_iff_iff, iff_true] at h
  obtain ⟨e, he, ω, hω, E, hE, _, h, fits, rfl⟩ := h
  obtain ⟨G, hG⟩ := exists_wanted hg hω
  have low : G.two.low = g := funext fun | .inl x => (hG (.inl x)).2 | .inr z => (hG (.inr (.inl (.inl z)))).2
  have toss (s i n) : G.two.G (.tossOut s i n) = ω i := (hG (.inr (.inl (.inr (.tossOut s i n))))).2
  have all {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) := PMF.mem_support_uniformOfFintype x
  have coin : ((E.1 : Score), 0, 0, (E.1 : Score) • (0 : Ext), fun j => (0 : Four) j • (0 : Ext)) ∈ (Γ.row J.B.row).values.support :=
    (PMF.mem_support_bind_iff ..).2 ⟨E, hE, (PMF.mem_support_bind_iff ..).2 ⟨0, all _, (PMF.mem_support_bind_iff ..).2 ⟨0, all _,
      (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  refine ⟨G, fun y => (hG y).1, fun t q v n => (hG (.inr (.inr (.finish t q v n)))).2, low, _, mem_each fun _ => coin, fun coins => ?_⟩
  have draw (i : J.S) : ∃ y ∈ (draws₃ G J d (coins i) i).support, y.1 = fun _ => e i :=
    let ⟨m, hm⟩ := PMF.support_nonempty _
    ⟨(_, m, 0, 0), (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => mem_pi.1 he i, (PMF.mem_support_bind_iff ..).2 ⟨m, hm,
      (PMF.mem_support_bind_iff ..).2 ⟨0, all _, (PMF.mem_support_map_iff ..).2 ⟨0, all _, rfl⟩⟩⟩⟩, rfl⟩
  choose y hy first using draw
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, mem_pi.2 hy, ?_⟩
  simp only [afterDraws, rooted, first, fits, implies_true, if_true, Run.tail, low, toss, ← Int.cast_add]
  refine (PMF.mem_support_map_iff ..).2 ⟨_, mem_each fun _ => mem_each fun _ => h, ?_⟩
  obtain ⟨B, eB⟩ := Nat.exists_eq_succ_of_ne_zero B.ne'
  obtain ⟨K, eK⟩ := Nat.exists_eq_succ_of_ne_zero K.ne'
  simp only [List.ofFn_const, eB, eK, List.replicate_succ, List.findSome?_cons, id, Option.join_some]
/-- For one table with a constant hash and one list of values, the direct run on stored shares of these values can give a valid signature. -/
theorem hushed_signs (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (size : #J.S = (Γ.row J.B.row).T') (ls : Γ.Δ.listed J.S J.B.row)
    (B : 0 < J.B.blocks) {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ} (ok : ∀ i ∈ J.S, let x := Γ.Δ.rest d J.S i
      Short (Γ.Δ.shape J.B.row x) ∧ ((Γ.row J.B.row).checked x (Γ.Δ.shape J.B.row x)).Passes 60 54.9 0.0159925) (bad last) :
    ∃ o, Fit (sampleInBall o) ∧ ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ G.two.low = flatTable Γ o ∧
      ∃ σ, ∃ x ∈ (each J.B.size fun _ => (Γ.row J.B.row).values).support, ∀ i₀ u (z : Ideal Γ), (∀ n, ∑ i ∈ J.S, u n.val i = x n) →
        z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩ → fixed G ((scheme₃ Γ).verify (k, d.estimate ∅) k.pk J.M σ) = pure True ∧
        ∃ w, (some σ, w) ∈ (lawWith (hushed G bad ((scheme₃ Γ).step · 0) J.S)
          (Prod.fst <$> (J.lead₂ (step := step₂) (k, d.estimate ∅) last).run.serve opened fun _ => none)
          (fun i => ((dealt k d 0 i, fun _ => none), 0, fun _ => none), z)).support := by
  obtain ⟨o, fit⟩ := exists_fit_out
  obtain ⟨σ, hσ⟩ := trial_mem (sized _) size (k := k) even fit (fun i hi => (ok i hi).2)
    (fun i hi => possible_of_fail (sized _) (signer (sized _) even (ok i hi).2 fit).honest.1.2.2.1 (spec ▸
      ((Qty.figured .spec Pingo.Scores.specNearHaar _ (sized _)).fail _ _ (ok i hi).1 fit (room (sized _) (ok i hi).2 fit)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))) (g := flatTable Γ o) fun _ => rfl
  obtain ⟨G, sup, works, low, x, hx, m⟩ := signed_any (Witness.rows_block _ (sized _)).1 B (by
    rintro (_ | _ | _ | _ | _) <;> exact PMF.mem_support_uniformOfFintype _) hσ
  refine ⟨o, fit, G, sup, low, σ, x, hx, fun i₀ u z sum hc => ?_⟩
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((lead_stored (k := k) (d := d) (K := 0) (bad := bad) honestChecks row sized
    (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) sup size B.ne' ls hx sum hc last).imp fun _ _ e => e.resolve_left fun f => f.2 works)
  rw [PMF.map_id] at run
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (run ▸ m (padded G J 0 u))
  refine (and_iff_right_of_imp fun ⟨w, hw⟩ => (anyReplies Γ J last).2.2 G _ _ _ _ (fun _ _ => rfl) _ hw σ rfl).2 ⟨r.2.2, ?_⟩
  rw [← marked_opened _ (fun _ => none, False), Functor.map_map, lawWith_map, lawWith_serve', PMF.map_comp]
  exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, Prod.ext e rfl⟩
/-- **The honest network signs on stored coins.** For one table, one deal and one list of values, the network gets a valid signature from
each state in which the coins are stored with shares of these values. -/
theorem signs_stored {Qa Qs Qr rate} {C : Finset (Party Γ.ρ)} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (sound : Γ.Δ.Sound rate)
    (fits : J.Fits Qa Qs) (cap : #J.S ≤ Qr) (B : 0 < J.B.blocks) (apart : Disjoint J.S C) (last) : ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧
      ∃ y ∈ (fixed G (scheme₃ Γ).setup).support, y.2.2.coins J.id = none ∧ ∃ x ∈ (each J.B.size fun _ => (Γ.row J.B.row).values).support,
        ∀ h, Refuses G (model₃ Γ Qa Qs Qr) h → ∀ i₀ u (z : Ideal Γ), (∀ n, ∑ i ∈ J.S, u n.val i = x n) →
          z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩ →
          ∃ r ∈ (lawWith h (J.network₃ last (y.1, fun i => if i ∈ C then some (y.2.1 i) else none))
            ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, z⟩).support, True ∈ (fixed G (returns J.M (fun ok _ => ok) r.1 r.2)).support := by
  obtain ⟨A, even⟩ := exists_even
  obtain ⟨d, hd⟩ := (given (deal Γ.ρ) Γ.Δ.pass).support_nonempty
  let k : Public := ((0, A), image A d.secret)
  obtain ⟨-, -, G, sup, -, σ, x, hx, go⟩ := hushed_signs (k := k) row sized spec fits.1 fits.2.2.2.2 B even
    (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S _ fits.1 fits.2.2.2.2) (· ∈ C) last
  refine ⟨G, sup, ((k, d.estimate ∅), fun i => ((dealt k d 0 i, fun _ => none), 0, fun _ => none), {}), (PMF.mem_support_bind_iff ..).2
    ⟨(0, A), PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨d, hd, (PMF.mem_support_bind_iff ..).2
      ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, rfl, x, hx, fun h H i₀ u z sum hc => ?_⟩
  obtain ⟨valid, w, hw⟩ := go i₀ u z sum hc
  let pub := (k, d.estimate ∅)
  let lead := Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none
  let st (i : Party Γ.ρ) : (scheme₃ Γ).State := ((dealt k d 0 i, fun _ => none), 0, fun _ => none)
  have tie := Cpl.map_eq (f := fun r => (r.1, r.2.2.log.pub)) (f' := fun r => (r.1, pub)) ((fine_hushed H (bad := (· ∈ C)) (pub := pub)
    (code := ((scheme₃ Γ).step · 0)) (fun _ => (ite_self _).symm) (fun i hi => disjoint_left.1 apart hi) lead
    ((fine_map _).2 (fine_lead₃ fits cap pub last).1) (u := (fun i => if i ∈ C then some (st i) else none, ⟨⟨pub, C.toList.map .corrupt⟩, st, z⟩))
    (w := (st, z)) ⟨fun i => by dsimp only; split_ifs <;> rfl, rfl, fun i => by simp, funext fun i => by simp [Log.Corrupt], rfl⟩
    fun i r x o n m => by simp at m).imp fun _ _ e => Prod.ext e.1 e.2)
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (tie ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hw, rfl⟩)
  refine ⟨(r.1, r.2.2), ?_, ?_⟩
  · rw [Job.network₃, carrying, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · obtain ⟨e, e'⟩ := Prod.ext_iff.1 e
    simp only [returns, show r.1 = some σ from e, show r.2.2.log.pub = pub from e', Option.elim_some]
    rw [fixed_map, valid]
    exact (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩

end Glaze.Game.OnEngine.Stored
