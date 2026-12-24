import Glaze.Game.Quantum.At228.Proof.Engine.SignsRun
import Glaze.Game.Quantum.At228.Proof.Honest.Whole
/-! # The honest run on stored coins signs -/
namespace Glaze.Game.At228.OnEngine.Stored
export Glaze.Game.OnEngine.Stored (Refuses fine_hushed hushed)
end Glaze.Game.At228.OnEngine.Stored
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Cpl Table afterDraws direct fine_map first fixed_plainAttempt lawWith_serve' laws low mem_each mem_pi muAt padded step)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (map_eq)
end Glaze.Game.At228.Run.Cpl
noncomputable section
namespace Glaze.Game.At228.OnEngine.Stored
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest At228.Run Prem Game.Path
open Finset hiding image pi
variable {Γ : Setting} {J : Job Γ}

/-- A signature that one plain attempt can give under a table can come from the pool with no parties, whatever the shares are. -/
theorem signed_any (K : 0 < Γ.ρ.K) (B : 0 < J.B) {k d σ} {g : Table Γ} (hg : ∀ y, g y ∈ (laws y).support)
    (h : ∀ m, (True, some (some σ)) ∈ (fixed g (plainAttempt J.S k d m)).support) :
    ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ Works G.three ∧ ∃ x ∈ (each (J.B * Γ.ρ.K) fun _ => Γ.ρ.values).support,
      ∀ coins : Party Γ.ρ → ℕ → Coin, some σ ∈ ((pi fun i : J.S => draws₃ G J d (coins i) i).bind
        fun a => afterDraws J k d G.two 0 x fun i => rooted (a i)).support := by
  replace h := h (muAt g.H k.pk J.M)
  simp only [fixed_plainAttempt, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq, eq_iff_iff, iff_true] at h
  obtain ⟨e, he, ω, hω, E, hE, _, h, fits, rfl⟩ := h
  obtain ⟨G, hG⟩ := exists_wanted hg hω
  have low : G.two.low = g := funext fun | .inl x => (hG (.inl x)).2 | .inr z => (hG (.inr (.inl (.inl z)))).2
  have toss (s i n) : G.two.G (.tossOut s i n) = ω i := (hG (.inr (.inl (.inr (.tossOut s i n))))).2
  have all {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) := PMF.mem_support_uniformOfFintype x
  have coin : ((E.1 : Score), 0, 0, (E.1 : Score) • (0 : Ext), fun j => (0 : Four) j • (0 : Ext)) ∈ Γ.ρ.values.support :=
    (PMF.mem_support_bind_iff ..).2 ⟨E, hE, (PMF.mem_support_bind_iff ..).2 ⟨0, all _, (PMF.mem_support_bind_iff ..).2 ⟨0, all _,
      (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  refine ⟨G, fun y => (hG y).1, fun t q v n => (hG (.inr (.inr (.finish t q v n)))).2, _, mem_each fun _ => coin, fun coins => ?_⟩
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
/-- **The honest network signs on stored coins.** For one table, one deal and one list of values, the network gets a valid signature from
each state in which the coins are stored with shares of these values. -/
theorem signs_stored {Qa Qs Qr rate} {C : Finset (Party Γ.ρ)} (row : Γ.ρ ∈ rows) (spec : Γ.R = .spec) (sound : Γ.Δ.Sound rate) (fits : J.Fits Qa Qs)
    (cap : Γ.ρ.T ≤ Qr) (B : 0 < J.B) (apart : Disjoint J.S C) (last) : ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧
      ∃ y ∈ (fixed G (scheme₃ Γ).setup).support, y.2.2.coins J.id = none ∧ ∃ x ∈ (each (J.B * Γ.ρ.K) fun _ => Γ.ρ.values).support,
        ∀ h, Refuses G (model₃ Γ Qa Qs Qr) h → ∀ i₀ u (z : Ideal Γ), (∀ n, ∑ i ∈ J.S, u n.val i = x n) →
          z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩ →
          ∃ r ∈ (lawWith h (Job.network₃ J last (y.1, fun i => if i ∈ C then some (y.2.1 i) else none))
            ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, z⟩).support, True ∈ (fixed G (returns J.M (fun ok _ => ok) r.1 r.2)).support := by
  obtain ⟨A, even⟩ := exists_even
  obtain ⟨d, hd⟩ := (given (deal Γ.ρ) Γ.Δ.pass).support_nonempty
  obtain ⟨o, fit⟩ := exists_fit_out
  have ok := sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S fits.1 fits.2.2.2.2
  let g : Table Γ := fun | .inl _ => o | .inr z => z.law.support_nonempty.some
  let k : Public := ((0, A), image A d.secret)
  obtain ⟨σ, hσ⟩ := trial_mem row fits.1 (k := k) even fit (fun i hi => (ok i hi).2)
    (fun i hi => possible_of_fail row (signer row even (ok i hi).2 fit).honest.1.2.2.1 (spec ▸
      ((Qty.figured .spec Pingo.Scores.specNearHaar _ row).fail _ _ (ok i hi).1 fit (room row (ok i hi).2 fit)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))) (g := g) fun _ => rfl
  obtain ⟨G, sup, works, x, hx, m⟩ := signed_any (Witness.rows_block _ row).1 B
    (fun | .inl _ => PMF.mem_support_uniformOfFintype (α := Out) _ | .inr z => z.law.support_nonempty.some_mem) hσ
  refine ⟨G, sup, ((k, d.estimate ∅), fun i => ((dealt k d 0 i, fun _ => none), 0, fun _ => none), {}), (PMF.mem_support_bind_iff ..).2
    ⟨(0, A), PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨d, hd, (PMF.mem_support_bind_iff ..).2
      ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, rfl, x, hx, fun h H i₀ u z sum hc => ?_⟩
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((lead_stored (k := k) (d := d) (K := 0) (bad := (· ∈ C)) honestChecks row
    (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) sup fits.1 B.ne' fits.2.2.2.2 hx sum hc last).imp fun _ _ e => e.resolve_left fun f => f.2 works)
  rw [PMF.map_id] at run
  let pub := (k, d.estimate ∅)
  let lead := Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none
  let st (i : Party Γ.ρ) : (scheme₃ Γ).State := ((dealt k d 0 i, fun _ => none), 0, fun _ => none)
  have direct : ∃ w, (some σ, w) ∈ (lawWith (hushed G (· ∈ C) ((scheme₃ Γ).step · 0) J.S) lead (st, z)).support := by
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (run ▸ m (padded G J 0 u))
    refine ⟨r.2.2, ?_⟩
    simp only [lead]
    rw [← marked_opened _ (fun _ => none, False), Functor.map_map, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, Prod.ext e rfl⟩
  obtain ⟨w, hw⟩ := direct
  have valid := (anyReplies Γ J last).2.2 G pub _ _ _ (fun _ _ => rfl) _ hw σ rfl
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

end Glaze.Game.At228.OnEngine.Stored
