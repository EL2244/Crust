import Glaze.Game.Quantum.At228.Proof.Engine.AllPath
/-! # The honest run on stored coins, under the key of each deal that passes, at 228 bits -/
noncomputable section
namespace Glaze.Game.At228.OnEngine.Stored
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest At228.Run Prem Game.Path
open Finset hiding image pi
variable {Γ : Setting} {J : Job Γ}

/-- `signs_stored` at a given matrix and deal, with the key in the event. -/
theorem signs_each {Qa Qs Qr rate} {C : Finset (Party Γ.ρ)} (row : Γ.ρ ∈ rows) (spec : Γ.R = .spec) (sound : Γ.Δ.Sound rate) (fits : J.Fits Qa Qs)
    (cap : Γ.ρ.T ≤ Qr) (B : 0 < J.B) (apart : Disjoint J.S C) (last) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2)
    {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) : let k : Public := (a, image a.2 d.secret)
    let st (i : Party Γ.ρ) : (scheme₃ Γ).State := ((dealt k d 0 i, fun _ => none), 0, fun _ => none)
    ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ ∃ x ∈ (each (J.B * Γ.ρ.K) fun _ => Γ.ρ.values).support,
      ∀ h, Refuses G (model₃ Γ Qa Qs Qr) h → ∀ i₀ u (z : Ideal Γ), (∀ n, ∑ i ∈ J.S, u n.val i = x n) → z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩ →
        ∃ r ∈ (lawWith h (Job.network₃ J last ((k, d.estimate ∅), fun i => if i ∈ C then some (st i) else none))
          ⟨⟨(k, d.estimate ∅), C.toList.map .corrupt⟩, st, z⟩).support, True ∈ (fixed G (returns J.M (fun ok k' => ok ∧ k' = k) r.1 r.2)).support := by
  intro k st
  obtain ⟨o, fit⟩ := exists_fit_out
  have ok := sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S fits.1 fits.2.2.2.2
  let g : Table Γ := fun | .inl _ => o | .inr z => z.law.support_nonempty.some
  obtain ⟨σ, hσ⟩ := trial_mem row fits.1 (k := k) even fit (fun i hi => (ok i hi).2)
    (fun i hi => possible_of_fail row (signer row even (ok i hi).2 fit).honest.1.2.2.1 (spec ▸
      ((Qty.figured .spec Pingo.Scores.specNearHaar _ row).fail _ _ (ok i hi).1 fit (Prem.room row (ok i hi).2 fit)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))) (g := g) fun _ => rfl
  obtain ⟨G, sup, works, x, hx, m⟩ := signed_any (Witness.rows_block _ row).1 B
    (fun | .inl _ => PMF.mem_support_uniformOfFintype (α := Out) _ | .inr z => z.law.support_nonempty.some_mem) hσ
  refine ⟨G, sup, x, hx, fun h H i₀ u z sum hc => ?_⟩
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((lead_stored (k := k) (d := d) (K := 0) (bad := (· ∈ C)) honestChecks row
    (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) sup fits.1 B.ne' fits.2.2.2.2 hx sum hc last).imp fun _ _ e => e.resolve_left fun f => f.2 works)
  rw [PMF.map_id] at run
  let pub := (k, d.estimate ∅)
  let lead := Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none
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
    exact (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_pure_iff ..).2 rfl, eq_true ⟨trivial, rfl⟩⟩
end Glaze.Game.At228.OnEngine.Stored

namespace Glaze.Game.At228.OnEngine.AllPath
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open OnEngine.Witness (task blank leads mem_map mem_then)
variable {Γ : Setting} {d : ℕ}
/-- `later` at a given matrix and deal, with the key in the event. -/
theorem later_each {R n Qr} {J : Job Γ} (row : Γ.ρ ∈ rows) (spec : Γ.R = .spec) (sound : Γ.Δ.Sound n.R) (fits : J.Fits n.Qa n.Qs) (cap : Γ.ρ.T ≤ Qr)
    (B : 0 < J.B) (last) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2) {D} (hD : D ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) :
    let K := rest ∅ R (All.model (.exact Γ.ρ Γ.R) true (d + 1) n Qr)
    ∃ g : (z : K.Z) → K.V z, (∀ z, g z ∈ (K.ν z).support) ∧ ∃ y ∈ (fixed g K.init).support,
      ∃ x ∈ (each (J.B * Γ.ρ.K) fun _ => Γ.ρ.values).support, ∀ u, (∀ k, ∑ i ∈ J.S, u k.val i = x k) →
        ∃ r ∈ (fixed g (((Job.network₃ J last (y.1.1, fun _ => none)).via lift).serve K.answer (store J.id (task (C := ∅) (R := R) J.S J.B) u y.2))).support,
          True ∈ (fixed g (returns J.M (fun ok k => ok ∧ k = (a, image a.2 D.secret)) r.1 r.2)).support := by
  intro K
  obtain ⟨G, sup, x, hx, go⟩ := Stored.signs_each row spec sound fits cap B (disjoint_empty_right _) last even hD
  have pass := given_passes (fun z => by simpa [z] using sound.rate) hD
  obtain ⟨i₀, hi⟩ := leads (C := ∅) (R := R) (S := J.S) (rows_share _ row).1 fits.1 J.B
  refine ⟨both G (planted a D 0), ?_, _, mem_map (fixed_right G _ _ ▸ mem_map (planted_setup a pass 0)), x, hx, fun u sums => ?_⟩
  · rintro ((z | (z | z) | z) | z)
    exacts [sup (.inl z), sup (.inr (.inl (.inl z))), sup (.inr (.inl (.inr z))), sup (.inr (.inr z)), planted_mem a (support_given_subset hD) 0 z]
  let z : Ideal Γ := { ({} : Ideal Γ) with coins := update ({} : Ideal Γ).coins J.id (some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) }
  obtain ⟨r, hr, win⟩ := go (fun x c => fixed G ((rest (P := glaze Γ) ∅ R (model₃ Γ n.Qa n.Qs Qr)).answer x c))
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ i₀ u z sums (by simp only [z, update_self])
  simp only [store, hi]
  simp only [notMem_empty, if_false, toList_empty, List.map_nil] at hr ⊢
  obtain ⟨r', hr', rfl⟩ := run_back (d := d + 1) G (planted a D 0) ∅ R n Qr _
    ⟨⟨_, []⟩, fun i => ((((dealt (a, image a.2 D.secret) D 0 i, fun _ => none), 0, fun _ => none), {}), fun _ => none), z⟩ hr
  exact ⟨r', hr', returns_back G _ _ _ _ _ ▸ win⟩
end Glaze.Game.At228.OnEngine.AllPath
