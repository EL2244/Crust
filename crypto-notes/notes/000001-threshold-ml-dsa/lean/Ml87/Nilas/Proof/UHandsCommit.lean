import Ml87.Nilas.Proof.UHandsOffer
-- A copy of `Nilas.Proof.UHandsCommit` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: a commitment of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z}

/-- **Same after a move of run `u`.** The left state changes run `u`'s record alone (and the log), the right one holds the same
with its own record of run `u`, the box is one, and signer `u` alone may change. -/
theorem same_putU {n u : ℕ} {dL dR : Desk P I U} {tL tR : Signers P} (R : Same n u γ dL dR tL tR) {rL : Run I.PK P.b}
    (hL : dL.s.2.runs u = some rL) (dL' dR' : Desk P I U) (tR' : Signers P) {rL' rR' : Run I.PK P.b}
    (s1 : dL'.s.1 = dL.s.1) (s2 : dL'.s.2.keys = dL.s.2.keys ∧ dL'.s.2.corrupt = dL.s.2.corrupt ∧ dL'.s.2.next = dL.s.2.next)
    (sr : dL'.s.2.runs = update dL.s.2.runs u (some rL'))
    (sR : dR'.s = (dL'.s.1, { dL'.s.2 with runs := update dL'.s.2.runs u (some rR') })) (w : wipe rR' = wipe rL')
    (kp : rL'.p = rL.p ∧ rL'.L = rL.L ∧ rL'.i = rL.i ∧ rL'.h = rL.h)
    (box : dR'.b = dL'.b) (grp : dL'.grp = dL.grp ∧ dR'.grp = dR.grp)
    (keys : ∀ ℓ, ℓ ≠ u → dL'.keys ℓ = dL.keys ℓ ∧ dR'.keys ℓ = dR.keys ℓ)
    (slots : ∀ ℓ, ℓ ≠ u → dL'.slots ℓ = dR'.slots ℓ) (mus : dL'.mus = dR'.mus) (fair : dL'.flag = .fair ∧ dR'.flag = .fair)
    (tR1 : tR'.1 = tR.1) (tR2 : tR'.2.table = tR.2.table ∧ tR'.2.next = tR.2.next ∧ tR'.2.shifts = tR.2.shifts)
    (tR3 : ∀ ℓ, ℓ ≠ u → tR'.2.slots ℓ = tR.2.slots ℓ)
    (made : Made dL') (twins : ¬ Twins dL'.s.2)
    (used : ∀ h ∈ dL'.b.used, ∃ r, dL'.s.2.runs h.1.val = some r ∧ h.2.val ≤ r.made) (good : rL'.Good P)
    (written : ∀ x n dg pd, dL'.b.cells (x, n) = some (dg, pd) → ⟨x, dg, pd⟩ ∈ dL'.b.known)
    (live : ∃ st D, tR'.2.slots u = some (.real st) ∧
      LiveU (tableOf γ tL.2.table) u dL'.s.1.1 rL' dL'.b (dR'.keys u) (dR'.slots u) (dR'.mus u) st D) :
    Same n u γ dL' dR' tL tR' := by
  have sR1 : dR'.s.1 = dL'.s.1 := by rw [sR]
  have runsR (ℓ) (ne : ℓ ≠ u) : dR'.s.2.runs ℓ = dL'.s.2.runs ℓ := by simp only [sR, update_of_ne ne]
  have runsU : dR'.s.2.runs u = some rR' := by simp only [sR, update_self]
  have sL (ℓ) (ne : ℓ ≠ u) : dL'.s.2.runs ℓ = dL.s.2.runs ℓ := by rw [sr]; exact update_of_ne ne ..
  have grpS : ∃ g, dL.grp = some g := by
    cases e : dL.grp with
    | none => rw [R.early e] at hL; cases hL
    | some g => exact ⟨g, rfl⟩
  obtain ⟨g0, hg0⟩ := grpS
  obtain ⟨gm, r0, hr0, eg⟩ := R.group g0 hg0
  rw [hL] at hr0; cases hr0
  have inG (d : Desk P I U) (ℓ) (hd : d.grp = dL.grp) (e : d.s.2.runs ℓ = dL'.s.2.runs ℓ) (e' : ∀ ℓ, ℓ ≠ u → dL'.s.2.runs ℓ = dL.s.2.runs ℓ) :
      d.InGroup ℓ ↔ dL.InGroup ℓ := by
    unfold Desk.InGroup
    rw [hd, e]
    by_cases hℓ : ℓ = u
    · subst hℓ; rw [sr, update_self, hL]
      constructor
      · rintro ⟨r, e1, e2⟩; cases e1; exact ⟨rL, rfl, by rw [e2, kp.1, kp.2.1, kp.2.2.1]⟩
      · rintro ⟨r, e1, e2⟩; cases e1; exact ⟨rL', rfl, by rw [e2, kp.1, kp.2.1, kp.2.2.1]⟩
    · rw [e' ℓ hℓ]
  refine Same.mk (by rw [sR1, s1, R.held]) ⟨by rw [s1]; exact R.matrix.1, by rw [tR1, s1]; exact R.matrix.2⟩ ?_ (fun ℓ ne => (runsR ℓ ne).symm)
    (by rw [runsU, sr, update_self]; exact congrArg some w) box.symm (by rw [grp.1, grp.2, R.grp])
    (fun ℓ ne => by rw [(keys ℓ ne).1, (keys ℓ ne).2, R.keys ℓ ne]) slots mus fair (R.table.trans tR2.1.symm)
    ⟨R.many.1.trans ?_, R.many.2.1.trans ?_, fun ℓ k => (R.many.2.2 ℓ k).trans (tR3 ℓ (by omega)).symm⟩ ?_ ?_ made ?_ twins
    ?_ ?_ ?_ ?_ ?_ used ?_ written
  · simp [sR]
  · rw [tR2.2.1]
  · rw [tR2.2.2]
  · intro e; rw [grp.1, hg0] at e; cases e
  · intro g e
    rw [grp.1, hg0] at e; cases e
    exact ⟨gm, rL', by rw [sr, update_self], by rw [eg, kp.1, kp.2.1, kp.2.2.1]⟩
  · intro ℓ r e
    by_cases hℓ : ℓ = u
    · subst hℓ; rw [sr, update_self] at e; cases e; rw [kp.2.1, kp.2.2.1, kp.1, s2.1]; exact R.keyed _ rL hL
    · rw [sL ℓ hℓ] at e; rw [s2.1]; exact R.keyed ℓ r e
  · obtain ⟨st, D, hst, lv⟩ := live
    refine ⟨st, hst, fun (e : dL'.s.2.runs u = none) => ?_, fun r (e : dL'.s.2.runs u = some r) => ?_⟩
    · rw [sr, update_self] at e; cases e
    · rw [sr, update_self] at e; cases e; exact ⟨D, lv⟩
  · intro ℓ hℓ
    obtain ⟨a1, a2, a3⟩ := R.targets ℓ hℓ
    have ne : ℓ ≠ u := by omega
    refine ⟨fun st e => a1 st (by rw [← tR3 ℓ ne]; exact e), fun p t ss e => ?_, fun r key g e k => ?_⟩
    · rw [(keys ℓ ne).2]; exact a2 p t ss (by rw [← tR3 ℓ ne]; exact e)
    · rw [(keys ℓ ne).2]
      have eq : dR'.s.2.runs ℓ = dR.s.2.runs ℓ := by rw [runsR ℓ ne, sL ℓ ne, R.runs ℓ ne]
      obtain ⟨r', h1, h2⟩ := g
      exact a3 r key ⟨r', by rw [← eq]; exact h1, by rw [← grp.2]; exact h2⟩ (by rw [← eq]; exact e) k
  · intro r e; rw [sr, update_self] at e; cases e
    obtain ⟨a, b⟩ := R.alive rL hL
    exact ⟨by rw [s2.2.2]; exact a, by rw [s2.2.1, kp.1]; exact b⟩
  · intro ℓ l
    rw [sr, update_of_ne (by have := (R.alive rL hL).1; rw [s2.2.2] at l; omega)]
    exact R.fresh ℓ (by rw [s2.2.2] at l; exact l)
  · rw [s2.1]; exact R.count
  · intro ℓ r e
    by_cases hℓ : ℓ = u
    · subst hℓ; rw [sr, update_self] at e; cases e; rw [s2.2.2]; exact ⟨(R.alive rL hL).1, good⟩
    · rw [sL ℓ hℓ] at e; rw [s2.2.2]; exact R.good ℓ r e
/-- The nonce that run `r` commits to, with the commitment's digest. -/
def committed (r : Run I.PK P.b) (cm : Dig) : Run I.PK P.b :=
  { r with nonces := update r.nonces r.made (some ⟨0, 0, cm, none⟩), made := r.made + 1 }
/-- A commitment of run `u` on the box with run `u`'s handles deferred. -/
theorem commit_ok (g : Table P I) (u : ℕ) (s : Held P I) (b : Box P U) {r : Run I.PK P.b} (hr : s.2.runs u = some r)
    (hp : r.p ∉ s.2.corrupt) {o : Opened} (ho : r.opened = some o) (lt : r.made < P.cap) {h0 : Handle P U}
    (eh : handle P U u (r.made + 1) = some h0) (free : h0 ∉ b.used) :
    left g u (boxHost P I U (.commit u) s) b = (unif (Dig × Pad P.b)).map fun v => ((.ok v, s.put u (committed r v.1)),
      ⟨h0 :: b.used, update b.made h0 (some ⟨.nonce o.kid r.i, v.1, v.2, P.nonce, fun y => enc P.b (image s.1.1.2 y)⟩),
        b.known, b.noted, b.cells, b.lost ∨ (Label.nonce o.kid r.i, v.1) ∈ b.noted⟩) := by
  simp only [boxHost]
  rw [hr]
  dsimp only
  rw [if_neg hp, ho]
  dsimp only
  rw [if_pos lt, left_bind, left_commit_mine g u eh free, PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun v => ?_)
  show left g u (pure _) _ = PMF.pure _
  rw [left_pure]
  simp only [committed, ho]
/-- Why the game refuses a commitment. -/
def commitErr (s : Held P I) (r : Run I.PK P.b) : Abort :=
  if r.p ∈ s.2.corrupt then .state else if r.opened.isSome ∧ P.cap ≤ r.made then .budget else .state
/-- A commitment of run `u` that the game refuses. -/
theorem commit_fail (g : Table P I) (u : ℕ) (s : Held P I) (b : Box P U) {r : Run I.PK P.b} (hr : s.2.runs u = some r)
    (c : ¬ (r.p ∉ s.2.corrupt ∧ r.opened.isSome ∧ r.made < P.cap ∧ (handle P U u (r.made + 1)).isSome)) :
    left g u (boxHost P I U (.commit u) s) b = .pure ((.error (commitErr s r), s), b) := by
  simp only [boxHost]
  rw [hr]
  dsimp only
  by_cases hp : r.p ∈ s.2.corrupt
  · rw [if_pos hp, commitErr, if_pos hp]; rfl
  rw [if_neg hp]
  cases ho : r.opened with
  | none => rw [commitErr, if_neg hp, ho]; rfl
  | some o =>
    dsimp only
    by_cases lt : r.made < P.cap
    · rw [if_pos lt]
      cases eh : handle P U u (r.made + 1) with
      | none =>
        rw [left_bind, commitAt, eh]
        dsimp only
        rw [left_pure, PMF.pure_bind, left_pure, commitErr, if_neg hp, if_neg (fun k => by omega)]
      | some h0 => exact (c ⟨hp, by rw [ho]; rfl, lt, by rw [eh]; rfl⟩).elim
    · rw [if_neg lt, commitErr, if_neg hp, ho, if_pos ⟨rfl, by omega⟩]; rfl
end Nilas.U.Hands
