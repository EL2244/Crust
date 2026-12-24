import Ml87.Nilas.Proof.UHands
-- A copy of `Nilas.Proof.UHandsLast` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the verdicts agree -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α : Type}

/-- Code on `H` alone reads the points set so far. -/
theorem runAt_hashes (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P))
    (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) (q : Prg α) (t : Signers P) :
    runAt mh γ (q.via fun y => many P I (.hash y)) t = (fixed (fun y => (t.2.table y).getD (γ (.inr y))) q).map (·, t) := by
  induction q with
  | ret a => show PMF.pure (a, t) = (PMF.pure a).map (·, t); rw [PMF.pure_map]
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    refine (runAt_bind mh γ (many P I (.hash y)) _ t).trans ?_
    rw [runAt_many, hh, fixed_map]
    unfold ShortLived.look
    cases h : t.2.table y
    · show (PMF.map _ (PMF.pure (γ (.inr y)))).bind _ = _
      rw [PMF.pure_map, PMF.pure_bind]; refine (ih _).trans ?_
      show _ = PMF.map _ (fixed _ (k ((t.2.table y).getD (γ (.inr y)))))
      rw [h]; rfl
    · show (PMF.map _ (PMF.pure _)).bind _ = _
      rw [PMF.pure_map, PMF.pure_bind]; refine (ih _).trans ?_
      show _ = PMF.map _ (fixed _ (k ((t.2.table y).getD (γ (.inr y)))))
      rw [h]; rfl

/-- What the verdict reads of a run. -/
def seenRun (a : Rho × Mat) (r : Run I.PK P.b) : ℕ × ℕ × Option Vouch × Option (Vec 8 Fq) :=
  (r.p, rank r.L r.i, r.vouch a, r.key)
theorem last_congr (n : ℕ) (o : Output I) {d d' : Desk P I U} (h1 : d.s.1 = d'.s.1)
    (hr : ∀ ℓ, (d.s.2.runs ℓ).map (seenRun d.s.1.1) = (d'.s.2.runs ℓ).map (seenRun d.s.1.1)) (hg : d.grp = d'.grp)
    (hm : d.mus = d'.mus) (hf : d.flag = d'.flag) : last P I n o d = last P I n o d' := by
  have key (ℓ) : (d.s.2.runs ℓ).bind (·.key) = (d'.s.2.runs ℓ).bind (·.key) := by
    have := congrArg (Option.map fun z => z.2.2.2) (hr ℓ)
    simp only [Option.map_map] at this
    cases e : d.s.2.runs ℓ <;> cases e' : d'.s.2.runs ℓ <;> rw [e, e'] at this <;> simp_all [seenRun]
  have vch (ℓ) : (d.s.2.runs ℓ).bind (Run.vouch d.s.1.1) = (d'.s.2.runs ℓ).bind (Run.vouch d.s.1.1) := by
    have := congrArg (Option.map fun z => z.2.2.1) (hr ℓ)
    cases e : d.s.2.runs ℓ <;> cases e' : d'.s.2.runs ℓ <;> rw [e, e'] at this <;> simp_all [seenRun]
  have grp (ℓ) : d.InGroup ℓ ↔ d'.InGroup ℓ := by
    have := hr ℓ
    unfold Desk.InGroup
    rw [hg]
    cases e : d.s.2.runs ℓ <;> cases e' : d'.s.2.runs ℓ <;> rw [e, e'] at this <;> simp_all [seenRun]
  unfold last
  rw [← h1, hg, hm, hf]
  simp only [grp, vch, key]
theorem lastSame : LastSame P I U := by
  intro W n u γ o eL eR R
  have e : last P I n o eR.1 = last P I n o eL.1 := (last_congr n o R.held.symm (fun ℓ => ?_) R.grp.symm R.mus.symm
    (R.fair.2.trans R.fair.1.symm)).trans rfl
  · rw [endAt, endAtL, fixed_map, fixed_map, show fixed γ (belowL P I U W (u + 1) (last P I n o eR.1) eR.2) =
      runAt (manyHostL P U W (u + 1)) γ (last P I n o eR.1) eR.2 from rfl, e]
    refine le_of_eq ?_
    show ((runAt (manyHost P U W (u + 1)) γ (last P I n o eL.1) eL.2).map _) true =
      ((runAt (manyHostL P U W (u + 1)) γ (last P I n o eL.1) eR.2).map _) true
    unfold last
    rw [runAt_bind, runAt_bind, runAt_side, runAt_side, PMF.pure_bind, PMF.pure_bind]
    dsimp only
    rw [runAt_bind, runAt_bind, runAt_hashes _ (manyHost_hash _), runAt_hashes _ (manyHostL_hash _), R.table]
    simp only [PMF.bind_map, runAt_pure, PMF.map_bind, Function.comp_def, PMF.pure_map]
  · obtain ⟨D, -⟩ := R.signer
    by_cases hℓ : ℓ = u
    · subst hℓ
      have w := R.runU
      cases eL' : eL.1.s.2.runs ℓ <;> cases eR' : eR.1.s.2.runs ℓ <;> rw [eL', eR'] at w <;> simp at w
      rename_i q q'
      have a1 : q'.p = q.p := (congrArg Run.p w :)
      have a2 : q'.i = q.i := (congrArg Run.i w :)
      have a3 : q'.vouch eR.1.s.1.1 = q.vouch eR.1.s.1.1 := (congrArg (Run.vouch eR.1.s.1.1) w :)
      simp only [Option.map_some, seenRun, a1, a2, a3, show q'.key = q.key from (congrArg Run.key w :),
        show q'.L = q.L from (congrArg Run.L w :)]
    · rw [R.runs ℓ hℓ]
end Nilas.U.Hands
