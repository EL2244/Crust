import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
/-! Inside the extractor, the servers that decrypt are the servers of game R1. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Bridge Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (at' : ℕ → Option (Fin u)) (sec : Fin u → Bytes) (sk : Fin u → (C.suite N).ServerKey)

/-- The servers after verification. -/
noncomputable def decSrv : ∀ q : PQ (C.suite N) u, Unit →
    Comp (Q₂ C N) (R₂ C N) (PR (C.suite N) u q × Unit)
  | .eval i t ct _, s => (fun r => (some r, s)) <$>
      onHQ ((C.suite N).respond (sk i).kid t ct (Params.decrypt (sk i).coins.S ct))
  | .value i t x, s => (·, s) <$> onHQ ((C.suite N).direct (sk i) t x)
  | .corrupt _, s => pure ((), s)

/-- A verdict read as a witness that nobody uses. -/
noncomputable def accB (b : Bool) : Option (C.suite N).P.ClWit := if b then some ⟨0, 0⟩ else none

theorem ctxOf_eq (hk : Injective fun j => (sk j).kid) (j) (t h ct) :
    ctxOf (fun j => (sk j).pub) ⟨(sk j).kid, t, h, ct⟩ = (sk j).full := by
  have : (List.finRange u).find? (fun i => decide ((sk i).pub.kid = (sk j).kid)) = some j := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [ServerKey.pub], j, by simp, by simp, fun i hi => ?_⟩
    simp only [List.getElem_finRange, ServerKey.pub, Bool.not_eq_true', decide_eq_false_iff_not]
    intro e
    have := congrArg Fin.val (hk e)
    simp at this; omega
  simp only [ctxOf, this]; rfl

variable (H : ∀ q, R₂ C N q)

noncomputable def g₀ : ∀ y : Q₂ C N ⊕ PQ (C.suite N) u, Unit →
    PMF (SumR (R₂ C N) (PR (C.suite N) u) y × Unit) :=
  fun y s => (ProofSys.serve₂ (decSrv sk) y s).eval H
noncomputable def g₁ : ∀ y : Q₂ C N ⊕ PQ (C.suite N) u, Unit →
    PMF (SumR (R₂ C N) (PR (C.suite N) u) y × Unit) :=
  fun y s => ((realSrv sk y).eval H).map (·, s)

theorem g₀_hash (q s) : g₀ sk H (.inl q) s = PMF.pure (H q, s) := by
  simp [g₀, ProofSys.serve₂, PMF.pure_map]
theorem g₁_hash (q s) : g₁ sk H (.inl q) s = PMF.pure (H q, s) := by
  simp [g₁, realSrv, PMF.pure_map]
theorem g_value (i t x s) : g₀ sk H (.inr (.value i t x)) s = g₁ sk H (.inr (.value i t x)) s := by
  simp [g₀, g₁, ProofSys.serve₂, decSrv, realSrv]
theorem g_corrupt (i s) : g₀ sk H (.inr (.corrupt i)) s = g₁ sk H (.inr (.corrupt i)) s := by
  simp [g₀, g₁, ProofSys.serve₂, decSrv, realSrv, PMF.pure_map]
theorem g_eval {i t ct w h} (w₀ s)
    (hh : (C.suite N).H.toH (H (.inl (.ht (sk i).kid t))) = some h)
    (hw : w.Short (sk i).full h ct) :
    g₀ sk H (.inr (.eval i t ct w₀)) s = g₁ sk H (.inr (.eval i t ct w)) s := by
  simp only [g₀, g₁, ProofSys.serve₂, decSrv, realSrv, onHQ, Suite.hash, subst_bind, subst_ask, eval_bind,
    eval_ask, PMF.pure_bind, eval_map]
  erw [hh]
  simp [hw, PMF.map_comp, Function.comp_def]

variable {X : QExtractor C N u} {dl cm : ℕ → ℕ → ℝ≥0∞} (hX : X.Sound (C.suite N).RelCl dl cm)
  {M : Reg (QV C N)}

variable (X) in
noncomputable def gX (g : ∀ y : Q₂ C N ⊕ PQ (C.suite N) u, Unit →
    PMF (SumR (R₂ C N) (PR (C.suite N) u) y × Unit)) :=
  compose (X.step (ctxOf fun j => (sk j).pub) (M := M)) (fixAt H g)

theorem gX_silent (x) (hx : ∀ t, ∃ n ≤ 1,
      (X.step (ctxOf fun j => (sk j).pub) (M := M) x t).Cost (weight 1 fun _ => 2) n) (s) :
    gX sk H X (g₀ sk H) x s = gX sk H X (g₁ sk H) x s := by
  obtain ⟨t, ψ, ⟨⟩⟩ := s
  obtain ⟨n, hn, h⟩ := hx t
  simp only [gX, compose]
  rw [run_fixAt_silent H _ (g₁ sk H) h hn ψ () (), PMF.map_comp]
  rfl

include hX

theorem gX_hash {g} (hg : ∀ q s, g (.inl q) s = PMF.pure (H q, s)) (q s) :
    gX sk H X (M := M) g (.inr (.inl (.inr q))) s = PMF.pure (H q, s) := by
  simp [gX, compose, hX.hash, fixAt, hg, PMF.pure_map]

theorem gX_pass (g y s) : gX sk H X (M := M) g (.inr (.inr (.inr y))) s =
    (g (.inr y) s.2.2).map fun o => (o.1, s.1, s.2.1, o.2) := by
  simp [gX, compose, hX.pass, fixAt, PMF.map_comp, Function.comp_def]

theorem gX_wit (g v s) : ∀ o ∈ (gX sk H X (M := M) g (.inr (.inr (.inl v))) s).support,
    ∀ w, o.1 = some w → (C.suite N).RelCl v.1 (ctxOf (fun j => (sk j).pub) v.1) w := by
  intro o ho
  rw [gX, compose, PMF.support_map] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  exact Ends.support (hX.wit _ M v s.1) (fixAt H g) s.2 o ho

theorem run_trans (hk : Injective fun j => (sk j).kid) (x) (s) :
    ((trans T at' (fun j => (sk j).pub) sec accB x).subst (C.suite N).cl.verdict).run
      (gX sk H X (M := M) (g₀ sk H)) s =
    (trans (β := Option (C.suite N).P.ClWit) T at' (fun j => (sk j).pub) sec id x).run (gX sk H X (g₁ sk H)) s := by
  rcases x with (o | q | q) | q
  · have := gX_silent sk H (X := X) (M := M) (.inl o)
      (fun t => ⟨_, by cases o <;> simp [weight], hX.op _ _ o t _⟩) s
    simpa [trans, ProofSys.verdict] using this
  · have := gX_silent sk H (X := X) (M := M) (.inr (.inl (.inl q)))
      (fun t => ⟨0, by simp, hX.own _ _ q t _⟩) s
    simpa [trans, ProofSys.verdict] using this
  · simp [trans, ProofSys.verdict, gX_hash sk H hX (g₀_hash sk H), gX_hash sk H hX (g₁_hash sk H)]
  cases q with
  | corrupt i =>
    cases e : at' i <;>
      simp [trans, transC, e, liftR, callP, ProofSys.verdict, gX_pass sk H hX, g_corrupt]
  | value i t x =>
    cases e : at' i
    · simp [trans, transC, e, liftR]
    simp only [trans, transC, e, Option.elim]
    split <;> simp [liftR, callP, ProofSys.verdict, gX_pass sk H hX, g_value]
  | eval i t r =>
    rcases e : at' i with _ | j
    · simp [trans, transC, e, liftR]
    simp only [trans, transC, e, Option.elim]
    split
    swap; · simp [liftR]
    rename_i t r _ _
    simp only [liftR, callT, subst_bind, subst_ask, ProofSys.verdict, run_bind, run_ask,
      gX_hash sk H hX (g₀_hash sk H), gX_hash sk H hX (g₁_hash sk H), PMF.pure_bind]
    cases hh : (C.suite N).H.toH (H (.inl (.ht (sk j).pub.kid t))) with
    | none => simp
    | some h =>
      simp only [callV, subst_bind, subst_ask, ProofSys.verdict, run_bind, run_ask, run_map,
        PMF.bind_map]
      rw [gX_silent sk H _ (fun t => ⟨0, by simp, hX.ver _ _ _ t _⟩)]
      refine bind_congr_support _ fun o ho => ?_
      have hw := gX_wit sk H hX _ _ _ o ho
      obtain ⟨_ | w, s⟩ := o
      · simp [accB]
      · have hw : w.Short (sk j).full h r.ct := by
          have := hw w rfl
          rw [← ctxOf_eq sk hk j t h r.ct]; exact this
        simp [accB, callP, ProofSys.verdict, gX_pass sk H hX, g_eval sk H _ _ hh hw]
  | _ => simp [trans, transC, liftR]

omit hX in
theorem run_corruptAll {M' : Reg (Q₂ C N)} (l : List (Fin u)) (s) :
    (corruptAll (M := M') l).run (fixAt H (g₁ sk H)) s = PMF.pure ((), s) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [corruptAll] at ih
    simp [corruptAll, fixAt, g₁, realSrv, PMF.pure_map]
    exact ih

theorem eval_extracted (hk : Injective fun j => (sk j).kid) {α}
    (A : Comp ((Op (RV C N) M ⊕ QV C N) ⊕ Srv) (SumR (SumR OpR (RV C N)) (Srv.Ans ℕ)) α)
    (l : List (Fin u)) :
    (((den (fun q => ask (R := SumR (R₂ C N) (PR (C.suite N) u)) (.inl q))
      (((A.subst (trans T at' (fun j => (sk j).pub) sec accB)).subst (C.suite N).cl.verdict).sim
        (X.step (ctxOf fun j => (sk j).pub)) X.init)).sim
        (ProofSys.serve₂ (decSrv sk)) ()).eval H).map Prod.fst =
    ((den (fun q => ask (R := SumR (R₂ C N) (PR (C.suite N) u)) (.inl q))
      (corruptAll l >>= fun _ => (A.subst (trans (β := Option (C.suite N).P.ClWit) T at'
        (fun j => (sk j).pub) sec id)).sim (X.step (ctxOf fun j => (sk j).pub)) X.init)).subst
        (realSrv sk)).eval H := by
  have e : ∀ {β} (c : Comp (Q₂ C N ⊕ PQ (C.suite N) u) (SumR (R₂ C N) (PR (C.suite N) u)) β),
      (c.subst (realSrv sk)).eval H = (c.run (g₁ sk H) ()).map Prod.fst := fun c => by
    have := congrArg (PMF.map Prod.fst) (eval_eq_run H (c.subst (realSrv sk)) ())
    rw [PMF.map_comp, run_subst] at this
    refine (PMF.map_id _).symm.trans (this.symm.trans ?_)
    congr 2; funext y s; exact eval_eq_run H _ _
  rw [e, eval_sim]
  change (Comp.run (g₀ sk H) _ _).map _ = _
  rw [run_den_at (H := H) (fun q s => by rw [run_ask, g₀_hash]),
    run_den_at (H := H) (fun q s => by rw [run_ask, g₁_hash]), run_bind, run_corruptAll,
    PMF.pure_bind, run_sim, run_sim, subst_subst, run_subst, run_subst]
  congr 4
  funext x s
  exact run_trans T at' sec sk H hX hk x s

end Sylvanite.Final.QPrf
