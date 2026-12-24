import Sylvanite.Proof.Math.Quantum.OmuExt
import Sylvanite.Proof.Math.Quantum.OmuNeeds
/-! The real game as a program that has its proofs verified. -/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q} {α : Type}

theorem run_askV (c : S.M α) (L : S.Logs) :
    (c.run S.rom L).map Prod.fst =
      ((c.subst askV).run (prodH S.cl.ro (ro (unif S.R))) (L.2.1, L.one)).map Prod.fst := by
  rw [run_subst]
  refine run_fst_eq (fun (L : S.Logs) (t : S.cl.L × Log S.Q S.R) =>
    t.1 = L.2.1 ∧ t.2.left = L.1 ∧ t.2.right.right = L.2.2) ?_ c
    ⟨rfl, by simp [Logs.one], by simp [Logs.one]⟩
  rintro (q | q | q) ⟨L₁, L₂, L₃⟩ ⟨_, L⟩ ⟨rfl, rfl, rfl⟩
  · simp only [askV, run_ask, rom, sumH, prodH]
    cases h : L.get (.inl q) with
    | some r =>
      rw [ro_of_some _ h, ro_of_some _ ((L.get_left q).trans h), PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      rw [ro_of_none _ h, ro_of_none _ ((L.get_left q).trans h), PMF.map_comp, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · simp only [askV, run_ask, rom, sumH, prodH, PMF.map_comp]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · simp only [askV, run_ask, rom, sumH, prodH, PMF.map_comp, ProofSys.ro]
    have e := (L.right.get_right q).trans (L.get_right (.inr q))
    cases h : L.get (.inr (.inr q)) with
    | some r =>
      rw [ro_of_some _ h, ro_of_some _ (e.trans h), PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      rw [ro_of_none _ h, ro_of_none _ (e.trans h), PMF.map_comp, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem eval_askV (H : ∀ q, S.RV q) (q) : (askV q).eval H = PMF.pure (pull H q) := by
  rcases q with q | q | q <;> rfl

theorem eval_liftL {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (H : ∀ q, SumR R R' q)
    (c : Comp Q R α) : (liftL c).eval H = c.eval fun q => H (.inl q) :=
  eval_subst_ask (R := SumR R R') H Sum.inl c

theorem eval_liftR {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (H : ∀ q, SumR R R' q)
    (c : Comp Q' R' α) : (liftR c).eval H = c.eval fun q => H (.inr q) :=
  eval_subst_ask (R := SumR R R') H Sum.inr c

theorem run_fixAt_liftR {Q Y σ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} (H : ∀ q, R q)
    (g : ∀ y, σ → PMF (RY y × σ)) (c : Comp Y RY α) (ψ : Ket M.W) (s : σ) :
    (liftR c : Prog R M Y RY α).run (fixAt H g) (ψ, s) =
      (c.run g s).map fun o => (o.1, ψ, o.2) := by
  rw [run_map_state' (h' := fun y => fixAt (M := M) H g (.inr y)) (fun s => (ψ, s)) (fun _ _ => rfl)]
  exact run_subst_ask (R := SumR OpR RY) Sum.inr _ c _

/-- Protocol hashes give the same values under functions that agree on them. -/
theorem eval_respond {H H' : ∀ q, S.R q} (h : ∀ q, H (.inl q) = H' (.inl q)) (kid tag ct z) :
    (S.respond kid tag ct z).eval H = (S.respond kid tag ct z).eval H' := by
  unfold respond
  dsimp only
  split <;> simp [hash, h]

theorem eval_prf {H H' : ∀ q, S.R q} (h : ∀ q, H (.inl q) = H' (.inl q)) (kid k tag input) :
    (S.prf kid k tag input).eval H = (S.prf kid k tag input).eval H' := by
  simp only [prf, hash, eval_bind, eval_ask, PMF.pure_bind, h]
  split
  · simp only [eval_bind, eval_ask, PMF.pure_bind, h]
    split <;> simp [h]
  · rfl

variable (sk : S.ServerKey) (H : ∀ q, S.RV q)

/-- The verifying server under `H`. -/
noncomputable def gV : ∀ x : S.VerQ, Unit → PMF (S.VerR Bool x × Unit) := fun x u =>
  (S.cl.serveV (fun _ => sk.full) (decServer sk) x u).eval H

theorem run_check (tag input out) :
    (callW (β := Bool) (.check tag input out)).run (gV sk H) () =
      (((fun o => decide (o = some out)) <$> S.direct sk tag input).eval (pull H)).map (·, ()) := by
  simp only [callW, run_ask, gV, ProofSys.serveV, eval_liftR, decServer, eval_map, PMF.map_comp,
    direct]
  rw [eval_prf (H := fun q => H (.inr q)) (H' := pull H) fun _ => rfl]
  rfl

theorem run_transC (q : S.OQ) (n) : (transC accB sk.kid q n).run (gV sk H) () =
    ((S.omuOracle sk q n).eval (pull H)).map (·, ()) := by
  rcases q with q | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · rcases q with q | q | q <;>
      simp [transC, omuOracle, askV, liftL, gV, ProofSys.serveV, pull, PMF.pure_map]
  · simp only [transC, omuOracle, evaluate, askV, liftL, hash, run_bind, eval_bind, subst_ask,
      run_ask, eval_ask, gV, ProofSys.serveV, eval_map, PMF.pure_map, PMF.pure_bind, pull]
    cases S.H.toH (H (.inr (.inl (.ht sk.kid tag)))) with
    | none => simp [PMF.pure_map]
    | some h =>
      have e : (liftCl (S.cl.verify ⟨sk.kid, tag, h, req.ct⟩ sk.full req.π)).eval (pull H) =
          (S.cl.verify ⟨sk.kid, tag, h, req.ct⟩ sk.full req.π).eval fun q => H (.inl q) :=
        eval_subst_ask (R := S.R) (pull H) (fun q => .inr (.inl q)) _
      simp only [callVer, run_bind, run_ask, eval_bind, gV, ProofSys.serveV, eval_map, eval_liftL,
        e, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def]
      congr 1; funext b
      cases b
      · simp [accB, PMF.pure_map]
      · simp only [accB, if_true, callW, run_bind, run_ask, gV, ProofSys.serveV, eval_liftR,
          decServer, eval_map, PMF.bind_map, Function.comp_def]
        rw [eval_respond (H := fun q => H (.inr q)) (H' := pull H) fun _ => rfl]
        simp [PMF.pure_map]
  · simp only [transC, run_map]
    erw [run_check]
    simp only [omuOracle, eval_bind, eval_map, PMF.map_comp, PMF.map_bind, pure_def, eval_pure,
      PMF.pure_map]
    rfl

theorem run_allC (l : List (S.H.Input × S.H.Out)) (tag) :
    (allC (l.map fun io => callW (β := Bool) (.check tag io.1 io.2))).run (gV sk H) () =
      ((allC (l.map fun io => (fun o => decide (o = some io.2)) <$> S.direct sk tag io.1)).eval
        (pull H)).map (·, ()) := by
  induction l with
  | nil => simp [allC, PMF.pure_map]
  | cons io l ih =>
    simp only [List.map_cons, allC, run_bind]
    erw [run_check]
    simp only [eval_bind, PMF.bind_map, PMF.map_bind, ih, Function.comp_def, pure_def, run_pure,
      eval_pure, PMF.pure_map]

theorem eval_whole (A : S.QOmuAdv M) :
    Pr (((S.omuPlay A.den sk).subst askV).eval H) (· = true) ≤
      Pr (((den (fun q => ask (R := S.VerR Bool) (.inl q)) (A.whole sk.pub)).sim
        (S.cl.serveV (fun _ => sk.full) (decServer sk)) ()).eval H) (·.1 = true) := by
  rw [eval_subst_of (pull H) H _ (eval_askV H), eval_sim]
  change _ ≤ Pr (Comp.run (gV sk H) _ _) _
  rw [run_den_at (H := H) (fun q s => by simp [gV, ProofSys.serveV, PMF.pure_map]), Pr_map]
  simp only [omuPlay, eval_bind, eval_sim, QOmuAdv.den, QOmuAdv.whole, run_bind, run_sim]
  rw [run_den_at (H := pull H) (fun q s => by simp [askO, omuOracle, PMF.pure_map])]
  simp only [pr_bind_ex, ex_map]
  refine le_of_le_of_eq (run_lift_zero (fun s t => t.1 = s.2 ∧ t.2.1 = s.1) ?_ (A sk.pk sk.π)
    ⟨rfl, rfl⟩ _ _ (fun _ => Pr_le_one _ _) ?_) (add_zero _)
  · rintro ((I | q) | q) ⟨ψ, n⟩ ⟨_, _, ⟨⟩⟩ ⟨rfl, rfl⟩
    · simp only [fixAt, compose, trans, run_map, run_ask, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
    · simp only [fixAt, compose, trans, run_map, run_ask, PMF.pure_map]
      exact .pure ⟨trivial, rfl, rfl⟩
    · simp only [fixAt, compose, trans, run_fixAt_liftR, ServerKey.pub, run_transC, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
  · rintro ⟨fg, ψ, n⟩ ⟨fg', n', ψ', ⟨⟩⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    subst h1 h2 h3
    rw [run_fixAt_liftR, Pr_map, finalC]
    dsimp only
    split
    · rw [run_allC, Pr_map]
    · simp

theorem omuPlay_le_whole (A : S.QOmuAdv M) {L : S.Logs} (hL : L.2.1 = []) :
    Pr ((S.omuPlay A.den sk).run S.rom L) (·.1 = true) ≤
      Pr (((den (fun q => ask (R := S.VerR Bool) (.inl q)) (A.whole sk.pub)).sim
        (S.cl.serveV (fun _ => sk.full) (decServer sk)) ()).run
          (prodH S.cl.ro (ro (unif S.R))) ([], L.one)) (·.1.1 = true) := by
  let _ : ∀ q, Fintype (S.RV q) := fun q => by cases q <;> infer_instance
  have h := needP (eval_whole sk · A) (Log.join [] L.one)
  rw [out_join, out_join, Pr_map, Pr_map] at h
  rw [← Pr_map (E := (· = true)), run_askV, hL, Pr_map]
  exact h

end Sylvanite.Suite
