import Sylvanite.Proof.Math.Final.PoprfStrings
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Spec.Final.RedEcho
/-! The simulated client of a suite on strings: its attempts on a tape, and the strings that it reads. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Privacy _root_.Sylvanite.Comp

/-- The public programs over strings. -/
noncomputable def Scheme.Echo.lower {Q Q' R R' Leak} {S : Scheme Q' R' Leak} {X : S.ClientSim}
    (E : S.Echo X) (ι : ∀ q, Comp Q R (R' q)) : (S.lower ι).Echo (X.lower ι) where
  reply st := (E.reply st).subst ι
  again pk t req resp := (E.again pk t req resp).subst ι

theorem eval_unread {Q α : Type} {R : Q → Type} {w : Q → ℕ} {H H' : ∀ q, R q}
    (e : ∀ q, w q = 0 → H q = H' q) {c : Comp Q R α} (h : c.Cost w 0) : c.eval H = c.eval H' := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    rw [eval_query, eval_query, e q (by omega)]; exact ih _ (by simpa using h2 _)
  | sample p k ih => exact congrArg p.bind (funext fun b => ih b (h.of_sample b))

theorem out_read {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R) [DecidableEq Bq] [DecidableEq Q]
    [Fintype A] [Nonempty A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (q : Q) :
    Sylvanite.out (unif (RB Bq A)) (β.read q) [] = unif R q := by
  have := β.law (Comp.ask (Q := Bq ⊕ Q) (R := SumR (RB Bq A) R) (.inr q))
  rw [subst_ask, sim_ask] at this
  refine this.trans ?_
  have e := β.g₂_inr q (([], []), [])
  have := congrArg (PMF.map Prod.fst) e
  exact ((PMF.map_comp ..).symm.trans this).trans ((PMF.map_comp ..).trans
    ((ro_fst _ q []).trans (PMF.map_id _)))

theorem muOf_zero (S : Suite) (sel) : S.muOf (S.slotX 0 sel) = S.muOf fun _ => none := by
  funext γ j
  have : ∀ x, S.slotX 0 sel j = some x → x = 0 := by
    refine Fin.addCases (motive := fun j => ∀ x, S.slotX 0 sel j = some x → x = 0)
      (fun i x e => ?_) (fun i x e => ?_) j
    · simpa [slotX] using e.symm
    · simp only [slotX, Fin.addCases_right, Option.map_eq_some_iff] at e
      obtain ⟨_, -, e⟩ := e; exact e.symm
  unfold muOf
  split
  · rename_i x e; rw [this x e]; simp
  · rfl

theorem encCoins_zero (S : Suite) (h sel) : S.encCoins h (S.slotX 0 sel) = S.encCoins h fun _ => none := by
  unfold encCoins; rw [muOf_zero]

section
variable {S : Suite} (Z : Seeding S)

open Classical in
/-- The attempt with coins `c` and `r`. -/
noncomputable def withCoins (H : ∀ q, S.cl.R q) (ck : S.ClientKey) (t : S.H.Tag)
    (h : Fin S.P.e → S.P.F) (c : Option S.Enc) (r : Option Z.CCl) :
    Option (S.Request × (S.P.Slot → S.P.F)) :=
  c.bind fun c => r.bind fun r =>
    ((Z.proveCl ⟨ck.kid, t, h, c.ct ck.K⟩ ck.K c.wit c.mask r).val H).join.bind fun π =>
      if c.wit.Short ck.K h (c.ct ck.K) then some (⟨c.ct ck.K, π⟩, S.P.slots c.w) else none

variable {Z} in
theorem dummy_close {Dcl Dpk ε} (hZ : Z.Faithful Dcl Dpk ε)
    (det : ∀ st K w m r, (Z.proveCl st K w m r).Det) (H ck t h) :
    Close ε ((S.dummyAttempt ck t h).eval H) ((PMF.uniformOfFintype Z.BT).map fun tp =>
      withCoins Z H ck t h (Z.enc h (S.slotX 0 (Z.sel tp)) tp) (Z.prover tp)) := by
  have c := ((hZ.blind h 0).map fun x => withCoins Z H ck t h x.2.1 x.2.2).symm
  rw [PMF.map_comp] at c
  refine Eq.mpr (congrArg (Close ε · _) ?_) c
  simp only [PMF.map_bind, PMF.map_comp, encCoins_zero, Function.comp_def, PMF.bind_const]
  simp only [dummyAttempt, eval_bind, eval_coin]
  congr 1; funext c
  rcases c with _ | c
  · exact (PMF.map_const ..).symm
  · simp only [eval_bind, hZ.cl, eval_coin, PMF.bind_bind, PMF.map]
    congr 1; funext r
    have d := det ⟨ck.kid, t, h, c.ct ck.K⟩ ck.K c.wit c.mask r
    obtain ⟨o, e'⟩ := d.eval_pure (H := H)
    simp only [e', PMF.pure_bind, Function.comp, withCoins, Option.bind_some, d.val_of_eval e',
      Option.join_some]
    cases o with
    | none => rfl
    | some π => dsimp only [Option.bind_some]; split_ifs <;> rfl
end

namespace Setting
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

noncomputable abbrev strS := scheme T.W (attempts T.W) T.Good T.β
noncomputable abbrev strL : T.strS.Last := last T.W T.Good T.β
noncomputable abbrev strX : T.strS.ClientSim := (clientSim T.W T.Good).lower T.β.lower
noncomputable abbrev strE : T.strS.Echo T.strX := (echo T.W T.Good).lower T.β.lower

/-- The answers to the client proof's calls. -/
noncomputable def clFn (O : Bytes → Block) : ∀ q, N.cl.R q := T.E.cl.typedFn O

noncomputable def onTape (H : ∀ q, N.cl.R q) (ck : (C.suite N).ClientKey) (t : C.hashes.Tag)
    (h : Fin P.e → P.F) (tp : (C.seeding N).BT) :=
  withCoins (C.seeding N) H ck t h (C.enc N h (fun _ => none) tp) ((C.seeding N).prover tp)

theorem enc_zero (h sel tp) : C.enc N h ((C.suite N).slotX 0 sel) tp = C.enc N h (fun _ => none) tp := by
  unfold Consts.enc; rw [muOf_zero (C.suite N) sel]; rfl

theorem attempt_close (H ck t h) : Close T.ε (((C.suite N).dummyAttempt ck t h).eval H)
    ((PMF.uniformOfFintype (C.seeding N).BT).map (onTape H ck t h)) := by
  have e : onTape H ck t h = fun tp => withCoins (C.seeding N) H ck t h ((C.seeding N).enc h
      ((C.suite N).slotX 0 ((C.seeding N).sel tp)) tp) ((C.seeding N).prover tp) :=
    funext fun tp => congrArg (withCoins _ H ck t h · _) (enc_zero h _ tp).symm
  rw [e]; exact dummy_close T.faithful T.detCl H ck t h

end Setting
end Sylvanite.Final
