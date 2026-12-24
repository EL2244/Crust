import Sylvanite.Proof.Math.Quantum.ThinSys
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
/-! The typed experiment, call by call, when all oracles but the tree are fixed. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

namespace Quantum
variable {B X Y α σ τ : Type} [Fintype B] {RX : X → Type} {RY : Y → Type}

/-- A handler on top of a handler into Kraus programs. -/
def kcomp (h : ∀ x, σ → Comp Y RY (RX x × σ)) (κ : ∀ y, τ → KProg B (RY y × τ)) (x : X) (s : σ × τ) :
    KProg B (RX x × σ × τ) := (fun o => (o.1.1, o.1.2, o.2)) <$> (h x s.1).sim κ s.2

theorem wp_kcomp (h : ∀ x, σ → Comp Y RY (RX x × σ)) (κ : ∀ y, τ → KProg B (RY y × τ))
    (c : Comp X RX α) (s t f ψ) : wp ((c.sim h s).sim κ t) (fun o => f (o.1.1, o.1.2, o.2)) ψ =
      wp (c.sim (kcomp h κ) (s, t)) f ψ := by
  induction c generalizing s t ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b s t ψ
  | query x k ih => simp only [sim_query, wp_sim_bind, wp_bind, kcomp, wp_map, ih]

theorem sub_kcomp (h : ∀ x, σ → Comp Y RY (RX x × σ)) {κ : ∀ y, τ → KProg B (RY y × τ)}
    (hκ : ∀ y t, Sub (κ y t)) (x s) : Sub (kcomp h κ x s) := (Sub.sim hκ _ _).map _

end Quantum

namespace ProofSys
variable {St Ctx Wit : Type} {P : ProofSys St Ctx Wit} (E : P.Thin) (H : ∀ q, P.R q)

/-- A query of the proof system when all but the inner values are `H`. -/
def Thin.at (q : P.Q) : Comp E.T (fun _ => E.D) (P.R q) :=
  (E.src q).elim (.pure (H q)) fun t => E.val q <$> ask (R := fun _ => E.D) t

variable {Q Y σ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {DT : Finset E.T}
  [∀ q, Nonempty (R q)] {rd : ∀ q, Comp Q R (P.R q)} {H' : ∀ q, R q}
  (hr : ∀ q, (liftR (rd q)).subst (atR (RX := fun _ : E.T => E.D) H') = .pure (H q))
include hr

theorem Thin.read_at (q) : (E.read rd q).subst (atR H') = E.at H q := by
  unfold Thin.read Thin.at
  cases E.src q with
  | none => exact hr q
  | some t => rfl

/-- Verification and extraction do not depend on how the outer values are read. -/
theorem Thin.wp_check (S : Carve R E.T E.D) (hD : S.Dom M DT) (g : ∀ y, σ → PMF (RY y × σ))
    (st ctx π L s f ψ) : wp ((E.check rd st ctx π).sim (S.kraus hD H' g) (L, s)) f ψ =
      wp (((P.verify st ctx π).subst (E.at H)).sim cread L) (fun o φ => if o.1 then
        wp (((E.aux st π).subst fun q => .pure (H q)).sim cread o.2) (fun o φ =>
          wp (cmeas (E.ext st ctx π o.1) o.2) (fun W => f ((E.fin st ctx W).map some, o.2, s)) φ) φ
        else f (some none, o.2, s) φ) ψ := by
  rw [Thin.check, wp_sim_bind, Carve.wp_reads, subst_subst, funext (E.read_at H hr)]
  refine congrArg (wp _ · ψ) ?_
  funext o φ
  rcases o with ⟨_ | _, L'⟩
  · rfl
  have : (liftR ((E.aux st π).subst rd)).subst (atR (RX := fun _ : E.T => E.D) H') =
      (E.aux st π).subst fun q => .pure (H q) := by
    rw [← funext hr, ← subst_subst, liftR, subst_subst rd]; rfl
  simp only [if_true, wp_sim_bind, Carve.wp_reads, this, wp_sim_map, TProg.call, sim_ask,
    Carve.kraus, wp_map]

end ProofSys

namespace Suite
variable {S : Suite} {M : Reg S.Q} (k : S.Pub) (H : ∀ q, S.R q) (G : S.SymQ → S.P.F)

/-- The server under fixed functions. -/
noncomputable def gAt (y : S.Q ⊕ S.WitQ) (s : S.WState) : PMF (SumR S.R S.WitR y × S.WState) :=
  (witServer k y s).eval (joinH H G)

open Classical in
/-- The chance that the final test passes. -/
noncomputable def finalAt (fg : S.Forgery) (s : S.WState) : ℝ≥0∞ :=
  if S.OneMore s.cnt fg then Ex ((allC (fg.2.map fun io => checkMS k.kid fg.1 io.1 io.2)).eval
    (joinH H G)) fun b => if b then 1 else 0 else 0

theorem finalAt_le (fg s) : finalAt k H G fg s ≤ 1 := by
  unfold finalAt; split_ifs
  · exact ex_le_of_le _ fun b _ => by split_ifs <;> simp
  · exact zero_le

theorem gAt_hash (q s) : gAt k H G (.inl q) s = PMF.pure (H q, s) := by
  simp [gAt, witServer, eval_liftL, joinH, PMF.pure_map]

theorem eval_play (A : S.QOmuAdv M) (X : S.QExtractor) :
    Ex ((den ask ((A.extract X).play.withSym G k)).eval H) (fun b => if b then 1 else 0) =
      Ex ((den (fun q => ask (R := SumR S.R S.WitR) (.inl q))
        (((A k.pk k.π).sim (trans id k.kid) fun _ => 0).sim (X.step fun _ => k.full) X.init)).run
        (gAt k H G) ⟨fun _ => 0, fun _ _ => none⟩)
        fun o => if X.ok o.1.2 then finalAt k H G o.1.1.1 o.2 else 0 := by
  have e : (den ask ((A.extract X).play.withSym G k)).eval H =
      (((A.extract X).play k).run (fixAt H fun y (u : Unit) => PMF.pure (joinH H G y, u))
        ((X.reg (regV M)).init, ())).map Prod.fst := by
    have := congrArg (PMF.map Prod.fst) (eval_eq_run H (den ask ((A.extract X).play.withSym G k)) ())
    rw [run_den_at (H := H) (fun q s => by simp), PMF.map_comp, PMF.map_comp] at this
    refine (PMF.map_id _).symm.trans (this.symm.trans ?_)
    rw [After.withSym, run_subst]
    refine congrArg (fun h => PMF.map Prod.fst (Comp.run h _ _)) ?_
    funext x ⟨ψ, u⟩
    rcases x with o | q | s
    · cases o <;> simp [underS, fixAt]
    · simp [underS, run_fixAt_liftR, fixSym, fixAt, joinH]
    · simp [underS, run_fixAt_liftR, fixSym, fixAt, joinH]
  rw [e, run_den_at (H := H) (fun q s => by rw [run_ask, gAt_hash]), ex_map, ex_map]
  simp only [WAdv.play, run_bind]
  erw [run_under]
  simp only [QOmuAdv.extract, run_map, ex_bind, ex_map]
  refine ex_congr _ fun o _ => ?_
  by_cases hok : X.ok o.1.2 = true
  · simp only [hok, if_true, finalAt]
    split_ifs
    · simp only [inProg, run_fixAt_liftR, eval_eq_run, ex_map]
    · simp [ex_pure]
  · simp [hok, ex_pure]

variable (E : S.cl.Thin) {DT : Finset E.T} (hD : E.carve.Dom (regV M) DT) (Hc : ∀ q, S.cl.R q)

abbrev TSt (E : S.cl.Thin) := (S.H.Tag → ℕ) × Unit × Log E.T (fun _ => E.D) × S.WState

/-- The forger's calls as Kraus programs. -/
noncomputable def kTyped : ∀ x : Op S.R M ⊕ S.OQ, TSt E →
    KProg (Bas (fun _ : E.T => E.D) ((regV M).on DT)) (SumR OpR S.OR x × TSt E) :=
  kcomp (trans id k.kid) (killed (E.step fun _ => k.full)
    (E.carve.kraus hD (joinH Hc H) fun y => gAt k H G (.inr y)))

theorem sub_kTyped (x s) : Sub (kTyped k H G E hD Hc x s) :=
  sub_kcomp _ (sub_killed _ (E.carve.sub_kraus hD _ _)) x s

theorem mean_typed {X : S.QExtractor} (hE : E.Implements X) (A : S.QOmuAdv M) :
    Mean (fun Hc => wp ((A k.pk k.π).sim (kTyped k H G E hD Hc)
        (fun _ => 0, (), [], ⟨fun _ => 0, fun _ _ => none⟩))
        (Quantum.out fun o => finalAt k H G o.1 o.2.2.2.2) (start _ _))
      (Ex ((den ask ((A.extract X).play.withSym G k)).eval H) fun b => if b then 1 else 0) := by
  rw [eval_play]
  exact (hE _ _ DT hD H _ (gAt_hash k H G) ((A k.pk k.π).sim (trans id k.kid) fun _ => 0) _ (fun o => finalAt k H G o.1.1 o.2)
    fun _ => finalAt_le ..).congr fun Hc => wp_kcomp _ _ _ _ _
      (Quantum.out fun o : _ × TSt E => finalAt k H G o.1 o.2.2.2.2) _

/-- A hash query when all but the inner values are fixed. -/
def hashAt : ∀ q : S.Q, Comp E.T (fun _ => E.D) (S.R q)
  | .inr (.inl q) => E.at Hc q
  | q => .pure (H q)

variable {k H G E hD Hc} (n : S.H.Tag → ℕ) (L : Log E.T fun _ => E.D) (s : S.WState)

theorem kTyped_query (q f ψ) : wp (kTyped k H G E hD Hc (.inl (.query q)) (n, (), L, s)) f ψ =
    f ((), n, (), L, s) (cquery L ((E.carve.mixed hD (queryV q)).q (joinH Hc H)) ψ) := by
  simp only [kTyped, kcomp, trans, wp_map, wp_sim_map, sim_ask, wp_killed_step, ProofSys.Thin.step,
    TProg.call, Carve.kraus, wp_apply]
  rfl

theorem kTyped_hash (q f ψ) : wp (kTyped k H G E hD Hc (.inr (.hash q)) (n, (), L, s)) f ψ =
    wp ((hashAt H E Hc q).sim cread L) (fun o => f (o.1, n, (), o.2, s)) ψ := by
  rcases q with q | q | q
  · rfl
  · simp only [kTyped, kcomp, trans, transC, askV, liftL, liftR, subst_map, subst_ask, wp_map,
      wp_sim_map, sim_ask, wp_killed_step, ProofSys.Thin.step, Carve.wp_reads]
    rw [E.read_at Hc fun _ => rfl]; rfl
  · rfl

theorem kTyped_check (tag i o f ψ) :
    wp (kTyped k H G E hD Hc (.inr (.check tag i o)) (n, (), L, s)) f ψ =
    Ex (gAt k H G (.inr (.check tag i o)) s) fun r => f (r.1, n, (), L, r.2) ψ := by
  simp only [kTyped, kcomp, trans, transC, callW, liftR, subst_map, subst_ask, wp_map,
    wp_sim_map, sim_ask, wp_killed_step, ProofSys.Thin.step, TProg.call, Carve.kraus, wp_coin]
  rfl

theorem kTyped_eval (tag req) (f : Option S.Response × Log E.T (fun _ => E.D) × S.WState → _) (ψ) :
    wp (kTyped k H G E hD Hc (.inr (.eval tag req)) (n, (), L, s)) (fun o => f (o.1, o.2.2.2)) ψ =
    (S.H.toH (H (.inl (.ht k.kid tag)))).elim (f (none, L, s) ψ) fun h =>
      wp ((E.check (fun q => ask (R := S.RV) (.inl q)) ⟨k.kid, tag, h, req.ct⟩ k.full req.π).sim
        (E.carve.kraus hD (joinH Hc H) fun y => gAt k H G (.inr y)) (L, s)) (fun o φ =>
        o.1.elim 0 fun w => w.elim (f (none, o.2) φ) fun w =>
          Ex (gAt k H G (.inr (.eval tag req.ct w)) o.2.2) fun r => f (r.1, o.2.1, r.2) φ) ψ := by
  simp only [kTyped, kcomp, trans, transC, liftR, subst_bind, wp_map, wp_sim_bind]
  change wp (Comp.pure _) _ _ = _
  rw [wp_pure]
  change wp (Comp.sim _ (Comp.subst _ (match S.H.toH (H (.inl (.ht k.kid tag))) with
    | some h => _ | _ => _)) _) _ _ = _
  cases S.H.toH (H (.inl (.ht k.kid tag))) with
  | none => rfl
  | some h =>
    simp only [callVer, subst_bind, subst_ask, wp_sim_bind, sim_ask, wp_killed_step,
      ProofSys.Thin.step, wp_sim_map, Option.elim_some]
    refine congrArg (wp _ · ψ) ?_
    funext o φ
    rcases o with ⟨_ | _ | w, L', s'⟩
    · rfl
    · rfl
    · simp only [Option.map_some, Option.elim_some, id, callW, subst_bind, subst_ask, wp_sim_bind,
        sim_ask, wp_killed_step, ProofSys.Thin.step, wp_sim_map, TProg.call, Carve.kraus, wp_map,
        wp_coin]
      rfl

end Suite
end Sylvanite
