import Sylvanite.Spec.Math.Quantum.KeyGenAfter
import Sylvanite.Proof.Math.Quantum.KeyGen
/-! The KeyGen step for experiments that use the key only through its symbols. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final Seeds
variable {S : Suite} {Z : Seeding S} {Bq A : Type} {α : Type}
  [DecidableEq (Bq ⊕ Z.Q)] [∀ q, Fintype (Z.BR Bq A q)] [∀ q, Nonempty (Z.BR Bq A q)]

variable {M : Reg (Bq ⊕ Z.Q)}

/-- The experiment with the symbols `G`. -/
def TAfter.withSym (B : Z.TAfter A M) (G : S.SymQ → S.P.F) (k : S.Pub) : Z.TProg A M Bool :=
  (B k).subst (underS fun
    | .inl q => ask q
    | .inr s => pure (G s))

theorem TAfter.restrict_cost {B : Z.TAfter A M} {a n} {w : Bq ⊕ Z.Q → ℕ} {w₁ : S.Q → ℕ}
    {v : S.SymQ → ℕ} (hw : ∀ q, w₁ q ≤ w (.inr (.inl q))) {k}
    (hB : (B k).Cost (weight a (Sum.elim w v)) n) :
    (B.restrict k).Cost (weight a (Sum.elim w₁ v)) n := by
  refine Cost.subst ?_ (KAdv.typed_cost (v := v) (a := a) hw (Cost.subst ?_ hB))
  · rintro (((_ | _) | _) | _) <;> exact Cost.ask _
  · rintro ((_ | _) | _ | _) <;> exact Cost.ask _

/-- Symbols as a game oracle. -/
def symH {Q : Type} {R : Q → Type} (G : S.SymQ → S.P.F) (q : S.SymQ) (u : Unit) :
    Comp Q R (S.P.F × Unit) := .pure (G q, u)

theorem adv_symH (B : Z.TAfter A M) (G k) :
    (B.adv k).sim (serveStep (symH G)) () = (·, ()) <$> B.withSym G k := by
  rw [TAfter.adv, TAfter.withSym, sim_subst]
  induction B k with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext ih)
  | query x f ih => rcases x with o | q | g <;> first | exact congrArg (Comp.query _) (funext ih) | exact ih _

theorem restrict_symH (B : Z.TAfter A M) (G k) :
    (B.adv.typed k).sim (serveStep (symH G)) () = (·, ()) <$> B.restrict.withSym G k := by
  rw [After.withSym, TAfter.restrict, subst_subst]
  induction B.adv.typed k with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext ih)
  | query x f ih => rcases x with (o | q) | g <;> first | exact congrArg (Comp.query _) (funext ih) | exact ih _

/-- The typed experiment is the experiment from a table `tab d` that joins the typed tables with
the entries of the key id. -/
theorem TAfter.restrict_eval (B : Z.TAfter A M) (G k) (L : S.Logs)
    (tab : Z.Sd × Z.Sd → Log (Bq ⊕ Z.Q) (Z.BR Bq A))
    (h : ∀ d, (Z.keyEmb Bq A).Joined L.one (kidTab k.pk k.π k.kid d) (tab d)) :
    (B.restrict.sym k L).eval G = Z.twoSd.bind fun d =>
      Sylvanite.out (unif (Z.BR Bq A)) (den ask (B.withSym G k)) (tab d) := by
  have e := congrArg (fun c => (Sylvanite.out (unif S.R) (den ask c) L.one).map Prod.fst)
    (restrict_symH B G k)
  simp only [Local.den_map, Sylvanite.out, run_map, PMF.map_comp] at e
  rw [After.eval_sym, rom_out]
  refine Eq.trans e.symm ?_
  simp only [KAdv.typed, coin_bind, sim_sample, den, map_def, sample_bind, run_sample, PMF.map_bind]
  congr 1; funext d
  have := congrArg (PMF.map Prod.fst) (Local.out_adv (Z.keyEmb Bq A).keep (symH G) (symH G) (B.adv k)
    L.one _ () (fun _ _ _ _ => rfl) |>.trans ((Z.keyEmb Bq A).keep_law' _ (h d)))
  rw [adv_symH] at this
  simp only [Local.den_map, Sylvanite.out, run_map, PMF.map_comp] at this
  exact this

/-- Such a table: the typed entries other than key ids, and the entries of the key id. -/
noncomputable def joinTab (L : Log S.Q S.R) (L₂ : Log (Bq ⊕ Z.Q) (Z.BR Bq A)) :
    Log (Bq ⊕ Z.Q) (Z.BR Bq A) :=
  L₂ ++ (L.filter fun e => wKid e.1 = 0).map fun e => ⟨.inr (.inl e.1), e.2⟩

theorem joined_joinTab (L : Log S.Q S.R) (pk π kid d) :
    (Z.keyEmb Bq A).Joined L (kidTab pk π kid d) (joinTab L (kidTab pk π kid d)) := by
  have g : ∀ x, Log.get (R := Z.BR Bq A) ((L.filter fun e => wKid e.1 = 0).map
      fun e => ⟨.inr (.inl e.1), e.2⟩) x =
      ((Z.keyEmb Bq A).dec x).elim none fun a => (L.get a.1).map a.2 := by
    intro x
    induction L with
    | nil => cases (Z.keyEmb Bq A).dec x <;> rfl
    | cons e L ih =>
      obtain ⟨q, r⟩ := e
      by_cases hq : wKid q = 0
      · rw [List.filter_cons_of_pos (by simpa using hq), List.map_cons]
        by_cases ex : x = .inr (.inl q)
        · subst ex; rw [keyEmb_dec hq]; simp
        · rw [Log.get_cons_ne ex, ih]
          cases e : (Z.keyEmb Bq A).dec x with
          | none => rfl
          | some b =>
            have : b.1 ≠ q := fun hb => ex ((Z.keyEmb Bq A).inj _ _ _ _ e (keyEmb_dec hq) hb)
            simp [Log.get_cons_ne this]
      · rw [List.filter_cons_of_neg (by simpa using hq), ih]
        cases e : (Z.keyEmb Bq A).dec x with
        | none => rfl
        | some b =>
          have : b.1 ≠ q := by
            rintro rfl
            rcases x with x | (x | x) | x <;> (try cases x) <;> cases e <;> exact hq rfl
          simp [Log.get_cons_ne this]
  intro x
  have ap : ∀ a b : Log (Bq ⊕ Z.Q) (Z.BR Bq A), Log.get (a ++ b) x = (a.get x).or (b.get x) :=
    fun a b => List.dlookup_append _ _ _
  rw [joinTab, ap, g]
  cases e : (Z.keyEmb Bq A).dec x with
  | none => simp
  | some y =>
    have hx : Log.get (kidTab (A := A) pk π kid d) x = none := by
      rcases x with x | x | x
      · cases e
      · simp [kidTab, Log.get]
      · cases e
    simp [hx]

variable {Dcl Dpk} {ε : ℝ≥0∞}

/-- **KeyGen, for an experiment on the symbols of the key**, in amplitude. `T` counts the
superposition queries and the classical queries under a seed. -/
theorem after_amp (hZ : Z.Faithful Dcl Dpk ε) {B : Z.TAfter A M} {T : ℕ}
    (hB : ∀ k, (B k).Cost (weight 1 (Sum.elim (wIn Z.seeded) fun _ => 0)) T) (X Y r DL) :
    rt (Pr (qrun (coin (PMF.uniformOfFintype Z.Sd) >>= fun seed =>
        (liftR (liftR (Z.keyGen seed)) : Z.TProg A M _) >>= fun o =>
          o.elim (pure false) fun k => B.withSym (symK k.2.coins.k) k.2.pub)) (· = true)) ≤
      rt (Ex (S.keyGen.run S.rom S.noLogs) (pwon (B.restrict.toPlay X Y r DL)) + S.P.keyTries * ε) +
        Z.qKeyErr 0 T := by
  have := keyGen_amp (h := fun sk => symH (symK sk.coins.k)) () hZ (fun _ _ _ => .pure _ _)
    (B := B.adv) (T := T) (fun k => Cost.subst (by rintro ((_ | _) | _ | _) <;> exact Cost.ask _) (hB k))
    fun r => r.1 = true
  convert this using 3
  · have m : ∀ c : Z.TProg A M (Option (Bool × Unit)), Pr (qrun c) (fun o => ∃ r, o = some r ∧ r.1 = true)
        = Pr (qrun ((fun o => o.elim false Prod.fst) <$> c)) (· = true) := fun c => by
      rw [qrun, qrun]; erw [Model.run_map']; rw [Pr_map]
      congr 1; funext o; cases o <;> simp
    rw [m]
    simp only [_root_.map_bind]
    congr 4; funext seed; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩
    · rfl
    · exact ((Functor.map_map _ _ _).trans ((congrArg _ (adv_symH B _ _)).trans
        ((Functor.map_map _ _ _).trans (id_map _)))).symm
  · congr 2; funext ⟨o, L⟩
    cases o with
    | none => rfl
    | some sk =>
      simp only [pwon, typedWin, Option.elim, After.toPlay, After.eval_sym, restrict_symH,
        Local.den_map, run_map, Pr_map]

end Sylvanite.Seeding
