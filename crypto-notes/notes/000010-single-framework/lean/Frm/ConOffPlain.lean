import Frm.ConOffStep
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Con.Off
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (uY : List HY)

namespace Off
abbrev FCs (Pt In X Y HY : Type) := FC Pt (Pub Pt Y) In (Y × X) HY
noncomputable def aL : Step (St Pt In X HX HY) (OA Pt In X HX) (OC Pt In X Y HY) := (offsP S P uY).adv
noncomputable def aR : Step (St Pt In X HX HY) (FA Pt In HX) (FCs Pt In X Y HY) := (S.alg.res P true uY).adv
noncomputable def hR : Step (St Pt In X HX HY) (SH Pt In HX) (SB (Pub Pt Y) HY) := (S.alg.res P true uY).hon
variable (x : X) (τ : Table HX HY) (ap : List (Appr Pt In)) (gv : List Pt)
theorem aL_eq (q) : aL S P uY (x, τ, ap, gv) q = match q with
    | .hash w => (lazy uY τ w).map fun r => (.y r.1, (x, r.2, ap, gv))
    | .appr => .pure (.appr ap, (x, τ, ap, gv))
    | .pub => .pure (.pub (S.φ x), (x, τ, ap, gv))
    | .give i => .pure (.unit, (x, τ, ap, i :: gv))
    | .sign m e => if P.Signed true ap m then (unif S.uX).bind fun k => (lazy uY τ (S.enc (S.φ x) (S.φ k + S.φ e) m)).map fun r =>
        (.sig (S.φ k) (k + smul (S.chal r.1) x), (x, r.2, ap, gv)) else .zero := by cases q <;> rfl
theorem aR_eq (q) : aR S P uY (x, τ, ap, gv) q = match q with
    | .hash w => (lazy uY τ w).map fun r => (.y r.1, (x, r.2, ap, gv))
    | .appr => .pure (.appr ap, (x, τ, ap, gv))
    | .pub => .pure (.pub (.key (S.φ x)), (x, τ, ap, gv))
    | .give i => .pure (.unit, (x, τ, ap, i :: gv))
    | .eval m => if P.Signed true ap m then (((S.alg (Pt := Pt)).eval x m).run (lazy uY) τ).map fun r => (.out r.1, (x, r.2, ap, gv))
        else .zero := by cases q <;> rfl

theorem adv_le (shift : ∀ (t : X) (G : X → Rat), (unif S.uX).E (fun z => G (z + t)) = (unif S.uX).E G) (q)
    (f : OC Pt In X Y HY × St Pt In X HX HY → Rat) (f' : OC Pt In X Y HY × (Unit × St Pt In X HX HY) → Rat)
    (h : ∀ a t, f (a, t) ≤ f' (a, ((), t))) :
    (aL S P uY (x, τ, ap, gv) q).E f ≤ (wrap (simP (Pt := Pt) S).step (aR S P uY) ((), (x, τ, ap, gv)) q).E f' := by
  refine Rat.le_trans ?_ (le_of_eq' (E_wrap (τ := Unit) (simP (Pt := Pt) S).step (aR S P uY) () (x, τ, ap, gv) q f').symm)
  rw [aL_eq]
  cases q with
  | hash w => simp only [simP, E_run_map, E_call, aR_eq, E_map]; exact E_mono _ fun r => h _ _
  | appr => simp only [simP, E_run_map, E_call, aR_eq, E_pure]; exact h _ _
  | pub => simp only [simP, E_run_map, E_call, aR_eq, E_pure]; exact h _ _
  | give i => simp only [simP, E_run_map, E_call, aR_eq, E_pure]; exact h _ _
  | sign m e =>
    simp only [simP, E_run_map, E_call, aR_eq]
    by_cases c : P.Signed true ap m
    · simp only [if_pos c, E_bind, E_map, Sigma.alg, E_coin, E_ask, E_ret]
      rw [← shift e fun k => (lazy uY τ (S.enc (S.φ x) (S.φ k) m)).E fun r => f' (.sig (S.φ k + smul (-1 : K) (S.φ e))
        (k + smul (S.chal r.1) x + smul (-1 : K) e), ((), (x, r.2, ap, gv)))]
      refine E_mono _ fun k => ?_
      rw [Sig.phi_add]
      refine E_mono _ fun r => ?_
      rw [sub_add, Sig.swap3 (K := K) k e, sub_add]
      exact h _ _
    · simp only [if_neg c, E_zero_dist]; exact Rat.le_refl
end Off

variable {S}
/-- **Offsets with a preimage** (proofs of knowledge of the corrupt parties' nonces): the signer with an offset realizes the
single-party signer with no error. -/
theorem offs_plain (shift : ∀ (t : X) (G : X → Rat), (unif S.uX).E (fun z => G (z + t)) = (unif S.uX).E G) :
    Realizes 0 (offsP S P uY) (simP S) (S.alg.res P true uY) := by
  refine Le.of_sim (fun s t => s = t.2) (fun f f' h _ => ?_) (fun s t q e f f' h _ => ?_) fun s t q e f f' h _ => ?_
  · exact Rat.le_trans (E_mono (S.alg.res P true uY).init fun s => h s ((), s) rfl)
      (le_of_eq' (E_map (fun s => ((), s)) (S.alg.res P true uY).init f').symm)
  · obtain ⟨u, s'⟩ := t; subst e
    have e : (offsP S P uY).hon s q = hR S P uY s q := by cases q <;> rfl
    rw [e]
    exact Rat.le_trans (E_mono (hR S P uY s q) fun r => h r.1 r.2 (u, r.2) rfl)
      (le_of_eq' (E_map (fun r => (r.1, (u, r.2))) (hR S P uY s q) f').symm)
  · obtain ⟨u, x, τ, ap, gv⟩ := t; subst e
    exact adv_le S P uY x τ ap gv shift q f f' fun a t => h a t ((), t) rfl

end Frm.Con
