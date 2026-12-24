import Sylvanite.Proof.Math.Quantum.ThinTyped
import Sylvanite.Proof.Math.Quantum.ThinTab
import Sylvanite.Spec.Lemmas.Eqns.Spec.QuantumThin
/-! The experiment on strings, call by call, when the function on strings is fixed. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Bridge
open Sylvanite.Comp hiding pure

theorem Comp.subst_of_val {Q Z α : Type} {R : Q → Type} {RZ : Z → Type} {H : ∀ q, R q}
    {c : Comp Q R α} {a} (h : c.val H = some a) :
    c.subst (fun q => (.pure (H q) : Comp Z RZ _)) = .pure a := by
  induction c with
  | pure b => cases h; rfl
  | query q k ih => exact ih _ h
  | sample p k _ => cases h

namespace Suite
variable {S : Suite} {H H' : ∀ q, S.R q} (G : S.SymQ → S.P.F)
  (e : ∀ q, wKid (.inl q) = 0 → H' (.inl q) = H (.inl q))
include e

theorem eval_checkMS_congr (kid tag i o) :
    (checkMS kid tag i o).eval (joinH H' G) = (checkMS kid tag i o).eval (joinH H G) := by
  simp only [checkMS, hash, eval_bind, eval_liftL, eval_ask, PMF.pure_bind, joinH, e (.ht ..) rfl]
  cases S.H.toH (H (.inl (.ht kid tag))) with
  | none => rfl
  | some h =>
    simp only [eval_bind, eval_liftL, eval_liftR, eval_ask, PMF.pure_bind, joinH, e (.h1 ..) rfl]
    split
    · rfl
    · simp only [eval_map, eval_liftL, eval_ask, joinH, e (.h2 ..) rfl]

theorem gAt_congr (k y s) : gAt k H' G (.inr y) s = gAt k H G (.inr y) s := by
  rcases y with ⟨tag, ct, w⟩ | ⟨tag, i, o⟩
  · simp only [gAt, witServer, hash, eval_bind, eval_liftL, eval_ask, PMF.pure_bind, joinH, e (.ht ..) rfl]
    cases S.H.toH (H (.inl (.ht k.kid tag))) with
    | none => rfl
    | some h =>
      dsimp only
      split
      · rfl
      simp only [eval_bind, eval_liftL, eval_liftR, joinH, respondSym]
      congr 1; funext c; congr 1
      split
      · rfl
      · simp only [hash, eval_bind, eval_ask, e (.hc ..) rfl, PMF.pure_bind]; rfl
  · simp only [gAt, witServer, eval_map, eval_checkMS_congr G e]

theorem finalAt_congr (k fg s) : finalAt k H' G fg s = finalAt k H G fg s := by
  unfold finalAt
  congr 2
  induction fg.2 with
  | nil => rfl
  | cons io l ih => simp only [List.map_cons, allC, eval_bind, eval_checkMS_congr G e, ih]; rfl

end Suite

namespace Seeding
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Nonempty A] [Fintype A]
  (β : Bridge Bq A Z.Q Z.R) (E : S.cl.Thin) {M : Reg Bq} {DT : Finset E.T}
  (hD : (carve β E).Dom M DT) (O : Bq → A) (G : S.SymQ → S.P.F) (k : S.Pub)

theorem read_at (q : Z.Q) : (liftR (β.read q)).subst (atR (RX := fun _ : E.T => E.D) O) =
    .pure (β.typedFn O q) := by
  rw [liftR, subst_subst]; exact subst_of_val (β.val_read O q)

/-- The operators of the calls on strings. -/
noncomputable abbrev krausS := (carve β E).kraus (β := E.Tab) (RY := fun _ : S.SymQ => S.P.F) hD O
  fun y (u : Unit) => PMF.pure (G y, u)

variable {ρ : ∀ q : Z.Q, Comp Bq (RB Bq A) (Z.R q)} {F : ∀ q, Z.R q}
  (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F q))

include hρ in
theorem wp_lowerS {α} (c : S.SymM α) (L f ψ) :
    wp ((lowerS E ρ c).sim (krausS β E hD O G) (L, ())) f ψ =
      Ex (c.eval (joinH (fun q => F (.inl q)) G)) fun a => f (a, L, ()) ψ := by
  induction c with
  | pure a => exact (ex_pure a fun a => f (a, L, ()) ψ).symm
  | sample p c ih => exact (ex_congr _ fun b _ => ih b).trans (ex_bind ..).symm
  | query x c ih =>
    simp only [lowerS] at ih
    rcases x with q | y
    · simp only [lowerS, subst_query, wp_sim_bind, Carve.wp_reads]
      erw [hρ]
      exact ih _
    · simp only [lowerS, subst_query, wp_sim_bind, TProg.call, sim_ask, Carve.kraus, wp_map, wp_coin,
        ex_pure]
      exact ih _

variable (ρ) in
/-- The forger's calls as Kraus programs. -/
noncomputable abbrev kStr := killed (serveS β E ρ (M := M) k) (krausS β E hD O G)

include hρ in
theorem val_playS (B) : (carve β E).val hD O G (playR β E ρ k B) =
    wp (B.sim (kStr β E hD O G k ρ) (⟨fun _ => 0, fun _ _ => none⟩, [], ()))
      (Quantum.out fun o => finalAt k (fun q => F (.inl q)) G o.1 o.2.1) (start _ _) := by
  rw [Carve.val, playR, wp_sim_bind, ← wp_killed]
  refine congrArg (wp _ · _) ?_
  funext o φ
  rcases o with ⟨_ | ⟨fg, s⟩, L, u⟩
  · simp [Quantum.out]
  · simp only [Option.elim_some, Quantum.out, finalAt]
    split_ifs
    · rw [wp_lowerS β E hD O G hρ, ← ex_mul_const]; rfl
    · simp [Quantum.out]

variable {β E hD O G k} (s : S.WState) (L : Log E.T fun _ => E.D)

theorem kStr_query (q f ψ) : wp (kStr β E hD O G k ρ (.inl (.inl (.query q))) (s, L, ())) f ψ =
    f ((), s, L, ()) (cquery L (((carve β E).mixed hD q).q O) ψ) := by
  simp only [wp_killed_step, serveS, wp_sim_map, TProg.call, sim_ask, Carve.kraus, wp_map, wp_apply]
  rfl

theorem kStr_read (q f ψ) : wp (kStr β E hD O G k ρ (.inl (.inr q)) (s, L, ())) f ψ =
    wp (((readS β E ρ q).subst (atR O)).sim cread L) (fun o => f (o.1, s, o.2, ())) ψ := by
  simp only [wp_killed_step, serveS, wp_sim_map, Carve.wp_reads]; rfl

theorem kStr_hash (q f ψ) : wp (kStr β E hD O G k ρ (.inr (.hash q)) (s, L, ())) f ψ =
    wp (((readS β E ρ (.inr (.inl q))).subst (atR O)).sim cread L)
      (fun o => f (o.1, s, o.2, ())) ψ := by
  simp only [wp_killed_step, serveS, wp_sim_map, Carve.wp_reads]; rfl

include hρ in
theorem kStr_check (tag i o f ψ) :
    wp (kStr β E hD O G k ρ (.inr (.check tag i o)) (s, L, ())) f ψ =
    Ex (gAt k (fun q => F (.inl q)) G (.inr (.check tag i o)) s)
      fun r => f (r.1, r.2, L, ()) ψ := by
  simp only [wp_killed_step, serveS, wp_sim_map, wp_lowerS β E hD O G hρ]; rfl

include hρ in
theorem kStr_eval (tag req f ψ) :
    wp (kStr β E hD O G k ρ (.inr (.eval tag req)) (s, L, ())) f ψ =
    (S.H.toH (F (.inl (.inl (.ht k.kid tag))))).elim (f (none, s, L, ()) ψ) fun h =>
      wp ((E.check (fun q => ρ (.inl (.inr (.inl q)))) ⟨k.kid, tag, h, req.ct⟩ k.full req.π).sim
        (krausS β E hD O G) (L, ())) (fun o φ =>
        o.1.elim 0 fun w => w.elim (f (none, s, o.2) φ) fun w =>
          Ex (gAt k (fun q => F (.inl q)) G (.inr (.eval tag req.ct w)) s)
            fun r => f (r.1, r.2, o.2) φ) ψ := by
  simp only [wp_killed_step, serveS, wp_sim_bind, Carve.wp_reads]
  erw [hρ]
  change wp (Comp.sim _ (match S.H.toH (F (.inl (.inl (.ht k.kid tag)))) with
    | some h => _ | _ => _) _) _ _ = _
  cases S.H.toH (F (.inl (.inl (.ht k.kid tag)))) with
  | none => rfl
  | some h =>
    simp only [wp_sim_bind, Option.elim_some]
    refine congrArg (wp _ · ψ) ?_
    funext o φ
    rcases o with ⟨_ | _ | w, L', u⟩
    · rfl
    · rfl
    · simp only [wp_sim_map, Option.elim_some]
      erw [wp_lowerS β E hD O G hρ]; rfl

end Seeding
end Sylvanite
