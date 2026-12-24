import Frm.ConWitWin
import Frm.KeyRelGame
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Con
open Frm.Mod (smul)
variable {Pt In K X Y HX HY Tw A C : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (τ : Tw → X)

/-- Ask the signer under the key itself, with the offset 0, and add c τ w. -/
def simOff : Simu (FA Pt (Tw × In) HX) (FC Pt (Sig.Pub Pt Y) (Tw × In) (Y × X) HY) (OA Pt (Tw × In) Y HX) (OC Pt (Tw × In) X Y HY) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .hash x => (call (.hash x)).map fun c => (match c with | .y h => .y h | _ => .unit, ())
    | .appr => (call .appr).map fun c => (match c with | .appr l => .appr l | _ => .unit, ())
    | .pub => (call .pub).map fun c => (match c with | .pub y => .pub (.key y) | _ => .unit, ())
    | .give i => (call (.give i)).map fun _ => (.unit, ())
    | .eval m => .ask .pub fun y => .ask (.sign m 0) fun s => match y, s with
      | .pub y, .sig r z => (call (.hash ((S.tweaked τ).enc y r m))).map fun c =>
          (match c with | .y h => .out (r, z + smul (S.chal h) (τ m.1)) | _ => .unit, ())
      | _, _ => Prog.fail
theorem related_offs (P : Pol Pt) (uY : List HY) :
    Realizes 0 ((related K S.alg τ).res P true uY) (simOff S τ) (offs (S.tweaked τ) P uY) := by
  refine Le.of_map (R := (related K S.alg τ).res P true uY) (R' := (simOff S τ).on (offs (S.tweaked τ) P uY)) (fun s => ((), s))
    (fun G => (E_map _ _ _).trans rfl) (fun ⟨x, t, l, g⟩ q G => (E_map _ _ _).trans (by
      cases q <;> simp only [offs, Alg.res, E_map, E_pure] <;> rfl))
    fun ⟨x, t, l, g⟩ q G => ?_
  refine (E_wrap _ _ _ _ _ _).trans ?_
  cases q with
  | eval m =>
    simp only [simOff, offs, Alg.res, E_ask, E_pure]
    split
    · simp only [related, Sig.Sigma.alg, Sig.Sigma.tweaked, E_bind, E_map, E_run_map, E_call, E_coin, E_ask, E_ret, add_zero K]
      refine E_congr _ fun k => ?_
      rw [Sig.phi_add]
      exact (Ev.E_again t _ fun h r => G (.out (S.φ k, k + smul (S.chal h) x + smul (S.chal r.1) (τ m.1)), ((), (x, r.2, l, g)))).trans
        <| E_congr _ fun r => by rw [Mod.smul_add, Mod.add_assoc (K := K)]; rfl
    · simp only [E_zero_dist]
  | _ => simp only [simOff, offs, Alg.res, E_run_map, E_call, E_map, E_pure] <;> rfl

/-- Take c τ w off the response of the forgery. -/
def takeOff (T : Prog (OQ Pt (Tw × In) Y HX) (OB Pt (Tw × In) X Y HY) (Pt × (Tw × In) × Y × X)) :
    Prog (OQ Pt (Tw × In) Y HX) (OB Pt (Tw × In) X Y HY) (Pt × (Tw × In) × Y × X) :=
  T.bind fun o => .ask (.inr .pub) fun y => match y with
    | .inr (.pub y) => .ask (.inr (.hash ((S.tweaked τ).enc y o.2.2.1 o.2.1))) fun h => match h with
      | .inr (.y h) => .ret (o.1, o.2.1, o.2.2.1, o.2.2.2 + smul (-S.chal h) (τ o.2.1.1))
      | _ => Prog.fail
    | _ => Prog.fail
theorem forge_takeOff (P : Pol Pt) (uY : List HY) (T) :
    forge P true (S.vfD τ) (offs (S.tweaked τ) P uY) T ≤ forge P true (S.tweaked τ).vf (offs (S.tweaked τ) P uY) (takeOff S τ T) := by
  rw [Con.forge_run, Con.forge_run]
  refine E_mono _ fun s => ?_
  unfold takeOff
  rw [E_run_bind]
  refine E_mono _ fun ⟨⟨i, m, R, z⟩, l, x, t, ap, g⟩ => ?_
  simp only [E_ask, E_wrap, note, offs, E_map, E_pure, E_ret, Ev.last]
  by_cases c : i ∈ g
  · simp only [if_pos c]
    by_cases d : P.Signed true l m
    · simp only [if_pos d, E_ret]; exact E_nonneg _ fun _ => Rat.le_refl
    · simp only [if_neg d, relVf, shiftKey, Sig.Sigma.vf, Sig.Sigma.tweaked, viaHash, E_ask, E_map, E_ret]
      refine le_of_eq' (Eq.trans (E_congr _ fun r => congrArg ind (decide_eq_decide.2 ?_))
        (Ev.E_again t _ fun h r => ind (decide (S.φ (z + smul (-S.chal h) (τ m.1)) = R + smul (S.chal r.1) (S.φ x)))).symm)
      rw [Sig.derived_test S (S.φ x) _ _ (τ m.1), Mac.mac_true]
  · simp only [if_neg c, E_ret]; exact E_nonneg _ fun _ => Rat.le_refl

variable {S τ}
/-- **A bound on the related-key game of Fiat–Shamir signatures whose challenge names the derived key.** Against any system that
realizes the signer under related keys, with qH calls of H and qS signatures, a forgery under a derived key is a key-only forgery. -/
theorem related_ko {p δ : Rat} (F : S.Fit p) (hτ : ∀ w w', S.φ (τ w) = S.φ (τ w') → w = w')
    (hy : ∀ y y' r r' m m', S.enc y r m = S.enc y' r' m' → y = y') (P : Pol Pt) (uY : List HY)
    {R : Res (SH Pt (Tw × In) HX) (SB (Sig.Pub Pt Y) HY) A C} {σ} (h : Realizes δ R σ ((related K S.alg τ).res P true uY)) (T)
    {qH qS : Nat} (bH : Budget Ev.tHash (σ.absorb T) qH) (bS : Budget Ev.tEval (σ.absorb T) qS) :
    forge P true (S.vfD τ) R T ≤
      Sig.ko (S.tweaked τ) uY (toKoO (S.tweaked τ) uY (takeOff S τ ((simOff S τ).absorb (σ.absorb T)))) +
        (qS * (qH + qS + 1 + qS) : Nat) * p + δ := by
  have a := Ev.forge_mono P true (S.vfD τ) h T
  rw [Ev.forge_absorb] at a
  have b := Ev.forge_mono P true (S.vfD τ) (related_offs S τ P uY) (σ.absorb T)
  rw [Ev.forge_absorb] at b
  have c := forge_takeOff S τ P uY ((simOff S τ).absorb (σ.absorb T))
  have sum : ∀ {α : Type} (U : Prog (Ev.TQ Pt (Tw × In) HX) (Ev.TA Pt (Sig.Pub Pt Y) (Tw × In) (Y × X) HY) α) a b,
      Budget Ev.tHash U a → Budget Ev.tEval U b → Budget (fun q => Ev.tHash q + Ev.tEval q) U (a + b) := fun U => by
    induction U with
    | ret => exact fun _ _ _ _ => trivial
    | ask q k ih => exact fun a b u v => ⟨Nat.add_le_add u.1 v.1, fun y => (ih y _ _ (u.2 y) (v.2 y)).mono (by have := u.1; have := v.1; dsimp only; omega)⟩
    | coin d k ih => exact fun a b u v y s => ih y _ _ (u y s) (v y s)
  have off : ∀ (c : OQ Pt (Tw × In) Y HX → Nat) (z : Nat), c (.inr .pub) = 0 → (∀ x, c (.inr (.hash x)) ≤ z) →
      ∀ U n, Budget c U n → Budget c (takeOff S τ U) (n + z) := fun c z c0 c1 U n u =>
    Budget.bind u fun o => ⟨by omega, fun y => by
      rw [c0]; dsimp only; split
      · exact ⟨c1 _, fun h => by dsimp only; split; trivial; exact budget_fail _ _⟩
      · exact budget_fail _ _⟩
  have b1 : Budget oH ((simOff S τ).absorb (σ.absorb T)) (qH + qS) :=
    Simu.Cost.absorb (fun _ q => by
      cases q with
      | eval m => exact ⟨Nat.zero_le _, fun y => ⟨Nat.zero_le _, fun s => by
          dsimp only; split
          · exact ⟨Nat.le_refl _, fun _ => trivial⟩
          · exact budget_fail _ _⟩⟩
      | _ => exact ⟨Nat.le_refl _, fun _ => trivial⟩) (fun x => by cases x <;> exact Nat.le_refl _) (sum _ _ _ bH bS)
  have b2 : Budget oS ((simOff S τ).absorb (σ.absorb T)) qS :=
    Simu.Cost.absorb (fun _ q => by
      cases q with
      | eval m => exact ⟨Nat.zero_le _, fun y => ⟨Nat.le_refl _, fun s => by
          dsimp only; split
          · exact ⟨Nat.le_refl _, fun _ => trivial⟩
          · exact budget_fail _ _⟩⟩
      | _ => exact ⟨Nat.le_refl _, fun _ => trivial⟩) (fun x => by cases x <;> exact Nat.le_refl _) bS
  have d := offs_ko uY (Sig.tweaked_fit F hτ hy) P _ (off oH 1 rfl (fun _ => Nat.le_refl _) _ _ b1)
    (off oS 0 rfl (fun _ => Nat.le_refl _) _ _ b2)
  simp only [Nat.add_zero] at d
  grind
end Frm.Key
