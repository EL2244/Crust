import Frm.KeyRelBad
import Frm.KeyPoolEx
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt Tw : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (τ : Tw → X)

/-- Take c τ w off the response. -/
def untweak (B : Y → Prog HX HY ((Tw × In) × Y × X)) (y : Y) : Prog HX HY ((Tw × In) × Y × X) :=
  (B y).bind fun o => .ask (S.enc (y + S.φ (τ o.1.1)) o.2.1 o.1.2) fun h => .ret (o.1, o.2.1, o.2.2 + smul (-S.chal h) (τ o.1.1))
/-- **A key-only forgery under a tweak** is, with one more call of H, a key-only forgery under the key itself, for the scheme whose
messages are pairs of tweak and message. -/
theorem koBy_tweak (uY : List HY) (B) : koBy (S.tweaked τ) (S.vfD (Pt := Pt) τ) uY B = ko (S.tweaked τ) uY (untweak S τ B) := by
  refine E_congr _ fun x => ?_
  unfold Pr untweak
  rw [E_out, E_out]
  simp only [E_pure, E_run_bind, Key.relVf, Key.shiftKey, Sigma.vf, Sigma.tweaked, E_ask, E_ret]
  refine E_congr _ fun r => ?_
  have t : ∀ h, (S.φ r.1.2.2 = r.1.2.1 + smul (S.chal h) (S.φ x + S.φ (τ r.1.1.1))) ↔
      S.φ (r.1.2.2 + smul (-S.chal h) (τ r.1.1.1)) = r.1.2.1 + smul (S.chal h) (S.φ x) := fun h => by
    rw [derived_test S (S.φ x) _ _ (τ r.1.1.1), Mac.mac_true]
  cases d : look r.2 (S.enc (S.φ x + S.φ (τ r.1.1.1)) r.1.2.1 r.1.1.2) with
  | some h => simp only [E_lazy_some d]; exact congrArg ind (decide_eq_decide.2 (t h))
  | none =>
    have l : ∀ h, look ((S.enc (S.φ x + S.φ (τ r.1.1.1)) r.1.2.1 r.1.1.2, h) :: r.2) (S.enc (S.φ x + S.φ (τ r.1.1.1)) r.1.2.1 r.1.1.2) =
      some h := fun h => if_pos rfl
    simp only [E_lazy_none d, E_lazy_some (l _)]
    exact E_congr _ fun h => congrArg ind (decide_eq_decide.2 (t h))

/-- After the run, the party named in the result outputs its key, and the verifier under the derived key tests the result. -/
noncomputable def thenVf (o : Pt × (Tw × In) × Y × X) : Prog (SeedQ Pt (Tw × In) HX X Y) (SeedA Pt (Tw × In) HY X Y) Bool :=
  .ask (.inl (.key o.1)) fun a => match a with | .inl (.key (some p)) => viaHash (S.vfD τ p o.2.1 o.2.2) | _ => .ret false
/-- **The protocol of tweaked_engine signs**: it opens z = k + d + c x, and z + c τ w passes the verifier under the derived key. The
session takes four activations and one more call of H. -/
theorem tweaked_signs (hg : S.gen.mass = 1) (hu : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (w : Tw) (m : In) (P : Pol Pt)
    (Q : List Pt → Prop) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : i ∈ W) (one : ∀ j ∈ W, P.cor j = false → j = i)
    (ok : P.ok W) (hQ : Q W) :
    (((seedRun S τ i W w w m).bind (thenVf S τ)).out
      (scheme (seeded (S.tweaked τ)) P uY ((box (Key.linBox K P.cor Q)).on (src (S.tweaked τ) even 2))).sys).Pr id = 1 := by
  have a0 : Lin K [] fun _ : Nat → X => ((0, 0) : Y × X) := ⟨fun _ _ r => Prod.ext (zero_lin r) (zero_lin r), fun _ _ _ => rfl⟩
  have a1 : Lin K [0, 1, 2] fun v : Nat → X => ((0, v 2) : Y × X) := lin_seed 0
  have a2 : ∀ c : K, Lin K [0, 1, 2] fun v : Nat → X => ((0, v 1 + v 2 + smul c (v 0)) : Y × X) := lin_resp' 0
  have fin : ∀ (x k d : X) (c : K), S.φ (k + d + smul c x + smul c (τ w)) = S.φ k + S.φ d + smul c (S.φ x + S.φ (τ w)) :=
    fun x k d c => by rw [Mod.add_assoc (K := K), ← Mod.smul_add, S.lin, phi_add, phi_add]
  have al : ∀ c r v l a, (∀ j ∈ W, P.cor j = false → BSt.Asked (Pb := Pub Pt Y) (L := Lab Nat (Tw × In))
      (X := X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ j r) ↔ True :=
    fun _ _ v _ _ => iff_true_intro fun j a b => ⟨v, one j a b ▸ List.mem_cons_self⟩
  have as : ∀ c r v l a, BSt.Asked (Pb := Pub Pt Y) (L := Lab Nat (Tw × In))
      (X := X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ i r ↔ True := fun _ _ v _ _ => iff_true_intro ⟨v, List.mem_cons_self⟩
  unfold Pr
  rw [E_out]
  simp only [scheme, src, oracle, iid, E_map, E_bind, E_pure]
  refine (E_congr _ fun x => (E_congr _ fun k => (E_congr _ fun d => ?_).trans (mass_unif hu)).trans (mass_unif hu)).trans hg
  simp [thenVf, seedRun, srcCall, deliver, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, hi, Prg.name, seeded, infos,
    box, call, read1, inL, inR, Cache.keep, ok, hW, Approved, advance, HP.prog, opn, Sigma.tweaked, shown, even,
    look, Key.linBox, hQ, a0, a1, a2, readAll, lazy, Key.relVf, Sigma.vf, Key.shiftKey, viaHash, Cache.val, al, as, fin, ind]
  exact mass_unif hY
/-- The budgets of tweaked_engine count this session: four activations, and one call of H besides. -/
theorem seedRun_budget (i : Pt) (W : List Pt) (w w' : Tw) (m : In) :
    Budget tH (seedRun S τ i W w w' m) 5 ∧ Budget tA (seedRun S τ i W w w' m) 4 ∧
      ¬ Budget tH (seedRun S τ i W w w' m) 4 ∧ ¬ Budget tA (seedRun S τ i W w w' m) 3 := by
  let s : SeedA Pt (Tw × In) HY X Y := .inr (.inr (.inl (.inr none)))
  let l : SeedA Pt (Tw × In) HY X Y := .inr (.inr (.inl (.inl (.log [(i, ⟨(0, (w, m), 0), [], [], fun _ => 0⟩, 0)]))))
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · simp only [seedRun, srcCall, deliver]
    repeat first | exact budget_fail _ _ | exact trivial | refine ⟨by simp [tH], fun _ => ?_⟩ | split | dsimp only
  · simp only [seedRun, srcCall, deliver]
    repeat first | exact budget_fail _ _ | exact trivial | refine ⟨by simp [tA], fun _ => ?_⟩ | split | dsimp only
  · exact absurd (((((((((((((((((h.2 s).2 s).2 s).2 s).2 s).2 s).2 s).2 s).2 l).2 s).2 s).2 l).2 s).2 s).2 l).2 s).2 s).1 (by simp [tH])
  · exact absurd ((((((((((((((((h.2 s).2 s).2 s).2 s).2 s).2 s).2 s).2 s).2 l).2 s).2 s).2 l).2 s).2 s).2 l).2 s).1 (by simp [tA])
end Frm.Sig
