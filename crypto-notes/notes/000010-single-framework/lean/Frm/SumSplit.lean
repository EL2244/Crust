import Frm.SumStd
import Frm.SigStd
namespace Frm.Sig
open Skel Skel.Dist Comp Lean.Grind Frm.Sum
open Frm.Mod (smul)
variable {K X Y In HX HY Pt A C : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (n : Nat)

/-- Open φ k, then c x + μ for the mask μ and the challenge c on the reported commitment, then k − μ. The last two add up to k + c x. -/
def split : Prg Pt (Pub Pt Y) In Nat (X × X) (Y × X) HX HY where
  once := true
  G a := [0, a + 1]
  W a p := match p with | [_, .slot W _] => if a < n then some W else none | _ => none
  next a p m vs := match p, vs with
    | [.key _, _], [] => .ret (some fun v => (S.φ (v (a + 1)).1, 0))
    | [.key y, _], [r] => .ask (S.enc y r.1 m) fun h => .ret (some fun v => (0, (v (a + 1)).2 + smul (S.chal h) (v 0).1))
    | [.key _, _], [_, _] => .ret (some fun v => (0, (v (a + 1)).1 + neg K (v (a + 1)).2))
    | _, _ => .ret none
  o0 := (0, 0)
noncomputable def simSplit (w : Dist X) (_ : Nat) (_ : List (Pub Pt Y)) (_ : In) (o : Y × X) : Prog HX HY (List (Y × X)) :=
  .coin w fun u => .ret [(o.1, 0), (0, u), (0, o.2 + neg K u)]

theorem split_shape : Std.Shape (split (Pt := Pt) S n) some 3 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _ :: _, _ => simp only [split]
  reads a p m vs := by
    simp only [split]
    split
    · intro φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp)]
    · intro y φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp)]
    · intro φ h; cases h

omit [CommRing K] [Mod K X] [Mod K Y] in
theorem val_set {Pb : Type} (x0 : X × X) (c : Cache Pb X) (u : Nat → X) (g : Nat) (t : X) (g' : Nat) :
    ((lift beside (setAt u g t) c).val x0 g').1 = ((lift beside u c).val x0 g').1 ∧
    (g' ≠ g → (lift beside (setAt u g t) c).val x0 g' = (lift beside u c).val x0 g') ∧
    ((c g).isSome → ((lift beside (setAt u g t) c).val x0 g).2 = t ∧ ((lift beside u c).val x0 g).2 = u g) := by
  refine ⟨?_, fun e => ?_, fun h => ?_⟩
  · cases e : c g' <;> simp [Cache.val, lift, beside, e]
  · cases z : c g' <;> simp [Cache.val, lift, beside, z, setAt_ne _ _ e]
  · cases z : c g <;> simp_all [Cache.val, lift, beside]
/-- The second step is masked: it alone among the first two steps reads the mask of its slot. -/
noncomputable def split_masked {w : Dist X} (hw : Flat K w) (x0 : X × X) :
    Masked (split (Pt := Pt) S n) twoSums (each w 0 (n + 1)) beside x0 (w.map (0, ·)) where
  add y δ := (0, y.2 + δ.2)
  sh a k δ u := if a < n ∧ k = 2 then setAt u (a + 1) (δ.2 + u (a + 1)) else u
  mass := (Unif.map_mass _ _).trans hw.mass
  hide y G := by simp only [E_map]; exact hw.shift y.2 fun u => G (0, u)
  pres a k δ G := by
    by_cases c : a < n ∧ k = 2
    · simp only [if_pos c]; exact each_pres hw.mass 0 (Nat.succ_lt_succ c.1) (fun G => hw.shift δ.2 G) G
    · simp only [if_neg c]
  own a p m vs φ h1 h2 h3 c u δ h4 h5 := by
    have lt : a < n := by
      simp only [split] at h5; split at h5
      · split at h5
        · assumption
        · cases h5
      · cases h5
    have sm := (val_set x0 c u (a + 1) (δ.2 + u (a + 1)) 0).2.2
      (pubs_some ((pubs_lift ..).symm.trans h4) _ (by simp [split]))
    simp only [split] at h3; split at h3
    · exact absurd rfl h1
    · cases h3 with | ask y t =>
      cases t
      simp only [List.length_singleton, lt, and_self, if_true, sm.1, sm.2, (val_set x0 c u (a + 1) (δ.2 + u (a + 1)) 0).1]
      rw [Mod.add_assoc (K := K), Mod.add_comm (K := K)]
    · cases h2
    · cases h3
  keep a k δ a' p m vs φ h1 h2 c u := by
    split
    · next z =>
      have v := val_set x0 c u (a + 1) (δ.2 + u (a + 1))
      have ne : 0 < vs.length → a' + 1 ≠ a + 1 := fun l e => by omega
      simp only [split] at h2; split at h2
      · cases h2; simp only [(v _).1]
      · cases h2 with | ask y t => cases t; simp only [(v _).1, (v _).2.1 (ne (by simp))]
      · cases h2; simp only [(v _).2.1 (ne (by simp))]
      · cases h2
    · rfl

theorem split_alg (k μ z : X) : k + z + neg K (μ + z) = k + neg K μ := by
  unfold neg
  rw [Mod.smul_add, Lss.add4 (K := K), Lss.add_neg, Lss.madd_zero]
theorem split_sim {w : Dist X} (hw : Flat K w) (uY : List HY) :
    Std.OutSim (split (Pt := Pt) S n) (padAlg S.alg w) (fun _ => both (unif S.uX) w) mkSlot some 3 uY (simSplit (K := K) w) 0 where
  key _ _ _ _ _ h := by cases h
  slot x a g W m τ _ _ := fun G _ => by
    simp only [Std.trace, split, Std.hbind, Sigma.alg, padAlg, both, mkSlot, HP.prog, Std.two, simSplit, Prog.bind, E_bind, E_map,
      List.nil_append, List.cons_append, Rat.add_zero, E_coin, E_ask, E_ret]
    refine le_of_eq' (E_congr _ fun k => ?_)
    rw [E_comm]
    refine E_congr _ fun r => ?_
    rw [← hw.shift (smul (S.chal r.1) x.1) fun u => G ([(S.φ k, 0), (0, u), (0, k + smul (S.chal r.1) x.1 + neg K u)], r.2)]
    exact E_congr _ fun μ => by rw [Mod.add_comm (K := K) _ μ, split_alg]

variable {w : Dist X} (hw : Flat K w) {uY : List HY} (hY : uY ≠ [])
include hw hY
/-- **Schnorr with a masked step under conditional release**, on any MPC layer for F_sum: the commitment opens as a sum, the masked
response as a sum on the reported commitment, and the rest under the claims. The masks w are uniform on the module of responses. -/
theorem split_cma (P : Pol Pt) (B : BoxPar Pt (X × X) (Y × X)) (hc : B.cor = P.cor) (hB : Reads B)
    (Q' : GReq Pt (Lab Nat In) (X × X) (Y × X) → Prop) {δ : Rat} {R : Res _ _ A C} {σ}
    (h : Realizes δ R σ ((gbox B Q').on
      (withMask (Std.stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) mkSlot n) (each w 0 (n + 1)) beside))) (T) :
    forge P true S.vf (schemeS (split S n) twoSums P uY R) T ≤
      cma S.alg S.vf uY (Ev.toCma (((simAll (split S n) twoSums P B Q' (w.map (0, ·)) σ).comp
        (Std.simStd (split S n) P mkSlot some n (simSplit (K := K) w))).absorb T)) + δ := by
  have := masked_cma (F := S.alg) hw.mass 0 P n hY Rat.le_refl (split_shape S n) (split_sim S n hw uY) rfl B hc hB Q'
    (split_masked S n hw B.x0) h S.vf T
  rwa [Rat.mul_zero, Rat.add_zero] at this

end Frm.Sig
