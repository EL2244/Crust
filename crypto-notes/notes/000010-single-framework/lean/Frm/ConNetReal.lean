import Frm.ConNetSim
import Frm.ConNetRealAct
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY)

noncomputable def lH : Step (LR Pt In X Y HX HY) (SH Pt In HX) (SB (Pub Pt Y) HY) := (lateR S early P Z (id : Y → Y) uY).hon
noncomputable def lStep : Step (LR Pt In X Y HX HY) (SH Pt In HX ⊕ WA Pt In X V Y HX) (SB (Pub Pt Y) HY ⊕ WC Pt In X Y HY) :=
  (lateR S early P Z f uY).sys.step
theorem ls_hon (u q G) : (lStep S early P Z f uY u (.inl q)).E G = (lH S early P Z uY u q).E fun r => G (.inl r.1, r.2) := E_map _ _ _
theorem ls_adv (u q G) : (lStep S early P Z f uY u (.inr q)).E G = (Con.lrA S early P Z f uY u q).E fun r => G (.inr r.1, r.2) := E_map _ _ _

theorem rounds_step {u : LR Pt In X Y HX HY} {l fx} (h : NInv u l fx) (q) (F F')
    (hf : ∀ o u' l' fx', NInv u' l' fx' → (mixN S fx' l').E (fun n => F (o, fillN S u' n)) ≤ F' (o, u')) :
    (mixN S fx l).E (fun n => (rStep S early P Z f uY (fillN S u n) q).E F) ≤ (lStep S early P Z f uY u q).E F' := by
  have keep := fun o => hf o u l fx h
  rcases q with (x | a | i) | ⟨i, x⟩ | d | c | z | x
  · refine le2 ((E_congr _ fun n => rs_hash S early P Z f uY _ _ _ _ _ x F).trans (E_comm _ (lazy uY u.τ x) _))
      (ls_hon S early P Z f uY u _ _) ?_
    simp only [lH, lateR]
    refine le2 rfl (E_map _ _ _) (E_mono _ fun r => ?_)
    exact hf _ { u with τ := r.2 } l fx (h.same rfl rfl (.inl rfl))
  · refine le2 (E_congr _ fun n => (rs_appr S early P Z f uY _ _ a _ F).trans (by rw [fillP_cons]))
      ((ls_hon S early P Z f uY u _ _).trans (E_pure _ _)) ?_
    exact hf _ { u with appr := a :: u.appr } l fx (h.same rfl rfl (.inl rfl))
  · refine le2 (E_congr _ fun n => rs_key S early P Z f uY _ _ i _ F) ((ls_hon S early P Z f uY u _ _).trans (E_pure _ _)) ?_
    have : ((share S Z (u.key, u.given) i).map fun k => Pub.key k.1.1 : Option (Pub Pt Y)) =
        if i ∈ u.given then u.key.map fun k => .key (S.φ k.2) else none := by
      unfold share; dsimp only; split <;> cases u.key <;> rfl
    rw [this]; exact keep _
  · rw [ls_adv]
    cases e : u.key with
    | none =>
      simp only [Con.lrA, lateR, e]
      exact le2 (E_congr _ fun n => rs_no S early P Z f uY _ _ i x _ F (.inr (by simp [share, e]))) (E_pure _ _) (keep _)
    | some k =>
      simp only [Con.lrA, lateR, e]
      split
      · next c =>
        refine le2 (E_congr _ fun n => rs_act S early P Z f uY _ _ i x
          ((imgSplit S Z.μ).pub k.1 k.2, (imgSplit S Z.μ).sh k.1 k.2 i) _ F (by simp [c.1]) (by simp [share, e, c.2])) (E_map _ _ _) ?_
        exact act_late S early P Z f uY h k.1 k.2 i (fun r => F (.inr (.inl r.1), r.2)) (fun r => F' (.inr (.inl r.1), r.2))
          (fun o => hf (.inr (.inl o))) x
      · next c =>
        refine le2 (E_congr _ fun n => rs_no S early P Z f uY _ _ i x _ F ?_) (E_pure _ _) (keep _)
        cases w : P.cor i with
        | true => exact .inl rfl
        | false => exact .inr (if_neg fun z => c ⟨w, z⟩)
  · rw [ls_adv]
    refine le2 (E_congr _ fun n => rs_deal S early P Z f uY _ _ d _ F) rfl ?_
    obtain ⟨Fr, kk, key, gv, ap, τ⟩ := u
    cases key with
    | none =>
      cases d with
      | name a =>
        simp only [nmA, named, Con.lrA, lateR, imgSplit]
        refine le2 ((E_congr _ fun n => E_map _ _ _).trans (E_comm _ _ _)) (E_map _ _ _) (E_mono _ fun x => ?_)
        exact hf _ ⟨Fr, kk, some (a, x), gv, ap, τ⟩ l fx (h.same rfl rfl (.inl rfl))
      | _ => exact le2 (E_congr _ fun n => E_pure _ _) (E_pure _ _) (keep _)
    | some k =>
      cases d with
      | give i =>
        exact le2 (E_congr _ fun n => E_pure _ _) (E_pure _ _) (hf _ ⟨Fr, kk, some k, i :: gv, ap, τ⟩ l fx (h.same rfl rfl (.inl rfl)))
      | _ => exact le2 (E_congr _ fun n => E_pure _ _) (E_pure _ _) (keep _)
  · refine le2 (E_congr _ fun n => rs_com S early P Z f uY _ _ _ _ _ c F) ((ls_adv S early P Z f uY u _ _).trans (E_pure _ _)) ?_
    refine le2 (E_congr _ fun n => ?_) rfl
      (hf _ { u with F := { u.F with cs := u.F.cs ++ [(c.1, some (f c.2))] } } l fx (h.same rfl rfl (.inr ⟨_, _, rfl⟩)))
    simp [fillN, fillC]
  · exact le2 (E_congr _ fun n => rs_log S early P Z f uY _ _ _ _ _ z F) ((ls_adv S early P Z f uY u _ _).trans (E_pure _ _)) (keep _)
  · refine le2 ((E_congr _ fun n => rs_ro S early P Z f uY _ _ _ _ _ x F).trans (E_comm _ (lazy uY u.τ x) _))
      (ls_adv S early P Z f uY u _ _) ?_
    simp only [Con.lrA, lateR]
    refine le2 rfl (E_map _ _ _) (E_mono _ fun r => ?_)
    exact hf _ { u with τ := r.2 } l fx (h.same rfl rfl (.inl rfl))

noncomputable def kapN (m : LR Pt In X Y HX HY × List (CLab Pt In) × Fx Pt In X) : Dist (NS Pt In X Y HX HY) :=
  (mixN S m.2.2 m.2.1).map (fillN S m.1)
theorem E_kapN (m : LR Pt In X Y HX HY × List (CLab Pt In) × Fx Pt In X) (G) :
    (kapN S m).E G = (mixN S m.2.2 m.2.1).E fun n => G (fillN S m.1 n) := E_map _ _ _
/-- A nonce inside a commitment that is not yet opened may be drawn at the opening. -/
theorem rounds_late : Le 0 (rounds S early Z.lam P f uY (named (imgSplit S Z.μ))) (lateR S early P Z f uY) := by
  refine le_late (R := RR S early P Z f uY) (R' := lateR S early P Z f uY) (kapN S)
    (fun m (s : LR Pt In X Y HX HY) => m.1 = s ∧ NInv m.1 m.2.1 m.2.2) (fun _ => True) (fun _ _ _ => trivial)
    (fun g g' hg => ?_) fun m s q h g g' _ hg => ?_
  · refine le2 (rs_init S early P Z f uY g) (E_pure _ _) ?_
    refine le2 ?_ rfl (hg ({ kk := fun _ _ => 0 }, [], fun _ => none) _
      ⟨rfl, List.nodup_nil, fun _ _ => ⟨List.not_mem_nil, rfl⟩, fun _ h => nomatch h⟩)
    refine Eq.symm ((E_kapN S _ g).trans ?_)
    simp only [mixN, prodF, E_pure]; rfl
  · obtain ⟨u, l, fx⟩ := m
    obtain ⟨rfl, h⟩ := h
    exact le2 (E_kapN S _ _) rfl (rounds_step S early P Z f uY h q g g' fun o u' l' fx' i =>
      le2 (E_kapN S (u', l', fx') fun t => g (o, t)).symm rfl (hg o (u', l', fx') u' ⟨rfl, i⟩))

end Frm.Con
