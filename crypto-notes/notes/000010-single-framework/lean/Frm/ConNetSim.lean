import Frm.ConNetSimAct
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Sig
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY)

noncomputable def lrA : Step (LR Pt In X Y HX HY) (WA Pt In X V Y HX) (WC Pt In X Y HY) := (lateR S early P Z f uY).adv
noncomputable def srS (v0 : V) (t : WSt Pt In X V Y) (q : WA Pt In X V Y HX) :
    VP Pt In X V Y HX HY (WC Pt In X Y HY × WSt Pt In X V Y) := (simRounds S early P Z.μ f v0).step t q
theorem late_adv (v0 : V) {u t c} (r : LRel S early P f u (t, c)) (q) (g) (g' : (WC Pt In X Y HY × WSt Pt In X V Y) × _ → Rat)
    (hf : ∀ o u t c, LRel S early P f u (t, c) → g (o, u) ≤ g' ((o, t), c)) :
    (lrA S early P Z f uY u q).E g ≤ ((srS S early P Z f v0 t q).run (lcA S P Z f uY) c).E g' := by
  cases r with
  | mk F kk key gv ap τ pre st kc a0 ha hg fi li =>
  have keep := fun o => hf o _ _ _ (.mk F kk key gv ap τ pre st kc a0 ha hg fi li)
  rcases q with ⟨i, q⟩ | d | c | z | z
  · cases key with
    | none =>
      obtain rfl := hg rfl
      simp only [lrA, lateR, srS, simRounds, List.not_mem_nil, and_false, if_false]
      exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
    | some k =>
      obtain ⟨a, x⟩ := k
      obtain rfl := ha _ rfl
      simp only [lrA, lateR, srS, simRounds]
      split
      · next c =>
        rw [E_map, E_run_map]
        exact act_sim S early P Z f uY fi li c.1 c.2 q _ _ fun o u t c r => hf _ u t c r
      · exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
  · cases key with
    | none =>
      cases d <;> simp only [lrA, lateR, srS, simRounds, Option.map_none]
      case name a =>
        rw [lc_net]; simp only [lateNet, RA.under, E_map, E_ret]
        exact E_mono _ fun x => hf _ _ _ _ (.mk F kk (some (a, x)) gv ap τ pre st kc a (fun _ e => by cases e; rfl) nofun fi li)
      all_goals exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
    | some k =>
      obtain ⟨a, x⟩ := k
      obtain rfl := ha _ rfl
      cases d <;> simp only [lrA, lateR, srS, simRounds, Option.map_some]
      case name a => exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
      case pub =>
        rw [lc_net]; simp only [lateNet, RA.under, E_pure, E_ret, imgSplit, S.lin]
        exact keep _
      case give i =>
        rw [lc_net]; simp only [lateNet, RA.under, E_pure, E_ret]
        exact hf _ _ _ _ (.mk F kk (some (a0, x)) (i :: gv) ap τ pre st kc a0 ha nofun
          (fi.mono (fun _ => List.mem_cons_of_mem _) fun _ e => e) li)
  · exact le2 (E_pure _ _) (E_ret _ _ _ _) (hf _ _ _ _ (.mk _ kk key gv ap τ _ st kc a0 ha hg (fi.commit c) (li.commit _ c.2)))
  · exact le2 (E_pure _ _) (E_ret _ _ _ _) (keep _)
  · simp only [lrA, lateR, srS, simRounds]
    rw [E_ask, lc_hash, E_map, E_map]
    exact E_mono _ fun r => le2 rfl (E_ret _ _ _ _) (hf _ _ _ _ (.mk F kk key gv ap r.2 pre st kc a0 ha hg fi li))

theorem late_late (v0 : V) : Le 0 (lateR S early P Z f uY) ((simRounds S early P Z.μ f v0).on (lateC S P Z f uY)) := by
  refine Le.of_sim (R := lateR S early P Z f uY) (R' := (simRounds S early P Z.μ f v0).on (lateC S P Z f uY)) (LRel S early P f)
    (fun g g' hf _ => ?_) (fun u v q r g g' hf _ => ?_) fun u v q r g g' hf _ => ?_
  · refine le2 (E_pure _ _) ((E_map _ _ _).trans (E_pure _ _)) (hf _ _ ?_)
    exact .mk {} _ none [] [] [] (fun _ => v0) (fun _ _ => .idle) _ _ nofun (fun _ => rfl)
      ⟨fun _ _ c => absurd rfl c, nofun, nofun, nofun, fun _ => nofun, nofun⟩ ⟨nofun, nofun, nofun, fun _ _ => .inl fun _ _ => rfl⟩
  · cases r with
    | mk F kk key gv ap τ pre st kc a0 ha hg fi li =>
    refine le2 rfl (E_map _ _ _) ?_
    cases q <;> dsimp only [lateR, lateC]
    case hash z =>
      exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun r => hf _ _ _ (.mk F kk key gv ap r.2 pre st kc a0 ha hg fi li))
    case approve b =>
      exact le2 (E_pure _ _) (E_pure _ _) (hf _ _ _ (.mk F kk key gv (b :: ap) τ pre st kc a0 ha hg
        (fi.mono (fun _ e => e) fun _ => List.mem_cons_of_mem _) li))
    case key i =>
      refine le2 (E_pure _ _) (E_pure _ _) ?_
      rw [Option.map_map]
      exact hf _ _ _ (.mk F kk key gv ap τ pre st kc a0 ha hg fi li)
  · obtain ⟨t, c⟩ := v
    exact le2 rfl (E_wrap (srS S early P Z f v0) (lcA S P Z f uY) t c q g')
      (late_adv S early P Z f uY v0 r q g _ fun o u t c r => hf o u (t, c) r)

end Frm.Con
