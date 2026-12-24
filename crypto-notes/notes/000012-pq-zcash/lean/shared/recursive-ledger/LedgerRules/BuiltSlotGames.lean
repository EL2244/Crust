import LedgerRules.BuiltSlotLaws
import LedgerRules.SortingFormGames
/-! The games on the built slot hB, every order. -/
namespace LedgerRules.ChainCircuits.Nd
open Safe List
variable {P : Par} {two em : Bool} {d m R : Nat} {cap : Option Nat}
theorem games_blt [Flo P (hQuad P two true d m R)] (h : P.QuadOk two true d m R) (mde) (g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync])
    (f : g = .refee → mde = .fresh ∨ cap = none) : LedgerRules.Solo (node P (hB P two d m R) em cap) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ keyAt (Hs := (hB P two d m R)) (open_blt nv) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := duties_blt h t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  rcases cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em cap _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) (Variants.lvV.prof cap) law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl
    · exact Variants.PrivateDiskNode.run_prune (Variants.lvV.prof cap) h.ok law dp pl vp knows_sym r
    · exact Variants.PrivateDiskNode.no_canon ev i
    · exact Variants.PrivateDiskNode.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.PrivateDiskNode.run_wf knows_sym pl vp h.ok law.toSound r)
    · exact absurd (by decide) hg
  · exact absurd rfl k
  · exact X.StolenDisk.refee_PS (X.arch_faithful _ P _) (f rfl) h.ok nv (fun _ _ => ⟨DomainTagNumber.fin, _, .inr (by decide), rfl⟩)
      (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u; cases g <;> decide) hg
end LedgerRules.ChainCircuits.Nd
namespace LedgerRules.ChainCircuits.Vw
open Safe List
open Nd (duties_end sym_ends)
variable {P : Par} {two em : Bool} {d m R : Nat}
theorem games_blt [Flo P (hQuad P two true d m R)] (h : P.QuadOk two true d m R) (mde) (g) (hg : g ∉ [.delegAll, .order, .syncList, .sync]) :
    LedgerRules.Solo (nodeC P (hB P two d m R) em) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ keyAt (Hs := (hB P two d m R)) (open_blt nv) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := duties_blt h t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  by_cases z : g = .agg
  · exact z ▸ Variants.PartlessAgg.no_aggV (N := .plain law.toSound nv) ev law vp pl
      (sync_blt h t).kept.1 knows_sym r ⟨nc_sym lt _, ev.num, h.ok⟩
  rcases cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) Variants.lvV law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl
    · exact Variants.RecursiveViewGames.run_prune Variants.lvV h.ok law dp pl vp knows_sym r
    · exact Variants.RecursiveViewGames.no_canon ev i
    · exact Variants.RecursiveViewGames.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.RecursiveViewGames.run_wf knows_sym pl vp h.ok law.toSound r)
    · exact absurd (by decide) hg
  · exact absurd rfl k
  · exact X.refee_V (X.arch_faithful _ P _) h.ok nv (fun _ _ => ⟨DomainTagNumber.fin, _, .inr (by decide), rfl⟩)
      (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u z; cases g <;> decide) hg
end LedgerRules.ChainCircuits.Vw
namespace LedgerRules.ChainCircuits.BuiltSlotGames
open Safe List
open Nd (duties_end sym_ends)
variable {P : Par} {two em : Bool} {d m R : Nat}
attribute [local instance] endOrd
theorem games_blt [Flo P (hQuad P two true d m R)] (h : P.QuadOk two true d m R) (mde) (g) (hg : g ∉ [.delegAll, .order]) :
    LedgerRules.Solo (@nodeS endOrd P (hB P two d m R) em) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ keyAt (Hs := (hB P two d m R)) (open_blt nv) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := duties_blt h t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  by_cases z : g = .agg
  · exact z ▸ Variants.PartlessAgg.no_aggL (N := .plain law.toSound nv) ev law vp pl
      (sync_blt h t).kept.1 knows_sym r ⟨nc_sym lt _, ev.num, h.ok⟩
  rcases cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) Variants.lvL law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl | rfl
    · exact Variants.ServiceViewGames.run_prune Variants.lvL h.ok law dp pl vp knows_sym r
    · exact Variants.ServiceViewGames.no_canon ev i
    · exact Variants.ServiceViewGames.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.ServiceViewGames.run_wf knows_sym pl vp h.ok law.toSound r)
    all_goals exact (Variants.ServiceViewGames.no_sync (N := .plain law.toSound nv) Variants.lvL knows_sym pl (sync_blt h t).ended ev law (dl _) vp h.live.dI h.live.n h.live.win ⟨nc_sym lt _, ev.num, h.ok⟩ i
      (Variants.ServiceViewGames.run_wf knows_sym pl vp h.ok law.toSound r) (Subset.refl _) (by decide))
  · exact absurd rfl k
  · exact X.refee_L (X.arch_faithful _ P _) h.ok nv (fun _ _ => ⟨DomainTagNumber.fin, _, .inr (by decide), rfl⟩)
      (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u z; cases g <;> decide) hg
end LedgerRules.ChainCircuits.BuiltSlotGames
#print axioms LedgerRules.ChainCircuits.Nd.games_blt
#print axioms LedgerRules.ChainCircuits.Vw.games_blt
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.games_blt
