import LedgerRules.KeptProfileGames
import LedgerRules.NodeOrderWithEnds
/-! Profile E on hQuad read in the order with ends: the games under every order. -/
namespace LedgerRules.ChainCircuits.KeptProfile
open Safe List
open Nd (duties_end cases30)
variable {P : Par} {two em : Bool} {d m R nr : Nat} {cap : Option Nat} {full : Bool}
theorem wire_end {W} [DecidableEq W] {o : Ops W} {cv} : Wire (nodeEK P (hQuad P two cv d m R).ended em cap nr full W o) :=
  X.wireP (X.wireEK <| X.wireV (X.wireS (core_wire o P (hQuad P two cv d m R).ended (fun _ => 0) (arch o P _) (hQuad_doc (P := P) (two := two) (cv := cv) (d := d) (m := m) (R := R))))) _
theorem games_end [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (hC : Fit P nr) (mde) (g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync])
    (f : g = .refee → mde = .fresh ∨ cap = none) : LedgerRules.Solo (nodeEK P (hQuad P two false d m R).ended em cap nr full) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ keyAt (Hs := (hQuad P two false d m R).ended) (fun lt p => have k := Key.open_hGap lt p nv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := duties_end h t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  rcases cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em cap nr full _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) (Variants.lvEK.prof cap) law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl
    · exact Variants.KeptProfileNode.run_prune (Variants.lvEK.prof cap) h.ok hC.1 law dp pl vp knows_sym r
    · exact Variants.KeptProfileNode.no_canon ev i
    · exact Variants.KeptProfileNode.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.KeptProfileNode.run_wf knows_sym pl vp h.ok law.toSound r)
    · exact absurd (by decide) hg
  · exact absurd rfl k
  · exact X.KeptFormRefee.refee_PS (X.arch_faithful _ P _) (f rfl) h.ok nv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩)
      (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u; cases g <;> decide) hg
theorem order_end (h : P.QuadOk two false d m R) (mde) : LedgerRules.Solo (nodeEK P (hQuad P two false d m R).ended em cap nr full) mde .order :=
  order h.ok h.live.vt (fun _ t => let ⟨law, k⟩ := duties_end h t; ⟨⟨law.toSound⟩, by tauto⟩) mde
end LedgerRules.ChainCircuits.KeptProfile
#print axioms LedgerRules.ChainCircuits.KeptProfile.games_end
