import LedgerRules.KeptRowsAnyHash
import LedgerRules.NodeOrderWithEnds
/-! The recursive design with kept rows on hQuad, read in the order with ends. -/
namespace LedgerRules.ChainCircuits.DesignGames
open Safe List
open Nd (duties_end sym_ends)
variable {P : Par} {two em full : Bool} {d m R nr : Nat}
attribute [local instance] endOrd
theorem wire_end {W} [DecidableEq W] {o : Ops W} {cv} : Wire (@nodeBE endOrd P (hQuad P two cv d m R).ended em nr full W _ o) :=
  (X.wireBE (X.wireV (X.wireS (core_wire o P (hQuad P two cv d m R).ended (fun _ => 0) (arch o P _) (hQuad_doc (P := P) (two := two) (cv := cv) (d := d) (m := m) (R := R))))))
theorem games_end [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (hC : Fit P nr) (mde) (g) (hg : g ∉ [.agg]) (fu : g = .delegAll → full = true) :
    LedgerRules.Solo (@nodeBE endOrd P (hQuad P two false d m R).ended em nr full) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ keyAt (Hs := (hQuad P two false d m R).ended) (fun lt p => have k := Key.open_hGap lt p nv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := duties_end h t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  by_cases z : g = .order
  · exact z ▸ Variants.SlotDutyGames.no_order knows_sym pl vp h.ok law.toSound i (Variants.SlotDutyGames.run_wf knows_sym pl vp h.ok law.toSound r) (Variants.tmp_sym _ h.ok i)
  by_cases y : g = .delegAll
  · cases fu y; exact y ▸ Variants.SlotDutyGames.no_delegAll knows_sym pl vp h.ok law.toSound ev i (Variants.SlotDutyGames.run_wf knows_sym pl vp h.ok law.toSound r) (Variants.tmp_sym _ h.ok i)
  rcases BuiltSlotGames.cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em nr full _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) Variants.lvBE law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl | rfl
    · exact Variants.SlotDutyGames.run_prune Variants.lvBE h.ok hC.1 law dp pl vp knows_sym r
    · exact Variants.SlotDutyGames.no_canon ev i
    · exact Variants.SlotDutyGames.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.SlotDutyGames.run_wf knows_sym pl vp h.ok law.toSound r)
    all_goals exact (Variants.SlotDutyGames.no_sync (N := .plain law.toSound nv) Variants.lvBE knows_sym pl (hQuad_sync (o := oE _) (R := R) (d := d) (m := m) h.ok (ord_of (sym_ends t).1)
      (hQuad_start h.start).1 (split_plain _ _) h.wid.2).ended ev law (dl _) vp ⟨h.live.dI, hC.2⟩ h.live.n h.live.win ⟨nc_sym lt _, ev.num, h.ok⟩ i
      (Variants.SlotDutyGames.run_wf knows_sym pl vp h.ok law.toSound r) (Subset.refl _) (by decide))
  · exact absurd rfl k
  · exact X.refee_B (X.arch_faithful _ P _) h.ok nv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩)
      (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u z y; clear fu; cases g <;> decide) hg
end LedgerRules.ChainCircuits.DesignGames
#print axioms LedgerRules.ChainCircuits.DesignGames.games_end
