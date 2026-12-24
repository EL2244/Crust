import LedgerRules.NodeGames
import LedgerRules.EndedSlotLaws
/-! The node on hQuad read in the order with ends: 25 games under every order. -/
namespace LedgerRules.ChainCircuits.Nd
open Safe List
variable {P : Par} {two em : Bool} {d m R : Nat} {cap : Option Nat}
theorem sym_ends {lt} (t : StrictTotal lt) : StrictTotal (oE (symOps lt)).lt ∧ Ends (oE (symOps lt)) :=
  oE_ok t fun e => by injection e with e; exact absurd e (by simp only [val]; decide)
/-- what the ended slot owes, on free terms -/
theorem duties_end (h : P.QuadOk two false d m R) {lt} (t : StrictTotal lt) : ∃ law : Law (symOps lt) P (hQuad P two false d m R).ended,
    (∀ ok, Decl law ok) ∧ DeclP law ∧ PubLaw (symOps lt) P (hQuad P two false d m R).ended :=
  have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start; have e := sym_ends t; have ho := ord_of e.1
  ⟨(hQuad_law _ h.ok hl d m R ho (numInj_sym lt) (split_plain _ _) hm hw).ended,
    fun _ => (hQuad_declA h.ok hl ho _ _ hm hw e.2 hr fun _ _ _ => ⟨nofun, nofun⟩).ended, (hQuad_prune h.ok hl ho _ _ hm hw h.wid.1).ended, (hQuad_pub ..).ended⟩
theorem wire_end {W} [DecidableEq W] {o : Ops W} {cv} : Wire (node P (hQuad P two cv d m R).ended em cap W o) :=
  X.wireP (X.wireV (X.wireS (core_wire o P (hQuad P two cv d m R).ended (fun _ => 0) (arch o P _) (hQuad_doc (P := P) (two := two) (cv := cv) (d := d) (m := m) (R := R))))) _
theorem games_end [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (mde) (g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync])
    (f : g = .refee → mde = .fresh ∨ cap = none) : LedgerRules.Solo (node P (hQuad P two false d m R).ended em cap) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ keyAt (Hs := (hQuad P two false d m R).ended) (fun lt p => have k := Key.open_hGap lt p nv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := duties_end h t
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
  · exact X.StolenDisk.refee_PS (X.arch_faithful _ P _) (f rfl) h.ok nv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩)
      (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u; cases g <;> decide) hg
end LedgerRules.ChainCircuits.Nd
#print axioms LedgerRules.ChainCircuits.Nd.games_end
