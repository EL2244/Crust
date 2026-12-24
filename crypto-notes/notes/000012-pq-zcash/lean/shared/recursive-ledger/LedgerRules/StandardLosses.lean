import LedgerRules.SignThenProveLosses
/-! The losses at the 16 settings: plan, join and press run in the kernel; the rest follows from games that are met. -/
namespace LedgerRules.ChainCircuits.Late
open Safe List SortingForm
open Boxed (ord)
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
variable (s : Sw) (mde : Mode)
/-- the 16 settings, both modes, tower and recursive view: hGap; hQuad at 16,384 rows, read with ends -/
theorem order_lostGap : let H := hGap s.par s.two s.rows
    ¬ Meets (node s.par H true none) mde .order ∧ ¬ Meets (nodeC s.par H true) mde .order :=
  lost_views s.ok.ok s.ok.toLive (hGap_law _ _ s.ok.ok _ (ord_of ord) (numInj_sym _) s.ok.lag) (fun _ => (decl_hGap s.ok.ok s.ok.lag).any _)
    (by dials s <;> cases mde <;> decide +kernel)
theorem order_lostQuad : let H := (hQuad s.par s.two false 13 8 16384).ended
    ¬ Meets (node s.par H true none) mde .order ∧ ¬ Meets (nodeC s.par H true) mde .order :=
  let ⟨law, dl, _⟩ := Nd.duties_end (s.quadOk false 16384) ord
  lost_views s.ok.ok s.ok.toLive law dl (by dials s <;> cases mde <;> decide +kernel)
theorem order_lostW (full) : ¬ Meets (designW s.par s.two s.rows full) mde .order ∧ ¬ Meets (designWf s.par s.two s.rows full 1) mde .order :=
  ⟨lost_W (ride := false) s.ok.ok s.ok.toLive s.ok.lag (by dials s <;> cases mde <;> cases full <;> decide +kernel),
   lost_W (ride := true) s.ok.ok s.ok.toLive s.ok.lag (by dials s <;> cases mde <;> cases full <;> decide +kernel)⟩
theorem deleg_lostGap : let H := hGap s.par s.two s.rows
    ¬ Meets (node s.par H true none) mde .delegAll ∧ ¬ Meets (nodeC s.par H true) mde .delegAll :=
  ⟨fun k => deleg_of (nv s.ok) (fun _ _ => rfl) (Nd.live s.ok.ok s.ok.toLive s.ok.lag mde _ (by decide)) (by dials s <;> cases mde <;> decide +kernel) ((solo_iff fun _ => rfl).2 k),
   fun k => deleg_ofC (nv s.ok) (fun _ _ => rfl) (Variants.meets_like s.ok.ok (nv s.ok) s.ok.lag s.ok.n s.ok.win (Vw.kind _ _ true) (fun _ => Variants.lvV) mde _ (by decide))
     (by dials s <;> cases mde <;> decide +kernel) ((solo_iff fun _ => rfl).2 k)⟩
theorem deleg_lostQuad : let H := (hQuad s.par s.two false 13 8 16384).ended
    ¬ Meets (node s.par H true none) mde .delegAll ∧ ¬ Meets (nodeC s.par H true) mde .delegAll :=
  ⟨fun k => deleg_of (nv s.ok) (fun _ _ => rfl) (Nd.games_end (s.quadOk false _) mde _ (by decide) nofun) (by dials s <;> cases mde <;> decide +kernel) ((solo_iff fun _ => rfl).2 k),
   fun k => deleg_ofC (nv s.ok) (fun _ _ => rfl) (fun lt _ _ _ _ t r => let ⟨law, dl, _⟩ := Nd.duties_end (s.quadOk false 16384) t
     Variants.live_X (N := .plain law.toSound (nv s.ok)) Variants.lvV law (dl _) s.ok.n s.ok.win (envOk_sym t) ⟨nc_sym _ _, numInj_sym _, s.ok.ok⟩ r (by decide)
       (fun _ => Variants.tmp_sym _ s.ok.ok (run_inv r)) (Subset.refl _)) (by dials s <;> cases mde <;> decide +kernel) ((solo_iff fun _ => rfl).2 k)⟩
end LedgerRules.ChainCircuits.Late
#print axioms LedgerRules.ChainCircuits.Late.order_lostGap
#print axioms LedgerRules.ChainCircuits.Late.order_lostQuad
#print axioms LedgerRules.ChainCircuits.Late.order_lostW
#print axioms LedgerRules.ChainCircuits.Late.deleg_lostGap
#print axioms LedgerRules.ChainCircuits.Late.deleg_lostQuad
