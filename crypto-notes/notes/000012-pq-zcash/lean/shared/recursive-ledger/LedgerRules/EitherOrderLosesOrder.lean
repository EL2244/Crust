import LedgerRules.EitherOrderAllOrders
import LedgerRules.StandardLosses
/-! Profile E with a join loses order: the join (the batch's slot) is a step of the host's prove and needs the device's row. -/
namespace LedgerRules.ChainCircuits.ProfileGames
open Safe List SortingForm Late
open Boxed (ord)
variable {P : Par} {Hs : Hist} {em full ride : Bool} {cap : Option Nat} {nr : Nat} {mde : Mode}
theorem lost_E [Flo P Hs] (hP : P.Ok) (pv : P.Live) (law : Law symOps P Hs) (du : ∀ ok, Decl law ok) (h : ready (kind P Hs em cap nr full ride) mde = true) :
    ¬ Meets (nodeE P Hs em cap nr full ride) mde .order :=
  lost_X (Y := kind P Hs em cap nr full ride) (Variants.lvE.prof cap) hP pv law du (fun _ _ p _ _ _ _ _ _ _ _ _ _ _ b e ru => by
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨a, l, q⟩ := exists_cons_of_length_pos (b.cells_pos hP).1
    have m : _ ∈ p.links symOps P := mem_map_of_mem (a := ((a, a), 0)) (by simp [q])
    obtain ⟨x, s, r, k⟩ := via_free ru nofun _ _ (mem_filter.2 ⟨mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, mem_append_right _ (.head _)⟩), rfl⟩) _ (.tail _ (.head _))
    cases x <;> try cases r
    obtain ⟨u, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 r
    injection u with _ u; injection u with _ u; injection u with _ u; injection u with u
    exact (show p.au = _ from u) ▸ freeSig k) h
/-- at the 16 settings, two rows, tower view -/
theorem order_lost (s : Sw) (mde) : ¬ Meets (nodeE s.par (hGap s.par s.two s.rows) true none 1 full ride) mde .order :=
  lost_E s.ok.ok s.ok.toLive (hGap_law _ _ s.ok.ok _ (ord_of ord) (numInj_sym _) s.ok.lag) (fun _ => (decl_hGap s.ok.ok s.ok.lag).any _)
    (by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases mde <;> cases full <;> cases ride <;> decide +kernel)
end LedgerRules.ChainCircuits.ProfileGames
#print axioms LedgerRules.ChainCircuits.ProfileGames.order_lost
