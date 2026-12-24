import LedgerRules.SortGrid
import LedgerRules.OwnedTransfers
/-! Honest runs in which the coalition is PAID on keys of its own making (inPaid = inPool less noHk): unseen lifts, merges, cuts, many stamps, forks.
    AllW = A, B, Count, whole runs with one more premise on the first play: every written word is a closed term (OwnL). -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
def CoresW (P : Par) (two : Bool) (R : Nat) (em : Bool) (mde : Mode) (B : List Ev → Bool) (L : Leak) (a : List Acct) (C : List Role) : Prop :=
  AllW (designS P two R) a C mde B L ∧ AllW (designV P two R em) a C mde (cook em B) L ∧ AllW (node P (hGap P two R) em none) a C mde (chain C (cook em B)) L
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) [Lives P two R] (em : Bool) (mde : Mode) (a : List Acct) (C : List Role)
include d
theorem allW {B L} (h : AllW (design P two R) a C mde B L) : CoresW P two R em mde B L a C :=
  have s := sim_K (R := R) d.ok d.vt d.lag; have r := RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag; have t := NearestNode.sim (R := R) (em := em) d.ok d.vt d.lag
  have v : AllW _ a C mde (cook em B) L := ⟨RefuseUnsorted.priv_W r h.1, RefuseUnsorted.count_W r h.2.1, RefuseUnsorted.whole_W r h.2.2⟩
  ⟨⟨priv_W s h.1, count_W s h.2.1, whole_W s h.2.2⟩, v, node_eq em C B ▸ ⟨NearestNode.priv_W t v.1, NearestNode.count_W t v.2.1, NearestNode.whole_W t v.2.2⟩⟩
/-- at the design's leak; at L0 with the anchor's block; at L0 under the anchor policy (tested class) -/
theorem paid (dc f F) : let g := dialOf P two R; let N := (CoresW P two R em mde · · a C)
    N (inPaid g) (leakK g) ∧ N (fun x => inPaid g x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) ∧
    N (fun x => inPaid g x && corBase g dc x && policy f F g dc C x) (leakBaseD dc) :=
  have an := @Bool.and_eq_true_iff; have D : DOk (dialOf P two R) := ⟨rfl, rfl, fun _ => rfl⟩
  ⟨allW d R em mde a C (paid_K d.ok d.vt d.lag d.win mde (fun _ => id) fun _ _ _ _ _ => kk_of_iso D),
   allW d R em mde a C (paid_K d.ok d.vt d.lag d.win mde (fun _ h => (an.1 (an.1 h).1).1) fun _ _ p q hb => hk_of_A D (an.1 (an.1 p).1).2 (an.1 (an.1 q).1).2 hb (an.1 p).2 (an.1 q).2),
   allW d R em mde a C (paid_K d.ok d.vt d.lag d.win mde (fun _ h => (an.1 (an.1 h).1).1) fun _ _ p q hb => hk_rel D (an.1 (an.1 p).1).2 (an.1 (an.1 q).1).2 hb (an.1 p).2 (an.1 q).2)⟩
/-- the same on the class stated on moves and verdicts -/
theorem paid_grid (ow : P.own = false) (dc f F) : let g := dialOf P two R
    CoresW P two R em mde (fun x => inPaid g x && decl g dc x && policy f F g dc C x) (leakBaseD dc) a C :=
  have an := @Bool.and_eq_true_iff; have mx := P.MAX.toNat_lt
  allW d R em mde a C (paid_K d.ok d.vt d.lag d.win mde (fun _ h => (an.1 (an.1 h).1).1) fun _ _ p q hb =>
    hk_rel ⟨rfl, rfl, fun _ => rfl⟩ (cor_of_decl mx ow (an.1 (an.1 p).1).2) (cor_of_decl mx ow (an.1 (an.1 q).1).2) hb (an.1 p).2 (an.1 q).2)
end LedgerRules.Sort
#print axioms LedgerRules.Sort.paid
#print axioms LedgerRules.Sort.paid_grid
