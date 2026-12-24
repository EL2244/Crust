import LedgerRules.SortUnseenMerges
import LedgerRules.AnchorRounding
/-! L0 itself, the allowed leakage, bounds the views when anchors are rounded over empty blocks (a wallet and stranger policy, AllowedLeakage.rounded). -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) [Lives P two R] (em : Bool) (mde : Mode)
include d
theorem exact_K (dc) {B} (s : ∀ x, B x = true → inPool (dialOf P two R) x = true ∧ corBase (dialOf P two R) dc x = true ∧ plain0 (dialOf P two R) dc x = true ∧ AllowedLeakage.rounded dc x = true) :
    All (design P two R) mde B (leakBaseD dc) ∧ ∀ x, B x = true → pasv x = true :=
  have t := (twins_Q R d.ok d.vt d.lag d.win mde).sub fun x h => (s x h).1
  have k := fun C x y a b n (l : LeakEq (leakBaseD dc C x) (leakBaseD dc C y)) => hk_of_A (C := C) ⟨rfl, rfl, fun _ => rfl⟩ (s x a).2.1 (s y b).2.1
    (hbit_pasv (t.cls x a).2.2 (t.cls y b).2.2 n) (s x a).2.2.1 (s y b).2.2.1 (by rw [AllowedLeakage.round_eq (s x a).2.2.2, AllowedLeakage.round_eq (s y b).2.2.2]; exact l)
  ⟨⟨t.law (dial_ok d.ok d.vt R) k, t.whole (dial_ok d.ok d.vt R) k⟩, fun x h => (t.cls x h).2.2⟩
/-- honest runs on the class of the main corollary (stated on moves and verdicts), rounded: both privacy clauses, Count and whole runs at L0 -/
theorem exact (ow : P.own = false) (dc) : let g := dialOf P two R
    let B x := inPool g x && decl g dc x && pAll g dc x.reverse && AllowedLeakage.rounded dc x
    All (designS P two R) mde B (leakBaseD dc) ∧ Nodes P two R em mde B (leakBaseD dc) ∧
    ∀ a C, AllAt (UnseenMerges.PoolPartsShown.designPS P two R none) mde (chain C B) (leakBaseD dc) a C := by
  intro g B
  have mx := P.MAX.toNat_lt
  have h := exact_K d R mde dc (B := B) fun x h => by
    simp only [B, Bool.and_eq_true] at h; exact ⟨h.1.1.1, cor_of_decl mx ow h.1.1.2, plain_of_decl mx ow h.1.1.2 h.1.2, h.2⟩
  exact ⟨all d R mde h.1, all_rej d R em mde h.1, fun a C => all_chain d R mde a C h.2 h.1⟩
/-- the same on the tested class (corBase, plain0: no other item of the design shows) -/
theorem exact_tested (dc) : let g := dialOf P two R
    let B x := inPool g x && corBase g dc x && plain0 g dc x && AllowedLeakage.rounded dc x
    All (designS P two R) mde B (leakBaseD dc) ∧ Nodes P two R em mde B (leakBaseD dc) ∧
    ∀ a C, AllAt (UnseenMerges.PoolPartsShown.designPS P two R none) mde (chain C B) (leakBaseD dc) a C := by
  intro g B
  have h := exact_K d R mde dc (B := B) fun x h => by simp only [B, Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  exact ⟨all d R mde h.1, all_rej d R em mde h.1, fun a C => all_chain d R mde a C h.2 h.1⟩
/-- with hostile moves, on the active class -/
theorem exact_active [Rich P] (dc) (a C) : let g := dialOf P two R
    let B x := pinned (inFree g) a C x && corBase g dc x && plain0 g dc x && AllowedLeakage.rounded dc x
    LawAt (designS P two R) mde B (leakBaseD dc) a C ∧ LawAt (designV P two R em) mde (cook em B) (leakBaseD dc) a C ∧
    LawAt (designN P two R em none) mde (chain C (cook em B)) (leakBaseD dc) a C := by
  intro g B
  have D := dial_ok (two := two) d.ok d.vt R; have dl := dial_all d.lag d.win R; have an := @Bool.and_eq_true_iff
  have f : Follows P two R g mde (inFree g) := Follows.or (follows_of D (fun _ h => (an.1 h).1) fun _ _ => CoalitionObjects.obeys_wild D dl)
    ⟨fun _ h => (an.1 (an.1 h).1).1, fun _ _ p h => (DeliveryRuns.fol_wildD D dl p h).imp_right (·.1)⟩
  have h := f.law D d.lag (B := B) (Lk := leakBaseD dc) (fun x b => (an.1 (an.1 (an.1 b).1).1).1) fun _ _ a b l h =>
    hk_of_A ⟨rfl, rfl, fun _ => rfl⟩ (an.1 (an.1 (an.1 a).1).1).2 (an.1 (an.1 (an.1 b).1).1).2 h (an.1 (an.1 a).1).2 (an.1 (an.1 b).1).2
      (by rw [AllowedLeakage.round_eq (an.1 a).2, AllowedLeakage.round_eq (an.1 b).2]; exact l)
  exact ⟨law_at d R mde h, law_rej d R em mde h⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.exact
#print axioms LedgerRules.Sort.exact_tested
#print axioms LedgerRules.Sort.exact_active
