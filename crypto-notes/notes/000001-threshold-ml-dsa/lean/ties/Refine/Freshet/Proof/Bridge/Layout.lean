import Refine.Freshet.Proof.Bridge.Lots
import Refine.Freshet.Proof.Bridge.Decoding
import Refine.Freshet.Proof.Bridge.Records
import Refine.Freshet.Proof.Bridge.Drawn
/-! # The layout, echoes, decoding and records -/
noncomputable section
namespace Refine.Freshet.Prepare
open Common Rust Classical Spec Polynomial _root_.Freshet

theorem layout (O : Oracles) : Layout O := Laying.layout O
theorem agrees (O : Oracles) : Agrees O := Laying.agrees O
open Refine.RangeKeys (range_map_get) in
theorem echoesMet : EchoesMet := by
  intro O g corrupt me out key d d' ok h1 h2 n heard k tags
  have sz := ok.sizes
  have len : ∀ j < n, (echoTag O k.back[j]! d).length = 32 := fun _ _ => Sharing.bytesG_length ..
  have hh {j} (hj : j < n) : k.heard[j]! = heard j := range_map_get heard hj
  have last : k.back[n - 1]! = Refine.RangeKeys.Spec.zeros 98 :=
    (range_map_get (n := n) _ (by omega)).trans (if_neg (by simp only [heard, decide_eq_true_eq]; omega))
  have ne : me ≠ n := h2.ne
  refine ⟨last, last ▸ Sharing.flat_cut len (by omega), mem_parties.2 ⟨h1, h2.le⟩, ?_, fun j hj _ h _ => ?_⟩
  · show k.hold O g (if me = n then d' else d) tags = _
    rw [if_neg ne, Links.hold, if_neg (not_not.2 (Sharing.flat_length len)), if_pos]
    have sub : ((Finset.range n).erase (me - 1)).erase (n - 1) ⊆ ((List.range n).filter fun j =>
        j + 1 ≠ k.me ∧ k.heard[j]! = true ∧ Refine.RangeKeys.Spec.cut tags (32 * j) 32 = echoTag O k.back[j]! d).toFinset := fun j hj => by
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      have a : j + 1 ≠ me ∧ j + 1 ≠ n := by omega
      exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 hj.2.2,
        decide_eq_true ⟨a.1, (hh hj.2.2).trans (decide_eq_true a), Sharing.flat_cut len hj.2.2⟩⟩)
    have c := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    have e1 := Finset.pred_card_le_card_erase (s := (Finset.range n).erase (me - 1)) (a := n - 1)
    have e2 := Finset.pred_card_le_card_erase (s := Finset.range n) (a := me - 1)
    rw [Finset.card_range] at e2
    refine le_trans ?_ (Nat.add_le_add_left c 1)
    omega
  · show (if j + 1 = n then d' else d) = if me = n then d' else d
    rw [if_neg ne, if_neg (of_decide_eq_true ((hh hj).symm.trans h)).2]
theorem rowsDecode (O : Oracles) : RowsDecode O := Laying.rowsDecode O
theorem records [Lock] (O : Oracles) : Records O := Laying.records O

end Refine.Freshet.Prepare
