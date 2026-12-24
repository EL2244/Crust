import Refine.Flat203.Proof.Laws
import Refine.Flat203.Statement.Registration
/-! # The frames of the registered form give the laws on rounds and trees -/
noncomputable section
namespace Refine.Flat203.Reg
open Aggregate.Iop Aggregate.Iop.Compile Refine.Flat Refine.Registration
open Aggregate.Registered (Coins In frame)
open Aggregate.Flat3 (Val Srt cv)
open Aggregate.Outer (twoKeys)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (cut Nw)
open Refine.Aggregate (Sha wordAt slice)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] {c : Coins E} [Fact (c.hw ≤ 8)] {tag : String} {h : Sha}
  {G : In c → Val} {T : (Fin 8 → Fin 256) → Fin 5474 → Word} (hU : (cells c tag).withStreams.Frames h (both G T))
  (κ nm : Fin 8 → Word)
include hU

theorem word_of (z : In c) (w : Fin 216) (hw : w.val < (cells c tag).width z) :
    G z w = wordAt (h (slice ((cells c tag).frame z (w.val / 8)))) (w.val % 8) :=
  (dif_pos w.isLt).symm.trans (hU (.inl z) w hw)
theorem first_of (z : In c) (j : ℕ) (hj : j < 8) (hw : (cells c tag).width z = 8) :
    G z ⟨j, by omega⟩ = wordAt (h (slice ((cells c tag).frame z 0))) j := by
  have := word_of hU z ⟨j, by omega⟩ (hw ▸ hj)
  rwa [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at this

theorem rounds_of : RoundsBy (F := frame c) h ("aggregate/flat-" ++ tag ++ "-round") κ (G ∘ twoKeys (T := Srt (F := frame c)) κ nm) :=
  fun cls i v m w => word_of hU (some (.inl κ), .round cls i v m) w w.isLt
theorem tree_of (k : (Fin 8 → Word) ⊕ (Fin 8 → Word)) {t : Compile.Tree} (hk : (if t = 0 then .inr nm else .inl κ) = k)
    {label : String} {key : Fin 8 → Word} (e : onTree tag k = Refine.Aggregate.begun label key) :
    TreeBy (F := frame c) h label key (G ∘ twoKeys (T := Srt (F := frame c)) κ nm) t := by
  have h8 : c.hw ≤ 8 := Fact.out
  refine ⟨fun index row hl j => ?_, fun height index left right h0 j => ?_⟩
  · have := first_of hU (some k, .leaf t index row) j (j.isLt.trans_le h8) (if_pos hl)
    rw [treeBytes, ← e]
    exact hk ▸ this
  · have := first_of hU (some k, .node ⟨t, height, index⟩ left right) j (j.isLt.trans_le h8) (if_neg h0)
    rw [treeBytes, ← e, List.length_append, List.length_ofFn, List.length_ofFn, ← Nat.two_mul]
    exact hk ▸ this
theorem trees_of (t : Compile.Tree) (ht : t ≠ 0) :
    TreeBy (F := frame c) h ("aggregate/flat-" ++ tag ++ "-tree") κ (G ∘ twoKeys (T := Srt (F := frame c)) κ nm) t :=
  tree_of hU κ nm (.inl κ) (if_neg ht) rfl
theorem list_of : TreeBy (F := frame c) h ("aggregate/flat-" ++ tag ++ "-list") nm (G ∘ twoKeys (T := Srt (F := frame c)) κ nm) 0 :=
  tree_of hU κ nm (.inr nm) (if_pos rfl) rfl
theorem key_of (b : Cls) (known : List Word) (hl : known.length ≤ Nw) :
    cv (G (none, .round b 0 0 (cut known))) = eight h (keyBytes ("aggregate/flat-" ++ tag ++ "-key") b known) := funext fun j => by
  have := first_of hU (none, .round b 0 0 (cut known)) j j.isLt (by simp [cells])
  have e : (cut known).1 = known := List.take_of_length_le hl
  refine this.trans ?_
  show wordAt (h (slice (keyBytes _ b (cut known).1))) j = _
  rw [e]; rfl

end Refine.Flat203.Reg
