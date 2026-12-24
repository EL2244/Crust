import Refine.SeedEngine.Proof.Tree.Base
/-! # The law on leaves can be met -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

/-- Hands the words with these numbers to the sink, in turn. -/
def pourList {S : Type} (sink : link.tree.Sink S) (rows : Usize → Array k.K 64#usize) : List Usize → S → Result S
  | [], s => ok s
  | w :: l, s => do
    let s' ← sink.word s w (rows w)
    pourList sink rows l s'
/-- Stored leaves, poured in the order of a list. -/
def stored (rows : Usize → Array k.K 64#usize) (order : List Usize) (n : Usize) : link.tree.Leaves Unit Unit Unit :=
  ⟨fun _ _ => ok n, fun sink _ _ _ s => pourList sink rows order s⟩

/-- Any rows, in any order that names each word once, meet the law. -/
theorem stored_pours (rows : Usize → Array k.K 64#usize) (order : List Usize) (n : Usize) (T : ℕ → K)
    (h : (order.map (·.val)).Perm (List.range n.val)) (hT : ∀ w : Usize, ∀ j < 64, elK (rows w).val[j]! = T (64 * w.val + j)) :
    Pours (stored rows order n) () () () n.val T := by
  refine ⟨(spec_ok _).2 rfl, fun S sink I s h0 hs => ?_⟩
  have key : ∀ (l : List Usize) done s, (l.map (·.val)).Nodup → (∀ w ∈ l, w.val < n.val ∧ w.val ∉ done) → I done s →
      pourList sink rows l s ⦃ I (done ∪ (l.map (·.val)).toFinset) ⦄ := by
    intro l
    induction l with
    | nil => intro done s _ _ h; simpa [pourList] using h
    | cons w l ih =>
      intro done s nd hl h
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      obtain ⟨a, b⟩ := hl w (by simp)
      unfold pourList
      step with hs done s w (rows w) a b (hT w) h as ⟨s', h'⟩
      refine spec_mono (ih _ s' n2 (fun x hx => ⟨(hl x (by simp [hx])).1, fun c => ?_⟩) h') fun _ r => by
        simpa [Finset.insert_union, Finset.union_insert] using r
      rcases Finset.mem_insert.1 c with c | c
      · exact n1 (List.mem_map.2 ⟨x, hx, c⟩)
      · exact (hl x (by simp [hx])).2 c
  have := key order ∅ s (h.nodup_iff.2 List.nodup_range)
    (fun w hw => ⟨List.mem_range.1 (h.subset (List.mem_map_of_mem hw)), by simp⟩) h0
  rwa [Finset.empty_union, List.toFinset_eq_of_perm _ _ h, List.toFinset_range] at this

end Refine.SeedEngine.Proof
