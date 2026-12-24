import Refine.OwnKeys.Proof.Table
import Seed.OwnKeys.Proof.Late
set_option linter.unusedSectionVars false
/-! # The late rule and the secrecy game, and tables from honest announcements -/
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]

theorem mem_filter' {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter
theorem slots_eq {J : Finset (Fin N)} {an : List (Option table.Entry)} (tb : table.Table)
    (he : ∀ j, (model N tb).entry j = if j ∈ J then entries an j else none) (hJ : ∀ j ∈ J, (entries an j).isSome) :
    univ.filter (fun j => ((model N tb).entry j).isSome) = J := by
  ext j
  simp only [mem_filter, mem_univ, true_and, he]
  split_ifs with h
  · simpa [h] using hJ j h
  · simp [h]

theorem lateLinks : LateLinks (N := N) := by
  intro valid context digest hv hc hd epoch view salt an hN hr
  dsimp only
  have h := tables valid context digest hv hc hd epoch view salt an hN
  simp only [hr, if_true] at h
  refine WP.spec_mono h fun o ho tb htb => ?_
  rw [Option.mem_def] at htb
  subst htb
  obtain ⟨-, -, hk, hg, -, -, -, he, ht, -⟩ := ho
  have hs := slots_eq tb he fun j hj => by
    obtain ⟨e, h1, -⟩ := (mem_filter'.1 (mem_filter.1 hj).1).2
    simp [Option.mem_def.1 h1]
  have c2 : #(univ.filter fun j => ((model N tb).entry j).isSome) = 2 * ((N - 1) / 3) + 1 := by
    rw [hs, card_lowest_min, min_eq_left hk]
  refine ⟨c2, ht, fun T honest log u hf hT hR hC => ?_, fun signers hs' => ?_⟩
  · have := Late.shut N T ((N - 1) / 3) honest log u hf hT hR hC
    refine lt_of_le_of_lt (card_le_card (filter_subset _ _)) ?_
    rw [ht]; exact this
  · have := Late.count N ((N - 1) / 3) _ signers c2 hs'
    rw [ht]
    refine this.trans (card_le_card fun j hj => ?_)
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨hj.2, hj.1⟩

theorem honestTable (k : MlKem) : HonestTable (N := N) k := by
  intro valid context digest hv hc hd hk epoch view salt an A hN hn h4 h128 hA hE
  refine WP.spec_mono (tables valid context digest hv hc hd epoch view salt an hN) fun o ho => ?_
  cases o with
  | some _ => rfl
  | none =>
    exfalso
    rcases ho with h | h | h | h
    · exact h hn
    · omega
    · omega
    · refine absurd (lt_of_lt_of_le h (le_trans hA (card_le_card fun j hj => ?_))) (lt_irrefl _)
      obtain ⟨s, d, e⟩ := hE j hj
      exact mem_filter'.2 ⟨mem_univ _, _, e, hk s⟩
end Refine.OwnKeys
