import RimeCapped.Witness.Any.Numbers
import RimeCapped.Levers.Witness.Any.Shares
/-! # The numbers of the states of a session -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row
open RimeCapped.Any.Wit (length_filter getElem?_filter count_lt)
variable {G : Sharing} {T : ℕ}

variable {S : Signers G} {first : ℕ} {n n' : Fin G.ρ.T}
theorem card_holders (S : Signers G) [DecidablePred fun m => S.at m ∉ G.C.1] : #{m | S.at m ∉ G.C.1} = #S.honest :=
  card_bij (fun m _ => S.at m) (fun _ h => mem_honest.2 (mem_filter.1 h).2) (fun _ _ _ _ e => at_injective S e)
    fun _ h => (exists_at_honest h).imp fun _ e => ⟨mem_filter.2 ⟨mem_univ _, e.2⟩, e.1⟩
theorem length_holders (S : Signers G) [DecidablePred fun m => S.at m ∉ G.C.1] :
    ((List.finRange G.ρ.T).filter (S.at · ∉ G.C.1)).length = #S.honest := (length_filter _).trans (card_holders S)
theorem number_holder (h : S.at n ∉ G.C.1) : number S first n = first + #{m | m < n ∧ S.at m ∉ G.C.1} := by
  rw [number, if_neg h]; congr 2; ext m; simp [h]
theorem number_corrupt (h : S.at n ∈ G.C.1) : number S first n = #{m | m < n ∧ S.at m ∈ G.C.1} := by
  rw [number, if_pos h, zero_add]; congr 1; ext m; simp [h]
theorem number_inj (side : S.at n ∈ G.C.1 ↔ S.at n' ∈ G.C.1) (e : number S first n = number S first n') : n = n' := by
  have a := getElem?_filter (fun m => S.at m ∈ G.C.1 ↔ S.at n' ∈ G.C.1) side
  have b := getElem?_filter (fun m => S.at m ∈ G.C.1 ↔ S.at n' ∈ G.C.1) (n := n') Iff.rfl
  simp only [number, side, add_right_inj] at e
  exact Option.some.inj (a.symm.trans (by convert b using 2))
theorem le_number (h : S.at n ∉ G.C.1) : first ≤ number S first n := number_holder h ▸ le_self_add
/-- After the holders have added their states in the order of their places, each finds its own at its number. -/
theorem getElem?_number_holder {β : Type} {l : List β} (len : l.length = first) (f : Fin G.ρ.T → β) (h : S.at n ∉ G.C.1) :
    (l ++ ((List.finRange G.ρ.T).filter (S.at · ∉ G.C.1)).map f)[number S first n]? = some (f n) := by
  rw [List.getElem?_append_right (len ▸ le_number h), number_holder h, len, Nat.add_sub_cancel_left, List.getElem?_map,
    getElem?_filter (fun m => S.at m ∉ G.C.1) h]; rfl
theorem getElem?_number_corrupt {β : Type} (f : Fin G.ρ.T → β) (h : S.at n ∈ G.C.1) :
    (((List.finRange G.ρ.T).filter (S.at · ∈ G.C.1)).map f)[number S first n]? = some (f n) := by
  rw [number_corrupt h, List.getElem?_map, getElem?_filter (fun m => S.at m ∈ G.C.1) h]; rfl
end RimeCapped.Levers.Any.Wit
