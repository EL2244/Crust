import RimeCapped.Witness.Any.Crew
import RimeCapped.Witness.Any.Shares
/-! # The numbers of the states of a session -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
variable {G : Sharing} {T : ℕ}

theorem getElem?_countP {α : Type} [LinearOrder α] {l : List α} (h : l.Pairwise (· < ·)) {a : α} (m : a ∈ l) :
    l[l.countP (· < a)]? = some a := by
  induction l with
  | nil => cases m
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 m with rfl | m
    · rw [List.countP_eq_zero.2 fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [by simp, by simpa using (hb x hx).le]]
      rfl
    · rw [List.countP_cons_of_pos (by simpa using hb a m), List.getElem?_cons_succ, ih ht m]
theorem length_filter (p : Fin T → Prop) [DecidablePred p] : ((List.finRange T).filter (p ·)).length = #{m | p m} := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange T).filter _)]
  congr 1; ext m; simp
theorem getElem?_filter (p : Fin T → Prop) [DecidablePred p] {n : Fin T} (h : p n) [DecidablePred fun m => m < n ∧ p m] :
    ((List.finRange T).filter (p ·))[#{m | m < n ∧ p m}]? = some n := by
  rw [← getElem?_countP (l := (List.finRange T).filter (p ·)) ((List.pairwise_lt_finRange T).filter _) (a := n) (by simpa using h),
    List.countP_filter, List.countP_eq_length_filter, ← length_filter]
  congr 3; funext m; simp
theorem count_lt (p : Fin T → Prop) [DecidablePred p] {n : Fin T} (h : p n) [DecidablePred fun m => m < n ∧ p m] :
    #{m | m < n ∧ p m} < #{m | p m} :=
  card_lt_card ⟨fun _ hm => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hm).2.2⟩,
    fun c => lt_irrefl n (mem_filter.1 (c (mem_filter.2 ⟨mem_univ n, h⟩))).2.1⟩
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
theorem number_lt (h : S.at n ∉ G.C.1) : number S first n < first + #S.honest := by
  rw [number_holder h, ← card_holders]; exact Nat.add_lt_add_left (count_lt _ h) _
theorem number_one (one : #S.honest = 1) (h : S.at n ∉ G.C.1) : number S first n = first := by
  have := le_number (first := first) h; have := number_lt (first := first) h; omega
/-- After the holders have added their states in the order of their places, each finds its own at its number. -/
theorem getElem?_number_holder {β : Type} {l : List β} (len : l.length = first) (f : Fin G.ρ.T → β) (h : S.at n ∉ G.C.1) :
    (l ++ ((List.finRange G.ρ.T).filter (S.at · ∉ G.C.1)).map f)[number S first n]? = some (f n) := by
  rw [List.getElem?_append_right (len ▸ le_number h), number_holder h, len, Nat.add_sub_cancel_left, List.getElem?_map,
    getElem?_filter (fun m => S.at m ∉ G.C.1) h]; rfl
theorem getElem?_number_corrupt {β : Type} (f : Fin G.ρ.T → β) (h : S.at n ∈ G.C.1) :
    (((List.finRange G.ρ.T).filter (S.at · ∈ G.C.1)).map f)[number S first n]? = some (f n) := by
  rw [number_corrupt h, List.getElem?_map, getElem?_filter (fun m => S.at m ∈ G.C.1) h]; rfl
end RimeCapped.Any.Wit
