import RimeCapped.Levers.Earned.Statement
import RimeEarned.Proof.Until
/-! # What ties the purse to the books -/
noncomputable section
namespace RimeCapped.Levers.Earned
open Classical Finset Function RimeEarned
variable {ρ : Row} {U I : Type} [DecidableEq I] {pr : Price} {par : U → I} {who : List I} {first : ℕ → Option ℕ} {b : I → Books ρ} {p : Purse ρ.K U}

/-- par gives the party of a caller, who the party of each state, and first the first slot of each state that passed Open and stands. -/
structure Tally (pr : Price) (par : U → I) (who : List I) (first : ℕ → Option ℕ) (b : I → Books ρ) (p : Purse ρ.K U) : Prop where
  own : p.owner.map par = who
  fresh : ∀ h, who.length ≤ h → first h = none
  paid : ∀ i, Under (pr.D * (b i).res) (fun u => if par u = i then p.credit u else 0) ((b i).att + p.copies * pr.C)
  capped : ∀ i, ∃ o, (b i).att = ρ.K * o ∧ ((b i).res = 0 ∨ 0 < ρ.K) ∧
    Under (b i).res (fun h => if who[h]? = some i ∧ (first h).isSome then pr.cap - #(p.sent h) else 0) (pr.cap * o)
  slots : ρ.ns = ρ.K → ∀ h i f, who[h]? = some i → first h = some f → f + ρ.K ≤ (b i).next ∧
    (∀ j : Fin ρ.K, j ∉ p.sent h → f + j ∈ (b i).slots) ∧ ∀ h' ≠ h, ∀ f', who[h']? = some i → first h' = some f' → f + ρ.K ≤ f' ∨ f' + ρ.K ≤ f

namespace Tally
theorem start : Tally (ρ := ρ) pr par [] (fun _ => none) (fun _ => .empty) .empty :=
  ⟨rfl, fun _ _ => rfl, fun _ F => by simp [Books.empty, Purse.empty], fun _ => ⟨0, rfl, .inl rfl, fun F => by simp [Books.empty]⟩,
    fun _ _ _ _ h => nomatch h⟩
variable (t : Tally pr par who first b p)
include t
theorem counts (i : I) : pr.D * (b i).res ≤ (b i).att + p.copies * pr.C ∧ (b i).res ≤ pr.cap * ((b i).att / ρ.K) := by
  obtain ⟨o, e, k, u⟩ := t.capped i
  refine ⟨(t.paid i).le, k.elim (fun z => z ▸ Nat.zero_le _) fun k => ?_⟩
  rw [e, Nat.mul_div_cancel_left _ k]; exact u.le
/-- Under the counts of the game, the responses stay within Q. -/
theorem within {cp : ℕ} (c : pr.Covers ρ.K ρ.Qa cp ρ.Q) (i : I) (a : (b i).att ≤ ρ.Qa) (k : p.copies ≤ cp) : (b i).res ≤ ρ.Q := by
  obtain ⟨x, y⟩ := t.counts i
  rcases c with ⟨d, c⟩ | c
  · refine le_trans ((Nat.le_div_iff_mul_le d).2 ?_) c
    have := Nat.mul_le_mul_right pr.C k
    rw [Nat.mul_comm]; omega
  · exact y.trans ((Nat.mul_le_mul_left _ (Nat.div_le_div_right a)).trans c)
theorem party {h : ℕ} {u : U} (o : p.Owns h u) : who[h]? = some (par u) := by
  rw [← t.own, List.getElem?_map, show p.owner[h]? = _ from o]; rfl
theorem born (u : U) : Tally pr par (who ++ [par u]) first b (p.born u) := by
  have old {h i} (f : (first h).isSome) : (who ++ [par u])[h]? = some i ↔ who[h]? = some i := by
    rw [List.getElem?_append_left (not_le.1 fun l => by simp [t.fresh h l] at f)]
  refine ⟨by simp [Purse.born, t.own], fun h l => t.fresh h (by simp at l; omega), t.paid, fun i => ?_, fun e h i f w x => ?_⟩
  · obtain ⟨o, e, k, v⟩ := t.capped i
    refine ⟨o, e, k, v.mono fun h => ?_⟩
    by_cases f : (first h).isSome
    · simp only [old f]; rfl
    · simp [f]
  · obtain ⟨a, c, d⟩ := t.slots e h i f ((old (by simp [x])).1 w) x
    exact ⟨a, c, fun h' n f' w' x' => d h' n f' ((old (by simp [x'])).1 w') x'⟩
theorem copy (u : U) (v : ℕ) : Tally pr par who first b (p.copy pr u v) :=
  ⟨t.own, t.fresh, fun i => (t.paid i).change u (fun v hv => by simp [Purse.copy, update_of_ne hv])
    (by simp only [Purse.copy, update_self, Nat.add_mul]; split_ifs <;> omega), t.capped, t.slots⟩
/-- The state h of the party i is erased, and its slots close. -/
theorem erase {h : ℕ} {i : I} (w : who[h]? = some i) :
    Tally pr par who (update first h none) (update b i ((b i).closed ((first h).elim ∅ fun f => Ico f (f + ρ.ns)))) p := by
  set b' := update b i ((b i).closed ((first h).elim ∅ fun f => Ico f (f + ρ.ns))) with hb
  have same (l : I) : (b' l).att = (b l).att ∧ (b' l).res = (b l).res ∧ (b' l).next = (b l).next := by
    rw [hb, update_apply]; split_ifs with e
    · subst e; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have old {h' f} (x : update first h none h' = some f) : h' ≠ h ∧ first h' = some f := by
    by_cases e : h' = h
    · subst e; simp at x
    · exact ⟨e, by rwa [update_of_ne e] at x⟩
  refine ⟨t.own, fun h' l => ?_, fun l => ?_, fun l => ?_, fun e h' l f w' x => ?_⟩
  · rw [update_apply]; split_ifs; exacts [rfl, t.fresh h' l]
  · rw [(same l).1, (same l).2.1]; exact t.paid l
  · obtain ⟨o, e, k, v⟩ := t.capped l
    rw [(same l).1, (same l).2.1]
    refine ⟨o, e, k, v.mono fun h' => ?_⟩
    by_cases e : h' = h
    · subst e; simp
    · rw [update_of_ne e]
  · obtain ⟨n, x⟩ := old x
    obtain ⟨a, c, d⟩ := t.slots e h' l f w' x
    refine ⟨(same l).2.2 ▸ a, fun j hj => ?_, fun h'' n' f' w'' x' => d h'' n' f' w'' (old x').2⟩
    rw [hb, update_apply]; split_ifs with z
    · subst z
      refine mem_sdiff.2 ⟨c j hj, ?_⟩
      rcases y : first h with _ | f'
      · simp
      · have := d h n.symm f' w y
        have := j.2
        simp only [Option.elim_some, mem_Ico]; omega
    · exact c j hj
/-- The state h passes Open. -/
theorem opened {h : ℕ} {u : U} (o : p.Owns h u) (n : first h = none) :
    Tally pr par who (update first h (some (b (par u)).next)) (update b (par u) (((b (par u)).opened ρ.ns).drawn ρ.K)) (p.earn pr u) := by
  have w := t.party o
  refine ⟨t.own, fun h' l => ?_, fun l => ?_, fun l => ?_, fun e h' l f w' x => ?_⟩
  · rw [update_of_ne (by rintro rfl; simp [List.getElem?_eq_none l] at w)]; exact t.fresh h' l
  · refine (t.paid l).change u (fun v hv => by simp [Purse.earn, update_of_ne hv]) ?_
    by_cases z : par u = l
    · subst z; simp only [Purse.earn, update_self, Books.opened, Books.drawn, if_true]; omega
    · simp only [z, if_false, update_of_ne (Ne.symm z), Purse.earn]; omega
  · obtain ⟨c, e, k, v⟩ := t.capped l
    by_cases z : l = par u
    · subst z
      rw [update_self]
      refine ⟨c + 1, by simp only [Books.opened, Books.drawn, e, Nat.mul_succ], k, v.change h (fun h' hh => by simp [update_of_ne hh, Purse.earn]) ?_⟩
      simp only [Books.opened, Books.drawn, Nat.mul_succ, n]; split_ifs <;> omega
    · rw [update_of_ne z]
      refine ⟨c, e, k, v.mono fun h' => ?_⟩
      by_cases y : h' = h
      · subst y; simp [w, Ne.symm z]
      · simp [update_of_ne y, Purse.earn]
  · have grow (l : I) : (b l).next ≤ (update b (par u) (((b (par u)).opened ρ.ns).drawn ρ.K) l).next ∧
        (b l).slots ⊆ (update b (par u) (((b (par u)).opened ρ.ns).drawn ρ.K) l).slots := by
      rw [update_apply]; split_ifs with z
      · subst z; exact ⟨Nat.le_add_right _ _, subset_union_left⟩
      · exact ⟨le_rfl, Subset.rfl⟩
    by_cases y : h' = h
    · subst y
      obtain rfl : l = par u := by simpa [w] using w'.symm
      obtain rfl : (b (par u)).next = f := by simpa using x
      rw [update_self]
      refine ⟨by simp [Books.opened, Books.drawn, e], fun j _ => ?_, fun h'' n' f' w'' x' => ?_⟩
      · have := j.2
        exact mem_union_right _ (mem_Ico.2 ⟨Nat.le_add_right _ _, by omega⟩)
      · rw [update_of_ne n'] at x'
        exact .inr (t.slots e h'' _ f' w'' x').1
    · rw [update_of_ne y] at x
      obtain ⟨a, c, d⟩ := t.slots e h' l f w' x
      refine ⟨a.trans (grow l).1, fun j hj => (grow l).2 (c j hj), fun h'' n' f' w'' x' => ?_⟩
      by_cases y' : h'' = h
      · subst y'
        obtain rfl : l = par u := by simpa [w] using w''.symm
        obtain rfl : (b (par u)).next = f' := by simpa using x'
        exact .inl a
      · exact d h'' n' f' w'' (by rwa [update_of_ne y'] at x')
/-- The state h gives the responses of the list js. -/
theorem pay {h f : ℕ} {u : U} {js : List (Fin ρ.K)} {b' : Books ρ} (o : p.Owns h u) (x : first h = some f) (r : p.Room pr h js) (s : ¬ p.Short pr u js)
    (e1 : b'.att = (b (par u)).att) (e2 : b'.next = (b (par u)).next) (e3 : b'.res = (b (par u)).res + js.length)
    (e4 : ∀ ℓ ∈ (b (par u)).slots, (∀ j ∈ js, ℓ ≠ f + j) → ℓ ∈ b'.slots) : Tally pr par who first (update b (par u) b') (p.pay pr h u js) := by
  have w := t.party o
  obtain ⟨r1, r2, r3, r4⟩ := r
  have card : #(p.sent h ∪ js.toFinset) = #(p.sent h) + js.length := by
    rw [card_union_of_disjoint (disjoint_right.2 fun j hj => r4 j (List.mem_toFinset.1 hj)),
      List.toFinset_card_of_nodup (r2.imp fun h => h.ne)]
  refine ⟨t.own, t.fresh, fun l => ?_, fun l => ?_, fun e h' l f' w' x' => ?_⟩
  · refine (t.paid l).change u (fun v hv => by simp [Purse.pay, update_of_ne hv]) ?_
    unfold Purse.Short at s
    by_cases z : par u = l
    · subst z; simp only [Purse.pay, update_self, if_true, e1, e3, Nat.mul_add, Nat.mul_comm pr.D js.length]; omega
    · simp only [z, if_false, update_of_ne (Ne.symm z), Purse.pay]; omega
  · obtain ⟨c, e, k, v⟩ := t.capped l
    by_cases z : l = par u
    · subst z
      rw [update_self]
      obtain ⟨j, -⟩ := List.exists_mem_of_ne_nil js r1
      refine ⟨c, e1 ▸ e, .inr j.pos, v.change h (fun h' hh => by simp [update_of_ne hh, Purse.pay]) ?_⟩
      simp only [Purse.pay, update_self, card, w, x, e3, Option.isSome_some, and_self, if_true]; omega
    · rw [update_of_ne z]
      refine ⟨c, e, k, v.mono fun h' => ?_⟩
      by_cases y : h' = h
      · subst y; simp [w, Ne.symm z]
      · simp [update_of_ne y, Purse.pay]
  · obtain ⟨a, c, d⟩ := t.slots e h' l f' w' x'
    by_cases z : l = par u
    · subst z
      rw [update_self]
      refine ⟨e2 ▸ a, fun j hj => ?_, d⟩
      by_cases y : h' = h
      · subst y
        obtain rfl : f = f' := by simpa [x] using x'
        simp only [Purse.pay, update_self, mem_union, List.mem_toFinset, not_or] at hj
        exact e4 _ (c j hj.1) fun j' hj' q => hj.2 (by rwa [show j = j' from Fin.ext (by omega)])
      · simp only [Purse.pay, update_of_ne y] at hj
        have := d h (Ne.symm y) f w x
        exact e4 _ (c j hj) fun j' _ q => by have := j.2; have := j'.2; omega
    · rw [update_of_ne z]
      refine ⟨a, fun j hj => c j fun m => hj ?_, d⟩
      simp only [Purse.pay, update_apply]; split_ifs with y
      · subst y; exact mem_union_left _ m
      · exact m
end Tally

/-- With no ledger the books always have room. -/
theorem holds (h1 : ρ.υ1 = 0) (h2 : ρ.υ2 = 0) (p1 : 0 ≤ ρ.pool1) (p2 : 0 ≤ ρ.pool2) (b : Books ρ) (n : ℕ) : b.Holds n :=
  ⟨fun v => by simpa [h1, Books.reserve1] using mul_nonneg p1 (energy_nonneg v), fun v => by simpa [h2, Books.reserve2] using mul_nonneg p2 (energy_nonneg v)⟩
end RimeCapped.Levers.Earned
