import Model.AM.WithC
import Model.AM.Star
namespace E2E.AD.MK
open Lean.Grind MM Fields Classical E2E.PE

/-- The honest rounder after H0 if i is in H0, and else i. -/
def partner (R : Par) (i : Id) : Id := if i ∈ R.H0 then (R.hon R.D).getD (R.f + 1) i else i
def swp (i k j : Id) : Id := if j = i then k else if j = k then i else j
theorem swp_swp (i k j : Id) : swp i k (swp i k j) = j := by unfold swp; grind
theorem swp_self (i j : Id) : swp i i j = j := by unfold swp; grind
theorem swp_other {i k j : Id} (h1 : j ≠ i) (h2 : j ≠ k) : swp i k j = j := by unfold swp; grind
theorem swp_mem {i k j : Id} {H : List Id} (h : i = k ∨ (i ∈ H ∧ k ∈ H)) (hj : j ∈ H) : swp i k j ∈ H := by unfold swp; grind

section
variable {F : Type} [Field F]
theorem lsum_swp {i k : Id} {H : List Id} (hH : H.Nodup) (h : i = k ∨ (i ∈ H ∧ k ∈ H)) (g : Id → F) :
    lsum H (fun j => g (swp i k j)) = lsum H g := by
  by_cases e : i = k
  · subst e; exact lsum_congr fun j _ => by rw [swp_self]
  · have hm := h.resolve_left e
    have : lsum H (fun j => g (swp i k j) - g j) = 0 := by
      rw [lsum_subset (m := [i, k]) hH (by simp [e]) (by simp [hm.1, hm.2]) fun j _ hj => by
        rw [swp_other (fun x => hj (by simp [x])) fun x => hj (by simp [x])]; grind]
      simp only [lsum_cons, lsum_nil, swp, if_true, Ne.symm e, if_false]; grind
    rw [lsum_sub] at this; grind
theorem take_filter_out {i : Id} (l : List Id) (n : Nat) (h : i ∉ l.take n) : (l.filter (· ≠ i)).take n = l.take n := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons, _root_.not_or] at h
      have : a ≠ i := Ne.symm h.1
      rw [List.filter_cons_of_pos (by simpa using this), List.take_succ_cons, List.take_succ_cons, ih n h.2]
theorem take_filter_in {i : Id} (g : Id → F) (l : List Id) (hl : l.Nodup) (n : Nat) (hn : n < l.length) (h : i ∈ l.take n) :
    lsum (l.take n) (fun j => g (swp i (l.getD n i) j)) = lsum ((l.filter (· ≠ i)).take n) g := by
  induction l generalizing n with
  | nil => cases hn
  | cons a l ih => cases n with
    | zero => cases h
    | succ n =>
      have hn' : n < l.length := by simpa using hn
      have nd := List.nodup_cons.1 hl
      have ek : (a :: l).getD (n + 1) i = l[n] := by simp [hn']
      rw [ek, List.take_succ_cons, lsum_cons]
      by_cases e : a = i
      · subst e
        have f1 : (a :: l).filter (· ≠ a) = l := by
          rw [List.filter_cons_of_neg (by simp)]
          exact List.filter_eq_self.2 fun x hx => by
            have : x ≠ a := fun z => nd.1 (z ▸ hx)
            simpa using this
        rw [f1, List.take_add_one, List.getElem?_eq_getElem hn', Option.toList_some, lsum_append, lsum_cons, lsum_nil,
          lsum_congr (g := g) fun j hj => by
            have hm := List.mem_of_mem_take hj
            have n1 : j ≠ a := fun z => nd.1 (z ▸ hm)
            have n2 : j ≠ l[n] := fun z => by
              obtain ⟨u, hu, eu⟩ := List.mem_take_iff_getElem.1 hj
              have := (List.getElem_inj nd.2).1 (eu.trans z)
              omega
            rw [swp_other n1 n2]]
        simp only [swp, if_true]; grind
      · have hi : i ∈ l.take n := by simpa [Ne.symm e] using h
        have := ih nd.2 n hn' hi
        rw [show l.getD n i = l[n] by simp [hn']] at this
        have n2 : a ≠ l[n] := fun z => nd.1 (by rw [z]; exact List.getElem_mem hn')
        rw [List.filter_cons_of_pos (by simpa using e), List.take_succ_cons, lsum_cons, this, swp_other e n2]
end

variable {R : Par} {i : Id}
theorem hon_addC (l : List Id) : (R.addC i).hon l = (R.hon l).filter (· ≠ i) := by
  unfold Par.hon; rw [List.filter_filter]
  exact List.filter_congr fun j _ => by
    by_cases e : j = i
    · subst e; simp [Par.addC, upd]
    · simp [Par.addC, upd, e]
theorem H0_sub : R.H0 ⊆ R.hon R.D := (List.take_sublist _ _).subset
theorem honD_nodup (h : R.Ok) : (R.hon R.D).Nodup := (D_nodup h).filter _
theorem honD_long (h : R.Ok) (h' : (R.addC i).Ok) (hi : i ∈ R.hon R.D) : R.f + 1 < (R.hon R.D).length := by
  have a := hon_len h' (D_nodup h') (D_sub h')
  have b := D_len h
  have c : ((R.hon R.D).filter (· ≠ i)).length < (R.hon R.D).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨i, hi, by simp⟩
  have e : (R.addC i).hon (R.addC i).D = (R.hon R.D).filter (· ≠ i) := hon_addC R.D
  have e2 : (R.addC i).D = R.D := rfl
  have e3 : (R.addC i).f = R.f := rfl
  rw [e, e2, e3] at a; omega
theorem partner_ok (h : R.Ok) (h' : (R.addC i).Ok) : i = partner R i ∨ (i ∈ R.hon R.D ∧ partner R i ∈ R.hon R.D) := by
  unfold partner; split
  · rename_i c
    have := honD_long h h' (H0_sub c)
    exact .inr ⟨H0_sub c, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.getElem_mem _⟩
  · exact .inl rfl
theorem lsum_H0 {F : Type} [Field F] (h : R.Ok) (h' : (R.addC i).Ok) (g : Id → F) :
    lsum R.H0 (fun j => g (swp i (partner R i) j)) = lsum (R.addC i).H0 g := by
  have e : (R.addC i).H0 = ((R.hon R.D).filter (· ≠ i)).take (R.f + 1) := congrArg (List.take (R.f + 1)) (hon_addC R.D)
  rw [e]; unfold partner; split
  · rename_i c; exact take_filter_in g _ (honD_nodup h) _ (honD_long h h' (H0_sub c)) c
  · rename_i c; rw [take_filter_out _ _ c]; exact lsum_congr fun j _ => by rw [swp_self]
theorem swp_cor (h : R.Ok) (h' : (R.addC i).Ok) {j : Id} (hj : R.C j = true) : swp i (partner R i) j = j := by
  rcases partner_ok h h' with e | ⟨a, b⟩
  · rw [← e, swp_self]
  · have := (mem_hon.1 a).2; have := (mem_hon.1 b).2
    exact swp_other (fun z => by simp_all) fun z => by simp_all

theorem wipe_mv {C : Id → Bool} {d : Strm} (hp : Quiet C d.p) (hq : Quiet C d.q) {ω : Om} {bk : Bx → Fin (2 ^ 128)}
    (hb : ∀ x, C x.1 = true → bk x = ω.2.2 x) (e : wipe C ω = ω) : wipe C (tr d (ω.1, ω.2.1, bk)) = tr d (ω.1, ω.2.1, bk) := by
  have e1 := congrArg (·.1) e; have e2 := congrArg (·.2.1) e; have e3 := congrArg (·.2.2) e
  simp only [wipe, tr, Prod.mk.injEq] at e1 e2 e3 ⊢
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · have := congrFun e1 x
    split
    · rename_i c; rw [if_pos c] at this
      simp only [trF, ← this]; rw [hp _ _ _ _ (by simp only [Bool.or_eq_true] at c; grind)]; grind
    · rfl
  · have := congrFun e2 x
    split
    · rename_i c; rw [if_pos c] at this
      simp only [trF, ← this]; rw [hq _ _ _ _ (by simp only [Bool.or_eq_true] at c; grind)]; grind
    · rfl
  · have := congrFun e3 x
    split
    · rename_i c; rw [if_pos c] at this; rw [hb x c, ← this]
    · rfl

end E2E.AD.MK
