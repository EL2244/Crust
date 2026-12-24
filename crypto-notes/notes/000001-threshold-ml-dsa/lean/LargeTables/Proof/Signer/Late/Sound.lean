import LargeTables.Proof.Signer.Plan

/-! # What the rules keep true of the record -/
noncomputable section
namespace LargeTables.Signer.Late
open MoulinTables
open Common Common.KeyOnly Function Classical
variable {F : Form} {p : Profile} {Q : ℕ}

structure Sound (s : Seen F p) : Prop where
  named : ∀ n e, s.lists n = some e → e.list.coin = n ∧ e.list.items.Nodup ∧ ∀ x ∈ e.list.positions, s.commits x.attempt ≠ none ∧ s.faces x.kit ≠ none
  frozen : ∀ n e k, s.lists n = some e → e.passed = some k → e.asked = k + 1
  apart : ∀ n e n' e' i i' x x', s.lists n = some e → s.lists n' = some e' → n ≠ n' → e.list.positions[i]? = some x →
    e'.list.positions[i']? = some x' → x.attempt = x'.attempt → (∃ k < i, e.passed = some k) ∨ ∃ k < i', e'.passed = some k
  covered : ∀ a y, s.commits a = some y → s.covers a ≠ none ∧ y.1.Wide F.row
  masked : ∀ κ a c D, s.masks κ = some (a, c, D) → s.commits a ≠ none
  faced : ∀ κ, s.masks κ ≠ none → s.faces κ ≠ none
theorem sound_start : Sound ({} : Seen F p) := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- The attempt had its verdict. -/
def Tested (s : Seen F p) (a : Name) : Prop := ∃ n e i x, s.lists n = some e ∧ e.list.positions[i]? = some x ∧ x.attempt = a ∧ i < e.asked
/-- The kit had its verdict. -/
def Asked (s : Seen F p) (κ : Name) : Prop := s.masks κ ≠ none ∧ ∃ n i e, s.home κ = some (n, i) ∧ s.lists n = some e ∧ i < e.asked

variable {s : Seen F p}
/-- The entry after a verdict. -/
def next (e : Entry p.base) (z : Option (Vec 5 Fq)) : Entry p.base := { e with asked := e.asked + 1, passed := z.map fun _ => e.asked }
theorem lists_verdict {a κ c D z o e i} (h : s.At a κ e i) (n) :
    (s.note (.verdict a κ c D) z o).lists n = if n = e.list.coin then some (next e z) else s.lists n := by
  simp only [Seen.note, Seen.after, h.1, Option.map_some, Option.some.injEq, eq_comm (a := e.list.coin)]
  split_ifs with c
  · rw [c, h.2.1]; rfl
  · rfl
/-- A list stays, with its positions, and its count of verdicts does not fall. -/
theorem lists_grow {x : Use F p} (al : s.Rules Q x) (r o) {n e} (h : s.lists n = some e) :
    ∃ e', (s.note x r o).lists n = some e' ∧ e'.list = e.list ∧ e.asked ≤ e'.asked := by
  cases x with
  | complete l => exact ⟨e, (update_of_ne (fun c => by rw [c, al.2.1] at h; cases h) _ _).trans h, rfl, le_rfl⟩
  | verdict a κ c D =>
    obtain ⟨-, e₀, t, -⟩ := al
    rw [lists_verdict t]
    split_ifs with c
    · obtain rfl : e₀ = e := Option.some.inj (t.2.1.symm.trans (c ▸ h))
      exact ⟨_, rfl, rfl, Nat.le_succ _⟩
    · exact ⟨e, h, rfl, le_rfl⟩
  | _ => exact ⟨e, h, rfl, le_rfl⟩
theorem Tested.note {x : Use F p} (al : s.Rules Q x) (r o) {a} (h : Tested s a) : Tested (s.note x r o) a := by
  obtain ⟨n, e, i, y, h1, h2, h3, h4⟩ := h
  obtain ⟨e', h5, h6, h7⟩ := lists_grow al r o h1
  exact ⟨n, e', i, y, h5, h6 ▸ h2, h3, h4.trans_le h7⟩
theorem Asked.note {x : Use F p} (al : s.Rules Q x) (r o) {κ} (h : Asked s κ) : Asked (s.note x r o) κ := by
  obtain ⟨m, n, i, e, h1, h2, h3⟩ := h
  obtain ⟨e', h5, -, h7⟩ := lists_grow al r o h2
  refine ⟨?_, n, i, e', ?_, h5, h3.trans_le h7⟩
  · cases x with
    | mask a κ' c => by_cases e : κ = κ' <;> simp [Seen.note, Seen.after, update_apply, e, m]
    | _ => exact m
  · cases x with
    | complete l =>
      have : (l.positions.map (·.kit)).idxOf? κ = none := List.idxOf?_eq_none_iff.2 fun hk => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
        exact m (al.2.2.2.2 y hy).2.2.1
      simp only [Seen.note, Seen.after, this, Option.elim_none, h1]
    | _ => exact h1
theorem tested_verdict {a κ c D} (al : s.Rules Q (.verdict a κ c D)) (z o) : Tested (s.note (.verdict a κ c D) z o) a := by
  obtain ⟨-, e, t, -⟩ := al
  obtain ⟨x, hx, ha, -⟩ := t.2.2
  exact ⟨_, next e z, e.asked, x, (lists_verdict t _).trans (if_pos rfl), hx, ha, Nat.lt_succ_self _⟩
theorem asked_verdict {a κ c D} (al : s.Rules Q (.verdict a κ c D)) (z o) : Asked (s.note (.verdict a κ c D) z o) κ := by
  obtain ⟨m, e, t, -⟩ := al
  exact ⟨by show s.masks κ ≠ none; simp [m], _, e.asked, next e z, t.1, (lists_verdict t _).trans (if_pos rfl), Nat.lt_succ_self _⟩
theorem not_asked {a κ c D} (al : s.Rules Q (.verdict a κ c D)) : ¬ Asked s κ := by
  obtain ⟨-, e, t, -⟩ := al
  rintro ⟨-, n, i, e', h1, h2, h3⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (t.1.symm.trans h1))
  obtain rfl : e = e' := Option.some.inj (t.2.1.symm.trans h2)
  exact lt_irrefl _ h3
theorem attempt_once {l : Listing p} (h : l.items.Nodup) {i i' : ℕ} {x x'} (e : l.positions[i]? = some x) (e' : l.positions[i']? = some x')
    (a : x.attempt = x'.attempt) : i = i' := by
  have n : (l.positions.map (·.attempt)).Nodup := by
    unfold Listing.items at h
    generalize l.positions = L at h
    induction L with
    | nil => simp
    | cons y L ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap, not_or, not_exists,
        not_and, List.map_cons, List.mem_map] at h ⊢
      exact ⟨fun z hz c => (h.1.2 z hz).1 (by rw [c]), ih h.2.2⟩
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 e'
  exact (List.Nodup.getElem_inj_iff n (hi := by simpa using h1) (hj := by simpa using h2)).1 (by simpa using a)

namespace Sound
variable (h : Sound s)
include h
theorem at_commit {a κ e i} (t : s.At a κ e i) : s.commits a ≠ none ∧ s.faces κ ≠ none := by
  obtain ⟨x, hx, rfl, rfl⟩ := t.2.2
  exact (h.named _ e t.2.1).2.2 x (List.mem_of_getElem? hx)
theorem not_tested {a κ c D} (al : s.Rules Q (.verdict a κ c D)) : ¬ Tested s a := by
  obtain ⟨-, e, t, open', -⟩ := al
  rintro ⟨n, e', i, y, h1, h2, h3, h4⟩
  obtain ⟨x, hx, ha, -⟩ := t.2.2
  by_cases c : n = e.list.coin
  · obtain rfl : e = e' := Option.some.inj (t.2.1.symm.trans (c ▸ h1))
    exact h4.ne (attempt_once (h.named _ e h1).2.1 h2 hx (h3.trans ha.symm))
  · rcases h.apart n e' _ e i _ y x h1 t.2.1 c h2 hx (h3.trans ha.symm) with ⟨k, k1, k2⟩ | ⟨k, -, k2⟩
    · have := h.frozen n e' k h1 k2; omega
    · rw [open'] at k2; cases k2
theorem fresh_untested {a} (c : s.commits a = none) : ¬ Tested s a := by
  rintro ⟨n, e, i, x, h1, h2, rfl, -⟩
  exact ((h.named n e h1).2.2 x (List.mem_of_getElem? h2)).1 c
theorem note {x : Use F p} (al : s.Rules Q x) (r o) : Sound (s.note x r o) := by
  cases x with
  | key | coin | plus => exact { h with }
  | nonce a v =>
    refine { h with covered := fun b y e => ⟨?_, (h.covered b y e).2⟩ }
    by_cases c : b = a <;> simp [Seen.note, Seen.after, update_apply, c, (h.covered b y e).1]
  | kit κ v =>
    have up {b} (t : s.faces b ≠ none) : (s.note (.kit κ v) r o).faces b ≠ none := by
      by_cases c : b = κ <;> simp [Seen.note, Seen.after, update_apply, c, t]
    exact { h with
      named := fun n e t => ⟨(h.named n e t).1, (h.named n e t).2.1, fun y hy => ⟨((h.named n e t).2.2 y hy).1, up ((h.named n e t).2.2 y hy).2⟩⟩
      faced := fun b t => up (h.faced b t) }
  | commit a v =>
    have up {b} (t : s.commits b ≠ none) : (s.note (.commit a v) r o).commits b ≠ none := by
      by_cases c : b = a <;> simp [Seen.note, Seen.after, update_apply, c, t]
    refine { h with
      named := fun n e t => ⟨(h.named n e t).1, (h.named n e t).2.1, fun y hy => ⟨up ((h.named n e t).2.2 y hy).1, ((h.named n e t).2.2 y hy).2⟩⟩
      covered := fun b y e => ?_, masked := fun κ b c D e => up (h.masked κ b c D e) }
    by_cases c : b = a
    · subst c
      obtain rfl : (v, r) = y := by simpa [Seen.note, Seen.after] using e
      exact ⟨al.1, al.2.2.2.2⟩
    · exact h.covered b y (by simpa [Seen.note, Seen.after, update_of_ne c] using e)
  | mask a κ c =>
    refine { h with masked := fun κ' b c' D e => ?_, faced := fun κ' e => ?_ }
    swap
    · by_cases t : κ' = κ
      · obtain ⟨-, -, e, i, t'⟩ := al
        exact t ▸ (h.at_commit t').2
      · exact h.faced κ' (by simpa [Seen.note, Seen.after, update_of_ne t] using e)
    by_cases t : κ' = κ
    · subst t
      obtain ⟨rfl, -⟩ : a = b ∧ _ := by simpa [Seen.note, Seen.after] using e
      obtain ⟨-, -, e, i, t⟩ := al
      exact (h.at_commit t).1
    · exact h.masked κ' b c' D (by simpa [Seen.note, Seen.after, update_of_ne t] using e)
  | complete l =>
    have cases {n e} (t : (s.note (.complete l) r o).lists n = some e) :
        n = l.coin ∧ e = { list := l, picks := o.map (·.2) } ∨ n ≠ l.coin ∧ s.lists n = some e := by
      by_cases c : n = l.coin
      · exact .inl ⟨c, by simpa [Seen.note, Seen.after, c, eq_comm] using t⟩
      · exact .inr ⟨c, by simpa [Seen.note, Seen.after, update_of_ne c] using t⟩
    refine { h with named := fun n e t => ?_, frozen := fun n e k t => ?_, apart := fun n e n' e' i i' x x' t t' ne a a' c => ?_ }
    · rcases cases t with ⟨rfl, rfl⟩ | ⟨-, t⟩
      · exact ⟨rfl, al.2.2.2.1, fun y hy => ⟨(al.2.2.2.2 y hy).1, (al.2.2.2.2 y hy).2.1⟩⟩
      · exact h.named n e t
    · rcases cases t with ⟨rfl, rfl⟩ | ⟨-, t⟩
      · nofun
      · exact h.frozen n e k t
    · rcases cases t with ⟨rfl, rfl⟩ | ⟨-, t⟩ <;> rcases cases t' with ⟨rfl, rfl⟩ | ⟨-, t'⟩
      · exact absurd rfl ne
      · exact .inr ((al.2.2.2.2 x (List.mem_of_getElem? a)).2.2.2 n' e' i' x' t' a' (.inl c.symm))
      · exact .inl ((al.2.2.2.2 x' (List.mem_of_getElem? a')).2.2.2 n e i x t a (.inl c))
      · exact h.apart n e n' e' i i' x x' t t' ne a a' c
  | verdict a κ c D =>
    obtain ⟨-, e₀, t₀, open', -⟩ := al
    have cases {n e} (t : (s.note (.verdict a κ c D) r o).lists n = some e) :
        n = e₀.list.coin ∧ e = next e₀ r ∨ n ≠ e₀.list.coin ∧ s.lists n = some e := by
      rw [lists_verdict t₀] at t
      split_ifs at t with c
      · exact .inl ⟨c, (Option.some.inj t).symm⟩
      · exact .inr ⟨c, t⟩
    refine { h with named := fun n e t => ?_, frozen := fun n e k t => ?_, apart := fun n e n' e' i i' x x' t t' ne a a' c => ?_ }
    · rcases cases t with ⟨rfl, rfl⟩ | ⟨-, t⟩
      · exact h.named _ e₀ t₀.2.1
      · exact h.named n e t
    · rcases cases t with ⟨rfl, rfl⟩ | ⟨-, t⟩
      · cases r <;> simp [next]
      · exact h.frozen n e k t
    · rcases cases t with ⟨rfl, rfl⟩ | ⟨-, t⟩ <;> rcases cases t' with ⟨rfl, rfl⟩ | ⟨-, t'⟩
      · exact absurd rfl ne
      · exact .inr ((h.apart _ e₀ n' e' i i' x x' t₀.2.1 t' ne a a' c).resolve_left (by simp [open']))
      · exact .inl ((h.apart n e _ e₀ i i' x x' t t₀.2.1 ne a a' c).resolve_right (by simp [open']))
      · exact h.apart n e n' e' i i' x x' t t' ne a a' c
end Sound

end LargeTables.Signer.Late
