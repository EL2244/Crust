import Refine.ChainFields.Statement
/-! # The seeds that stay -/
noncomputable section
namespace Refine.ChainFields
open Spec Classical
open Common (Bytes)

variable {V : Type}

theorem trim_suffix (floor : At) : ∀ l : List (At × V), trim floor l <:+ l
  | [] => List.suffix_rfl
  | x :: l => by
    rw [trim]; split
    exacts [(trim_suffix floor l).trans (List.suffix_cons x l), List.suffix_rfl]

/-- An entry at or above the floor stays, and so does one with fewer than 256 entries behind it. -/
theorem mem_trim (floor : At) {x : At × V} : ∀ l : List (At × V), l.Pairwise (·.1 < ·.1) → x ∈ l →
    (floor ≤ x.1 ∨ (l.filter (x.1 < ·.1)).length < 256) → x ∈ trim floor l
  | [], _, h, _ => h
  | y :: l, hl, h, hx => by
    rw [trim]; split
    swap; · exact h
    rename_i c
    obtain ⟨hy, hl⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 h with rfl | h
    · rcases hx with hx | hx
      · exact absurd c.2 (not_lt.2 hx)
      · rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2 (by simpa using fun a b z => hy (a, b) z)] at hx
        omega
    · refine mem_trim floor l hl h (hx.imp_right fun z => lt_of_le_of_lt ?_ z)
      exact ((List.sublist_cons_self y l).filter _).length_le

/-- Rising entries whose rounds lie among three are at most three. -/
theorem three {l : List (At × V)} (hl : l.Pairwise (·.1 < ·.1)) {a b c : At} (h : ∀ x ∈ l, ¬(x.1 ≠ a ∧ x.1 ≠ b ∧ x.1 ≠ c)) :
    l.length ≤ 3 := by
  have nd : (l.map (·.1)).Nodup := List.pairwise_map.2 (hl.imp ne_of_lt)
  have : (l.map (·.1)).Subperm [a, b, c] := nd.subperm fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := h x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  simpa using this.length_le

theorem kept_seeds : Kept := by
  intro V r a v ⟨hr, hn⟩
  generalize hm : r.held.filter (·.1 < a) ++ (a, v) :: r.held.filter (a < ·.1) = m
  have mem : ∀ x, x ∈ m ↔ x = (a, v) ∨ (x ∈ r.held ∧ x.1 ≠ a) := fun x => by
    simp only [← hm, List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
    constructor
    · rintro (⟨h, h'⟩ | h | ⟨h, h'⟩)
      exacts [.inr ⟨h, ne_of_lt h'⟩, .inl h, .inr ⟨h, ne_of_gt h'⟩]
    · rintro (h | ⟨h, h'⟩)
      · exact .inr (.inl h)
      · rcases lt_or_gt_of_ne h' with c | c
        exacts [.inl ⟨h, c⟩, .inr (.inr ⟨h, c⟩)]
  have rises : m.Pairwise (·.1 < ·.1) := by
    rw [← hm, List.pairwise_append, List.pairwise_cons]
    refine ⟨hr.filter _, ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2, hr.filter _⟩, fun y hy z hz => ?_⟩
    have hy' : y.1 < a := by simpa using (List.mem_filter.1 hy).2
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy'
    · exact lt_trans hy' (by simpa using (List.mem_filter.1 hz).2)
  have count : ∀ p : At × V → Bool, (m.filter p).length ≤ (r.held.filter p).length + 1 := fun p => by
    have nd : (m.filter p).Nodup := (rises.filter p).imp fun h e => by rw [e] at h; exact lt_irrefl _ h
    have : (m.filter p).Subperm ((a, v) :: r.held.filter p) := nd.subperm fun y hy => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
      rcases (mem y).1 h1 with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h.1, h2⟩)
    simpa using this.length_le
  have newer : ∀ p : At × V → Bool, (m.filter p).length ≤ (((a, v) :: r.held.filter (·.1 ≠ a)).filter p).length := fun p => by
    have nd : (m.filter p).Nodup := (rises.filter p).imp fun h e => by rw [e] at h; exact lt_irrefl _ h
    refine List.Subperm.length_le (nd.subperm fun y hy => ?_)
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    refine List.mem_filter.2 ⟨?_, h2⟩
    rcases (mem y).1 h1 with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h.1, decide_eq_true h.2⟩)
  have whole : m.length ≤ r.held.length + 1 := by simpa using count fun _ => true
  have sub := (trim_suffix r.floor m).sublist
  have rl := rises.sublist sub
  have ll := sub.length_le
  have held : (r.put a v).held = if 65536 < (trim r.floor m).length then
      (trim r.floor m).eraseP fun x => x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built else trim r.floor m := by
    rw [← hm]; rfl
  have keep := fun x => mem_trim (x := x) r.floor m rises
  generalize trim r.floor m = l at sub rl ll held keep
  unfold Record.Good
  rw [held]
  split
  swap
  · refine ⟨⟨rl, by omega⟩, fun x hx => (mem x).1 (sub.subset hx), fun x hx c => keep x ((mem x).2 hx) ?_⟩
    exact c.imp (·.1) fun z => lt_of_le_of_lt (newer _) z
  rename_i full
  rcases List.exists_or_eq_self_of_eraseP (fun x => decide (x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built)) l with e | ⟨y, l₁, l₂, h1, h2, rfl, e⟩
  · have := three rl fun x hx z => by
      have := List.length_eraseP_of_mem (p := fun x => decide (x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built)) hx (by simpa using z)
      rw [e] at this; omega
    omega
  rw [e]
  have s2 : (l₁ ++ l₂).Sublist (l₁ ++ y :: l₂) := (List.sublist_cons_self y l₂).append_left l₁
  simp only [List.length_append, List.length_cons] at full ll
  refine ⟨⟨rl.sublist s2, by simp; omega⟩, fun x hx => (mem x).1 (sub.subset (s2.subset hx)), fun x hx c => ?_⟩
  have inl := keep x ((mem x).2 hx) (c.imp (·.1) fun z => lt_of_le_of_lt (newer _) z)
  have ne : x ≠ y := by
    rintro rfl
    have h2 : x.1 ≠ r.floor ∧ x.1 ≠ r.tested ∧ x.1 ≠ r.built := by simpa using h2
    rcases c with ⟨-, c⟩ | c
    · rcases c with c | c
      · omega
      · tauto
    · have p := List.pairwise_append.1 rl
      have few := three p.1 fun z hz => by simpa using h1 z hz
      have l2 : l₂.Sublist (m.filter (x.1 < ·.1)) := by
        have all : l₂.filter (x.1 < ·.1) = l₂ :=
          List.filter_eq_self.2 fun z hz => decide_eq_true ((List.pairwise_cons.1 p.2.1).1 z hz)
        rw [← all]
        refine List.Sublist.filter _ ?_
        exact ((List.sublist_cons_self x l₂).trans (List.sublist_append_right l₁ _)).trans sub
      have := l2.length_le
      have := newer (x.1 < ·.1)
      omega
  simpa [ne] using inl

end Refine.ChainFields
