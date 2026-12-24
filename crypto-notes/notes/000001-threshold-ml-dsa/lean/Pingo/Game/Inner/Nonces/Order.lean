import Pingo.Game.Inner.Base

/-! # Pingo: what the order of calls gives on attempts

The cells of an attempt are sent after its leaf and before its state opens, and a score comes after. -/
noncomputable section
namespace Pingo.Game.Order
open Classical Function
open Common Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {l : Ledger Γ}
  {x : Inner Γ} {a : x.Ans}

theorem has_cons {y : Inner Γ} : Has (⟨x, a⟩ :: l) y ↔ y = x ∨ l.Has y := by
  constructor
  · rintro ⟨b, h⟩
    rcases List.mem_cons.1 h with e | h
    · exact .inl (congrArg Sigma.fst e)
    · exact .inr ⟨b, h⟩
  · rintro (rfl | ⟨b, h⟩)
    · exact ⟨a, List.mem_cons_self⟩
    · exact ⟨b, List.mem_cons_of_mem _ h⟩
theorem layout_cons {pid} (h : ∀ L, x ≠ .pool pid L) : layout (⟨x, a⟩ :: l) pid = l.layout pid := by
  cases x <;> simp only [layout, List.findSome?_cons]
  rw [if_neg fun e => h _ (by rw [e])]
theorem layout_keep (ok : l.Allows C T pick x) {pid} (h : l.layout pid ≠ none) : layout (⟨x, a⟩ :: l) pid = l.layout pid :=
  layout_cons fun _ e => by subst e; exact h ok
theorem place_keep (ok : l.Allows C T pick x) {ct y} (h : l.place ct = some y) : place (⟨x, a⟩ :: l) ct = some y := by
  obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 h
  have n : l.layout z.1 ≠ none := fun n => by simp [n] at e
  refine Option.bind_eq_some_iff.2 ⟨z, Eq.trans ?_ hz, by rw [layout_keep ok n, e]⟩
  cases x <;> simp only [List.findSome?_cons]
  rw [if_neg fun e => by subst e; exact Option.some_ne_none _ (h.symm.trans ok.1)]
theorem place_layout {ct y} (h : l.place ct = some y) : l.layout y.1 = some y.2.2 := by
  obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 e
  exact hL
theorem twist_cons {pid b k j} (h : ∀ w, x ≠ .cells pid b k j w) : twist (⟨x, a⟩ :: l) pid b k j = l.twist pid b k j := by
  cases x <;> simp only [twist, List.findSome?_cons]
  rw [if_neg fun e => h _ (by cases e; rfl)]
theorem twist_self {pid b k j w a} : twist (⟨.cells pid b k j w, a⟩ :: l) pid b k j = some w := by
  simp only [twist, List.findSome?_cons, if_true]
theorem twist_keep {pid b k j} (h : l.twist pid b k j ≠ none) : twist (⟨x, a⟩ :: l) pid b k j ≠ none := by
  by_cases e : ∃ w, x = .cells pid b k j w
  · obtain ⟨w, rfl⟩ := e; rw [twist_self]; exact Option.some_ne_none _
  · rwa [twist_cons fun w h => e ⟨w, h⟩]
theorem scored_cons {pid b k j} (h : ∀ c, x ≠ .score pid b k j c) : scored (⟨x, a⟩ :: l) pid b k j = l.scored pid b k j := by
  cases x <;> simp only [scored, List.findSome?_cons]
  rw [if_neg fun e => h _ (by cases e; rfl)]
theorem opened_keep (ok : l.Allows C T pick x) {pid b j} : l.Opened pid b j → Opened (⟨x, a⟩ :: l) pid b j :=
  fun ⟨ct, L, last, p, h⟩ => ⟨ct, L, last, place_keep ok p, has_cons.2 (.inr h)⟩

/-- All cells of `j` in the block of the content were sent. -/
def Full (l : Ledger Γ) (ct : Dig) (j : Place Γ) : Prop := ∃ y ∈ l.place ct, ∀ k < y.2.2.size, l.twist y.1 y.2.1 k j ≠ none
theorem Full.keep (ok : l.Allows C T pick x) {ct j} : Full l ct j → Full (⟨x, a⟩ :: l) ct j :=
  fun ⟨y, p, h⟩ => ⟨y, place_keep ok p, fun k hk => twist_keep (h k hk)⟩
structure Good (l : Ledger Γ) : Prop where
  leaf : ∀ pid b k j, l.Has (.leaf pid b k j) → l.layout pid ≠ none
  commit : ∀ pid b j, l.Has (.commit pid b j) → ∃ L ∈ l.layout pid, ∀ k < L.size, l.Has (.leaf pid b k j)
  twist : ∀ pid b k j, l.twist pid b k j ≠ none → l.layout pid ≠ none ∧ l.Has (.leaf pid b k j)
  reply : ∀ ct j y, l.Has (.reply ct j y) → Full l ct j
  opens : ∀ ct j y, l.Has (.opens ct j y) → Full l ct j
  scored : ∀ pid b k j, l.scored pid b k j ≠ none → l.Opened pid b j
theorem Good.nil : Good ([] : Ledger Γ) :=
  ⟨fun _ _ _ _ ⟨_, h⟩ => (nomatch h), fun _ _ _ ⟨_, h⟩ => (nomatch h), fun _ _ _ _ h => (h rfl).elim, fun _ _ _ ⟨_, h⟩ => (nomatch h), fun _ _ _ ⟨_, h⟩ => (nomatch h),
    fun _ _ _ _ h => (h rfl).elim⟩
theorem Good.cons (g : Good l) (ok : l.Allows C T pick x) : Good (⟨x, a⟩ :: l) := by
  have keep {pid L} (h : l.layout pid = some L) : layout (⟨x, a⟩ :: l) pid = some L := by
    rw [layout_keep ok (by simp [h]), h]
  refine ⟨fun pid b k j h => ?_, fun pid b j h => ?_, fun pid b k j h => ?_, fun ct j y h => ?_, fun ct j y h => ?_, fun pid b k j h => ?_⟩
  · have n : l.layout pid ≠ none := by
      rcases has_cons.1 h with rfl | h
      · obtain ⟨-, L, hL, -⟩ := ok; exact fun n => Option.some_ne_none _ (hL.symm.trans n)
      · exact g.leaf _ _ _ _ h
    rwa [layout_keep ok n]
  · obtain ⟨L, hL, all⟩ : ∃ L ∈ l.layout pid, ∀ k < L.size, l.Has (.leaf pid b k j) := by
      rcases has_cons.1 h with rfl | h
      · obtain ⟨-, L, hL, -, -, -, all⟩ := ok; exact ⟨L, hL, all⟩
      · exact g.commit _ _ _ h
    exact ⟨L, keep hL, fun k hk => has_cons.2 (.inr (all k hk))⟩
  · obtain ⟨n, hl⟩ : l.layout pid ≠ none ∧ l.Has (.leaf pid b k j) := by
      by_cases e : ∃ w, x = .cells pid b k j w
      · obtain ⟨w, rfl⟩ := e
        obtain ⟨-, c, L, hL, -, -, -, hk⟩ := ok
        obtain ⟨L', hL', all⟩ := g.commit _ _ _ c
        obtain rfl : L = L' := Option.some.inj (hL.symm.trans hL')
        exact ⟨fun n => Option.some_ne_none _ (hL.symm.trans n), all k hk⟩
      · exact g.twist _ _ _ _ (by rwa [twist_cons fun w h => e ⟨w, h⟩] at h)
    exact ⟨by rwa [layout_keep ok n], has_cons.2 (.inr hl)⟩
  · refine Full.keep ok ?_
    rcases has_cons.1 h with rfl | h
    · obtain ⟨-, -, y, p, -, all, -⟩ := ok; exact ⟨y, p, all⟩
    · exact g.reply _ _ _ h
  · refine Full.keep ok ?_
    rcases has_cons.1 h with rfl | h
    · obtain ⟨⟨z, r⟩, -⟩ := ok; exact g.reply _ _ _ r
    · exact g.opens _ _ _ h
  · refine opened_keep ok ?_
    by_cases e : ∃ c, x = .score pid b k j c
    · obtain ⟨c, rfl⟩ := e; exact ok.2.2.1
    · exact g.scored _ _ _ _ (by rwa [scored_cons fun w h => e ⟨w, h⟩] at h)
theorem Good.shut (g : Good l) {pid b k j L} (hL : l.layout pid = some L) (hk : k < L.size) (n : l.twist pid b k j = none) :
    ¬ l.Opened pid b j := fun ⟨_, L', _, p, h⟩ => by
  obtain ⟨y, q, all⟩ := g.opens _ _ _ h
  obtain rfl : y = (pid, b, L') := Option.some.inj (q.symm.trans p)
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans (place_layout p))
  exact all k hk n
/-- A state opens by the call opens alone. -/
theorem Good.opened (g : Good l) (ok : l.Allows C T pick x) {pid b j} : Opened (⟨x, a⟩ :: l) pid b j ↔
    l.Opened pid b j ∨ ∃ ct last L, x = .opens ct j last ∧ l.place ct = some (pid, b, L) := by
  refine ⟨fun ⟨ct, L, last, p, h⟩ => ?_, ?_⟩
  · have back (f : Full l ct j) : l.place ct = some (pid, b, L) := by
      obtain ⟨y, q, -⟩ := f; rw [← p, place_keep ok q]; exact q
    rcases has_cons.1 h with rfl | h
    · obtain ⟨⟨z, r⟩, -⟩ := id ok; exact .inr ⟨ct, last, L, rfl, back (g.reply _ _ _ r)⟩
    · exact .inl ⟨ct, L, last, back (g.opens _ _ _ h), h⟩
  · rintro (h | ⟨ct, last, L, rfl, p⟩)
    · exact opened_keep ok h
    · exact ⟨ct, L, last, place_keep ok p, has_cons.2 (.inl rfl)⟩
end Pingo.Game.Order
