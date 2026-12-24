import Pingo.Game.Inner.Replies.Defs

/-! # Pingo: what the rules keep, for the hop on replies -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {l : Ledger Γ} {T pick} {x : Inner Γ} {a : x.Ans}

theorem layout_keep (h : l.Allows C T pick x) {pid L} (e : l.layout pid = some L) : layout (⟨x, a⟩ :: l) pid = some L := by
  by_cases p : ∃ q M, x = .pool q M
  · obtain ⟨q, M, rfl⟩ := p
    have : q ≠ pid := fun c => by subst c; simp only [Allows] at h; simp [h] at e
    simp [this, e]
  · rw [layout_skip _ fun c => p ⟨_, _, c⟩, e]
theorem place_keep (h : l.Allows C T pick x) {ct y} (e : l.place ct = some y) : place (⟨x, a⟩ :: l) ct = some y := by
  obtain ⟨pid, b, L⟩ := y
  refine place_some.2 ⟨?_, layout_keep h (place_some.1 e).2⟩
  by_cases p : ∃ c q b, x = .content c q b
  · obtain ⟨c, q, b', rfl⟩ := p
    have : c ≠ ct := fun c => by subst c; simp only [Allows] at h; simp [h.1] at e
    simp [this, (place_some.1 e).1]
  · rw [content_skip _ fun c => p ⟨_, _, _, c⟩, (place_some.1 e).1]
theorem twist_keep {pid b k j} (e : l.twist pid b k j ≠ none) : twist (⟨x, a⟩ :: l) pid b k j ≠ none := fun h =>
  e (twist_eq_none.2 fun w c => twist_eq_none.1 h w c.cons)

/-- The facts on a ledger of allowed calls that the hop reads. -/
structure Good (C : Finset (Party Γ)) (l : Ledger Γ) : Prop where
  reply : ∀ ct j u, l.Has (.reply ct j u) → l.Has (.bind ct j) ∧ ∃ y ∈ l.place ct, l.Has (.commit y.1 y.2.1 j) ∧
    ∀ k < y.2.2.size, l.twist y.1 y.2.1 k j ≠ none
  bind : ∀ ct j, l.Has (.bind ct j) → ∃ y ∈ l.place ct, y.2.2.S j ∉ C ∧ ∀ x, l.place x = some y → l.Has (.bind x j) → x = ct
  gate : ∀ ct p j, l.Has (.gate ct p j) → Hides C l ct p j
  commit : ∀ pid b j, l.Has (.commit pid b j) → ∃ L ∈ l.layout pid, ∀ k < L.size, l.Has (.leaf pid b k j)
  cells : ∀ pid b k j w, l.Has (.cells pid b k j w) → l.Has (.leaf pid b k j) ∧ ∃ L ∈ l.layout pid, k < L.size
theorem Good.nil : Good C ([] : Ledger Γ) := by constructor <;> simp
theorem Good.cons (g : Good C l) (h : l.Allows C T pick x) : Good C (⟨x, a⟩ :: l) := by
  refine ⟨fun ct j u m => ?_, fun ct j m => ?_, fun ct p j m => ?_, fun pid b j m => ?_, fun pid b k j w m => ?_⟩
  · obtain ⟨hb, y, hy, hc, ht⟩ : l.Has (.bind ct j) ∧ ∃ y ∈ l.place ct, l.Has (.commit y.1 y.2.1 j) ∧
        ∀ k < y.2.2.size, l.twist y.1 y.2.1 k j ≠ none := by
      rcases has_cons.1 m with rfl | m
      · obtain ⟨-, hb, y, hy, -, ht, hc⟩ := h; exact ⟨hb, y, hy, hc, ht⟩
      · exact g.reply ct j u m
    exact ⟨hb.cons, y, place_keep h hy, hc.cons, fun k hk => twist_keep (ht k hk)⟩
  · have old : ∀ c y, place (⟨x, a⟩ :: l) c = some y → l.Has (.bind c j) → l.place c = some y := fun c y e m => by
      obtain ⟨y', hy', -⟩ := g.bind c j m
      rw [place_keep h hy'] at e; rwa [← e]
    rcases has_cons.1 m with rfl | m₀
    · obtain ⟨y, hy, hs, hu⟩ := id h
      refine ⟨y, place_keep h hy, hs, fun c e m => ?_⟩
      rcases has_cons.1 m with m | m
      · cases m; rfl
      · exact (hu c (old c y e m) m).elim
    · obtain ⟨y, hy, hs, hu⟩ := g.bind ct j m₀
      refine ⟨y, place_keep h hy, hs, fun c e m' => ?_⟩
      rcases has_cons.1 m' with rfl | m'
      · obtain ⟨y', hy', -, hu'⟩ := id h
        rw [place_keep h hy'] at e; cases e
        exact (hu' ct hy m₀).elim
      · exact hu c (old c y e m') m'
  · obtain ⟨y, hy, r⟩ : Hides C l ct p j := by
      rcases has_cons.1 m with rfl | m
      · obtain ⟨-, hb, y, hy, h1, h2, -⟩ := h
        obtain ⟨y', hy', hs, -⟩ := g.bind _ _ hb
        cases Option.mem_unique hy hy'; exact ⟨y, hy, h2, h1, hs⟩
      · exact g.gate ct p j m
    exact ⟨y, place_keep h hy, r⟩
  · obtain ⟨L, hL, r⟩ : ∃ L ∈ l.layout pid, ∀ k < L.size, l.Has (.leaf pid b k j) := by
      rcases has_cons.1 m with rfl | m
      · obtain ⟨-, L, hL, -, -, -, r⟩ := h; exact ⟨L, hL, r⟩
      · exact g.commit pid b j m
    exact ⟨L, layout_keep h hL, fun k hk => (r k hk).cons⟩
  · obtain ⟨hl, L, hL, r⟩ : l.Has (.leaf pid b k j) ∧ ∃ L ∈ l.layout pid, k < L.size := by
      rcases has_cons.1 m with rfl | m
      · obtain ⟨-, hc, L, hL, -, -, -, r⟩ := h
        obtain ⟨L', hL', r'⟩ := g.commit _ _ _ hc
        cases Option.mem_unique hL hL'; exact ⟨r' k r, L, hL, r⟩
      · exact g.cells pid b k j w m
    exact ⟨hl.cons, L, layout_keep h hL, r⟩

theorem has_reply {ct j} : l.replied ct j ≠ none ↔ ∃ u, l.Has (.reply ct j u) := by
  rw [Ne, replied_eq_none]; push Not; rfl
/-- A place replies on one content of a block at most. -/
theorem Good.one (g : Good C l) {pid b j ct ct' L} (s : Sent l pid b j ct) (e : l.place ct' = some (pid, b, L))
    (m : l.Has (.bind ct' j)) : ct' = ct := by
  obtain ⟨⟨M, hM⟩, r⟩ := s
  obtain ⟨u, r⟩ := has_reply.1 r
  obtain ⟨y, hy, -, hu⟩ := g.bind ct j (g.reply ct j u r).1
  cases Option.mem_unique hy hM
  obtain rfl : L = M := Option.some.inj ((place_layout e).symm.trans (place_layout hM))
  exact hu ct' e m
theorem Good.sent (g : Good C l) {pid b j ct} (s : Sent l pid b j ct) (U v) :
    sdOf l U v pid b j = (l.replied ct j).getD 0 - ∑ p, (v ct p j).getD 0 := by
  obtain ⟨⟨L, hL⟩, r⟩ := epsilon_spec (p := Sent l pid b j) ⟨ct, s⟩
  obtain ⟨u, r⟩ := has_reply.1 r
  rw [sdOf, if_pos ⟨ct, s⟩, g.one s hL (g.reply _ j u r).1]
theorem Good.committed (g : Good C l) {pid b j ct} (s : Sent l pid b j ct) : l.Has (.commit pid b j) := by
  obtain ⟨⟨L, hL⟩, r⟩ := s
  obtain ⟨u, r⟩ := has_reply.1 r
  obtain ⟨-, y, hy, hc, -⟩ := g.reply ct j u r
  cases Option.mem_unique hy hL; exact hc
end Pingo.Game.Replies
