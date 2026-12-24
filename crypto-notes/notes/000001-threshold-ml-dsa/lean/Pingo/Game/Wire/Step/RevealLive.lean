import Pingo.Game.Wire.Steps
import Pingo.Game.Inner.Ledger.Lookup
import Pingo.Game.Inner.Ledger.Seats
import Pingo.Seeds.Main

/-! # Pingo: a content to which all honest signers are bound stands on the true toss -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ}

/-- Each digest has one input in the record. -/
def Rec.Single (L : Rec Γ) : Prop := ∀ p p' d, L.Gave p d → L.Gave p' d → p = p'

theorem Tabs.of_source (T : Tabs g C key s L) {d p} (e : s.book.source d = some p) : L.Gave p d := by
  unfold Book.source at e
  split_ifs at e with x
  obtain rfl := Option.some.inj e
  exact T.table _ _ x.choose_spec
theorem Tabs.source (T : Tabs g C key s L) (one : L.Single) {d p} (e : L.Gave p d) (n : ¬ s.Hit C (.digest p)) :
    s.book.source d = some p := by
  have x : ∃ p, s.book.table (.other (.digest p)) = some d := by
    rcases T.covered _ _ e with t | ⟨y, q, t⟩
    · exact ⟨p, t⟩
    · obtain rfl : Other.digest p = y := by injection q
      exact (t.elim n id).elim
  rw [Book.source, dif_pos x]
  exact congrArg some (one _ _ _ (T.table _ _ x.choose_spec) e)

theorem Names.honest (N : Names g C key s L h) {pid j Y} (o : h.owner pid j ≠ none) (e : s.ledger.layout pid = some Y) :
    Y.S j ∉ C := by
  obtain ⟨n, o⟩ := Option.ne_none_iff_exists'.1 o
  obtain ⟨Y', e', st, -⟩ := N.owner _ _ _ o
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact (N.started _ _ _ st).2.1
theorem Names.honest_point (N : Names g C key s L h) {pid lst j Y} (p : s.ledger.Has (.point lst j))
    (l : s.ledger.listed lst = some pid) (e : s.ledger.layout pid = some Y) : Y.S j ∉ C :=
  let ⟨_, m⟩ := p; N.honest (N.about _ m (pid, j) (by simp [Ledger.about, l])) e
theorem card_honest (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (Y : Layout Γ) : Γ.row.f + 1 ≤ #{l : Place Γ | Y.S l ∉ C} := by
  have a := (sized r).half
  have b := (card_within Y C).trans few
  have c : ({l : Place Γ | Y.S l ∉ C} : Finset _) = (Seeds.within Y.S.toEmbedding C)ᶜ := by ext l; simp
  rw [c, card_compl, Fintype.card_fin]; omega

/-- A signer that is bound to a content is ready on its `tr`. -/
theorem Names.ready_of_bound (N : Names g C key s L h) (one : L.Single) {ct pid b Y tr mu cm x l}
    (pl : s.ledger.place ct = some (pid, b, Y)) (gc : L.Gave (.content tr b mu cm x) ct) (e : s.ledger.Has (.bind ct l)) :
    h.ready pid l = some tr ∧ ∃ n r, (s.book.desk (Y.S l)).approved n = some (univ.map Y.S.toEmbedding, r) ∧
      L.Digests key (format r) mu := by
  obtain ⟨y, hy, -, tr', mu', cm', x', n, r, a, c, d, f⟩ := (N.bound ct l).2 e
  obtain rfl := Option.some.inj (pl.symm.trans hy)
  cases one _ _ _ gc c
  exact ⟨a, n, r, d, f⟩
/-- **If all honest signers are bound to one content, its `tr` is the true one of a live name.** -/
theorem Names.live_of_bound (N : Names g C key s L h) (mints : ∀ z a, L.Has z a → a = g z) (one : L.Single) (r : Lasting.OnLine Γ.row)
    (few : #C ≤ Γ.row.f) {ct pid b Y tr mu cm x} (pl : s.ledger.place ct = some (pid, b, Y))
    (gc : L.Gave (.content tr b mu cm x) ct) (all : ∀ l, Y.S l ∉ C → s.ledger.Has (.bind ct l)) : s.book.live pid = some tr := by
  have lay : s.ledger.layout pid = some Y := Ledger.place_layout pl
  have rd l (hl : Y.S l ∉ C) := (N.ready_of_bound one pl gc (all l hl)).1
  obtain ⟨l₀, -, h₀⟩ := exists_honest_active r few Y 0
  obtain ⟨late, lst, a, y, -, -, -, -, -, gt, -⟩ := N.ready _ _ _ (rd l₀ h₀)
  have each l (hl : Y.S l ∉ C) : h.held pid l = some y ∧ s.ledger.listed lst = some pid ∧ s.ledger.Has (.point lst l) ∧
      Seeds.Passes Γ.places a l (Γ.places.point (tossAt s.truth.tapes Y lst) l) := by
    obtain ⟨-, lst', a', y', Y', e, p, q, u, v, w⟩ := N.ready _ _ _ (rd l hl)
    obtain rfl := Option.some.inj (lay.symm.trans e)
    obtain ⟨rfl, e₁, e₂, rfl⟩ := Point.turn.inj (one _ _ _ gt v)
    obtain rfl : y = y' := Prod.ext e₁ e₂
    exact ⟨p, q, u, w⟩
  have true : a = Seeds.coeffs Γ.places (tossAt s.truth.tapes Y lst) :=
    (Seeds.fixes _ _ _ _ _).2 _ a (card_honest r few Y) fun l hl => (each l (mem_filter.1 hl).2).2.2.2
  rcases N.late _ late with lv | ⟨j, tr', lst', x', d', a', Y', e, rd', gt', ne⟩
  · obtain ⟨tr', lv⟩ := Option.ne_none_iff_exists'.1 lv
    obtain ⟨-, lst', j, y', Y', e, -, p, q, u, v, -⟩ := N.live _ _ lv
    obtain rfl := Option.some.inj (lay.symm.trans e)
    obtain ⟨p', q', u', -⟩ := each j (N.honest_point u q lay)
    obtain rfl := Option.some.inj (p.symm.trans p')
    obtain ⟨pid', l', -, uniq, -⟩ := N.point _ _ u
    obtain rfl := Option.some.inj (q.symm.trans l')
    obtain rfl := uniq _ q' u'
    rw [lv, mints _ _ v, mints _ _ gt, true]
  · obtain rfl := Option.some.inj (lay.symm.trans e)
    obtain ⟨-, lst'', -, -, -, -, -, q, u, -⟩ := N.ready _ _ _ rd'
    obtain rfl := Option.some.inj (rd'.symm.trans (rd j (N.honest_point u q lay)))
    obtain ⟨rfl, -, -, rfl⟩ := Point.turn.inj (one _ _ _ gt gt')
    exact (ne true).elim
end Pingo.Game
