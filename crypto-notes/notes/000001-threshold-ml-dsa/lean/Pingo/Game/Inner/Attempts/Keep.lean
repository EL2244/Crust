import Pingo.Game.Inner.Attempts.Link
import Pingo.Game.Inner.Ledger.Unique

/-! # Pingo: what a call leaves of the relation -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {s s' : St Γ} {u u' : Sim Γ} {c c' : G.T.Core} {a r a' r' : ℕ}
  {L : Layout Γ} {pid : Dig} {b k : Serial} {x : Inner Γ} {y : x.Ans} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}

theorem closed_iff {C} (ok : l.Allows C T pick x) (h : l.Legal C) : Closed (⟨x, y⟩ :: l) pid b ↔
    Closed l pid b ∨ ∃ ct L j z, x = .opens ct j (some z) ∧ l.place ct = some (pid, b, L) := by
  refine ⟨fun ⟨ct, L, j, z, e, m⟩ => ?_, ?_⟩
  · rcases has_cons.1 m with rfl | m
    · obtain ⟨-, w, e', -⟩ := id ok
      exact .inr ⟨ct, L, j, z, rfl, by rw [← e, ok.place e']; exact e'⟩
    · obtain ⟨-, w, e', -⟩ := h.backed m
      exact .inl ⟨ct, L, j, z, by rw [← e, ok.place e']; exact e', m⟩
  · rintro (⟨ct, L, j, z, e, m⟩ | ⟨ct, L, j, z, rfl, e⟩)
    exacts [⟨ct, L, j, z, ok.place e, m.cons⟩, ⟨ct, L, j, z, ok.place e, has_cons.2 (.inl rfl)⟩]
/-- All honest active places of a closed block are open. -/
theorem Closed.opened {C} (h : l.Legal C) (e : l.layout pid = some L) (cl : Closed l pid b) {p} (hp : L.S p ∉ C) (ac : Γ.Active b p) :
    l.Opened pid b p := by
  obtain ⟨ct, L', j, z, e', m⟩ := cl
  obtain ⟨-, w, f, -, v⟩ := h.backed m
  cases f.symm.trans e'; cases (place_layout e').symm.trans e
  exact ((v rfl).2 p hp).2 ac
theorem scored_backed {C} (h : l.Legal C) {j} (e : l.scored pid b k j ≠ none) : l.Has (.coins pid) ∧ l.Opened pid b j ∧
    l.Acts C pid b j (k < ·.size) := by
  obtain ⟨⟨c, o⟩, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨p, q, -, w, f, -⟩ := h.backed ⟨_, scored_mem e⟩
  exact ⟨p, q, (h.backed (twist_mem f)).2.2⟩
/-- A place that has responded under a view has scored at its attempt. -/
theorem respond_scored {C} (h : l.Legal C) {vw j z} (m : l.Has (.respond vw j)) (e : l.scene vw = some z)
    (f : l.place z.ct = some (pid, b, L)) : l.scored pid b z.k j ≠ none := by
  obtain ⟨z', e', w, f', p, -, ⟨_, o, -, q, -⟩, -⟩ := h.backed m
  cases e'.symm.trans e; cases f'.symm.trans f
  simp [q]

/-- The call and the new state leave attempt `k` of block `b` alone. -/
structure Still (l : Ledger Γ) (x : Inner Γ) (y : x.Ans) (s s' : St Γ) (pid : Dig) (b k : Serial) : Prop where
  toss : ∀ v, x ≠ .toss pid b k v
  opens : ∀ ct j z L, x = .opens ct j z → l.place ct ≠ some (pid, b, L)
  score : ∀ j c, x ≠ .score pid b k j c
  coins : l.Has (.coins pid) → got (⟨x, y⟩ :: l) (.coins pid) = l.got (.coins pid)
  pick : s'.pick pid b k = s.pick pid b k
  late : ∀ j, s'.late pid b k j = s.late pid b k j
theorem tossed_other (h : ∀ v, x ≠ .toss pid b k v) : tossed (⟨x, y⟩ :: l) pid b k = l.tossed pid b k := by
  cases x <;> try rfl
  rw [tossed_hit, if_neg fun e => h _ (by cases e; rfl)]
theorem scored_other {j} (h : ∀ c, x ≠ .score pid b k j c) : scored (⟨x, y⟩ :: l) pid b k j = l.scored pid b k j := by
  cases x <;> try rfl
  rw [scored_hit, if_neg fun e => h _ (by cases e; rfl)]
theorem Match.keep {z} (M : Match G l s L pid b k z) (h : l.Legal G.C) (ok : l.Allows G.C T pick x) (q : Still l x y s s' pid b k)
    (tapes : s'.tapes = s.tapes) (locks : ∀ vw, s.locks vw ≠ none → s'.locks vw ≠ none) : Match G (⟨x, y⟩ :: l) s' L pid b k z := by
  have op j : Opened (⟨x, y⟩ :: l) pid b j ↔ l.Opened pid b j :=
    (ok.opened_iff h).trans (or_iff_left fun ⟨ct, L, z, e, f⟩ => q.opens _ _ _ _ e f)
  have cl : Closed (⟨x, y⟩ :: l) pid b ↔ Closed l pid b :=
    (closed_iff ok h).trans (or_iff_left fun ⟨ct, L, j, z, e, f⟩ => q.opens _ _ _ _ e f)
  have sc j : Ledger.scored (⟨x, y⟩ :: l) pid b k j = l.scored pid b k j := scored_other (q.score j)
  refine ⟨M.team, by rw [tossed_other q.toss, tapes, M.tossed], fun j => (M.images j).trans (op j).symm,
    by rw [M.closed, q.pick]; simp only [cl], fun j => by rw [sc, M.scored], fun j o => ?_, fun all => ?_, fun e => ?_⟩
  · simpa only [sc, q.late] using M.late j ((op j).1 o)
  · simp only [sc] at all ⊢
    obtain ⟨p, ac, hp⟩ := exists_honest_active G.facts.row G.facts.few L b
    rw [q.coins (scored_backed h (all p ac hp)).1, tapes]
    exact M.shown all
  · obtain ⟨vw, w, e, f, g⟩ := M.released e
    exact ⟨vw, w, ok.scene e, ok.place f, locks vw g⟩

/-- The relation after an allowed call that starts no pool. -/
theorem Link.next (K : Link G l s u c a (r + (isAnswer x).toNat)) (ok : l.Allows G.C T pick x) (np : ∀ p L, x ≠ .pool p L)
    (tapes : s'.tapes = s.tapes ∧ u'.tapes = u.tapes) (hid : s'.hid = s.hid ∧ u'.hid = u.hid) (picks : u'.pick = s'.pick)
    (key : u'.key = s'.key) (lock : u'.lock = s'.locks) (good : ¬ s'.bad) (msgs : ∀ m ∈ c'.2.2, m ∈ s'.msgs)
    (first : u'.first = u.first ∧ u'.next = u.next) (fresh : ∀ n, u.next ≤ n → c'.1 n = none)
    (slots : ∀ pid L b k, l.layout pid = some L → b < L.blocks → k < L.size →
      Match G (⟨x, y⟩ :: l) s' L pid b k (c'.slot (number u L pid b k) (G.team L b)))
    (locks : ∀ vw, s'.locks vw ≠ none → s.locks vw ≠ none ∨ ∃ z w, l.scene vw = some z ∧ l.place z.ct = some w ∧
      ∀ p, Γ.Active w.2.1 p → w.2.2.S p ∉ G.C → l.Has (.respond vw p))
    (count : c'.2.1 ≤ #{vw | s'.locks vw ≠ none})
    (old : ∀ vw j z pid b L, l.Has (.respond vw j) → l.scene vw = some z → l.place z.ct = some (pid, b, L) →
      s'.value vw j = s.value vw j ∧ s'.nonce 14 pid b z.k j = s.nonce 14 pid b z.k j)
    (new : ∀ vw j z pid b L, x = .respond vw j → l.scene vw = some z → l.place z.ct = some (pid, b, L) →
      s'.value vw j = modq (JointTest.parts (s'.nonce 14 pid b z.k j)).1 +
        scale ((l.scored pid b z.k j).elim 0 (·.1)) (G.d.2 (L.S j) (L.team b)).share) :
    Link G (⟨x, y⟩ :: l) s' u' c' a r := by
  have lay pid : layout (⟨x, y⟩ :: l) pid = l.layout pid := layout_skip _ fun e => np _ _ e
  have num : number u' = number u := by funext L pid b k; simp only [number, first.1]
  refine ⟨K.legal.cons y ok, by rw [tapes.1, tapes.2, K.tapes], by rw [hid.1, hid.2, K.hid], picks, key, lock, good, msgs,
    by simpa only [lay, first.1, first.2] using K.room, by simpa only [lay, first.1] using K.apart, by simpa only [first.2] using fresh,
    by simpa only [lay, num] using slots, fun vw e => ?_, count, fun vw j z pid b L m e f => ?_, first.2 ▸ K.pools, ?_⟩
  · obtain ⟨z, w, e, f, all⟩ := (locks vw e).elim (K.locks vw) id
    exact ⟨z, w, ok.scene e, ok.place f, fun p ac hp => (all p ac hp).cons⟩
  · have g := K.legal.cons y ok
    have back (m : Backed G.C l (.respond vw j) ∨ l.Allows G.C T pick (.respond vw j)) :
        l.scene vw = some z ∧ l.place z.ct = some (pid, b, L) ∧ ∃ v, l.scored pid b z.k j = some v := by
      obtain ⟨z', e', w, f', p, -, ⟨_, o, -, q, -⟩, -⟩ : Backed G.C l (.respond vw j) := m.elim id fun ⟨z, e, _, v⟩ => ⟨z, e, v⟩
      cases (ok.scene e').symm.trans e; cases (ok.place f').symm.trans f
      exact ⟨e', f', _, q⟩
    rcases has_cons.1 m with rfl | m
    · obtain ⟨e', f', v, q⟩ := back (.inr ok)
      rw [new _ _ _ _ _ _ rfl e' f', ok.scored q, q]
    · obtain ⟨e', f', v, q⟩ := back (.inl (K.legal.backed m))
      rw [(old _ _ _ _ _ _ m e' f').1, (old _ _ _ _ _ _ m e' f').2, ok.scored q, K.value _ _ _ _ _ _ m e' f', q]
  · have := K.replies
    have e : answers (⟨x, y⟩ :: l) = answers l + (isAnswer x).toNat := by cases x <;> simp [answers, isAnswer]
    omega
end Pingo.Game.Attempts
