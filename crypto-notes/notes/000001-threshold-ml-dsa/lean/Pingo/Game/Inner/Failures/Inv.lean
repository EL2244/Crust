import Pingo.Game.Inner.Failures.Draw
import Pingo.Game.Inner.Ledger.Lookup
import Pingo.Game.Inner.Nonces.Order

/-! # Pingo: what holds of the secrets of an attempt from stage 7 on -/
noncomputable section
namespace Pingo.Game.Failures
open Classical Finset Function MeasureTheory
open Common Coin Relation JointTest JointTest.Proof Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {T T' : Tapes Γ} {H : Hid Γ} {pick : Dig → Serial → Serial → Option Challenge} {l : Ledger Γ}
  {x : Inner Γ} {v : x.Ans} {part : Parts Γ} {pid : Dig} {b k : Serial} {j : Place Γ} {a : Late Γ} {s s' : St Γ}

theorem twist_stay (ok : l.Allows C T pick x) {w} (h : l.twist pid b k j = some w) : twist (⟨x, v⟩ :: l) pid b k j = some w := by
  rw [Order.twist_cons fun w' e => by subst e; exact Option.some_ne_none _ (h.symm.trans ok.1), h]
theorem layout_stay (ok : l.Allows C T pick x) {L} (h : l.layout pid = some L) : layout (⟨x, v⟩ :: l) pid = some L := by
  rw [Order.layout_keep ok (by simp [h]), h]

/-- What the rules asked when cells and scores were sent. -/
structure Marked (l : Ledger Γ) : Prop where
  scored : ∀ pid b k j c o, l.scored pid b k j = some (c, o) → Fit c ∧ ∃ w, l.twist pid b k j = some w ∧ ¬ Γ.tw.void w
theorem Marked.cons (m : Marked l) (ok : l.Allows C T pick x) : Marked (⟨x, v⟩ :: l) := ⟨fun pid b k j c o h => by
  obtain ⟨f, w, hw, n⟩ : Fit c ∧ ∃ w, l.twist pid b k j = some w ∧ ¬ Γ.tw.void w := by
    by_cases e : ∃ c', x = .score pid b k j c'
    · obtain ⟨c', rfl⟩ := e
      rw [scored_hit, if_pos rfl] at h
      cases h
      exact ⟨ok.2.2.2.1, ok.2.2.2.2⟩
    · exact m.scored _ _ _ _ _ o (by rwa [Order.scored_cons fun w h => e ⟨w, h⟩] at h)
  exact ⟨f, w, twist_stay ok hw, n⟩⟩
theorem Marked.unscored (m : Marked l) (h : l.twist pid b k j = none) : l.scored pid b k j = none := by
  rcases e : l.scored pid b k j with _ | ⟨c, o⟩
  · rfl
  · obtain ⟨-, w, hw, -⟩ := m.scored _ _ _ _ _ _ e; simp [h] at hw

/-- The secrets of one attempt. -/
structure Fine (C : Finset (Party Γ)) (part : Parts Γ) (A : Mat) (T : Tapes Γ) (H : Hid Γ) (l : Ledger Γ) (pid : Dig) (b k : Serial)
    (j : Place Γ) (a : Late Γ) : Prop where
  u : 0 ≤ a.u ∧ a.u < 2 ^ 32
  fresh : l.twist pid b k j = none → a.held = Γ.draws.start
  twist : ∀ w, l.twist pid b k j = some w → ∃ L, l.layout pid = some L ∧ L.S j ∉ C ∧ Γ.Active b j ∧ ∃ y h,
    (y, h) ∈ (lateCommit Γ A (part (L.S j) (L.team b)) w a.u Γ.draws.start).support ∧ (l.scored pid b k j = none → a.held = h) ∧
    ∀ c o, l.scored pid b k j = some (c, o) → o = Coin.shown a.score (Coin.mask j (bitsAt (merge C L T H) L pid b k j)) ∧
      (a.score, a.held) ∈ (lateScore Γ (part (L.S j) (L.team b)) c h).support
theorem Fine.keep {A} (f : Fine C part A T H l pid b k j a) (ok : l.Allows C T' pick x) (h : ∀ w, x ≠ .cells pid b k j w)
    (h' : ∀ c, x ≠ .score pid b k j c) : Fine C part A T H (⟨x, v⟩ :: l) pid b k j a :=
  ⟨f.u, fun n => f.fresh (by rwa [Order.twist_cons h] at n), fun w hw => by
    rw [Order.twist_cons h] at hw
    rw [Order.scored_cons h']
    obtain ⟨L, e, r⟩ := f.twist w hw
    exact ⟨L, layout_stay ok e, r⟩⟩

def Inv (C : Finset (Party Γ)) (part : Parts Γ) (A : Mat) (l : Ledger Γ) (s : St Γ) : Prop :=
  Order.Good l ∧ Marked l ∧ ∀ pid b k j a, s.late pid b k j = some a → Fine C part A s.tapes s.hid l pid b k j a
/-- The call leaves tapes and attempts alone. -/
def Same (s s' : St Γ) : Prop := s'.tapes = s.tapes ∧ s'.hid = s.hid ∧ s'.late = s.late
theorem Inv.same {A} (i : Inv C part A l s) (ok : l.Allows C T pick x) (e : Same s s')
    (h : ∀ pid b k j a, s.late pid b k j = some a → (∀ w, x ≠ .cells pid b k j w) ∧ ∀ c, x ≠ .score pid b k j c) :
    Inv C part A (⟨x, v⟩ :: l) s' := ⟨i.1.cons ok, i.2.1.cons ok, fun pid b k j a ha => by
  rw [e.2.2] at ha; rw [e.1, e.2.1]
  exact (i.2.2 _ _ _ _ _ ha).keep ok (h _ _ _ _ _ ha).1 (h _ _ _ _ _ ha).2⟩
theorem Inv.keep {A} (i : Inv C part A l s) (ok : l.Allows C T pick x)
    (h : ∀ p b' k' j', (p, b', k', j') ≠ (pid, b, k, j) → (∀ w, x ≠ .cells p b' k' j' w) ∧ ∀ c, x ≠ .score p b' k' j' c)
    (f : Fine C part A s.tapes s.hid (⟨x, v⟩ :: l) pid b k j a) : Inv C part A (⟨x, v⟩ :: l) (s.keep pid b k j a) :=
  ⟨i.1.cons ok, i.2.1.cons ok, fun p b' k' j' a' ha => by
    by_cases e : (p, b', k', j') = (pid, b, k, j)
    · cases e
      obtain rfl : a = a' := by simpa [St.keep] using ha
      exact f
    · exact (i.2.2 _ _ _ _ _ ((if_neg e).symm.trans ha)).keep ok (h _ _ _ _ e).1 (h _ _ _ _ e).2⟩

variable {key : KeyOnly.Public}
theorem base_same (x : Inner Γ) : Ends (fun r => Same s r.2) (base C key part l x s) := Ends.map_all _ fun _ => ⟨rfl, rfl, rfl⟩
theorem stage_same (h : ∀ pid b k j, x ≠ .leaf pid b k j) (h' : ∀ pid b k j w, x ≠ .cells pid b k j w)
    (h'' : ∀ pid b k j c, x ≠ .score pid b k j c) : Ends (fun r => Same s r.2) (stage C key part 8 l x s) := by
  cases x <;> simp only [stage, Nat.reduceLT, if_true, if_false]
  case leaf => exact (h _ _ _ _ rfl).elim
  case cells => exact (h' _ _ _ _ _ rfl).elim
  case score => exact (h'' _ _ _ _ _ rfl).elim
  case prove =>
    simp only [proves, Nat.reduceLT, if_true, if_false]
    refine Ends.elim (fun _ => ⟨rfl, rfl, rfl⟩) fun ⟨pid, b, L, a, w, c, o⟩ _ => Ends.seq _ fun _ => Ends.seq _ fun ⟨x, ϱ⟩ => Ends.pure ?_
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    generalize Squares.Secrets.entries _ _ _ = e
    rcases e with _ | val
    · exact ⟨rfl, rfl, rfl⟩
    simp only [Option.elim_some]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  case opens ct j last =>
    simp only [opens, Nat.reduceLT, if_true, pure_bind]
    refine Ends.elim (fun _ => ⟨rfl, rfl, rfl⟩) fun ⟨pid, b, L⟩ _ => Ends.seq _ fun _ => Ends.pure ?_
    cases last <;> exact ⟨rfl, rfl, rfl⟩
  case respond =>
    refine Ends.elim (fun _ => ⟨rfl, rfl, rfl⟩) fun ⟨x, pid, b, L⟩ _ => ?_
    dsimp only
    split_ifs <;> exact Ends.seq _ fun _ => ⟨rfl, rfl, rfl⟩
  all_goals first | exact base_same _ | exact ⟨rfl, rfl, rfl⟩ | exact Ends.map_all _ fun _ => ⟨rfl, rfl, rfl⟩
end Pingo.Game.Failures
