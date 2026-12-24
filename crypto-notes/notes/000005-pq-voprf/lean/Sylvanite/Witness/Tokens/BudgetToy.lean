import Sylvanite.Proof.Math.Tokens.Budget
/-! Runs that meet the bound of `Budget`, and that exceed it when the clock goes back. -/
namespace Sylvanite.Tok.Client.BudgetToy

/-- Times are whole days. -/
def days : Lib where
  Cons := Unit
  consUri _ := [47]
  current _ _ _ := some ⟨0, [1], 0, 100000⟩
  list _ _ _ := .ok ()
  readOffers _ := [⟨⟨0, [], [], [0]⟩, none, []⟩]
  readTimes b := if 255 ∈ b then none else some (b.map (86400 * ·.toNat))
  writeTimes l := if ∀ t ∈ l, t % 86400 = 0 ∧ t / 86400 < 255 then l.map fun t => .ofNat 8 (t / 86400) else [255]
  sha _ := []
  bare _ := [0]
  allows _ _ := true
  entryOk _ := true
  keyPath _ := []
  params _ := []
  split _ _ _ := .ok []
  respMedia _ := []

theorem days_rw (l) : ∀ l' ∈ days.readTimes (days.writeTimes l), l' = l := by
  intro l' h
  simp only [days, Option.mem_def] at h
  by_cases hl : ∀ t ∈ l, t % 86400 = 0 ∧ t / 86400 < 255
  · rw [if_pos hl] at h
    split at h
    · cases h
    · cases h
      rw [List.map_map]
      refine (List.map_congr_left fun t ht => ?_).trans (List.map_id _)
      have := hl t ht
      simp only [Function.comp, BitVec.toNat_ofNat, id]; omega
  · rw [if_neg hl] at h; simp at h

theorem days_lt (b) : ∀ l ∈ days.readTimes b, ∀ t ∈ l, t < 2 ^ 64 := by
  intro l h t ht
  simp only [days, Option.mem_def] at h
  split at h <;> cases h
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ht
  have := x.isLt; omega

/-- One failure a day. -/
def cfg (_ : ℕ) : Config days :=
  ⟨⟨0, 1, false, 1, 9, 0, 9, 9⟩, [], [], [], [], none, [⟨[], []⟩], 1, 0, 1, 1, false⟩

abbrev Wd := World days Unit Unit Unit
def dec (_ : Unit) : Option (Wallet Unit Unit) := none

/-- A new client object `i` refills at time `now`. -/
def opens (i now : ℕ) (w : Wd) : Wd := w.play cfg i (.begin 1 [0] [] now) w.store

/-- The store answers its actions, but keeps no record of periods; the others get `ev`. -/
def auto (i : ℕ) (w : Wd) (ev : Event Unit Unit Unit) : Wd :=
  match (w.obj i).act with
  | .read 0 => w.play cfg i (.got (.bytes [])) w.store
  | .swap 0 .. => w.play cfg i (.got (.flag true)) w.store
  | .read r => w.play cfg i (.got (.bytes (w.store.get 0 r))) w.store
  | .swap r old new => if old = w.store.get 0 r then w.play cfg i (.got (.flag true)) (w.store.put 0 r new)
      else w.play cfg i (.got (.flag false)) w.store
  | .readW | .swapW .. => w.play cfg i (.got (.failed .store)) w.store
  | _ => w.play cfg i (.got ev) w.store

theorem reach_auto {i w} (ev) (h : w.Reach cfg dec) : (auto i w ev).Reach cfg dec := by
  unfold auto; split
  · rename_i e; exact .got (k := 0) _ _ _ h (e ▸ .other _ _ _ nofun nofun nofun nofun)
  · rename_i e; exact .got (k := 0) _ _ _ h (e ▸ .other _ _ _ nofun nofun nofun nofun)
  · rename_i e; exact .got (k := 0) _ _ _ h (e ▸ .read ..)
  · rename_i e; split
    · rename_i e'; exact .got (k := 0) _ _ _ h (e ▸ e' ▸ .swap _ _ _ _ (.inl rfl))
    · rename_i e'; exact .got (k := 0) _ _ _ h (e ▸ .miss _ _ _ _ e')
  · exact .got (k := 0) _ _ _ h (.fail ..)
  · exact .got (k := 0) _ _ _ h (.fail ..)
  · rename_i h1 h2 h3 h4
    exact .got (k := 0) _ _ _ h (.other _ _ _ (h1 3) (h2 3) h3 h4)

def session (i now : ℕ) (evs : List (Event Unit Unit Unit)) (w : Wd) : Wd :=
  (List.replicate 9 (Event.bytes []) ++ evs).foldl (auto i) (opens i now w)

theorem reach_session {w} (i now evs) (h : w.Reach cfg dec) : (session i now evs w).Reach cfg dec := by
  have : ∀ (l : List _) w, w.Reach cfg dec → (l.foldl (auto i) w).Reach cfg dec := fun l => by
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun w h => ih _ (reach_auto a h)
  exact this _ _ (.begin _ _ _ _ _ h)

/-- Blind fails. -/
def bad : List (Event Unit Unit Unit) := [.nonces [()], .failed (.oprf 0)]
/-- The generator fails and the session is refunded. -/
def mild : List (Event Unit Unit Unit) := [.failed .store, .bytes [], .bytes []]

def empty : Wd := ⟨⟨fun _ _ => [], [], fun _ => ()⟩, fun _ => {}, []⟩
def one : Wd := session 0 0 bad empty
def back : Wd := session 2 0 bad (session 1 86400 mild one)

theorem reach_one : one.Reach cfg dec := reach_session _ _ _ (.init _ (by simp [dec]))
theorem reach_back : back.Reach cfg dec := reach_session _ _ _ (reach_session _ _ _ reach_one)

/-- The failed Blind calls that got an error. -/
def blindErrors (w : Wd) : List ℕ :=
  w.log.filterMap fun r => match r.2.1, r.2.2.cur with
    | .got _, (.blind .., .failed _) :: _ => some r.2.2.now
    | _, _ => none

theorem blindErrors_sub (w : Wd) : (blindErrors w).Sublist (w.failed cfg) := by
  unfold blindErrors World.failed
  induction w.log with
  | nil => simp
  | cons r l ih =>
    simp only [List.filterMap_cons]
    split
    · split
      · exact ih
      · exact ih.cons _
    · rename_i b hb
      split at hb
      · rename_i e1 e2
        cases hb
        simp only [e1, e2]
        rw [if_pos ⟨by simp [Failure, Event.toBytes], .inl rfl⟩]
        exact ih.cons_cons _
      · cases hb

/-- The hypotheses of `Budget` hold with `n = 1`, and one session has failed. -/
theorem budget_met : one.Reach cfg dec ∧ one.begun = [0] ∧
    1 ≤ ((one.failed cfg).filter fun u => 0 ≤ u ∧ u + 0 < 0 + 86400).length :=
  ⟨reach_one, by decide +kernel, le_trans (by decide +kernel) ((blindErrors_sub one).filter _).length_le⟩

/-- With the clock a day ahead and then set back, two sessions of one day fail. -/
theorem budget_needs_clock : back.Reach cfg dec ∧ back.begun = [0, 86400, 0] ∧
    2 ≤ ((back.failed cfg).filter fun u => 0 ≤ u ∧ u + 0 < 0 + 86400).length :=
  ⟨reach_back, by decide +kernel, le_trans (by decide +kernel) ((blindErrors_sub back).filter _).length_le⟩

end Sylvanite.Tok.Client.BudgetToy
