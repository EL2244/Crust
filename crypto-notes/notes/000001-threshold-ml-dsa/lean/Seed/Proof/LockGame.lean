import Seed.Proof.LockState
/-! # toGame plays the lock: with the true tail in the first world, and a fresh one on the named row in the second -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Lk
open Classical Common Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

/-- The tail that the offset of a row reads. -/
def tailAt (real : Bool) (ω : p.Draws K Y) (named : Option (S × V)) (s : S) (v : V) (D : p.Deal) : p.Tail v :=
  if real = false ∧ named = some (s, v) then ω.freshTail s v else (point ω s D v 0).2

/-- The lock's answers, with the named row's offset on a fresh tail unless real. -/
def mid (real : Bool) (d : p.LockDraws K Y Lb C) (σ : p.LockState K Lb) : (x : p.LockCall K Lb C) → x.Reply Y
  | .keys s v => if keyed v ∧ ((s, v) ∈ σ.game.tails ∨ σ.named = some (s, v)) then
      (σ.game.deal s).map fun D => ((fun i => (d.2.1 s v).1 i * (d.2.1 s v).1 i),
        (rowKey k d s v).map fun y => ((d.2.1 s v).2, y.1.2, pack y.2 - tail205 p (tailAt real d.1 σ.named s v D)))
      else none
  | x => lockReply k keyed d σ x

theorem mid_true (d : p.LockDraws K Y Lb C) (σ : p.LockState K Lb) (x : p.LockCall K Lb C) :
    mid k keyed true d σ x = lockReply k keyed d σ x := by
  cases x <;> simp [mid, lockReply, tailAt]

/-- The answers along a path. -/
def midRep (real : Bool) : Tree.Rep (p.LockDraws K Y Lb C) (p.LockCall K Lb C) (LockCall.Reply Y) := fun d xs x =>
  mid k keyed real d { lockStep keyed x (aft keyed xs) with held := (aft keyed xs).held } x

theorem law_map_call {Q' τ β : Type} {R' : Q' → Type} (H : (y : Q') → τ → R' y × τ) (y : Q') (f : R' y → β) (t : τ) :
    lawWith (fun y t => PMF.pure (H y t)) (f <$> call y) t = .pure (f (H y t).1, (H y t).2) :=
  PMF.pure_bind _ _

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]

theorem lockWin_eq (𝒜 : p.LockAdversary K Y Lb C) :
    lockWin k keyed 𝒜 = (Tree.prob (midRep k keyed true) 𝒜 fun b d _ => b = d.2.2.2.1).toReal := by
  unfold lockWin midRep
  simp only [mid_true]
  exact Tree.chance_host (lockStep keyed) {}
    (fun d σ x => lockReply k keyed d { lockStep keyed x σ with held := σ.held } x) 𝒜 fun b d => b = d.2.2.2.1

/-- toGame's state beside the seed's game's state is the lock's state. -/
def Rel (real : Bool) (z : p.LockDraws K Y Lb C) (xs : List (p.LockCall K Lb C))
    (st : Option (S × V) × (Fin 205 → Zp) × Timelock.Held Lb) (t : p.State K) : Prop :=
  t = (aft keyed xs).game ∧ st.1 = (aft keyed xs).named ∧ st.2.2 = (aft keyed xs).held ∧
    ∀ s v D, st.1 = some (s, v) → t.deal s = some D → st.2.1 = tail205 p (tailAt real z.1 st.1 s v D)

variable {k keyed}
theorem rel_keep {real : Bool} {z : p.LockDraws K Y Lb C} {xs : List (p.LockCall K Lb C)}
    {st : Option (S × V) × (Fin 205 → Zp) × Timelock.Held Lb} {t : p.State K} (h : Rel keyed real z xs st t)
    (x : p.LockCall K Lb C) (h' : Timelock.Held Lb) (hn : (lockStep keyed x (aft keyed xs)).named = (aft keyed xs).named)
    (hh : (lockStep keyed x (aft keyed xs)).held = h') :
    Rel keyed real z (x :: xs) (st.1, st.2.1, h') (lockStep keyed x (aft keyed xs)).game := by
  obtain ⟨rfl, h1, -, h3⟩ := h
  refine ⟨rfl, h1.trans hn.symm, hh.symm, fun s v D hs hD => ?_⟩
  have hi := aft_inv (keyed := keyed) xs
  obtain ⟨D₀, hD₀⟩ := Option.ne_none_iff_exists'.1 (hi.1 _ (hi.2 _ (h1 ▸ hs)).1).1
  have := lock_deal (keyed := keyed) x _ hD₀
  rw [hD] at this
  cases this
  exact h3 s v D hs hD₀

variable (k keyed)
theorem toGame_eq (real : Bool) (𝒜 : p.LockAdversary K Y Lb C) :
    play Safe real (toGame k keyed 𝒜) (fun b _ _ => b = true) =
      (Tree.prob (midRep k keyed real) 𝒜 fun b d _ => b = d.2.2.2.1).toReal := by
  unfold play toGame
  refine Tree.chance_reduction _ _ _ _ _ (fun (b : Bool) (e : KeyDraws S V Lb C) => b == e.2.2.1) (fun b _ => b = true)
    (fun b (d : p.LockDraws K Y Lb C) => b = d.2.2.2.1) (fun a ω e => by simp) (midRep k keyed real)
    (Rel keyed real) (fun z => ⟨rfl, rfl, rfl, fun s v D h => by cases h⟩) (fun z xs st t x h => ?_) 𝒜
  have hi := aft_inv (keyed := keyed) xs
  cases x with
  | game y =>
    have keep := rel_keep h (.game y) st.2.2 (by cases y <;> rfl) (by cases y <;> exact h.2.2.1.symm)
    obtain ⟨rfl, -⟩ := h
    cases y <;> first
      | exact ⟨_, _, law_map_call _ _ _ _, keep⟩
      | exact ⟨_, _, rfl, keep⟩
  | keys s v =>
    have keep := rel_keep h (.keys s v) st.2.2 (by simp only [lockStep]; split_ifs <;> rfl)
      (by simp only [lockStep]; split_ifs <;> exact h.2.2.1.symm)
    obtain ⟨rfl, h1, h2, h3⟩ := h
    by_cases hk : keyed v
    · by_cases hn : st.1 = some (s, v)
      · have hs : lockStep keyed (.keys s v : p.LockCall K Lb C) (aft keyed xs) = aft keyed xs := by
          simp only [lockStep, ← h1, hn, or_true, if_true]
        obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (hi.1 _ (hi.2 _ (h1 ▸ hn)).1).1
        refine ⟨st, (aft keyed xs).game, ?_, by simpa only [hs] using keep⟩
        simp only [hk, hn, not_true, if_false, if_true, lawWith_pure, midRep, hs, mid, ← h1, or_true, and_self, hD,
          Option.map_some, h3 s v D hn hD]
        rfl
      · have hs : lockStep keyed (.keys s v : p.LockCall K Lb C) (aft keyed xs) =
            { aft keyed xs with game := step (aft keyed xs).game Safe (.tail s v) } := by
          simp only [lockStep, ← h1, hn, hk, not_true, or_self, if_false]
        refine ⟨st, step (aft keyed xs).game Safe (.tail s v), ?_, by simpa only [hs] using keep⟩
        simp only [hk, hn, not_true, if_false]
        refine (law_map_call _ _ _ _).trans ?_
        simp only [hk, hn, midRep, hs, mid, ← h1, or_false, true_and, reply, tailAt, and_false, if_false]
        congr 3
        cases (step (aft keyed xs).game Safe (Call.tail s v)).deal s with
        | none => simp
        | some D => split_ifs <;> simp [rowKey]
    · have hs : lockStep keyed (.keys s v : p.LockCall K Lb C) (aft keyed xs) = aft keyed xs := by
        simp only [lockStep, hk, not_false_iff, true_or, if_true]
      refine ⟨st, (aft keyed xs).game, ?_, by simpa only [hs] using keep⟩
      simp only [hk, not_false_iff, if_true, lawWith_pure, midRep, mid, false_and, if_false]
  | name s v =>
    obtain ⟨rfl, h1, h2, h3⟩ := h
    by_cases hc : st.1 = none ∧ keyed v
    · by_cases ht : (s, v) ∈ (step (aft keyed xs).game Safe (.testTail s v)).tailTests
      · have hs : lockStep keyed (.name s v : p.LockCall K Lb C) (aft keyed xs) =
            { aft keyed xs with game := step (aft keyed xs).game Safe (.testTail s v), named := some (s, v) } := by
          simp only [lockStep, ← h1, hc, and_self, if_true, ht]
        obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 ((step_inv hi.1 (.testTail s v)) _ ht).1
        refine ⟨(some (s, v), tail205 p (tailAt real z.1 (some (s, v)) s v D), st.2.2),
          step (aft keyed xs).game Safe (.testTail s v), ?_, ?_⟩
        · simp only [hc, and_self, if_true]
          refine (law_map_call _ _ _ _).trans ?_
          simp only [midRep, hs, mid, lockReply, reply, hD, ht, Option.bind_some, Option.isSome_some, tailAt, if_true]
          cases real <;> simp
        · refine ⟨by rw [aft_cons, hs], by rw [aft_cons, hs], by rw [aft_cons, hs]; exact h2, fun s' v' D' e hD' => ?_⟩
          cases e
          rw [hD] at hD'
          cases hD'
          rfl
      · have hg := step_test_refused _ ht
        have hs : lockStep keyed (.name s v : p.LockCall K Lb C) (aft keyed xs) = aft keyed xs := by
          simp only [lockStep, ← h1, hc, and_self, if_true, ht, if_false]
        refine ⟨st, (aft keyed xs).game, ?_, ?_⟩
        · rw [hg] at ht
          simp only [hc, and_self, if_true]
          refine (law_map_call _ _ _ _).trans ?_
          simp only [midRep, hs, mid, lockReply, reply, hg, ht, if_false, ← h1, hc.1, Option.isSome_none]
          cases (aft keyed xs).game.deal s <;> rfl
        · exact ⟨by rw [aft_cons, hs], by rw [aft_cons, hs]; exact h1, by rw [aft_cons, hs]; exact h2, h3⟩
    · have hs : lockStep keyed (.name s v : p.LockCall K Lb C) (aft keyed xs) = aft keyed xs := by
        simp only [lockStep, ← h1, hc, if_false]
      refine ⟨st, (aft keyed xs).game, ?_, ?_⟩
      · simp only [hc, if_false, lawWith_pure, midRep, hs, mid, lockReply, ← h1]
      · exact ⟨by rw [aft_cons, hs], by rw [aft_cons, hs]; exact h1, by rw [aft_cons, hs]; exact h2, h3⟩
  | «seal» u =>
    have keep := rel_keep h (.seal u) _ rfl rfl
    obtain ⟨rfl, h1, h2, h3⟩ := h
    obtain ⟨n, τ, hd⟩ := st
    dsimp only at h1 h2 keep
    subst h2
    cases n with
    | none =>
      refine ⟨_, _, ?_, keep⟩
      simp only [lawWith_pure, midRep, mid, lockReply, lockStep, ← h1, Option.isSome_none]
      rfl
    | some y =>
      obtain ⟨s, v⟩ := y
      refine ⟨_, _, ?_, keep⟩
      simp only [lawWith_pure, midRep, mid, lockReply, lockStep, ← h1, Option.isSome_some]
      rfl
end Seed.Setup.Lk
