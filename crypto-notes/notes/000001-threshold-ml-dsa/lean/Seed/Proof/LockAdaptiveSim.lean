import Seed.Proof.LockAdaptiveState
import Common.Tools.Law
/-! # With the guess g, the reduction answers as the game with a late row until g is out of reach -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Late
open Classical Common Finset Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

/-- The host of the lock, and that of the game with a late row. -/
def lockHost (d : p.LockDraws K Y Lb C) (x : p.LockCall K Lb C) (t : p.LockState K Lb) :
    PMF (x.Reply Y × p.LockState K Lb) :=
  .pure (lockReply k keyed d { lockStep keyed x t with held := t.held } x, lockStep keyed x t)
def lateHost (d : p.LockDraws K Y Lb C) (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    PMF (x.Reply Y × p.LockState K Lb) :=
  .pure (lateReply k keyed d { lateStep keyed x σ with held := σ.held } x, lateStep keyed x σ)

/-- The lock's state t is the late game's state σ but for shown and tested tails and the name, g is still in reach,
and the lock has named g if σ has. -/
def Rel (g : S × V) (σ t : p.LockState K Lb) : Prop := ∃ a b n, t = ⟨retail σ.game a b, n, σ.held⟩ ∧
  σ.game.tails ⊆ a ∧ g ∉ a ∧ Safe σ.game g.1 g.2 true ∧ σ.game.seedTests = ∅ ∧
  ((n = none ∧ b = ∅) ∨ (n = some g ∧ b = {g} ∧ σ.game.deal g.1 ≠ none)) ∧
  ((σ.named = none ∧ σ.game.tailTests = ∅) ∨ (σ.named = some g ∧ σ.game.tailTests = {g} ∧ n = some g))

variable {keyed} {g : S × V} (d : p.LockDraws K Y Lb C) {σ t : p.LockState K Lb}
theorem law_ask (x : p.LockCall K Lb C) (t : p.LockState K Lb) :
    lawWith (lockHost k keyed d) (askLock x) t = lockHost k keyed d x t := lawWith_call _ _ _

/-- What a call must give: the late game's answer, and related states. -/
def Follows (g : S × V) (σ t : p.LockState K Lb) (x : p.LockCall K Lb C) : Prop :=
  ∃ t', lawWith (lockHost k keyed d) (guessReply keyed g σ x) t =
    .pure (lateReply k keyed d { lateStep keyed x σ with held := σ.held } x, t') ∧ Rel g (lateStep keyed x σ) t'

theorem tests_safe {σ : p.State K} {b : Finset (S × V)} (hs : Safe σ g.1 g.2 true) (hb : b = ∅ ∨ b = {g}) :
    ∀ z ∈ b, Safe σ z.1 z.2 true := by
  rcases hb with rfl | rfl
  · simp
  · intro z hz; rw [Finset.mem_singleton.1 hz]; exact hs

theorem sim_plain (h : Rel g σ t) {y : p.Call K} (hy : Plain y) :
    Dead g (lateStep keyed (.game y : p.LockCall K Lb C) σ) ∨ Follows k (keyed := keyed) d g σ t (.game y) := by
  obtain ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, hσ⟩ := h
  have e1 : ∀ t : p.LockState K Lb, lockStep keyed (.game y : p.LockCall K Lb C) t =
      { t with game := step t.game Safe y } := fun t => by cases y <;> first | exact hy.elim | rfl
  have e2 : ∀ t : p.LockState K Lb, lockReply k keyed d t (.game y) = reply t.game true d.1 y := fun t => by
    cases y <;> first | exact hy.elim | rfl
  have hm := move_plain σ.game hy
  have hb : b = ∅ ∨ b = {g} := hl.imp (·.2) (·.2.1)
  have hb' : σ.game.tailTests = ∅ ∨ σ.game.tailTests = {g} := hσ.imp (·.2) (·.2.1)
  have both : ∀ g' : p.State K, step σ.game Safe y = g' → step (retail σ.game a b) Safe y = retail g' a b →
      g'.tails ⊆ a → Safe g' g.1 g.2 true → g'.seedTests = ∅ → (σ.game.deal g.1 ≠ none → g'.deal g.1 ≠ none) →
      g'.tailTests = σ.game.tailTests →
      Follows k (keyed := keyed) d g σ ⟨retail σ.game a b, n, σ.held⟩ (.game y) := fun g' s1 s2 q1 q2 q3 q4 q5 => by
    refine ⟨⟨retail g' a b, n, σ.held⟩, ?_, a, b, n, ?_⟩
    · show lawWith _ (askLock (.game y)) _ =
        PMF.pure (lockReply k keyed d { lockStep keyed (.game y) σ with held := σ.held } (.game y), _)
      rw [law_ask, lockHost, e1, e1, e2, e2]
      simp only [s1, s2, reply_retail g' a b d.1 hy]
    · show _ = LockState.mk (retail (lockStep keyed (.game y) σ).game a b) n (lockStep keyed (.game y) σ).held ∧ _
      simp only [lateStep, e1, s1]
      exact ⟨trivial, q1, hg, q2, q3, hl.imp id fun e => ⟨e.1, e.2.1, q4 e.2.2⟩, by simpa only [q5] using hσ⟩
  by_cases hs' : Safe (move σ.game y) g.1 g.2 true
  · refine .inr (both (move σ.game y) (step_take _ _ (hm.2.2.trans h0) (by rw [hm.2.1]; exact tests_safe hs' hb')) ?_
      (hm.1 ▸ hsub) hs' (hm.2.2.trans h0) (move_deal_ne _ _) hm.2.1)
    rw [step_take _ _ (by rw [move_retail _ _ _ hy]; exact hm.2.2.trans h0)
      (by rw [move_retail _ _ _ hy]; exact tests_safe hs' hb), move_retail _ _ _ hy]
  · rcases hσ with hσ | hσ
    · left
      have := step_take σ.game y (hm.2.2.trans h0) (by simp [hm.2.1, hσ.2])
      simp only [lateStep, e1, this]
      exact ⟨by simp [hσ.1], .inr ⟨hm.2.1.trans hσ.2, .inr hs'⟩⟩
    · have hbg : b = {g} := by
        rcases hl with hl | hl
        · rw [hl.1] at hσ; cases hσ.2.2
        · exact hl.2.1
      refine .inr (both σ.game (step_refuse (z := g) _ _ (by simp [hm.2.1, hσ.2.1]) hs') ?_ hsub hs h0 id rfl)
      exact step_refuse (z := g) _ _ (by rw [move_retail _ _ _ hy, hbg]; exact Finset.mem_singleton_self _)
        (by rw [move_retail _ _ _ hy]; exact hs')

theorem sim_tail (h : Rel g σ t) (s : S) (v : V) :
    Dead g (lateStep keyed (.game (.tail s v) : p.LockCall K Lb C) σ) ∨
      Follows k (keyed := keyed) d g σ t (.game (.tail s v)) := by
  obtain ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, hσ⟩ := h
  have hb : b = ∅ ∨ b = {g} := hl.imp (·.2) (·.2.1)
  have hb' : σ.game.tailTests = ∅ ∨ σ.game.tailTests = {g} := hσ.imp (·.2) (·.2.1)
  have both : ∀ a₁ a₂, step σ.game Safe (.tail s v) = retail σ.game a₁ σ.game.tailTests →
      step (retail σ.game a b) Safe (.tail s v) = retail σ.game a₂ b → a₁ ⊆ a₂ → g ∉ a₂ →
      (σ.game.deal s = none ∨ ((s, v) ∈ a₂ ↔ (s, v) ∈ a₁)) →
      Follows k (keyed := keyed) d g σ ⟨retail σ.game a b, n, σ.held⟩ (.game (.tail s v)) :=
    fun a₁ a₂ s1 s2 q1 q2 q3 => by
      refine ⟨⟨retail σ.game a₂ b, n, σ.held⟩, ?_, a₂, b, n, ?_⟩
      · show lawWith _ (askLock (.game (.tail s v))) _ = _
        rw [law_ask, lockHost]
        simp only [lateStep, lateReply, lockStep, lockReply, s1, s2, reply]
        congr 2
        rcases q3 with q3 | q3
        · simp only [retail, q3, Option.bind_none]
        · simp only [retail, q3]
          congr!
      · simp only [lateStep, lockStep, s1]
        exact ⟨rfl, q1, q2, hs, h0, hl, hσ⟩
  by_cases hd : σ.game.deal s = none
  · exact .inr (both σ.game.tails a (tail_idle (a := σ.game.tails) (.inl hd)) (tail_idle (.inl hd)) hsub hg (.inl hd))
  by_cases e : (s, v) = g
  · subst e
    rcases hσ with hσ | hσ
    · left
      have := tail_take (a := σ.game.tails) (b := σ.game.tailTests) (v := v) hd (by simp [hσ.2]) h0 (tests_safe hs hb')
      simp only [lateStep, lockStep]
      rw [show step σ.game Safe (.tail s v) = _ from this]
      exact ⟨by simp [hσ.1], .inr ⟨hσ.2, .inl (Finset.mem_insert_self _ _)⟩⟩
    · have hbg : b = {(s, v)} := by
        rcases hl with hl | hl
        · rw [hl.1] at hσ; cases hσ.2.2
        · exact hl.2.1
      exact .inr (both σ.game.tails a (tail_idle (a := σ.game.tails) (.inr (by simp [hσ.2.1])))
        (tail_idle (.inr (by simp [hbg]))) hsub hg (.inr ⟨fun m => absurd m hg, fun m => hsub m⟩))
  · have out : ∀ c : Finset (S × V), c = ∅ ∨ c = {g} → (s, v) ∉ c := fun c hc => by
      rcases hc with rfl | rfl <;> simp [e]
    exact .inr (both _ _ (tail_take (a := σ.game.tails) hd (out _ hb') h0 (tests_safe hs hb'))
      (tail_take hd (out _ hb) h0 (tests_safe hs hb)) (Finset.insert_subset_insert _ hsub)
      (by simp [hg, Ne.symm e]) (.inr (by simp)))

theorem sim_game (h : Rel g σ t) (y : p.Call K) :
    Dead g (lateStep keyed (.game y : p.LockCall K Lb C) σ) ∨ Follows k (keyed := keyed) d g σ t (.game y) := by
  cases y with
  | tail s v => exact sim_tail k d h s v
  | testSeed s u => exact .inr ⟨t, law_ask k d _ t, h⟩
  | testTail s v => exact .inr ⟨t, law_ask k d _ t, h⟩
  | _ => exact sim_plain k d h trivial

/-- Naming g in the lock: it takes once g's session has its dealing. -/
theorem name_guess (hk : keyed g.2) (h : Rel g σ t) :
    Rel g σ (lockStep keyed (.name g.1 g.2 : p.LockCall K Lb C) t) ∧
      (σ.game.deal g.1 ≠ none → (lockStep keyed (.name g.1 g.2 : p.LockCall K Lb C) t).named = some g) := by
  obtain ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, hσ⟩ := h
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hd⟩
  · by_cases hd : σ.game.deal g.1 = none
    · rw [name_idle hd]
      exact ⟨⟨a, ∅, none, rfl, hsub, hg, hs, h0, .inl ⟨rfl, rfl⟩, hσ⟩, fun e => absurd hd e⟩
    · rw [name_take hk hd hg h0 hs]
      exact ⟨⟨a, {g}, some g, rfl, hsub, hg, hs, h0, .inr ⟨rfl, rfl, hd⟩,
        hσ.imp id fun e => ⟨e.1, e.2.1, rfl⟩⟩, fun _ => rfl⟩
  · rw [name_named rfl]
    exact ⟨⟨a, {g}, some g, rfl, hsub, hg, hs, h0, .inr ⟨rfl, rfl, hd⟩, hσ⟩, fun _ => rfl⟩

/-- Keys in the lock answer as in the late game, if the row is not g or the lock has named g when it can. -/
theorem keys_lock (h : Rel g σ t) (s : S) (v : V) (hn : (s, v) = g → σ.game.deal s ≠ none → t.named = some g) :
    ∃ t', lockHost k keyed d (.keys s v) t = .pure (lateReply k keyed d σ (.keys s v), t') ∧ Rel g σ t' := by
  have h' := h
  obtain ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, hσ⟩ := h
  have hb : b = ∅ ∨ b = {g} := hl.imp (·.2) (·.2.1)
  by_cases hk : keyed v
  · by_cases hd : σ.game.deal s = none
    · have e : lockStep keyed (.keys s v : p.LockCall K Lb C) ⟨retail σ.game a b, n, σ.held⟩ =
          ⟨retail σ.game a b, n, σ.held⟩ := by
        simp only [lockStep, tail_idle (.inl hd), ite_self]
      refine ⟨_, ?_, h'⟩
      rw [lockHost, e]
      simp only [lockReply, lateReply, retail, hd, Option.map_none, ite_self]
    · by_cases e : (s, v) = g
      · obtain rfl : n = some g := hn e hd
        subst e
        refine ⟨_, ?_, h'⟩
        simp only [lockHost, lockStep, lockReply, lateReply, hk, or_true, if_true, and_self, retail]
      · have hout : (s, v) ∉ b := by rcases hb with rfl | rfl <;> simp [e]
        have hne : n ≠ some (s, v) := by
          rcases hl with hl | hl <;> simp [hl.1, Ne.symm e]
        have e' : lockStep keyed (.keys s v : p.LockCall K Lb C) ⟨retail σ.game a b, n, σ.held⟩ =
            ⟨retail σ.game (insert (s, v) a) b, n, σ.held⟩ := by
          simp only [lockStep, hk, hne, not_true, or_self, if_false, tail_take hd hout h0 (tests_safe hs hb)]
        refine ⟨_, ?_, insert (s, v) a, b, n, rfl, hsub.trans (Finset.subset_insert _ _),
          by simp [hg, Ne.symm e], hs, h0, hl, hσ⟩
        rw [lockHost, e']
        simp only [lockReply, lateReply, retail, hk, Finset.mem_insert_self, true_or, and_self, if_true]
  · refine ⟨_, ?_, h'⟩
    simp only [lockHost, lockStep, lockReply, lateReply, hk, not_false_iff, true_or, if_true, false_and, if_false]

theorem sim_keys (hk : keyed g.2) (h : Rel g σ t) (s : S) (v : V) :
    Follows k (keyed := keyed) d g σ t (.keys s v) := by
  by_cases e : (s, v) = g
  · subst e
    obtain ⟨h1, h2⟩ := name_guess (C := C) hk h
    obtain ⟨t', e1, e2⟩ := keys_lock k (keyed := keyed) d h1 s v fun _ => h2
    refine ⟨t', ?_, e2⟩
    simp only [guessReply, if_true]
    rw [lawWith_seq, law_ask, lockHost, PMF.pure_bind, law_ask, e1]
    rfl
  · obtain ⟨t', e1, e2⟩ := keys_lock k (keyed := keyed) d h s v fun e' => absurd e' e
    refine ⟨t', ?_, e2⟩
    simp only [guessReply, e, if_false]
    rw [law_ask, e1]
    rfl

theorem sim_name (hk : keyed g.2) (h : Rel g σ t) (s : S) (v : V) :
    Dead g (lateStep keyed (.name s v : p.LockCall K Lb C) σ) ∨ Follows k (keyed := keyed) d g σ t (.name s v) := by
  by_cases e : (s, v) = g
  · subst e
    obtain ⟨h1, h2⟩ := name_guess (C := C) hk h
    refine .inr ⟨lockStep keyed (.name s v : p.LockCall K Lb C) t, ?_, ?_⟩
    · simp only [guessReply, if_true]
      rw [lawWith_map, law_ask, lockHost, PMF.pure_map]
      rfl
    · generalize lockStep keyed (.name s v : p.LockCall K Lb C) t = t' at h1 h2
      have h1' := h1
      obtain ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, hσ⟩ := h1
      obtain ⟨γ, ν, η⟩ := σ
      rcases hσ with ⟨rfl, hσ⟩ | hσ
      · have hγ : γ = retail γ γ.tails ∅ := by rw [← show γ.tailTests = ∅ from hσ]; rfl
        by_cases hd : γ.deal s = none
        · have := name_idle (keyed := keyed) (C := C) (a := γ.tails) (v := v) (h := η) hd
          rw [← hγ] at this
          simpa only [lateStep, this] using h1'
        · have := name_take (keyed := keyed) (C := C) (a := γ.tails) (h := η) hk hd (fun m => hg (hsub m)) h0 hs
          rw [← hγ] at this
          simp only [lateStep, this]
          exact ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, .inr ⟨rfl, rfl, h2 hd⟩⟩
      · simpa only [lateStep, name_named (keyed := keyed) (C := C) (s := s) (v := v) hσ.1] using h1'
  · by_cases hs : lateStep keyed (.name s v : p.LockCall K Lb C) σ = σ
    · refine .inr ⟨t, ?_, by rw [hs]; exact h⟩
      simp only [guessReply, e, if_false]
      rfl
    · left
      simp only [lateStep, lockStep] at hs ⊢
      split_ifs at hs ⊢ with h1 h2
      · exact ⟨fun m => e (Option.some.inj m), .inl (by simp)⟩
      · exact absurd rfl hs
      · exact absurd rfl hs

theorem sim_seal (h : Rel g σ t) (u : Timelock.Call Lb C) : Follows k (keyed := keyed) d g σ t (.seal u) := by
  have h' := h
  obtain ⟨a, b, n, rfl, hsub, hg, hs, h0, hl, hσ⟩ := h
  obtain ⟨γ, ν, η⟩ := σ
  rcases hσ with ⟨rfl, hσ⟩ | ⟨rfl, hσ, rfl⟩
  · have hash : ∀ u : Timelock.Call Lb C, u.step η = η → lockStep keyed (.seal u) ⟨retail γ a b, n, η⟩ =
        (⟨retail γ a b, n, η⟩ : p.LockState K Lb) := fun u hu => by simp only [lockStep, hu, ite_self]
    refine ⟨_, ?_, h'⟩
    cases u with
    | start => rfl
    | challenge => rfl
    | verdict => rfl
    | tag y =>
      show lawWith _ (askLock (.seal (.tag y))) _ = _
      rw [law_ask, lockHost, hash _ (by cases η <;> rfl)]
      rcases n with _ | ⟨s, v⟩ <;> rfl
    | mask y =>
      show lawWith _ (askLock (.seal (.mask y))) _ = _
      rw [law_ask, lockHost, hash _ (by cases η <;> rfl)]
      rcases n with _ | ⟨s, v⟩ <;> rfl
    | reject y =>
      show lawWith _ (askLock (.seal (.reject y))) _ = _
      rw [law_ask, lockHost, hash _ (by cases η <;> rfl)]
      rcases n with _ | ⟨s, v⟩ <;> rfl
  · refine ⟨⟨retail γ a b, some g, u.step η⟩, ?_, a, b, some g, rfl, hsub, hg, hs, h0, hl, .inr ⟨rfl, hσ, rfl⟩⟩
    show lawWith _ (askLock (.seal u)) _ = _
    rw [law_ask]
    rfl

theorem sim_step (hk : keyed g.2) (h : Rel g σ t) (x : p.LockCall K Lb C) :
    Dead g (lateStep keyed x σ) ∨ Follows k (keyed := keyed) d g σ t x := by
  cases x with
  | game y => exact sim_game k d h y
  | keys s v => exact .inr (sim_keys k d hk h s v)
  | name s v => exact sim_name k d hk h s v
  | «seal» u => exact .inr (sim_seal k d h u)
end Seed.Setup.Late
