import Seed.Proof.LockBatchPair
import Seed.Proof.LockGame
import Seed.Proof.HiddenAlg
/-! The states of the game with batches, and the reduction's answers as functions of the path. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Polynomial Common Seed.Keys Seed.Batch
variable {S U V P K Y Lb C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {L : p.Layout R}
  [Fintype R]

/-- What holds of each state. -/
structure SInv (σ : BatchState K Lb L) : Prop where
  inv : Lk.Inv keyed σ.lock
  safe : ∀ y ∈ σ.lock.game.tailTests, Safe σ.lock.game y.1 y.2 true
  base : ∀ s D, σ.lock.game.deal s = some D → D.base ⊆ p.committee s
  opened : ∀ s v, σ.shift s v ≠ none → σ.lock.game.deal s ≠ none ∧
    (σ.lock.named ≠ some (s, v) → (s, v) ∈ σ.lock.game.tails)

variable {keyed}
theorem step_safe {g : p.State K} (h : ∀ y ∈ g.tailTests, Safe g y.1 y.2 true) (x : p.Call K) :
    ∀ y ∈ (step g Safe x).tailTests, Safe (step g Safe x) y.1 y.2 true := by
  unfold step
  split_ifs with hc
  exacts [hc.2, h]
theorem step_base {g : p.State K} (h : ∀ s D, g.deal s = some D → D.base ⊆ p.committee s) (x : p.Call K) :
    ∀ s D, (step g Safe x).deal s = some D → D.base ⊆ p.committee s := by
  rcases Lk.step_cases g x with e | e <;> rw [e]
  swap; · exact h
  cases x with
  | deal s' D' =>
    intro s D
    simp only [move]
    split_ifs with hc
    · by_cases e : s = s'
      · subst e
        simp only [Function.update_self, Option.some.injEq]
        rintro rfl
        exact hc.2.2.1.trans hc.2.1
      · simpa [Function.update_of_ne e] using h s D
    · exact h s D
  | _ => simp only [move]; (try split_ifs) <;> exact h
theorem step_exposed (g : p.State K) (x : p.Call K) (s : S) : g.exposedTail s ⊆ (step g Safe x).exposedTail s := by
  rcases Lk.step_cases g x with e | e <;> rw [e]
  cases x <;> simp only [move] <;> (try split_ifs) <;> simp

/-- The second state goes on from the first. -/
structure Later (t t' : p.LockState K Lb) : Prop where
  exposed : ∀ s, t.game.exposedTail s ⊆ t'.game.exposedTail s
  deal : ∀ s D, t.game.deal s = some D → t'.game.deal s = some D
  tails : t.game.tails ⊆ t'.game.tails
  named : ∀ y, t.named = some y → t'.named = some y

theorem later_step (x : p.LockCall K Lb C) (t : p.LockState K Lb) : Later t (lockStep keyed x t) := by
  refine ⟨fun s => ?_, fun _ _ h => Lk.lock_deal x t h, Lk.lock_tails x t, fun _ h => Lk.lock_keeps x t h⟩
  rcases Lk.lock_game (keyed := keyed) x t with e | ⟨y, e⟩ <;> rw [e]
  exact step_exposed _ y s

theorem batch_lock (σ : BatchState K Lb L) (x : BatchCall K Lb C L) : (batchStep keyed σ x).lock = σ.lock ∨
    ∃ y : p.LockCall K Lb C, (batchStep keyed σ x).lock = lockStep keyed y σ.lock := by
  cases x with
  | game y => exact .inr ⟨.game y, rfl⟩
  | name s v => exact .inr ⟨.name s v, rfl⟩
  | «seal» u => by_cases h : Ready σ; exacts [.inr ⟨.seal u, by simp only [batchStep, if_pos h]⟩, .inl (by simp only [batchStep, if_neg h])]
  | look => exact .inl rfl
  | keys s v E =>
    by_cases h : Opens C keyed σ s v
    exacts [.inr ⟨.keys s v, by simp only [batchStep, if_pos h]⟩, .inl (by simp only [batchStep, if_neg h])]
theorem later_batch (σ : BatchState K Lb L) (x : BatchCall K Lb C L) : Later σ.lock (batchStep keyed σ x).lock := by
  rcases batch_lock (keyed := keyed) σ x with e | ⟨y, e⟩ <;> rw [e]
  exacts [⟨fun _ => subset_rfl, fun _ _ => id, subset_rfl, fun _ => id⟩, later_step y _]

/-- The row on which a call acts. -/
def touch : BatchCall K Lb C L → Option (S × V) | .look s v _ => some (s, v) | .keys s v _ => some (s, v) | _ => none

theorem update_other {A : S → Type} (W : (s : S) → V → A s) {s s' : S} {v v' : V} (q : A s') (h : (s', v') ≠ (s, v)) :
    Function.update W s' (Function.update (W s') v' q) s v = W s v := by
  by_cases e : s = s'
  · subst e
    rw [Function.update_self, Function.update_of_ne fun e' => h (by rw [e'])]
  · rw [Function.update_of_ne e]
theorem update_same {A : S → Type} (W : (s : S) → V → A s) (s : S) (v : V) (q : A s) :
    Function.update W s (Function.update (W s) v q) s v = q := by simp

theorem shift_other (σ : BatchState K Lb L) {x : BatchCall K Lb C L} {s : S} {v : V} (h : touch x ≠ some (s, v)) :
    (batchStep keyed σ x).shift s v = σ.shift s v := by
  cases x with
  | keys s' v' E =>
    simp only [batchStep]
    split_ifs
    · exact update_other σ.shift _ fun e => h (congrArg some e)
    · rfl
  | «seal» u => simp only [batchStep]; split_ifs <;> rfl
  | _ => rfl
theorem shift_stays (σ : BatchState K Lb L) (x : BatchCall K Lb C L) {s : S} {v : V} (h : σ.shift s v ≠ none) :
    (batchStep keyed σ x).shift s v = σ.shift s v := by
  by_cases e : touch x = some (s, v)
  · cases x with
    | keys s' v' E =>
      cases e
      simp only [batchStep]
      rw [if_neg fun ho => h ho.1]
    | look => rfl
    | _ => cases e
  · exact shift_other σ e

theorem sinv_step {σ : BatchState K Lb L} (h : SInv keyed σ) (x : BatchCall K Lb C L) :
    SInv keyed (batchStep keyed σ x) := by
  have hl := later_batch (keyed := keyed) σ x
  refine ⟨?_, ?_, ?_, fun s v hs => ?_⟩
  · rcases batch_lock (keyed := keyed) σ x with e | ⟨y, e⟩ <;> rw [e]
    exacts [h.inv, Lk.lock_inv h.inv y]
  · rcases batch_lock (keyed := keyed) σ x with e | ⟨y, e⟩ <;> rw [e]
    · exact h.safe
    · rcases Lk.lock_game (keyed := keyed) y σ.lock with e | ⟨y, e⟩ <;> rw [e]
      exacts [h.safe, step_safe h.safe y]
  · rcases batch_lock (keyed := keyed) σ x with e | ⟨y, e⟩ <;> rw [e]
    · exact h.base
    · rcases Lk.lock_game (keyed := keyed) y σ.lock with e | ⟨y, e⟩ <;> rw [e]
      exacts [h.base, step_base h.base y]
  · by_cases h0 : σ.shift s v = none
    · by_cases e : touch x = some (s, v)
      · cases x with
        | keys s' v' E =>
          cases e
          by_cases ho : Opens C keyed σ s v
          · simp only [batchStep, if_pos ho]
            exact ⟨ho.2.2.1, fun hn => ho.2.2.2.resolve_right hn⟩
          · simp only [batchStep, if_neg ho] at hs; exact absurd h0 hs
        | look => exact absurd h0 hs
        | _ => cases e
      · rw [shift_other σ e] at hs; exact absurd h0 hs
    · obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (h.opened s v h0).1
      exact ⟨by rw [hl.deal s D hD]; simp, fun hn => hl.tails ((h.opened s v h0).2 fun e => hn (hl.named _ e))⟩

theorem named_iff {σ : BatchState K Lb L} (h : SInv keyed σ) (x : BatchCall K Lb C L) {s : S} {v : V}
    (h0 : σ.shift s v ≠ none) : (batchStep keyed σ x).lock.named = some (s, v) ↔ σ.lock.named = some (s, v) := by
  refine ⟨fun e => ?_, (later_batch σ x).named _⟩
  by_contra hn
  have h' := (sinv_step h x).inv
  exact (h'.1 _ (h'.2 _ e).1).2 ((later_batch σ x).tails ((h.opened s v h0).2 hn))

theorem keys_deal (t : p.LockState K Lb) (s : S) (v : V) :
    (lockStep keyed (.keys s v : p.LockCall K Lb C) t).game.deal = t.game.deal := by
  simp only [lockStep]
  split_ifs
  · rfl
  · rcases Lk.step_cases t.game (.tail s v) with e | e <;> rw [e]
    simp only [move]; split_ifs <;> rfl
theorem inspect_step (t : p.LockState K Lb) (s : S) (h : Zp) :
    lockStep keyed (.game (.inspect s h) : p.LockCall K Lb C) t = t := by
  have : step t.game Safe (.inspect s h) = t.game := by rcases Lk.step_cases t.game (.inspect s h) with e | e <;> exact e
  simp only [lockStep, this]

variable (keyed) in
/-- The state that a path leaves. -/
abbrev bst (xs : List (BatchCall K Lb C L)) : BatchState K Lb L := Tree.after (fun x σ => batchStep keyed σ x) {} xs
theorem sinv (xs : List (BatchCall K Lb C L)) : SInv keyed (bst keyed xs) := by
  induction xs with
  | nil => exact ⟨Lk.aft_inv (C := C) [], by simp [Tree.after], by simp [Tree.after], by simp [Tree.after]⟩
  | cons x xs ih => exact sinv_step ih x

variable (keyed)
/-- serveBatch under the lock's draws d. -/
def served (d : p.LockDraws K Y Lb C) (σ : BatchState K Lb L) (W : Rows p R) :
    (x : BatchCall K Lb C L) → x.Reply Y × Rows p R
  | .game y => (lockAnswer k keyed d σ.lock (.game y), W)
  | .name s v => (lockAnswer k keyed d σ.lock (.name s v), W)
  | .seal u => (lockAnswer k keyed d (if Ready σ then σ.lock else {}) (.seal u), W)
  | .look s v h => if h.1 ∈ σ.lock.game.exposedTail s then
      let q := (W s v).look k ((σ.shift s v).bind fun E => (σ.lock.game.deal s).map (E, ·)) v h
        (((lockAnswer k keyed d σ.lock (.game (.inspect s h.1))).map (·.1)).getD 0)
      (some (holding q.w h), W.set s v q) else (none, W)
  | .keys s v E => if Opens C keyed σ s v then
      let q := (W s v).plant k E (if σ.lock.named = some (s, v) then (lockAnswer k keyed d σ.lock (.keys s v)).getD (0, none)
        else tell k (points E (W s v).w 0) (tail205 p ((lockAnswer k keyed d σ.lock (.game (.tail s v))).getD 0)))
      ((σ.lock.game.deal s).map fun D => shown k E q.w q.y q.r fun x g =>
        (standIn q.seen (tailPoint D v q.got) q.z g).eval x, W.set s v q) else (none, W)

theorem law_served (d : p.LockDraws K Y Lb C) (σ : BatchState K Lb L) (W : Rows p R) (x : BatchCall K Lb C L) :
    lawWith (fun y t => PMF.pure (lockAnswer k keyed d t y, lockStep keyed y t)) (serveBatch k keyed σ W x) σ.lock =
      .pure (served k keyed d σ W x, (batchStep keyed σ x).lock) := by
  cases x with
  | game y => exact Lk.law_map_call _ _ _ _
  | name s v => exact Lk.law_map_call _ _ _ _
  | «seal» u =>
    by_cases h : Ready σ
    · simp only [serveBatch, served, batchStep, if_pos h]; exact Lk.law_map_call _ _ _ _
    · simp only [serveBatch, served, batchStep, if_neg h]
      obtain ⟨⟨g, n, held⟩, sh⟩ := σ
      cases u <;> first
        | rfl
        | (refine (Lk.law_map_call _ _ _ _).trans ?_
           rcases n with _ | ⟨s, v⟩ <;> cases held <;> rfl)
  | look s v h =>
    by_cases hh : h.1 ∈ σ.lock.game.exposedTail s
    · simp only [serveBatch, served, batchStep, if_pos hh]
      refine (Lk.law_map_call _ _ _ _).trans ?_
      rw [inspect_step]
    · simp only [serveBatch, served, batchStep, if_neg hh]; rfl
  | keys s v E =>
    by_cases ho : Opens C keyed σ s v
    · by_cases hn : σ.lock.named = some (s, v)
      · simp only [serveBatch, served, batchStep, if_pos ho, if_pos hn, Functor.map_map]
        exact Lk.law_map_call _ _ _ _
      · simp only [serveBatch, served, batchStep, if_pos ho, if_neg hn, Functor.map_map]
        refine (Lk.law_map_call _ _ _ _).trans ?_
        simp only [lockStep, ho.2.1, hn, not_true, or_self, if_false]
    · simp only [serveBatch, served, batchStep, if_neg ho]; rfl
end Seed.Setup.Bt
