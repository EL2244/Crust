import Seed.Proof.SessionShift
import Seed.Proof.SessionTree
/-! # Pads under keys that no honest process reads, and the step that passes the echo -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

section Machine
variable {τ : Types} (q : Plan p τ) (e : Env p τ) (pd : τ.Run → (v : V) → F → F → τ.K → p.Pair v)
/-- A round reads pads under the own secret and under the keys of the file's ciphertexts alone. -/
theorem round_pad (h1 : ∀ m, pairs q { e with pad := pd } m e.me 0 e.own = pairs q e m e.me 0 e.own)
    (h2 : ∀ m j, pairs q { e with pad := pd } m j e.me
        (q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (runOf q e m) j)).2 =
      pairs q e m j e.me (q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (runOf q e m) j)).2)
    (m : Member p τ) (x : Inbox p τ) : round q { e with pad := pd } m x = round q e m x := by
  have a1 : ∀ m y, sharing q { e with pad := pd } m y = sharing q e m y := fun m y => by
    exact congrArg (fun a => through (nodes q e m e.me) (fun j => if j = 0 then
      ((a, e.part (runOf q e m)), e.blind (runOf q e m)) else streamTo q e m j) y) (h1 m)
  have a2 : ∀ m, parts q { e with pad := pd } m = parts q e m := fun m => by
    funext j
    simp only [parts, a1]
    rfl
  have a3 : ∀ m, dealing q { e with pad := pd } m = dealing q e m := fun m => by
    simp only [dealing, a1, a2]
    rfl
  have a4 : ∀ m x i, receive q { e with pad := pd } m x i = receive q e m x i := fun m x i => by
    simp only [receive, a1]
    rfl
  have a5 : ∀ m, fileOf q { e with pad := pd } m = fileOf q e m := fun m => by
    funext j
    have := h2 m j
    unfold fileOf
    exact congrArg (fun y => if j ∈ missing e m ∧ Whole e m then some ((q.kem.encaps (q.longKey (p.party e.s j))
      (e.fileCoins (runOf q e m) j)).1, Session.column q e m j - y) else none) this
  have a6 : ∀ m, settle q { e with pad := pd } m = settle q e m := fun m => by
    simp only [settle, a5]
    rfl
  unfold round
  split
  · rfl
  · simp only [deal, a2, a3]; rfl
  · simp only [state, a4]; rfl
  · simp only [answer, a2, a6]; rfl
  · simp only [file, a6]; rfl
  all_goals rfl

variable {q e} {m m' : Member p τ} {x : Inbox p τ} {y : Post p τ}
/-- After the echo, a round posts the coin and changes nothing else. -/
theorem round_echo (hl : m.last = some .echo) (h : round q e m x = some (m', y)) :
    m' = { m with last := some .coin, passed := true } := by
  simp only [round, hl, coin, plain] at h
  split_ifs at h <;> cases h <;> rfl
/-- A round that brings a member past the echo starts at the echo. -/
theorem round_passes (h : round q e m x = some (m', y)) (h1 : m.rank < 7) (h2 : 7 ≤ m'.rank) :
    m.last = some .echo := by
  unfold round at h
  split at h <;> rename_i hl
  · cases h
    simp [Member.rank, Step.rank] at h2
  · unfold deal at h
    dsimp only at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    simp [Member.rank, Step.rank] at h2
  · cases h
    simp [Member.rank, Step.rank] at h2
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · obtain ⟨c, l, h1, rfl⟩ := settle_eq h
      rcases h1 with rfl | rfl <;> simp [Member.rank, Step.rank] at h2
    · cases h
      simp [Member.rank, Step.rank] at h2
  · obtain ⟨c, l, h1, rfl⟩ := settle_eq h
    rcases h1 with rfl | rfl <;> simp [Member.rank, Step.rank] at h2
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h
    simp [Member.rank, Step.rank] at h2
  · exact hl
  all_goals simp [Member.rank, hl, Step.rank] at h1
end Machine

theorem point_ne (hw : w.Ok N B ε η) (π : Pr) : w.point π ≠ 0 := fun e =>
  (hw.setup.2.1 (w.attempt π)).1 (e ▸ hw.point π)

theorem after_nil (z' : w.Draws Y) : after rule z [] = after rule z' [] := by simp only [after, List.foldr_nil]
theorem step_congr {z' : w.Draws Y} (h : ∀ π x, out z' σ π x = out z σ π x) (x : w.Call) :
    step z' σ rule x = step z σ rule x := by
  cases x
  case round => simp only [step, h]
  all_goals simp only [step]

section Mask
variable (r) (v : V) (j h : F) (κ : K)
/-- The draws with the mask b under the key κ at the address (r, v, j, h). -/
def setMask (z : w.Draws Y) (b : p.Tag) : w.Draws Y := { z with pad := fun r' v' j' h' κ' =>
  ((z.pad r' v' j' h' κ').1, if (r', v', j', h', κ') = (r, v, j, h, κ) then b else (z.pad r' v' j' h' κ').2) }
variable {r v j h κ} {b b' : p.Tag}
theorem setMask_pad : (setMask r v j h κ z b).pad r v j h κ = ((z.pad r v j h κ).1, b) := by simp [setMask]
theorem setMask_other {r' v' j' h' κ'} (e : (r', v', j', h', κ') ≠ (r, v, j, h, κ)) :
    (setMask r v j h κ z b).pad r' v' j' h' κ' = z.pad r' v' j' h' κ' := by simp only [setMask, if_neg e]
theorem setMask_back : setMask r v j h κ (setMask r v j h κ z b) (z.pad r v j h κ).2 = z := by
  cases z
  simp only [setMask, Draws.mk.injEq, true_and, and_true]
  funext r' v' j' h' κ'
  split_ifs with e
  · cases e; rfl
  · rfl
theorem truePairs_setMask (hκ : κ ≠ trueKey z r v j h) (r' : w.τ.Run) (j' h' : F) :
    truePairs (setMask r v j h κ z b) r' j' h' = truePairs z r' j' h' := by
  funext v'
  refine setMask_other fun e => hκ ?_
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
  exact e.symm
theorem out_setMask (hw : w.Ok N B ε η) (hκ : κ ≠ trueKey z r v j h) (π : Pr) (x : Inbox p w.τ) :
    out (setMask r v j h κ z b) σ π x = out z σ π x := by
  have := round_pad w.plan (w.env z π) (setMask r v j h κ z b).pad
    (fun m => (pairs_own (z := setMask r v j h κ z b) π m).trans
      ((truePairs_setMask hκ _ _ _).trans (pairs_own π m).symm))
    (fun m j' => (pairs_file (z := setMask r v j h κ z b) π m (point_ne hw π) j').trans
      ((truePairs_setMask hκ _ _ _).trans (pairs_file π m (point_ne hw π) j').symm)) (σ.mem π)
    fun j => (x j).filter fun y => Counts z σ π j y.1
  unfold out
  split_ifs
  · exact this
  · rfl
theorem after_setMask (hw : w.Ok N B ε η) (hκ : κ ≠ trueKey z r v j h) :
    after rule (setMask r v j h κ z b) xs = after rule z xs := by
  induction xs with
  | nil => exact after_nil _
  | cons x xs ih => rw [after_cons, after_cons, ih, step_congr (out_setMask hw hκ)]
theorem rep_setMask (hw : w.Ok N B ε η) (hκ : κ ≠ trueKey z r v j h) (real : Bool) {x : w.Call}
    (hx : x ≠ .hashPad r v j h κ) : rep rule real (setMask r v j h κ z b) xs x = rep rule real z xs x := by
  unfold rep
  rw [after_setMask hw hκ, after_setMask hw hκ]
  cases x with
  | hashPad r' v' j' h' κ' => exact setMask_other fun e => hx (by cases e; rfl)
  | round π x => simp only [reply, out_setMask hw hκ]
  | _ => rfl
end Mask
end Seed.Session.Frame
