import Seed.Proof.SessionPath
/-! # The machine reads H(key; ·) and H(pad; ·) at the true names alone -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
open Classical Finset Common Seed.Uq
variable {F S U V P : Type} [Field F] {p : Setup F S U V P}

section Machine
variable {τ : Types} (q : Plan p τ) (e : Env p τ) (a : τ.Run → V → F → F → τ.Key → τ.K)
  (b : τ.Run → (v : V) → F → F → τ.K → p.Pair v)
/-- The process with other tables of keys and pads. -/
abbrev Env.retable : Env p τ := { e with key := a, pad := b }
/-- The other tables give the same pads at the process's own place and in its file. -/
structure Alike : Prop where
  own : ∀ m, pairs q (e.retable a b) m e.me 0 e.own = pairs q e m e.me 0 e.own
  file : ∀ m j, pairs q (e.retable a b) m j e.me
      (q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (runOf q e m) j)).2 =
    pairs q e m j e.me (q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (runOf q e m) j)).2

variable {q e a b} (h : Alike q e a b) (m : Member p τ)
include h
theorem Alike.sharing : sharing q (e.retable a b) m = sharing q e m := by
  funext x
  unfold Session.sharing
  rw [show pairs q (e.retable a b) m (e.retable a b).me 0 (e.retable a b).own = _ from h.own m]
  rfl
theorem Alike.parts : parts q (e.retable a b) m = parts q e m := by
  funext j
  unfold Session.parts
  rw [h.sharing]
  rfl
theorem Alike.dealing : dealing q (e.retable a b) m = dealing q e m := by
  unfold Session.dealing
  rw [h.sharing, h.parts]
  rfl
theorem Alike.receive (x : Inbox p τ) : receive q (e.retable a b) m x = receive q e m x := by
  funext i
  unfold Session.receive
  rw [h.sharing]
  rfl
theorem Alike.fileOf : fileOf q (e.retable a b) m = fileOf q e m := by
  funext j
  have := h.file m j
  unfold Session.fileOf
  exact ite_congr rfl (fun _ => congrArg (fun y => some (_, column q e m j - y)) this) fun _ => rfl
theorem Alike.settle : settle q (e.retable a b) m = settle q e m := by
  unfold Session.settle
  simp only [h.fileOf]
  rfl
theorem Alike.round (x : Inbox p τ) : round q (e.retable a b) m x = round q e m x := by
  unfold Session.round
  split
  · rfl
  · unfold deal
    simp only [h.dealing, h.parts]
    rfl
  · unfold state
    simp only [h.receive]
    rfl
  · unfold answer
    simp only [h.settle, h.parts]
    rfl
  · unfold Session.file
    simp only [h.settle]
    rfl
  all_goals rfl
end Machine

namespace Frame
variable {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y : Type} {w : Frame p Pr A K G Col k} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] {rule : w.Rule}
/-- The draws give honest processes the same values. -/
structure Same (z z' : w.Draws Y) : Prop where
  part : z'.part = z.part
  blind : z'.blind = z.blind
  stream : z'.stream = z.stream
  weigh : z'.weigh = z.weigh
  pairs : ∀ r j h, truePairs z' r j h = truePairs z r j h

variable {z z' : w.Draws Y} (h0 : ∀ π, w.point π ≠ 0) (h : Same z z')
include h
theorem Same.env (π : Pr) : w.env z' π = (w.env z π).retable z'.key z'.pad := by
  simp only [Frame.env, Env.retable, h.part, h.blind, h.stream, h.weigh]
theorem Same.carry (π : Pr) (m : Member p w.τ) : carry w.plan (w.env z' π) m = carry w.plan (w.env z π) m := by
  rw [h.env]; rfl
include h0
theorem Same.out (σ : w.State) (π : Pr) (x : Inbox p w.τ) : out z' σ π x = out z σ π x := by
  have al : Alike w.plan (w.env z π) z'.key z'.pad := ⟨fun m => ?_, fun m j => ?_⟩
  · have c : Counts z' σ π = Counts z σ π := by
      funext j b
      unfold Counts
      rw [h.env]
      rfl
    unfold Frame.out
    rw [h.env, al.round, c]
  · have := h.pairs (w.attempt π, m.joins) (w.point π) 0
    unfold truePairs trueKey secret at this
    simp only [if_true] at this
    exact this
  · have := h.pairs (w.attempt π, m.joins) j (w.point π)
    unfold truePairs trueKey secret at this
    simp only [if_neg (h0 π)] at this
    exact this
theorem Same.step (σ : w.State) (x : w.Call) : step z' σ rule x = step z σ rule x := by
  cases x with
  | round π x => rw [Frame.step, Frame.step, h.out h0]
  | _ => rfl
theorem Same.after (xs : List w.Call) : after rule z' xs = after rule z xs := by
  induction xs with
  | nil => exact (show Frame.after rule z' [] = {} from rfl).trans (show Frame.after rule z [] = {} from rfl).symm
  | cons x xs ih => rw [after_cons, after_cons, ih, h.step h0]
end Frame
end Seed.Session
