import NistP.GoSmall.Asm.Served
import NistP.GoSmall.Asm.IfmaCode
import NistP.GoSmall.Asm.Avx2Code
import NistP.GoSmall.Asm.NeonCode
import Mathlib.Data.Nat.ModEq
import Isa.ForksSound
/-! # The trace of a unit fixes the way of every branch

An event does not say whether a branch is taken; the address of the next one does, unless the branch has the next instruction for its target. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Trace
set_option maxRecDepth 100000

/-- STATUS: no conditional branch of the units has the next instruction for its target, and no instruction is exempt from the rule on plain loads. -/
theorem forks_ok : ∀ p ∈ [ifma, avx2, neon, armv8], forks p = true ∧ p.code.all (!·.forPublic) = true := by decide +kernel

variable {env : Env} {p : Program} (a : Alone env p) (hp : p ∈ [ifma, avx2, neon, armv8])
include a hp

theorem same_ways {k n u v s t s' t' tr} (x : run env k u s = some (s', tr)) (y : run env n v t = some (t', tr)) (os : Outside env p s'.rip) (ot : Outside env p t'.rip) :
    k = n ∧ ways env k u s = ways env n v t := by
  obtain rfl : k = n := (Abi.run_length x).symm.trans (Abi.run_length y)
  exact ⟨rfl, ways_eq a (forks_ok p hp).1 _ x y os ot⟩

/-- The address to which the unit returns. -/
def Abi.link (A : Abi) (s : State) : W := if A.a64 then s.reg (A64.xLoc 30) else word s.mem (s.reg 4) 0

omit a hp in
theorem Abi.Back.rip {A : Abi} {s s'} (h : A.Back s s') : s'.rip = A.link s := by
  unfold Abi.Back at h; unfold Abi.link; split_ifs at h ⊢ <;> exact h.1

/-- STATUS: two calls of a unit on a space from outside the program, with the same arguments and registers `shown`, take every branch the same way. -/
theorem Performs.same_ways {l A V m unit} (h : Performs env p l A V m unit) : ∃ entry, p.labels.lookup l = some entry ∧ ∀ args t w s s₂ u v,
    V.task unit (fun _ => 0) args = some t → A.Entry env p entry V.size w (args.map (.ofNat 64)) s → A.Entry env p entry V.size w (args.map (.ofNat 64)) s₂ →
    A.shown s = A.shown s₂ → Outside env p (A.link s) → Outside env p (A.link s₂) →
    ∃ k s' s₂' tr, run env k u s = some (s', tr) ∧ run env k v s₂ = some (s₂', tr) ∧ A.Back s s' ∧ A.Back s₂ s₂' ∧ ways env k u s = ways env k v s₂ :=
  let ⟨e, he, _, h⟩ := h
  ⟨e, he, fun args t w s s₂ u v k E F q os ot => by
    obtain ⟨k, s', x, b, -⟩ := h args t w s u k E
    obtain ⟨n, t', y, c, -⟩ := h args t w s₂ v ‹_› F
    rw [← q] at y
    obtain ⟨rfl, z⟩ := Asm.same_ways a hp x y (b.rip ▸ os) (c.rip ▸ ot)
    exact ⟨_, _, _, _, x, y, b, c, z⟩⟩

/-- STATUS: the same for the units on words. -/
theorem Serves.same_ways {l m unit} (h : Serves env p l m unit) : ∃ entry, p.labels.lookup l = some entry ∧ ∀ ptrs nums t w s s₂ u v, wordTask unit ptrs nums = some t →
    Given env p entry t.reach w (ptrs.map (fun i => w + .ofNat 64 (8 * i)) ++ nums.map (.ofNat 64)) s →
    Given env p entry t.reach w (ptrs.map (fun i => w + .ofNat 64 (8 * i)) ++ nums.map (.ofNat 64)) s₂ →
    framedArm.shown s = framedArm.shown s₂ → Outside env p (framedArm.link s) → Outside env p (framedArm.link s₂) →
    ∃ k s' s₂' tr, run env k u s = some (s', tr) ∧ run env k v s₂ = some (s₂', tr) ∧ framedArm.Back s s' ∧ framedArm.Back s₂ s₂' ∧ ways env k u s = ways env k v s₂ :=
  let ⟨e, he, _, h⟩ := h
  ⟨e, he, fun ptrs nums t w s s₂ u v k E F q os ot => by
    obtain ⟨k, s', x, b, -⟩ := h ptrs nums t w s u k E
    obtain ⟨n, t', y, c, -⟩ := h ptrs nums t w s₂ v ‹_› F
    rw [← q] at y
    obtain ⟨rfl, z⟩ := Asm.same_ways a hp x y (b.rip ▸ os) (c.rip ▸ ot)
    exact ⟨_, _, _, _, x, y, b, c, z⟩⟩

/-- STATUS: the same for the units with a contract: equal addresses and public inputs, and an exit outside the program. -/
theorem valid_same_ways {c f P} (h : Valid env p c f P) {β x y s t} (u v) (L : Layout env p c β) (hs : c.Pre env p β x s) (ht : c.Pre env p β y t) (px : P x) (py : P y)
    (q : c.pub.map (x.getD · 0) = c.pub.map (y.getD · 0)) (out : ∀ z ∈ [x, y], ∀ r, c.exit.Is env β z (f z) r → Outside env p r) :
    ∃ k s' t' tr, run env k u s = some (s', tr) ∧ run env k v t = some (t', tr) ∧ c.Post env p β x (f x) s s' ∧ c.Post env p β y (f y) t t' ∧ ways env k u s = ways env k v t := by
  obtain ⟨_, h⟩ := h
  obtain ⟨k, s', r, b, -⟩ := h β x s u L hs px
  obtain ⟨n, t', r', c, -⟩ := h β y t v L ht py
  rw [← q] at r'
  obtain ⟨rfl, z⟩ := same_ways a hp r r' (out x (by simp) _ b.rip) (out y (by simp) _ c.rip)
  exact ⟨_, _, _, _, r, r', b, c, z⟩

end NistP.GoSmall.Asm
