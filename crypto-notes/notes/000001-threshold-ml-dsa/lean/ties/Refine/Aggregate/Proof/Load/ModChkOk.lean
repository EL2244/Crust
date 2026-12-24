import Aggregate.Outer.Statement.Scheme
import Aggregate.Outer.Statement.Transcript
import Refine.Aggregate.Proof.Load.ChkOk
import Refine.Aggregate.Statement.Packed.Test

namespace Refine.Aggregate.Packed.Mod

open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.CompileOuter (depthAt wordsAt)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

def kindFor (b : Cls) (payload : ℕ) (kd : Kind) : Params :=
  let ly := (pinOf own b).ly
  ⟨0, ly.mu, ly.lu, ly.nn, ly.nb, ly.na, ly.mi, ly.sl, ly.cut, [0, 0, 0, 0], kd.gm, nv b, payload,
    Aggregate.Reader.nonceBits ly kd, (List.range kd.levels.length).map fun i =>
      let lv := kd.levels.getD i ⟨0, 0, 0, 0, 0, 0⟩
      ⟨lv.k, lastVars kd.mu (kd.levels.take (i + 1)), depthAt kd i, wordsAt (pinOf own b).cols kd i, lv.gq, lv.t⟩⟩

def pinnedFor (b : Cls) : Option Pinned := do
  let x ← table.lookup b.val
  let kd ← kindOf own b
  some ⟨x.1, x.2.1, ((pinOf own b).MU, (pinOf own b).M, (pinOf own b).lty), cz b, kindFor b (payloadOf x) kd⟩

/-- All numbers of a record, in lists. -/
def numbers : Pinned → List (List ℕ)
  | ⟨a, b, (c, d, e), f, ⟨g, h, i, j, k, l, m, n, o, nf, p, q, r, s, levels⟩⟩ =>
    [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s] :: nf :: levels.map fun ⟨t, u, v, w, x, y⟩ => [t, u, v, w, x, y]

theorem numbers_injective : Function.Injective numbers := by
  rintro ⟨_, _, ⟨_, _, _⟩, _, ⟨⟩⟩ ⟨_, _, ⟨_, _, _⟩, _, ⟨⟩⟩ h
  simp only [numbers, List.cons.injEq, and_true] at h
  have e := List.map_injective_iff.2 (by rintro ⟨⟩ ⟨⟩ k; simpa using k) h.2.2
  simp only [h.1, h.2.1, e]

theorem pinned_for : ∀ x ∈ pinned, x.1 < 256 ∧ pinnedFor (Fin.ofNat _ x.1) = some x.2 := fun x hx =>
  have h := (by decide +kernel : ∀ x ∈ pinned, x.1 < 256 ∧ (pinnedFor (Fin.ofNat _ x.1)).map numbers = some (numbers x.2)) x hx
  ⟨h.1, Option.map_injective numbers_injective h.2⟩

end Refine.Aggregate.Packed.Mod
