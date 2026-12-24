import Rep3.Spec.ListingStatement
import Rep3.Spec.KeyGenListing
/-! The hypotheses can be met, and the third gadget, when run, publishes the printed values. -/
namespace Faest.Rep3.GadgetRun
open TwoLayers

example (h : PresignListingValid) (set : ParamSet) (hl : set.params.lam = 128) (T sk pk b m) :
    (Presigner.listing (set := set) (T := T) (sk := sk) ⟨shakeHash _, pk, b, fun _ => [.masked (.replicate (forestDepth set) false)], m, byRound⟩).Valid
      (presignProgram _ (shakeHash _) pk b) :=
  h set T sk hl ⟨shakeHash _, pk, b, fun _ => [.masked (.replicate (forestDepth set) false)], m, byRound⟩ (fun _ => rfl)
    (by simp [Stretch.depth, List.count_replicate]) fun _ => id

open Classical in
/-- Every arrangement is the output of a sound scheduler. -/
example (N body) (h : Arranges N body) : ∃ s : Scheduler, s.Sound ∧ s N = body :=
  ⟨fun M => if M = N then body else byRound M, fun M k => by by_cases e : M = N <;> simp [e, h, k], by simp⟩

#guard ([ParamSet.em128f, .f128f, .em128s, .f128s].map fun s => (s.params.L, s.params.nmult, forestDepth s)) ==
  [(2304, 312, 130), (2304, 312, 140), (22528, 312, 160), (22528, 312, 170)]

def both' (x : B8) := (do let e ← publishE 1 (fun _ => x) 6; let f ← publishF 0 1 (fun _ => x) e 7; pure (e, f) : Build _).run 0 0

def state (masks results pubs : Array K) : State :=
  ⟨fun | .mask [_, i] => masks.getD i 0 | .result [_, i] => results.getD i 0 | _ => 0, fun | [_, i] => pubs.getD i 0 | _ => 0⟩

def test (x : B8) (seed : Nat) : Bool :=
  let ((e, f), N) := both' x
  let masks := (tab N.length fun i => Subfield.F16.decode (toBits (BitVec.ofNat 4 ((i + seed) ^ 5 % 1009)))).toArray
  let results := (N.map fun g => if g.2.masked then 0 else (g.2.product g.1).value (state masks #[] #[])).toArray
  let σ := state masks results #[]
  let pubs := (N.map fun g => if g.2.masked then (g.2.product g.1).value σ + σ.val (.mask g.1) else 0).toArray
  let σ := state masks results pubs
  let S := tab 7 fun k => (e k).r σ; let T := tab 8 fun k => (f k).r σ
  let E := tab 7 fun k => (e k).m σ; let F := tab 7 fun k => (f k).m σ
  let s k := S.getD k 0; let t k := T.getD k 0
  let okE := [1, 2, 3, 4, 5, 6].all fun k => E.getD k 0 = s k + s (k - 1) * x ^ (2 ^ k)
  let okF := (List.range 7).all fun i => F.getD i 0 =
    ((List.range 7).filter (i ≤ ·)).foldl (fun acc j => acc + s (j - i) ^ (2 ^ i) * (t j + t (j + 1) * x ^ (2 ^ (j + 1)))) 0
  N.length == 210 && (N.filter (·.2.masked)).length == 102 && okE && okF && solve (E.getD · 0) (F.getD · 0) 7 0 = t 0 + x ^ 254
#guard test (byte 0x53) 7
#guard test 0 100

-- An operand of f₅ (order 8) reads a mask of f₆ (order 7), so the order of pair.rs, f₀ to f₆, fails (L1) as Lean states it.
#guard let N := (both' 1).2; let o := state #[] #[] #[]
  (N.filter (·.2.order = 7)).any fun a => (N.filter (·.2.order = 8)).any fun b => b.2.x (o.set (.mask a.1) 1) ≠ b.2.x o

-- S-boxes of an inner node in its first two rounds, as the counter carries.
#guard ([0, 0xff, 0xffff].map fun iv => tab 2 fun r => (Trees.cells true (Trees.prgBlocks iv 7 256) r).length) ==
  [[21, 24], [22, 28], [23, 32]]
end Faest.Rep3.GadgetRun
