import Advice.Common
import Advice.Keccak
/-! Advice for the programs that verify wallet proofs. -/
namespace Advice.Leaf
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum SlotProgramsModel
open Advice.Keccak
abbrev τ := ℕ
abbrev ρ := Unit

/-- the variables of each node of the four graphs, as bit masks -/
def masks (s : ReferenceVerifier.NL) : Array (Array ℕ) := (Array.range 4).map fun l =>
  (s.nd l).foldl (fun a c => a.push (c.foldl (fun x i => if 0 < i then x ^^^ a.getD (i - 1) 0 else x) 0)) ((Array.range 10496).map (2 ^ ·))

/-- P = the program, sh and ex = shape and expanded circuit, b = the compiler's advice -/
def lane (P : KeccakPrograms.Prog) (sh : List ℕ) (ex b : ByteArray) : AdF × AdL τ ρ :=
  let f := file P b; let M := masks (nlOf sh ex); let v := views P f.maps
  (⟨sh, ex, f.hh, f.nb, f.hd, f.kv, fun l n => (M.getD l #[]).getD n 0, id, id, 0, 0⟩,
   ⟨fun _ => let F := Finder.of P.tb.R; run F.find f.script, v.1, v.2, addr, #[], fun _ => (), fun _ _ => 0, 0, fun _ => default⟩)

def advice (I : Im) (dir : System.FilePath) : IO (LeafAd τ ρ) := do
  let v ← readAdv dir "V.leaf"; let s ← readAdv dir "S.leaf"
  let a := lane I.V.P (shpLane I.m 0) (sec I.m 7) v; let b := lane I.S.P (shpLane I.m 1) (sec I.m 18) s
  pure ⟨fun j => (if j = 0 then a else b).1, fun j => (if j = 0 then a else b).2⟩
end Advice.Leaf
