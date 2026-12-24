import Refine.MoulinMajorityFull.Proof.CircuitAt
import Rust.MoulinMajorityFull.Types.Key
import Refine.MoulinMajorityFull.Proof.Game.Run.CodeProgram
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Circ

def keyB (e : ℕ → Fp) (i : ℕ) : Fp := bit (e i)
def tiedP (e s : ℕ → Fp) : Program Fp (ℕ → Fp) :=
  maskedOpen true 4352 [] fun i => if i < 2816 then s i else ∑ j ∈ range 20, (2 : Fp) ^ j • keyB e (20 * (i - 2816) + j)
def rootsP (a sq y : ℕ → Fp) : Program Fp (ℕ → Fp) := need (∀ i < 5632, y i ≠ 0) >>= fun _ => pure (tritsOf a sq y)
def cubesP (a sq : ℕ → Fp) : Program Fp (ℕ → Fp) := reveal 5632 [(a, sq)] 0 >>= rootsP a sq
def sixthP (r : Row) (e t : ℕ → Fp) : Program Fp ((ℕ → Fp) × (ℕ → Fp) × Fp) :=
  let s (i : ℕ) : Fp := (3 : Fp) • t (2 * i) + t (2 * i + 1)
  (tiedP e s).par (MoulinMajority.gram r s)
theorem sixthP_eq (r : Row) (e a sq y : ℕ → Fp) :
    sixthP r e (tritsOf a sq y) = (tiedP e (MoulinMajority.keyOf a sq y)).par (MoulinMajority.gram r (MoulinMajority.keyOf a sq y)) := rfl
def gateRest (e : ℕ → Fp) (c : ℕ) (p : ℕ → Fp) : Program Fp ((ℕ → Fp) × Fp) := do
  let lt ← Num.lessC ⟨22, after (30720 + 44 * c) (keyB e), p⟩ P
  pure (p, (← goodC 1 fun _ => lt) 0)
def gateP (e : ℕ → Fp) (c : ℕ) : Program Fp ((ℕ → Fp) × Fp) := MoulinMajority.paired 22 (after (30720 + 44 * c) (keyB e)) >>= gateRest e c
def gatesP (e : ℕ → Fp) : Program Fp (ℕ → (ℕ → Fp) × Fp) := all 6 (gateP e)
def makingRest (r : Row) (kept e : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) : Program Fp (Outputs Fp) := do
  let b (i : ℕ) := keyB e i
  let (tied, (gm, x1), gates) := z
  let found := (List.range 6).filter fun c => (gates c).2 = 1
  needC (2 ≤ found.length)
  let bits ← keyTestC r (fun i => let c := found.getD i 0; ⟨22, after (30720 + 44 * c) b, (gates c).1⟩)
    fun i => if i = 0 then ((r.sc1 : Fp) ^ 2)⁻¹ • gm 0 else x1
  pure ⟨fun _ => none, fun
    | .key => fun i => if i < 2816 then tied i else gm (i - 2816) | .quotient => after 2816 tied | .testBits => bits
    | .tieMask => below 21 kept | .seedCoin => below 12 (after 21 kept) | _ => 0⟩

def bothRest (r : Row) (kept e : ℕ → Fp) (z : ((ℕ → Fp) × (ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) : Program Fp (Outputs Fp) :=
  makingRest r kept e (z.1.1, z.1.2, z.2)

def gmOf (half : ℕ → Fp) : ℕ → Fp := below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)
def candNum (e : ℕ → Fp) (c : ℕ) (p : ℕ → Fp) : MoulinMajority.Num Fp := ⟨22, after (30720 + 44 * c) (keyB e), p⟩

attribute [local irreducible] mulShared reveal maskedOpen need MoulinMajority.gram in
theorem makingC_eq (r : Row) (kept e : ℕ → Fp) :
    makingC r kept e = ((mulShared 5632 (after 33 kept) (after 33 kept) >>= cubesP (after 33 kept)) >>= sixthP r e).par (gatesP e) >>=
      bothRest r kept e := by
  unfold makingC; simp only [← trits_eq]; rfl

open moulin_majority_full in
structure FourthAt (m : Prog) (x : key.Fourth) (e : ℕ → Fp) (pv : ℕ → Ys → ℕ → Fp) : Prop where
  cands : x.candidates.val.length = 6
  pairs : x.paired.val.length = 6
  each : ∀ i < 6, Holds m x.candidates.val[i]! 44 (fun _ => after (30720 + 44 * i) (keyB e)) ∧
    (∃ B, wv x.candidates.val[i]! = Wv.run B 44) ∧ m.Has (wv x.paired.val[i]!) 22 (pv i) ∧ (wv x.paired.val[i]!).listed = 0
open moulin_majority_full in
structure SourcesAt (m : Prog) (x : key.Fourth) (A e : ℕ → Fp) (sq : Ys → ℕ → Fp) : Prop where
  runs : (∃ B, wv x.sources = Wv.run B 5632) ∧ (∃ B, wv x.squares = Wv.run B 5632) ∧ ∃ B, wv x.qm_bits = Wv.run B 30720
  sources : m.Has (wv x.sources) 5632 fun _ => A
  squares : m.Has (wv x.squares) 5632 sq
  qm : m.Has (wv x.qm_bits) 30720 fun _ => keyB e

end Refine.MoulinMajorityFull.Key
