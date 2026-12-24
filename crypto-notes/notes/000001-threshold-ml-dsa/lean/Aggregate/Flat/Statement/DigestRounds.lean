import Aggregate.Flat.Statement.DigestRing
open Aggregate.Iop.WordReading

/-!
# Flat Moraine with a digest, at 142 bits a round: the rounds before the opening

The fields have `q^6` and `p^4` elements, and the link takes ten bases.
-/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)
open Aggregate.Reader (e2 e4)

/-- The field of `p^4` elements. -/
abbrev G : Type := AdjoinRoot (X ^ 4 - C 3 : (ZMod p)[X])
/-- The two fields. Over `p`, each word is one coordinate. -/
def six : Ext F := ⟨6, 3, 6, AdjoinRoot.root _, coord, readF, drawF, (8396808 / 2 ^ 46) ^ 6⟩
@[inherit_doc six]
def four : Ext G :=
  let read (w : Fin 4 → Word) : G := ∑ t : Fin 4, ((w t).val : G) * AdjoinRoot.root _ ^ t.val
  ⟨4, 4, 4, AdjoinRoot.root _,
    fun f t => ((AdjoinRoot.modByMonicHom (monic_X_pow_sub_C 3 (by norm_num)) f).coeff t).val, read, read,
    ((2 ^ 64 / p + 1 : ℕ) / 2 ^ 64) ^ 4⟩

namespace Digested
variable (S : Digested)
/-- A leaf is a product of two powers, one for each field. Last rounds split the claim on the leaves into the two tables. -/
def link (o : Sums F G) : Prot (Link E2) :=
  ground 18 ((Fin 10 → E4) × (Fin S.r → E2) × E2) fun d =>
  let H₁ (l : ℕ) : E4 := ∏ t ∈ range 6, point d.1 t ^ S.power six four o l t
  let H₂ (l : ℕ) : E4 := ∏ t ∈ range 4, point d.1 (6 + t) ^ S.power six four o l (6 + t)
  grind 16 <| (layersDown S.r (layers (S.wide + 4)) 0
    (join S.r (fun y => ∏ t : Fin 10, d.1 t ^ o.V y t) (point d.2.1), d.2.2, point d.2.1)).bind fun c =>
  (bottomWith S.r S.wide (fun h q k => draw ((Fin 2 → E2) × E2) fun y =>
    (overCoords (eqRound 2) (List.range (S.wide + 6)) (lam y.2 (join 2 (point h) (point y.1)), cat 2 (point y.1) q)).bind
      fun s => check (lam y.2 (join (S.wide + 6) H₁ s.2 * join (S.wide + 6) H₂ s.2) = s.1) k) c).map fun b =>
  ⟨cat (S.r - 4) (drop 4 b.1) b.2.1, fun bit i => eqv 10 (cat 4 b.1 (drop S.high b.2.1)) i * eqv 6 b.2.2.1 bit, b.2.2.2⟩
@[inherit_doc link]
def linkSteps : List Step :=
  tested (.draw ((Decode.pi 10 (WordReading.map quad e4)).pair ((reads e2 S.r).pair (Decode.elem e2))) ::
    layerSteps S.r (layers (S.wide + 4)) 0 ++ bottomStepsWith S.r S.wide (.draw ((reads e2 2).pair (Decode.elem e2)) ::
      (List.range (S.wide + 6)).flatMap fun _ => [.msg (reads e2 2), .draw (Decode.elem e2)]))

/-- All rounds before the opening, their steps, and the grinding value of each run of draws. -/
def front : Prot (E2 × (ℕ → E2)) :=
  (S.ringTwo six four 8 8 (some 6)).bind fun o => (S.link o).bind fun l => (S.boolean l).bind S.switch
@[inherit_doc front]
def steps : List Step :=
  tested [.draw (Decode.pi S.n (Decode.pi 6 Decode.word)), .draw ((Decode.pi 8 (Decode.pi 6 Decode.word)).pair quad)] ++
    S.roundSteps six four (some 6) ++ S.linkSteps ++ S.booleanSteps ++ tested [.msg (list e2 64), .draw (reads e2 6)]
@[inherit_doc front]
def grinds : List ℕ :=
  [8, 8] ++ List.replicate (S.n + 8) 6 ++ [0, 0, 0, 0] ++ 18 :: List.replicate (WordReading.rounds S.linkSteps - 1) 16 ++
    [18, 19, 21] ++ List.replicate (WordReading.rounds S.booleanSteps - 3) 16 ++ [powG 6]
end Digested

/-- False sums leave a false claim on the last words. -/
def DigestLinkSound : Prop := ∀ (S : Digested) (o : Sums F G) (z : ℕ → ℕ → W), S.Ok → (∀ y t, o.V y t < 2 ^ 64) →
  ¬ S.Summed six four o z → Doomed κ (fun l => OnBlock S.n l z) (S.link o)
/-- **Round-by-round soundness for one table of slots,** of the rounds before the opening. -/
def DigestFrontSound : Prop := ∀ (S : Digested) (T : ℕ → K), S.Ok → ¬ S.Holds T →
  Doomed κ (fun o => ∑ y ∈ range (2 ^ (S.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) S.front

end Aggregate.Flat
