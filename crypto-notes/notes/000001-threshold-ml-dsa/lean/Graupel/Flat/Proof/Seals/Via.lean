import Graupel.Flat.Proof.Plan.Order
import Graupel.Proof.SignTableVia
/-! # Flat Graupel: the code of the games under a change of oracles -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
open Graupel.Proof.Sign.Table (via_digest via_verify)
variable {E : Evaluator} (F : Primitives E) (T : ℕ) (C : Finset Party) {Q Q' Y : Type} {R : Q → Type} {R' : Q' → Type}
  (r : (x : Q) → Prog Q' R' (R x))

theorem via_keyGen (up : (z : Fixed) → Prog Q R z.Ans) (name) :
    (keyGen up name).via r = keyGen (fun z => (up z).via r) name := by
  simp only [keyGen, expand, via_bind, via_map, via_pure, via_sample]
theorem via_dealing (up : (z : Top) → Prog Q R z.Ans) : (dealing F T up).via r = dealing F T fun z => (up z).via r := by
  simp only [dealing, via_bind, via_pure, via_sample, via_keyGen]
theorem via_forges (pk : PK) (hash : Bytes → Prog Q R Out) (l o) :
    (Signer.forges pk hash l o).via r = Signer.forges pk (fun y => (hash y).via r) l o := by
  rcases o with _ | f
  · rfl
  · simp only [Signer.forges, Option.elim, via_bind, via_pure, Proof.Sign.Table.via_digest, Proof.Sign.Table.via_verify]
theorem via_ending (d : Dealt) (up : (z : Top) → Prog Q R z.Ans) (o l) :
    (ending F C d up o l).via r = ending F C d (fun z => (up z).via r) o l := by
  simp only [ending, via_map, via_forges]
theorem via_matrices (up : (z : Inner) → Prog Q R z.Ans) (τ id c k v) :
    (matrices up τ id c k v).via r = matrices (fun z => (up z).via r) τ id c k v := by
  simp only [matrices, via_bind, via_pure, via_each]
theorem via_pick (H : Bytes → Prog Q R Out) (A μ w) : (pick H A μ w).via r = pick (fun y => (H y).via r) A μ w := by
  simp only [pick, firstPick, via_bind, via_map, via_pure, via_each]; rfl
/-- The code on other oracles. -/
def Sums.Code.via (c : Sums.Code R Y) : Sums.Code R' Y where
  up z := (c.up z).via r
  piece x := (c.piece x).via r
  shown x a := (c.shown x a).via r
  keyed h x m W := (c.keyed h x m W).via r
  told h x k o := (c.told h x k o).via r
  skip h k := (c.skip h k).via r
  closed h m a := (c.closed h m a).via r
theorem via_code (c : Sums.Code R Y) (K table) (x : Sums.Call) (t : Sums.Tries Y) :
    (c.serve E K T C table x t).via r = (c.via r).serve E K T C table x t := by
  rcases x with z | x | x | ⟨τ, x, msg, W⟩ | ⟨τ, x, k⟩ | ⟨τ, m, a⟩ <;> simp only [Sums.Code.serve]
  · exact via_map ..
  · split_ifs
    · simp only [via_bind, via_map, via_each]; rfl
    · rfl
  · split
    · split_ifs
      exacts [via_map .., rfl]
    · rfl
  · split
    · simp only [via_bind, via_map, Proof.Sign.Table.via_digest]; rfl
    · rfl
  · split
    · split_ifs
      · rw [via_bind, via_pick]
        refine congrArg _ (funext fun o => ?_)
        cases o
        exacts [rfl, via_map ..]
      · rfl
    · rfl
  · split
    · exact via_map ..
    · split_ifs
      all_goals first
        | rfl
        | rw [via_bind, via_pick]
          refine congrArg _ (funext fun o => ?_)
          cases o
          exacts [rfl, (via_bind ..).trans (congrArg _ (funext fun _ => via_map ..))]
    · rfl
theorem via_added (d : Dealt) (draw : (c : PrfCall) → Prog Q R c.Ans) (x b m c v u) :
    (added E C d draw x b m c v u).via r = added E C d (fun c => (draw c).via r) x b m c v u := by
  simp only [added, via_map, via_each]
theorem via_summing (d : Dealt) (up : (z : Top) → Prog Q R z.Ans) (total) : (summing E C d up total).via r =
    summing E C d (fun z => (up z).via r) fun x b m c v u => (total x b m c v u).via r := by
  simp only [Sums.Code.via, summing, via_bind, via_map, via_pure, via_sample, via_ite, via_matrices]
end Graupel.Flat
