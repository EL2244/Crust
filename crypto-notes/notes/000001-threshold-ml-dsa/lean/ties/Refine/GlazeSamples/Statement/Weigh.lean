import Rust.GlazeSamplesRelation.Funs
import Refine.GlazeSamples.Statement.Check4
import Refine.GlazeSamples.Statement.Score
import Refine.GlazeSamples.Statement.Tags
/-! # The calls on weights and the check (section 7 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples.Score
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Mldsa (Gives)
open Glaze (F Runs Words64 draws)
open Glaze.Argument (sample)
open MoulinUnaided.Wire (Holding)
open relation.weigh (Maps Weights)

/-- The list holds n elements, and entry i is f i. -/
def AreE (l : List field.K) (n : ℕ) (f : ℕ → Kq) : Prop := Tags.Holds IsE l n f
/-- kappa c, and both parts of the rotation on a. -/
def images (s : Input) (O : List ℤ × List ℤ) (k : ℕ → Kq) (i : ℕ) : Kq :=
  if i < 256 then kc s k i else if i < 513 then turned k O.1 (i - 256) else turned k O.2 (i - 513)
/-- On these weights, prove and solve compute the text for the statement s. -/
def Weighs (W : Weights) (s : Input) (G z : List ℤ) (chi : List Kq) : Prop := ∀ st p O, input st = s → InputOk st → PartsAre p O → let n := count s.row.slack
  (∀ (w tags : Slice field.K) (m : Maps) (masks : Std.Array (Std.Array field.K 3#usize) 2#usize) (v : ℕ → F) M M' mu, AreE w.val n (inK <| v ·) →
    AreE m.val 770 (images s O (inK <| v ·)) → AreE tags.val n M → AreE masks.val[0]!.val 3 M' → AreE masks.val[1]!.val 3 mu →
    W.prove st p w m tags masks ⦃ r => AreE r.val.val 4 ((proven s O G z chi M v M' mu)[·]!) ⦄) ∧
  ∀ (keys sent : Slice field.K) d (masks : Std.Array field.K 3#usize) K D K' U, AreE keys.val n K → IsE d D → AreE masks.val 3 K' → AreE sent.val 3 U →
    W.solve st p keys d masks sent ⦃ r => IsE r (solved s O G z chi K D K' U) ⦄

/-- **The product in K, images, weights, masks and both ends of the check.** -/
class Weigh [Ext] : Prop where
  mul : ∀ {a b x y}, IsE a x → IsE b y → field.K.Insts.CoreOpsArithMulKK.mul a b ⦃ r => IsE r (x * y) ⦄
  maps : ∀ st p O (k : Slice field.K) n (v : ℕ → F), (input st).Formed → PartsAre p O → 385 ≤ n → AreE k.val n (inK <| v ·) →
    Maps.new st p k 1#usize ⦃ r => AreE r.val 770 (images (input st) O (inK <| v ·)) ⦄
  draw : ∀ {f i} s (n : Usize), Gives s f i → 472 ≤ n.val → n.val ≤ 557 → Runs (relation.weigh.draw s n) (draws (sample f) (5 * (n.val - 385)) i) fun r y =>
    List.Forall₂ IsE r.1.val (Kq.group y.1 (n.val - 385)) ∧ Gives r.2 f y.2
  new : ∀ st (x : alloc.vec.Vec field.K) (g : Slice I16) (z : Slice I64) chi, InputOk st → (input st).Formed → List.Forall₂ IsE x.val chi →
    chi.length = count st.numbers.slack.val - 385 → g.length = 59 * 391 → (∀ a ∈ g.val, |a.val| ≤ 190) → z.length = 59 →
    Weights.new st x g z ⦃ W => Weighs W (input st) (ints g.val) (ints z.val) chi ⦄
  values : ∀ (x : Slice U64) v, Holding x.val v → 15 ≤ v.length → relation.weigh.mask_values x ⦃ r => AreE r.val.val 3 ((Kq.group v 3)[·]!) ⦄
  keys : ∀ (x : Slice field.K) n M, AreE x.val n M → 15 ≤ n → relation.weigh.mask_keys x ⦃ r => AreE r.val.val 3 (maskKey M) ⦄
def Weigh.Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Streams.Laws] [Quintic.Laws] [Values], Weigh

end Refine.GlazeSamples.Score
