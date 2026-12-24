import Refine.Flat.Proof.Same.Abs
import Rust.FlatVerify.Funs.Boolean
/-! # The links that the transcript absorbs, and the nonces of the zerocheck -/
noncomputable section
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify
variable [X : Ext] {c : Ctx} {a k n : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The grinding values of the first point and of the skip, as numbers and in the code. -/
abbrev gz : ℕ := 19
@[inherit_doc gz]
abbrev gk : ℕ := 21
omit X in
theorem GZ_val : pins.level1.GRIND_ZEROCHECK.val = gz := by simp [global_simps]
omit X in
theorem GK_val : pins.level1.GRIND_SKIP.val = gk := by simp [global_simps]
theorem grind_z (h : Rep c a k tr s m) : tr.grind_subfield pins.level1.GRIND_ZEROCHECK ⦃ r tr' =>
    Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub gz s) ⦄ :=
  GZ_val ▸ grind_subfield_spec h _ (by rw [GZ_val]; decide)
theorem grind_k (h : Rep c a k tr s m) : tr.grind_subfield pins.level1.GRIND_SKIP ⦃ r tr' =>
    Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub gk s) ⦄ :=
  GK_val ▸ grind_subfield_spec h _ (by rw [GK_val]; decide)
/-- The words that link 0 and link 1 add, the room that they take, and the words left to draw after them. At category 1
the code absorbs no link, so there are no words, no room is taken and the count stays. -/
def linksWords (_ : ℕ) (_ : L × (ℕ → L)) (_ : Option (L × (ℕ → L))) : List (List Word) := []
@[inherit_doc linksWords]
abbrev room (_ : ℕ) : ℕ := 0
@[inherit_doc linksWords]
abbrev afterLinks (k : ℕ) : ℕ := k
omit X in
theorem links_left (k : ℕ) : 100 ≤ afterSub (afterLinks k) := by simp [afterSub, afterLinks]
theorem absorb_links_spec (h : Rep c (a + room n) k tr s m) (_hn : n ≤ 31) (l : link.BitClaim) (mu : Option claims.Sample)
    {x : L × (ℕ → L)} {y : L × (ℕ → L)} (_hl : Pt IsL l.slot.val n x.2 ∧ IsL l.value x.1)
    (_hm : ∀ u ∈ mu, Pt IsL u.slot.val n y.2 ∧ IsL u.value y.1) : boolean.absorb_links tr l mu ⦃ tr' =>
      Returns (Rep c a (afterLinks k)) m (fun _ _ => True) () tr'
        ((linksWords n x (if mu.isSome then some y else none)).forM (tape c).absorb s) ⦄ :=
  (WP.spec_ok _).2 (Returns.pure trivial h)

end Refine.Flat.Code
