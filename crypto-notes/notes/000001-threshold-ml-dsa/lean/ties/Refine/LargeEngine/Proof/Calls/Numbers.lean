import Refine.LargeEngine.Proof.Calls.Laws
import Refine.LargeEngine.Proof.Numbers
/-! The claims on numbers and terms as steps. -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof
variable [W : Fact Words64]
@[step] theorem Ring.bits_spec (ρ : Ring) : base.Ring.bits ρ ⦃ r => r.val = bitsOf ρ ⦄ := ((numbers_holds W.out).1 ρ).1
@[step] theorem Ring.planes_spec (ρ : Ring) : base.Ring.planes ρ ⦃ r => r.val = coords ρ ⦄ := ((numbers_holds W.out).1 ρ).2.1
@[step] theorem Ring.lanes_spec (ρ : Ring) : base.Ring.lanes ρ ⦃ r => r.val = lanes ρ ⦄ := ((numbers_holds W.out).1 ρ).2.2.1
@[step] theorem Ring.degree_spec (ρ : Ring) : base.Ring.degree ρ ⦃ r => r.val = degreeOf ρ ⦄ := ((numbers_holds W.out).1 ρ).2.2.2.1
@[step] theorem Ring.wider_spec (ρ : Ring) :
    base.Ring.wider ρ ⦃ r => r = match ρ with | .Small => some .Wide | .Wide => some .Huge | _ => none ⦄ := by
  rw [((numbers_holds W.out).1 ρ).2.2.2.2]; cases ρ <;> simp
theorem RINGS_val : base.RINGS.val = [.Bit, .Small, .Wide, .Q] := (numbers_holds W.out).2.1
@[step] theorem Ring.bytes_spec (planes count bits : Usize) (h : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 40) (hb : bits.val < 2 ^ 7) :
    base.Ring.bytes planes count bits ⦃ r => r.val = planes.val * ((count.val * bits.val + 7) / 8) ⦄ :=
  (numbers_holds W.out).2.2.1 planes count bits h hc hb
@[step] theorem mask_spec (bits : Usize) (h : 1 ≤ bits.val) (h' : bits.val ≤ 64) : base.mask bits ⦃ r => r.val = 2 ^ bits.val - 1 ⦄ :=
  (numbers_holds W.out).2.2.2.1 bits h h'
@[step] theorem odd_inverse_spec (a : U64) : base.odd_inverse a ⦃ r => Odd a.val → a.val * r.val % 2 ^ 64 = 1 ⦄ :=
  (numbers_holds W.out).2.2.2.2.1 a
omit W in
@[step] theorem rule.off_spec (a b : U64) : rule.off a b ⦃ r => r = false ⦄ := by simp [rule.off]

@[step] theorem Terms.new_spec (n f slots : Usize) : Terms.new n f slots ⦃ r => IsList r n.val f.val slots.val ⦄ :=
  ((onTerms_holds W.out).1 n f slots).1
@[step] theorem Terms.most_spec (n f : Usize) (h : n.val < 2 ^ 63) (h' : f.val < 2 ^ 63) :
    Terms.most n f ⦃ r => IsList r n.val f.val (min ((n.val + 1 - 2 * f.val) / 2) (256 - n.val)) ⦄ := ((onTerms_holds W.out).1 n f n).2 h h'
@[step] theorem Terms.whole_spec (t : Terms) : Terms.whole t ⦃ r => (r = true ↔ Whole t) ⦄ := ((onTerms_holds W.out).2 t).1
@[step] theorem Terms.valid_spec (t : Terms) (h : t.base.val < 2 ^ 63) : Terms.valid t ⦃ r => (r = true ↔ Valid t) ⦄ :=
  ((onTerms_holds W.out).2 t).2.1 h
@[step] theorem Terms.encode_spec (t : Terms) : Terms.encode t ⦃ r => bytes r.val = termBytes t ⦄ := ((onTerms_holds W.out).2 t).2.2.1
@[step] theorem Terms.degree_spec (t : Terms) (h : Valid t) : Terms.degree t ⦃ r => r.val = deg t ⦄ := (((onTerms_holds W.out).2 t).2.2.2.1 h).1
@[step] theorem Terms.values_spec (t : Terms) (ρ : Ring) (h : Valid t) : Terms.values t ρ ⦃ r => r.val = t.slots.val * lanes ρ ⦄ :=
  (((onTerms_holds W.out).2 t).2.2.2.1 h).2 ρ
@[step] theorem Terms.number_spec (t : Terms) (a : Usize) : Terms.number t a ⦃ r => r.val = numberAt t a.val ⦄ :=
  (((onTerms_holds W.out).2 t).2.2.2.2.1 a a).1
@[step] theorem Terms.ends_spec (t : Terms) (a b : Usize) : Terms.ends t a b ⦃ r => bytes r.val = ends t a.val b.val ⦄ :=
  (((onTerms_holds W.out).2 t).2.2.2.2.1 a b).2
@[step] theorem Terms.eq_spec (t t' : Terms) : points.Terms.Insts.CoreCmpPartialEqTerms.eq t t' ⦃ r => (r = true ↔ t = t') ⦄ :=
  ((onTerms_holds W.out).2 t).2.2.2.2.2.1 t'
@[step] theorem Terms.ne_spec (t t' : Terms) :
    core.cmp.PartialEq.ne.trait_default points.Terms.Insts.CoreCmpPartialEqTerms t t' ⦃ r => (r = true ↔ t ≠ t') ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Terms.eq_spec t t')
  rw [ne_of_eq points.Terms.Insts.CoreCmpPartialEqTerms e]; simp [← h]
@[step] theorem Terms.among_spec (t : Terms) (m : Slice Usize) (slots : Usize) : Terms.among t m slots ⦃ r => r.base = t.base ∧
    r.n.val = m.val.length ∧ r.slots = slots ∧ if Whole t ∧ Valid t ∧ Rising t.n.val (nats m.val) then r.f = t.f ∧
      ∀ j < 256, numberAt r j = if m.val.length = t.n.val ∧ slots = t.slots then j else (nats m.val).getD j 0 else r.f.val = 0 ⦄ :=
  ((onTerms_holds W.out).2 t).2.2.2.2.2.2 m slots

end Refine.LargeEngine.Calls
