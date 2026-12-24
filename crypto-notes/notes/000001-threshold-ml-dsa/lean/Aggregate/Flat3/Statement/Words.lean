import Aggregate.Flat.Proof.Link
import Aggregate.Flat3.Statement.Systems
open Aggregate.Reader

/-! # Elements of `E4` in messages and draws -/

noncomputable section
namespace Aggregate.Flat3
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof
open Aggregate.Iop.Fields (E4)

/-- `n` elements in turn, two and three elements, and a list of `n` elements that comes limb by limb. -/
abbrev els (n : ℕ) : Decode (Fin n → E4) := Decode.pi n el
@[inherit_doc els]
abbrev two4 : Decode (E4 × E4) := el.pair el
@[inherit_doc els]
abbrev three4 : Decode (E4 × E4 × E4) := el.pair two4
@[inherit_doc els]
def list4 (n : ℕ) : Decode (Fin n → E4) := ⟨4 * n, fun v i => e4 fun l => v (finProdFinEquiv (l, i))⟩

theorem el_uniform : el.Uniform := Flat.Link.quad_uniform
theorem els_uniform (n : ℕ) : (els n).Uniform := pi_uniform n el_uniform
theorem el_onto : Function.Surjective el.run := Keeps.surjective el_uniform
theorem els_onto (n : ℕ) : Function.Surjective (els n).run := Keeps.surjective (els_uniform n)
theorem two4_onto : Function.Surjective two4.run := pair_onto el_onto el_onto
theorem three4_onto : Function.Surjective three4.run := pair_onto el_onto two4_onto
theorem list4_onto (n : ℕ) : Function.Surjective (list4 n).run := fun a =>
  ⟨fun k => e4.symm (a (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1, by
    funext i
    simp only [list4, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩

end Aggregate.Flat3
