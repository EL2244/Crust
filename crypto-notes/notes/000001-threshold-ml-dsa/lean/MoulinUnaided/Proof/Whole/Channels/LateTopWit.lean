import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Whole.Digest.Chain
import MoulinUnaided.Whole.Pads
open Common MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late
open Classical Function MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
variable {G : MoulinUnaided.Box.Setup}

instance : Countable (Polynomial ℤ) :=
  (show Injective fun p : Polynomial ℤ => (⟨p.support, p.coeff, fun _ => Polynomial.mem_support_iff⟩ : ℕ →₀ ℤ) from
    fun _ _ h => Polynomial.ext fun n => DFunLike.congr_fun h n).countable
instance : Countable O := Quotient.countable
deriving instance Countable for Body, Common, Echo, Listing, Item, Echoed, Written, Hashed
instance : Countable (MoulinUnaided.Whole.Pairwise.Heard (eng G) (hashed Long (Vec 5 Fq) Long)) :=
  (show Injective fun e : MoulinUnaided.Whole.Pairwise.Heard (eng G) (hashed Long (Vec 5 Fq) Long) => (e.name, e.i, e.j, e.d, e.x) from
    fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl).countable
abbrev Bare (G : MoulinUnaided.Box.Setup) := ℕ × MoulinUnaided.Box.Party G × MoulinUnaided.Box.Party G × Piece × Bytes × Bytes
theorem inputs (j : MoulinUnaided.Box.Party G) : Countable (Input (eng G) (hashed Long (Vec 5 Fq) Long)) :=
  (show Injective fun x : Input (eng G) (hashed Long (Vec 5 Fq) Long) => (match x with
      | .pair a b l c => .inl (0, a, b, l, c) | .outside y => .inl (1, j, j, 0, y, []) | .echo e => .inr e
      | .encryption r a b => .inl (2, a, b, r, [], []) | .pad r => .inl (3, j, j, r, [], []) | .share r => .inl (4, j, j, r, [], [])
      | .request n d => .inl (5 + n, j, j, d, [], []) : Bare G ⊕ _) from fun x y h => by
    cases x <;> cases y <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      first | omega | (simp_all [Fin.ext_iff, Prod.ext_iff]; done) | (obtain ⟨h, -⟩ := h; omega)).countable
theorem zeros : Injective fun n : ℕ => (List.replicate n 0 : Bytes) := fun _ _ h => by simpa using congrArg List.length h
theorem coded (T : Type) [Countable T] : ∃ f : T → Bytes, Injective f :=
  let ⟨g, h⟩ := exists_injective_nat T; ⟨_, zeros.comp h⟩
end Moulin.Proof.Late
