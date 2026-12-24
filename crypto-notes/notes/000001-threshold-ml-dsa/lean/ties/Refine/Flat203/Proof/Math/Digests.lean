import Refine.Flat203.Proof.Math.Listed
import Refine.Flat203.Proof.Opening
/-! # The digests of tree 0 under a fixed hash -/
noncomputable section
namespace Refine.Flat203.Reg
open Classical Common Aggregate.Iop Aggregate.Iop.Compile Refine.Flat Refine.Registration
open Aggregate.Flat3 (Frame Srt Val cv)
open Aggregate.Registered (register keyed Coins In frame)
open Aggregate.Iop.Fields (K)

theorem via_bind {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (k : α → Prog Q R β) :
    ∀ p : Prog Q R α, (p.bind k).via h = (p.via h).bind fun a => (k a).via h
  | .ret _ => rfl
  | .draw p n => congrArg (Prog.draw p) (funext fun b => via_bind h k (n b))
  | .ask x n => by
    show (h x).bind _ = ((h x).bind _).bind _
    rw [show ∀ (a : Prog Q' R' (R x)) (f : R x → Prog Q' R' α) (g : α → Prog Q' R' β),
      (a.bind f).bind g = a.bind fun y => (f y).bind g from fun a f g => bind_assoc a f g]
    exact congrArg (h x).bind (funext fun r => via_bind h k (n r))

section
variable [F : Frame] (g : Cell Srt → Val) (rows : ℕ → List Word)
/-- The digest at height h and index i. -/
def digestAt : ℕ → ℕ → Aggregate.Flat3.Dig
  | 0, i => (leafOf g 0 (i, rows i)).2
  | h + 1, i => (nodeOf g 0 (h + 1) (i, digestAt h (2 * i), digestAt h (2 * i + 1))).2

theorem via_register {C Z : Type} {W : Z → Type} (τ : Cell Srt → C) (G : C → Val) : ∀ h i,
    ((register rows h i).via fun c => call (R := fun _ => Val) (τ c)).via (fun c => (pure (G c) : Prog Z W Val)) =
      .ret (digestAt (G ∘ τ) rows h i)
  | 0, _ => rfl
  | h + 1, i => by
    rw [register, via_bind, via_bind, via_register τ G h, Prog.bind, via_bind, via_bind, via_register τ G h]
    rfl
end

variable {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)]
theorem registers_of (G : In c → Val) (T keys) : Registers c G T keys ((listOf keys).header
    (List.ofFn (cv (G (none, .keys (listOf keys).hashes))) ++ List.ofFn (digestAt (F := frame c)
      (G ∘ Aggregate.Outer.twoKeys 0 (cv (G (none, .keys (listOf keys).hashes))))
      (((listOf keys).listed (pairsOf T)).leaf (listOf keys).n) 23 0))) := by
  refine ⟨_, ?_, rfl⟩
  rw [Accepts, Law.map_eq, via_bind, keyed]
  erw [via_register (F := frame c)]
  exact rfl

theorem chunk_flatMap {α : Type} (f : ℕ → List α) {w : ℕ} (hf : ∀ t, (f t).length = w) :
    ∀ n j, j < n → (((List.range n).flatMap f).drop (w * j)).take w = f j := by
  have len : ∀ n, ((List.range n).flatMap f).length = w * n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.mul_succ]
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [List.range_succ, List.flatMap_append]
    by_cases e : j = n
    · subst e
      rw [List.drop_append_of_le_length (len j).ge, List.drop_of_length_le (len j).le]
      simp [← hf j]
    · have : w * j + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [List.drop_append_of_le_length (by rw [len]; omega), List.take_append_of_le_length (by rw [List.length_drop, len]; omega),
        ih j (by omega)]

end Refine.Flat203.Reg
