import Refine.Pingo.Statement.Rules
import Refine.Pingo.Proof.Steps.Read
/-! # A block serves once -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family} {β : Type}

/-- Each value of p meets Q. -/
def Yields (p : P β) (Q : β → Prop) : Prop := ∀ s r, (p s).run = some (.ok r) → Q r.1
theorem Yields.bind {δ} {p : P β} {f : β → P δ} {Q} (h : ∀ a, Yields (f a) Q) : Yields (p >>= f) Q := fun s r e => by
  rw [run_bind] at e
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
  rcases y with _ | y
  · cases e
  · exact h _ _ _ e
theorem Yields.pure {a : β} {Q : β → Prop} (h : Q a) : Yields (pure a) Q := fun _ _ e => by cases e; exact h
theorem Yields.throw {e} {Q : β → Prop} : Yields (throw e) Q := fun _ _ e => by cases e
theorem Yields.then {δ} {p : P β} {f : β → P δ} {R Q} (hp : Yields p R) (h : ∀ a, R a → Yields (f a) Q) : Yields (p >>= f) Q := fun s r e => by
  rw [run_bind] at e
  obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases y with _ | y
  · cases e
  · exact h _ (hp _ _ e1) _ _ e

theorem answer_used (K : Signer Γ) (O x tr m b y) : Yields (K.answer O x tr m b y) fun r => r.2 = .used ∧ y.rank < 5 := by
  unfold Signer.answer
  cases y <;> first
    | exact fun s r e => by cases e
    | (repeat' first | exact .pure ⟨rfl, by simp [Block.rank]⟩ | refine .bind fun _ => ?_ | split)
theorem steps_rank (K : Signer Γ) (O u v) : ∀ i : ℕ, ∀ f ∈ (K.steps O u v)[i]?, ∀ x tr m b y,
    Yields (f x tr m b y) fun r => y.rank ≤ i ∧ i < r.2.rank := by
  rintro (_ | _ | _ | _ | _ | i) f ⟨⟩ <;> intro x tr m b y
  · cases y <;> first | exact .throw | (unfold Signer.commit; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · unfold Signer.reveal
    cases y <;> repeat' first | exact .throw | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_
  · cases y <;> first | exact .throw | (unfold Signer.score; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · cases y <;> first | exact .throw | (unfold Signer.prove; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · exact fun s r e => by obtain ⟨h1, h2⟩ := answer_used K O x tr m b y s r e; rw [h1]; exact ⟨by omega, by simp [Block.rank]⟩

theorem once : Once := by
  intro Γ K O u v x tr m request r s b
  have key (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) (Q : Block → Prop)
      (h : Yields (f x tr m b x.blocks[b]!) fun r => Q r.2) (e : blocking f request (.ready x tr m) = some (r, s)) :
      s = .ready x tr m ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
      ∃ y, s = .ready { x with blocks := x.blocks.set b y } tr m ∧ if r.isOk then Q y else y = .used := by
    simp only [blocking] at e
    split_ifs at e with c1 c2
    · cases e; exact .inl ⟨rfl, .inl c1, by simp [Except.isOk, Except.toBool]⟩
    · cases e; exact .inl ⟨rfl, .inr c2, by simp [Except.isOk, Except.toBool]⟩
    · obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | y <;> cases e2
      · exact .inr ⟨_, rfl, by simp [Except.isOk, Except.toBool]⟩
      · exact .inr ⟨_, rfl, by simpa [Except.isOk, Except.toBool] using h _ _ e1⟩
  refine ⟨fun i f hf => key f (fun y => _ ≤ i ∧ i < y.rank) (steps_rank K O u v i f hf _ _ _ _ _), fun e ok => ?_⟩
  rcases key _ (· = .used) (fun s r e => (answer_used K O x tr m b _ s r e).1) e with ⟨-, -, h⟩ | ⟨y, h1, h2⟩
  · exact absurd ok h
  · rw [if_pos ok] at h2; rw [h1, h2]

end Refine.Pingo
