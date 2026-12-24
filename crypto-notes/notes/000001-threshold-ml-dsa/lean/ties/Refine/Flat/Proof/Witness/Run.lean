import Refine.Flat.Statement.Object
import Aggregate.Flat.Statement.Prover
import Aggregate.Outer.Statement.Named
import Aggregate.Proof.Wp
/-! # A proof that passes with some chance passes under some fixed hash -/
noncomputable section
namespace Refine.Flat.Witness
open Classical Common _root_.Aggregate Aggregate.Hashed

theorem some_of_wp {α : Type} {f : α → ENNReal} : ∀ p : Closed α, wp p f ≠ 0 → ∃ a, f a ≠ 0
  | .ret a, h => ⟨a, h⟩
  | .draw μ k, h => by
    obtain ⟨b, hb⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h)
    exact some_of_wp (k b) (right_ne_zero_of_mul hb)
  | .ask x _, _ => x.elim

variable {Stmt : Type} (S : ProofSystem Stmt)
theorem fixed_of_wp : ∀ (p : Prog S.In (fun _ => S.Out) Prop), NoDraw p → ∀ log,
    wp (p.serve S.oracle log) (fun x => ind x.1) ≠ 0 → ∃ G, (∀ c v, log c = some v → G c = v) ∧ Accepts G p
  | .ret a, _, log, h => ⟨fun c => (log c).getD (Classical.arbitrary _), fun c v e => by simp [e],
      show a from by_contra fun n => h (ind_false n)⟩
  | .draw _ _, n, _, _ => n.elim
  | .ask c k, n, log, h => by
    rw [serve_ask, ProofSystem.oracle, keeps] at h
    cases e : log c with
    | some v =>
      rw [e] at h
      obtain ⟨G, h1, h2⟩ := fixed_of_wp (k v) (n v) log h
      exact ⟨G, h1, by rw [← h1 c v e] at h2; exact h2⟩
    | none =>
      rw [e] at h
      obtain ⟨v, hv⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h)
      obtain ⟨G, h1, h2⟩ := fixed_of_wp (k v) (n v) (Function.update log c (some v)) (right_ne_zero_of_mul hv)
      refine ⟨G, fun c' v' e' => h1 c' v' ?_, by rw [← h1 c v (Function.update_self ..)] at h2; exact h2⟩
      have : c' ≠ c := by rintro rfl; simp [e] at e'
      rw [Function.update_of_ne this, e']

theorem accepts_of_completes {x : Stmt} {n : ℕ} {ε : ℝ} (h : Completes S x n ε) (hε : ε < 1)
    (nd : ∀ π, NoDraw (S.verify x π)) : ∃ G π, Accepts G (S.verify x π) := by
  obtain ⟨P, -, h⟩ := h
  rw [chance_eq] at h
  generalize hq : (_ >>= _ : Closed Prop) = q at h
  have h0 : wp q ind ≠ 0 := fun e => (sub_pos.2 hε).not_ge (by rwa [e, ENNReal.toReal_zero, Nat.cast_one] at h)
  rw [← hq, Aggregate.bind_eq, wp_bind] at h0
  obtain ⟨⟨π, log⟩, hp⟩ := some_of_wp _ h0
  obtain ⟨G, -, hG⟩ := fixed_of_wp S _ (nd π) log fun e => hp ((wp_bind _ _ _).trans e)
  exact ⟨G, π, hG⟩

variable {C C' V α β : Type}
theorem noDraw_map (f : α → β) : ∀ p : Prog C (fun _ => V) α, NoDraw p → NoDraw (f <$> p)
  | .ret _, _ => trivial
  | .draw _ _, n => n
  | .ask _ k, n => fun v => noDraw_map f (k v) (n v)
theorem noDraw_via (h : C → C') : ∀ p : Prog C (fun _ => V) α, NoDraw p →
    NoDraw (p.via fun c => call (R := fun _ => V) (h c))
  | .ret _, _ => trivial
  | .draw _ _, n => n
  | .ask _ k, n => fun v => noDraw_via h (k v) (n v)

open Aggregate.Iop.Compile in
theorem named_rest {T : Sorts} {S I : Type} (X : Outer.Check T S) (names) (key : T.Val → I) {x π G}
    (h : Accepts G ((X.named names key).verify x π)) : ∃ u κ, ∃ G' : Option I × Cell T → T.Val,
      Leaves id (((X.rest x π u).via fun c => call (R := fun _ => T.Val) (Outer.keyCell (I := I) κ c)).via
        fun c => (pure (G' c) : Aggregate.Closed T.Val)) := by
  obtain ⟨j, u, κ, e⟩ : ∃ j u κ, Leaves id ((((X.rest x π u).via fun c => call (R := fun _ => T.Val) (Outer.nameCell (I := I) j c)).via
      fun c => call (R := fun _ => T.Val) (Outer.keyCell (I := I) κ c)).via fun c => (pure (G c) : Aggregate.Closed T.Val)) :=
    ⟨_, _, _, h⟩
  refine ⟨u, κ, fun c => G (c.1, Outer.nameCell j c.2), ?_⟩
  generalize X.rest x π u = p at e ⊢
  induction p with
  | ret a => exact e
  | draw l n ih => exact fun b => ih b (e b)
  | ask c n ih => cases c <;> exact ih _ e
open Aggregate.Iop.Compile in
theorem named_noDraw {T : Sorts} {S I : Type} (X : Outer.Check T S) (names) (key : T.Val → I) {x π}
    (h : ∀ u, NoDraw (X.rest x π u)) : NoDraw ((X.named names key).verify x π) :=
  fun _ u _ => noDraw_via _ _ (noDraw_via _ _ (h u))

end Refine.Flat.Witness
