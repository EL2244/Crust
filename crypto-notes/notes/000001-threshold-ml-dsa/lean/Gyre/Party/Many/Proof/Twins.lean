import Gyre.Party.Many.Proof.Nonces
import Gyre.Records.Proof.TypedSeats
/-! # Two processes deal under one name only if two inputs of the oracle have one digest -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset Function
open scoped ENNReal
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest Path)
open Gyre.Keyed.Typed (lazily under_drawing)
open Gyre.Records (Primitives Seeds Service Book)
open Gyre.Records.Typed (In Code Sent NoNonce Once once_start path_drive hellos pairs mem_hellos num_same)
open Gyre.Party.Bridge (InTab calls_drawing)
/-- The host beside random oracles has two names. -/
theorem lazily_eq : @Records.Typed.lazily = @lazily := by funext _ _ _ _ _ _ _ x _; cases x <;> rfl
theorem fixedly_eq : @Records.Typed.fixedly = @Keyed.Typed.fixedly := by funext _ _ _ _ _ _ _ x _; cases x <;> rfl
variable {p : Setup} {π : Primitives} {α : Type}
abbrev Point (p : Setup) (π : Primitives) := In p π ⊕ Label × Input
abbrev Point.Out : Point p π → Type := Two In.Out fun x => x.1.Out
def Point.law : (z : Point p π) → PMF z.Out | .inl x => x.law | .inr x => unif x.1.Out
def digestAt : (z : Point p π) → z.Out → Digest ⊕ Point p π
  | .inl (.hash _), v | .inl (.nonce ..), v | .inr (.digest, _), v => .inl v
  | z, _ => .inr z
/-- Two points of the tables have one digest. -/
def Collides (T : Tab (Point.Out (p := p) (π := π))) : Prop :=
  ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ digestAt z v = digestAt z' v'
theorem collides_le {h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)} {c : Prog (Service p.N π ⊕ Point p π) (Two Service.Reply Point.Out) α} {n : ℕ}
    (hc : c.Calls Sum.isRight n) (b) : mean (lawWith (lazily Point.law h) c (b, fun _ => none)) (fun r => ind (Collides r.2.2)) ≤ n ^ 2 / 2 ^ 512 := by
  have := ro_birthday Point.law (digestAt (p := p) (π := π)) (γ := (2 ^ 512)⁻¹) (fun x z w ne => ?_) _ (calls_drawing (h := h) hc b).law
    (fun _ => none) (s₀ := 0) (by simp [Tab.size, Tab.dom])
  · dsimp only at this
    rw [mean_lawWith_serve, under_drawing, ind_neg (by simp)] at this
    refine this.trans_eq ?_
    rw [zero_add, Nat.cast_zero, zero_add, ← mul_assoc, sq, div_eq_mul_inv]
  have dig {i : Fintype Digest} (y : Digest ⊕ Point p π) : mean (@unif Digest i _) (fun v => ind (Sum.inl v = y)) ≤ (2 ^ 512)⁻¹ := by
    rcases y with y | y
    · simp only [Sum.inl.injEq, mean_ind_eq, unif_apply]; rw [← card_Dig]; exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (Fintype.card_congr (Equiv.refl _)))
    · simp [ind]
  have off (e : ∀ v, digestAt x v = .inr x) : mean (Point.law x) (fun v => ind (digestAt x v = digestAt z w)) ≤ (2 ^ 512)⁻¹ :=
    mean_le _ fun v _ => (ind_neg fun k => by
      rw [e] at k; unfold digestAt at k; split at k <;> first | exact ne (Sum.inr.inj k) | cases k).le.trans zero_le
  rcases x with x | ⟨l, x⟩
  · cases x <;> first | exact off fun _ => rfl | exact dig _
  · cases l <;> first | exact off fun _ => rfl | exact dig _
/-- Each process holds the nonce of its number, and the name of a list with its hello. -/
def Named (F : Tab (In.Out (p := p) (π := π))) (s : Records.Typed.State p π) : Prop := ∀ (n : ℕ) x, s.procs[n]? = some x →
  (F (.nonce n x.party x.duty.task x.spare.1) = some x.nonce ∧ x.duty.who.com.Ok ∧ x.party ∈ x.duty.who.com.members) ∧ ∀ b ∈ x.batch,
    F (.hash (.list x.duty.task (hellos x.duty.who.com b.M) (pairs x.duty.who.com b.objections))) = some b.sid ∧
      b.M x.party = some (x.nonce, x.spare.1) ∧ ∀ i, (b.M i).isSome → i ∈ x.duty.who.com.members
theorem Once.path {ans n P₀ P₁} {P : α → Prop} {c : Code p π α} (h : Once ans n P₀ P₁ c) (h0 : ∀ a, P₀ a → P a)
    (h1 : ∀ i t e v a, ans (.inr (.nonce n i t e)) v → P₁ i t e v a → P a) : Path (fun _ => True) ans P c := by
  induction c with
  | ret a => exact h0 a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    refine ⟨trivial, fun r a => ?_⟩
    rcases x with x | x; exact ih r (h r)
    cases x <;> first | exact ih r (h r) | skip
    obtain ⟨rfl, h⟩ := h
    exact (h r).mono (fun _ _ => trivial) fun _ => h1 _ _ _ _ _ a
theorem named [Inhabited π.kem.EK] {enc mat Γ H E} (F) (keys) (x) (s : Records.Typed.State p π) (hs : Named F s) :
    Path (fun _ => True) (InTab F) (fun r => Named F r.2) (Records.Typed.answer enc mat Γ H E keys x s) := by
  rcases x with x | mv
  · cases x <;> first | exact hs | exact ⟨trivial, fun _ _ => hs⟩
  by_cases c : ∃ i job r l, mv = .start i job r l
  · obtain ⟨i, job, r, l, rfl⟩ := c
    refine Once.path (once_start (mat := mat) (Γ := Γ) (H := H) (E := E) keys i job r l s) (fun r e n x k => hs n x (e ▸ k)) ?_
    rintro _ _ _ _ r a ⟨y, e, rfl, rfl, rfl, rfl, hb, ok⟩ n x k
    rw [e] at k
    rcases lt_trichotomy n s.procs.length with l | rfl | l
    · rw [List.getElem?_append_left l] at k; exact hs n x k
    · simp only [List.getElem?_concat_length, Option.some.injEq] at k; subst k; exact ⟨⟨a, ok⟩, by simp [hb]⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at k; cases k
  refine (path_drive keys mv s fun i job r l e => c ⟨i, job, r, l, e⟩).mono (fun _ _ => trivial) fun r k => ?_
  rcases k with k | ⟨m, x, y, hx, k, h1, h2, h3, h4, h5⟩
  · exact fun n x e => hs n x (k ▸ e)
  intro n w e
  rw [k] at e
  by_cases d : m = n
  · subst d
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at e; cases e
    rw [h1, h2, h3, h4]
    refine ⟨(hs m x hx).1, ?_⟩
    rcases h5 with h5 | ⟨b, h5, h6⟩
    · rw [h5]; exact (hs m x hx).2
    · intro c e; cases h5.symm.trans e; exact h6
  · rw [List.getElem?_set_ne d] at e; exact hs n w e
theorem twin_collides {κ K} {F : Tab (Point.Out (p := p) (π := primitives p κ K))} {s : Records.Typed.State p (primitives p κ K)}
    (h : Named (fun x => F (.inl x)) s) (t : Twin κ s) : Collides F := by
  obtain ⟨n, m, ne, x, hx, y, hy, e, b, hb, c, hc, k⟩ := t
  obtain ⟨⟨a1, -, -⟩, a2⟩ := h n x hx; obtain ⟨⟨b1, ok, mem⟩, b2⟩ := h m y hy
  obtain ⟨a2, a3, -⟩ := a2 b hb; obtain ⟨b2, b3, sub⟩ := b2 c hc
  by_cases d : hellos x.duty.who.com b.M = hellos y.duty.who.com c.M
  · refine ⟨_, _, _, _, fun q => ne (by injection q with q; injection q), a1, b1, congrArg Sum.inl ?_⟩
    obtain ⟨i, u, hi, eq⟩ := mem_hellos.1 (d ▸ mem_hellos.2 ⟨_, _, a3, rfl⟩)
    obtain ⟨e1, rfl⟩ := Prod.mk.inj eq
    obtain rfl := num_same ok (sub i (by simp [hi])) mem (e1.symm.trans e)
    exact (Prod.mk.inj (Option.some.inj (hi.symm.trans b3))).1
  · exact ⟨_, _, _, _, fun q => d (by injection q with q; injection q with q; injection q), a2, b2, congrArg Sum.inl k⟩
end Gyre.Party.Many
