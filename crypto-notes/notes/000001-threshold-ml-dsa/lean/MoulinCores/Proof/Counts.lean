import MoulinCores.Statement.Claims
import Common.Tools.Calls

/-! # Counts of calls around the adversary -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical

section Costs
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c c₁ c₂ : Q → ℕ} {c' : Q' → ℕ}
/-- On each path that can occur, the weights of the calls sum to at most `n`. -/
def Costs (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Costs c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Costs c (k r) (n - c x)

theorem costs_iff {o : Q → Bool} {p : Prog Q R α} {n : ℕ} : Costs (fun x => (o x).toNat) p n ↔ Law.Calls o p n := by
  induction p generalizing n with
  | ret a => exact Iff.rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr Iff.rfl (forall_congr' fun r => ih r)

namespace Costs
theorem mono {p : Prog Q R α} {a b : ℕ} (h : Costs c₂ p a) (hc : ∀ x, c₁ x ≤ c₂ x) (l : a ≤ b) : Costs c₁ p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih =>
    have := h.1; have := hc x
    exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
theorem le {p : Prog Q R α} {a b : ℕ} (h : Costs c p a) (l : a ≤ b) : Costs c p b := h.mono (fun _ => le_rfl) l
theorem pure (a : α) (n : ℕ) : Costs c (Pure.pure a : Prog Q R α) n := trivial
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : Costs c p a) (hf : ∀ x, Costs c (f x) b) (l : a + b ≤ n) :
    Costs c (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact (hf x).le (by omega)
  | draw q k ih => exact fun x hx => ih x (hp x hx) l
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => ih r (hp.2 r) (by omega)⟩
theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : Costs c p a) : Costs c (f <$> p) a :=
  hp.bind (f := fun x => Pure.pure (f x)) (fun x => pure (f x) 0) le_rfl
theorem call {x : Q} {n : ℕ} (h : c x ≤ n) : Costs c (Common.call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem sample (p : PMF α) (n : ℕ) : Costs c (Common.sample p : Prog Q R α) n := fun _ _ => trivial
theorem ite {P : Prop} {_ : Decidable P} {p p' : Prog Q R α} {n : ℕ} (h : Costs c p n) (h' : Costs c p' n) :
    Costs c (if P then p else p') n := by split <;> assumption
theorem zero (p : Prog Q R α) (n : ℕ) : Costs (fun _ => 0) p n := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
theorem add {p : Prog Q R α} {a b : ℕ} (h₁ : Costs c₁ p a) (h₂ : Costs c₂ p b) : Costs (fun x => c₁ x + c₂ x) p (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h₁ x hx) (h₂ x hx)
  | ask x k ih =>
    have := h₁.1; have := h₂.1
    exact ⟨by show c₁ x + c₂ x ≤ _; omega, fun r => (ih r (h₁.2 r) (h₂.2 r)).le (by show _ ≤ _ - (c₁ x + c₂ x); omega)⟩
theorem times (j : ℕ) {p : Prog Q R α} {a : ℕ} (h : Costs c p a) : Costs (fun x => j * c x) p (j * a) := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨Nat.mul_le_mul_left j h.1, fun r => (ih r (h.2 r)).le (by rw [Nat.mul_sub])⟩
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Costs c' (h x s) (c x)) {p : Prog Q R α} {n : ℕ}
    (hp : Costs c p n) (s : σ) : Costs c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact bind (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Costs c' (g x) (c x)) {p : Prog Q R α} {n : ℕ} (hp : Costs c p n) :
    Costs c' (p.via g) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact bind (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
theorem of_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : Costs (fun x => (o x).toNat) p n := costs_iff.2 h.law
/-- Two classes of calls, with the weights `j` and `j'`. -/
theorem two {Z Z' : Type} {V : Z ⊕ Z' → Type} {p : Prog (Z ⊕ Z') V α} {h m : ℕ} (l : Law.Calls Sum.isLeft p h)
    (r : Law.Calls Sum.isRight p m) (j j' : ℕ) : Costs (Sum.elim (fun _ => j) fun _ => j') p (j * h + j' * m) :=
  (((costs_iff.2 l).times j).add ((costs_iff.2 r).times j')).mono (by rintro (x | x) <;> simp) le_rfl
end Costs
end Costs

variable {p : Profile} {α : Type} (C : Finset p.Party) (N : Counts) {c : Bytes ⊕ Ask p → ℕ} {n j : ℕ}

theorem costs_hash (h : ∀ x, c (.inl x) ≤ j) (x : Bytes) : Costs c (hash (p := p) x) j := Costs.call (h x)
theorem costs_vault {x : Ask p} (h : c (.inr x) ≤ n) : Costs c (vault x) n := Costs.call h

/-- An act makes four calls of the hash, or one call of the vault, or the three calls of a last opening. -/
theorem costs_act (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n)
    (three : ∀ a s ch v, c (.inr (.low a s ch)) + (c (.inr (.mask a v)) + c (.inr (.check a v))) ≤ n)
    (B : Book p) (pk : PK) (m : ℕ) (r : Request p) (x : Act p) : Costs c (B.act C N pk m r x) n := by
  have v (y : Ask p) : Costs c (vault y) n := costs_vault (one y)
  cases x with
  | hear i l w =>
    simp only [Book.act]
    split
    · refine Costs.bind (a := j + j) (b := j + j) ?_ (fun mu => ?_) (by omega)
      · exact (costs_hash four _).bind (fun _ => (costs_hash four _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
      · refine Costs.bind (a := j + j) (b := 0) ?_ (fun _ => trivial) le_rfl
        exact (costs_hash four _).bind (fun _ => (costs_hash four _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
    · trivial
  | «open» i l kit =>
    simp only [Book.act]
    split
    · refine Costs.ite (Costs.map ?_) trivial
      exact (costs_vault le_rfl).bind (fun ψ => Costs.ite
        ((costs_vault le_rfl).bind (fun _ => (costs_vault le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl) trivial)
        (three _ _ _ _)
    · trivial
  | tell i l ψ D => simp only [Book.act]; split <;> trivial
  | release i l =>
    simp only [Book.act]
    split
    · exact Costs.ite (Costs.map (Costs.ite ((v _).bind (fun _ => Costs.pure _ 0) le_rfl) trivial)) trivial
    · trivial
  | ask i =>
    simp only [Book.act]
    split
    · exact Costs.ite (v _).map.map trivial
    · trivial
  | top i l msg => exact Costs.ite (Costs.map (Costs.ite (v _).map (v _).map)) trivial
  | close i l => trivial
  | join l | fail l | pass l _ | spoil => exact Costs.ite trivial trivial
  | nonce | kit | block | start | enter | round | showBlock | showDither => exact Costs.ite (v _).map.map trivial

theorem costs_step (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n)
    (three : ∀ a s ch v, c (.inr (.low a s ch)) + (c (.inr (.mask a v)) + c (.inr (.check a v))) ≤ n)
    (x : Call p) (B : Book p) : Costs c (Book.step C N x B) n := by
  cases x with
  | key => exact Costs.ite trivial (costs_vault (one _)).map
  | act m x =>
    simp only [Book.step]
    split
    · exact costs_act C N four hj one three ..
    · trivial
  | propose | drop | restart => trivial

theorem costs_around (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n)
    (three : ∀ a s ch v, c (.inr (.low a s ch)) + (c (.inr (.mask a v)) + c (.inr (.check a v))) ≤ n)
    {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) : Costs c (around C N A) (j * h + n * m) := by
  refine Costs.serve ?_ (Costs.two hA.1 hA.2 j n) _
  rintro (x | x) B
  · exact (costs_hash four x).map
  · exact costs_step C N four hj one three x B

variable {A : Adversary p α} {h m : ℕ}
/-- A step makes at most four calls of the hash. -/
theorem step_hashes (x : Call p) (B : Book p) : Costs (fun y => (Sum.isLeft y).toNat) (Book.step C N x B) 4 :=
  costs_step C N (j := 1) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) (fun _ _ _ _ => Nat.zero_le _) x B
/-- The adversary with the signers around it makes at most `h + 4 m` calls of the hash. -/
theorem around_hashes (hA : A.Calls h m) : Law.Calls Sum.isLeft (around C N A) (h + 4 * m) :=
  costs_iff.1 ((costs_around C N (j := 1) (n := 4) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _)
    (fun _ _ _ _ => Nat.zero_le _) hA).le (by omega))
/-- It makes at most `3 m` calls of the vault. -/
theorem around_asks (hA : A.Calls h m) : Law.Calls (!Sum.isLeft ·) (around C N A) (3 * m) :=
  costs_iff.1 ((costs_around C N (j := 0) (n := 3) (fun _ => le_rfl) (by omega) (fun _ => by simp)
    (fun _ _ _ _ => le_rfl) hA).le (by omega))
theorem result_hashes (hA : A.Calls h m) : Law.Calls Sum.isLeft (Prod.fst <$> around C N A) (h + 4 * m) :=
  costs_iff.1 (costs_iff.2 (around_hashes C N hA)).map
theorem result_asks (hA : A.Calls h m) : Law.Calls (!Sum.isLeft ·) (Prod.fst <$> around C N A) (3 * m) :=
  costs_iff.1 (costs_iff.2 (around_asks C N hA)).map
theorem around_sends (hA : A.Calls h m) : Sends Sum.isLeft (fun _ : Unit => around C N A) (3 * m) :=
  fun _ => around_asks C N hA
theorem result_sends (hA : A.Calls h m) : Sends Sum.isLeft (fun _ : Unit => Prod.fst <$> around C N A) (3 * m) :=
  fun _ => result_asks C N hA

end MoulinCores
