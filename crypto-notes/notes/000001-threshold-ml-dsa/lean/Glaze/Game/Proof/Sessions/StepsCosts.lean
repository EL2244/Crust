import Glaze.Game.Proof.Sessions.Plan
/-! # Sessions: rules for weighted counts of calls, and the sizes of the rows -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

namespace Costs
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {a b n : ℕ}
theorem mono {p : Prog Q R α} (h : Costs c p a) (l : a ≤ b) : Costs c p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem pure {x : α} : Costs c (Pure.pure x : Prog Q R α) n := trivial
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p a) (hf : ∀ x, Costs c (f x) b) : Costs c (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact mono (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - c x = a - c x + b by have := hp.1; omega]
theorem bind_le {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p a) (hf : ∀ x, Costs c (f x) b) (l : a + b ≤ n) :
    Costs c (p >>= f) n := (hp.bind hf).mono l
/-- A first part that costs nothing. -/
theorem free_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p 0) (hf : ∀ x, Costs c (f x) n) : Costs c (p >>= f) n :=
  hp.bind_le hf (by omega)
/-- A rest that costs nothing. -/
theorem bind_free {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p n) (hf : ∀ x, Costs c (f x) 0) : Costs c (p >>= f) n :=
  hp.bind hf
theorem map {p : Prog Q R α} {f : α → β} (hp : Costs c p n) : Costs c (f <$> p) n := hp.bind_free fun _ => pure
theorem call {x : Q} (h : c x ≤ n) : Costs c (Common.call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem sample {p : PMF α} : Costs c (Common.sample p : Prog Q R α) n := fun _ _ => trivial
theorem sample_bind {p : PMF α} {f : α → Prog Q R β} (hf : ∀ x, Costs c (f x) n) : Costs c (Common.sample p >>= f) n :=
  fun x _ => hf x
theorem ite {P : Prop} {_ : Decidable P} {p p' : Prog Q R α} (h : Costs c p n) (h' : Costs c p' n) :
    Costs c (if P then p else p') n := by split_ifs; exacts [h, h']
theorem elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Costs c p n) (h' : ∀ b, Costs c (f b) n) :
    Costs c (o.elim p f) n := by cases o; exacts [h, h' _]
theorem each {f : Fin n → Prog Q R α} (hf : ∀ i, Costs c (f i) a) : Costs c (Common.each n f) (n * a) := by
  induction n with
  | zero => exact pure
  | succ n ih => exact bind_le (hf 0) (fun _ => bind_free (ih fun i => hf i.succ) fun _ => pure) (by ring_nf; rfl)
theorem foldlM {l : List β} {f : α → β → Prog Q R α} (hf : ∀ s x, Costs c (f s x) a) (s : α) :
    Costs c (l.foldlM f s) (l.length * a) := by
  induction l generalizing s with
  | nil => exact pure
  | cons x l ih => exact bind_le (hf s x) ih (by simp only [List.length_cons]; ring_nf; rfl)
/-- The host answers each call within its weight. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Costs c' (h x s) (c x)) {p : Prog Q R α} (hp : Costs c p n)
    (s : σ) : Costs c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (hp x hx) s
  | ask x k ih => exact bind_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Costs c' (h x) (c x)) {p : Prog Q R α} (hp : Costs c p n) :
    Costs c' (p.via h) n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact bind_le (hh x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
/-- With no weights, nothing counts. -/
theorem free (p : Prog Q R α) : Costs (fun _ => 0) p 0 := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact fun x _ => ih x
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- Two counts give a weighted count. -/
theorem of_calls {o : Q → Bool} {p : Prog Q R α} {q m : ℕ} (h : Law.Calls o p q) (h' : Law.Calls (!o ·) p m) (a b : ℕ) :
    Costs (fun x => if o x then a else b) p (a * q + b * m) := by
  induction p generalizing q m with
  | ret x => trivial
  | draw l k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask x k ih =>
    have e := h.1; have e' := h'.1
    cases eo : o x
    · simp only [eo, Bool.not_false, Bool.toNat_true] at e'
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' e'
      refine ⟨by simp only [eo, Bool.false_eq_true, if_false]; ring_nf; omega, fun r => (ih r (h.2 r) (h'.2 r)).mono ?_⟩
      simp only [eo, Bool.false_eq_true, if_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.add_sub_cancel, Nat.sub_zero]
      ring_nf; omega
    · simp only [eo, Bool.toNat_true] at e
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' e
      refine ⟨by simp only [eo, if_true]; ring_nf; omega, fun r => (ih r (h.2 r) (h'.2 r)).mono ?_⟩
      simp only [eo, if_true, Bool.toNat_false, Bool.not_true, Bool.toNat_true, Nat.add_sub_cancel, Nat.sub_zero]
      ring_nf; omega
theorem of_le {c₂ : Q → ℕ} (l : ∀ x, c x ≤ c₂ x) {p : Prog Q R α} (h : Costs c₂ p n) : Costs c p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨(l x).trans h.1, fun r => (ih r (h.2 r)).mono (Nat.sub_le_sub_left (l x) _)⟩
theorem add {c₂ : Q → ℕ} {p : Prog Q R α} (h : Costs c p a) (h' : Costs c₂ p b) : Costs (fun x => c x + c₂ x) p (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask x k ih =>
    exact ⟨Nat.add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).mono (by have := h.1; have := h'.1; dsimp only; omega)⟩
theorem of_marked {o : Q → Bool} {p : Prog Q R α} (h : Law.Calls o p n) (a : ℕ) : Costs (fun x => a * (o x).toNat) p (a * n) := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨Nat.mul_le_mul_left a h.1, fun r => (ih r (h.2 r)).mono (Nat.mul_sub ..).le⟩
/-- A count of marked calls is a weighted count. -/
theorem calls {o : Q → Bool} {p : Prog Q R α} (h : Costs (fun x => (o x).toNat) p n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw l k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem digest {hash : Bytes → Prog Q R Out} (hh : ∀ x, Costs c (hash x) a) (pk : PK) (m : Bytes) :
    Costs c (Common.digest hash pk m) (2 * a) :=
  bind_le (hh _) (fun _ => bind_free (hh _) fun _ => pure) (by omega)
variable {Γ : Setting}
theorem forMembers {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (hf : ∀ l, Costs c (f l) a) :
    Costs c (Game.forMembers S d f) (Γ.ρ.N * a) := each fun l => ite (hf l) pure
theorem masks {S : Finset (Party Γ.ρ)} {i : Party Γ.ρ} {f : Party Γ.ρ → Prog Q R Response} (hf : ∀ l, Costs c (f l) a) :
    Costs c (Game.masks f S i) (Γ.ρ.N * a) := bind_free (forMembers hf) fun _ => pure
theorem cell {ι : Type} {t : ι → Option α} {i : ι} {p : Prog Q R α} (hp : Costs c p n) : Costs c (Game.cell t i p) n :=
  elim hp.map fun _ => pure
end Costs

/-- On each row a block has at most 375 attempts, and there are at most 20 parties. -/
theorem row_sizes {ρ : Row} (h : ρ ∈ rows) : ρ.K ≤ 375 ∧ ρ.N ≤ 20 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

end Glaze.Game.Sess
