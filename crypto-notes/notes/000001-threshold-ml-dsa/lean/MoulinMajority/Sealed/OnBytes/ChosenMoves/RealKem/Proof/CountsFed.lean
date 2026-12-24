import Common.Hops.Back
import MoulinMajority.Sealed.OnBytes.Proof.TablesTop
import MoulinMajority.Sealed.OnBytes.Proof.CountsGains
/-! # Gains through a layer whose caller takes a further input -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common Common.Hop
variable {I₀ I Y Q α Q' α' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The layer L, whose caller gets its input from y as well. -/
def fed (L : Common.Layer I₀ R α Unit R' α') (f : Y → I₀ → I) : Common.Layer I R α Y R' α' :=
  ⟨L.σ, L.Z, L.V, L.ν, fun y => (fun r => (f y r.1, r.2)) <$> L.first (), L.host, L.last⟩
variable {L : Common.Layer I₀ R α Unit R' α'} {f : Y → I₀ → I} {o : Q → Bool}
theorem fed_run (B : I → Prog Q R α) : (fed L f).run B = fun y => L.run (fun i => B (f y i)) () := funext fun _ =>
  congrArg (aside L.ν) (bind_map_left ..)
theorem fed_mine {c : Q' ⊕ L.Z → Bool} (p : Prog Q R α) : (fed L f).Mine o c p = L.Mine o c p := by
  induction p with
  | ret a => rfl
  | draw q k ih => funext s n; simp only [Layer.Mine, ih]
  | ask x k ih => funext s n; simp only [Layer.Mine, ih]; rfl
theorem spends_map {β γ : Type} {c : Q → Bool} {g : β → γ} {p : Prog Q R β} {U : γ → ℕ → Prop} : ∀ {n}, Law.Spends c p n (fun a m => U (g a) m) →
    Law.Spends c (g <$> p) n U := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem fed_passes {o' : Q' → Bool} {c : ℕ → ℕ} (p : L.Profile o o' c) (ne : Nonempty L.σ) {B : I → Prog Q R α} {v : Gains} {n}
    (own : ∀ y, L.Own o (onBelow o') (fun i => B (f y i)) n) :
    (v.Bounds o B → (v.under c n).Bounds o' fun y => L.run (fun i => B (f y i)) ()) ∧
      (v.Back o B → (v.under c n).Back o' fun y => L.run (fun i => B (f y i)) ()) := by
  have u : (fed L f).Own o (onBelow o') B n := fun y => spends_map (by rw [show (fed L f).Mine o (onBelow o') = L.Mine o _ from funext fed_mine]; exact own y ())
  rw [← fed_run]
  exact ⟨(tools.passes _ _ _ _ _ _ _ _ (fed L f) o o' c p).1 ne B v n u, back.1 _ _ _ _ _ _ _ _ (fed L f) o o' c B v n p ne u⟩
theorem under_under (v : Gains) (a b : ℕ) : (v.under id a).under id b = v.under id (a + b) := by
  simp only [Gains.under, id, Nat.mul_add, Nat.add_assoc, Nat.add_comm (_ * b)]
theorem weigh_pay {Z β : Type} {V : Z → Type} {o' c : Q' → Bool} {p : Prog (Q' ⊕ Z) (Two R' V) β} : ∀ {m}, Weigh o' 1 p m →
    Pay (fun x => (onBelow c x).toNat) p m fun _ => True := by
  induction p with
  | ret => exact fun _ => trivial
  | draw => exact fun h => h.elim
  | ask x k ih =>
    intro m h
    rcases x with x | x
    · exact ⟨(Bool.toNat_le _).trans h.2.1, fun r => (ih r (h.2.2 r)).up (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
    · exact ⟨Nat.zero_le _, fun r => (ih r (h.2 r)).up (Nat.sub_le ..)⟩
theorem pay_aside {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {c : Q' → Bool} {p : Prog (Q' ⊕ Z) (Two R' V) β} {n}
    (h : Pay (fun x => (onBelow c x).toNat) p n fun _ => True) : Law.Calls c (aside ν p) n := by
  refine Pay.calls (P := fun _ => True) (Pay.map _ (Pay.serve (P := fun _ => True) h (fun x s => ?_) _))
  rcases x with x | x
  · exact .ask x _ le_rfl fun _ => trivial
  · simp only [Common.keeps]; cases s x; exacts [fun _ _ => trivial, trivial]
/-- If the answer to a call x weighs at most k for each mark on x, a caller with n marks gives n k. -/
theorem run_calls {I' : Type} (L : Common.Layer I R α I' R' α') {c : Q → Bool} {c' : Q' → Bool} {k n : ℕ}
    (h₁ : ∀ i, Pay (fun x => (onBelow c' x).toNat) (L.first i) 0 fun _ => True)
    (h₂ : ∀ x s, Pay (fun x => (onBelow c' x).toNat) (L.host x s) ((c x).toNat * k) fun _ => True)
    (h₃ : ∀ a s, Pay (fun x => (onBelow c' x).toNat) (L.last a s) 0 fun _ => True) {A : I → Prog Q R α} (hA : ∀ i, Law.Calls c (A i) n) (i) :
    Law.Calls c' (L.run A i) (k * n) :=
  pay_aside _ (((h₁ i).bind fun y _ => ((Pay.ofCalls (hA y.1) fun _ => le_rfl).serve h₂ y.2).bind fun r _ => h₃ r.1 r.2).up (by rw [Nat.mul_comm]; omega))
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
