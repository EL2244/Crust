import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.ExpandA.Game
import Rime.Estimates.Proof.Rest
import Rime.Proof.Tools.BoxSpec
noncomputable section
namespace Rime.Estimates.Wide
open Classical Function Shared.Games Common
section
variable {I Q α : Type} {R : Q → Type} {o : Q → Bool} {ok : Q → Prop} {ask : Key → Q} {rd : (rho : Key) → R (ask rho) → Mat}
def narrowAns (ask : Key → Q) (rd : (rho : Key) → R (ask rho) → Mat) (_ : Unit) : (x : Ask ok) → Prog (Q ⊕ Spot) (Two R fun _ => Full) (x.Reply R)
  | .x p => .ask (.inl (ask p.1)) fun A => .ask (.inr p) fun u => .ret (fill (ntt (rd p.1 A p.2.1 p.2.2)) u.1)
  | .send c _ => .ask (.inl c) .ret
theorem narrow_reads (h : ∀ rho, o (ask rho)) : (narrow I R α ok ask rd).Reads (Ask.isOra o) o (fun _ => ()) (narrowAns ask rd) (· + 1) :=
  ⟨fun _ x _ => by cases x <;> rfl, fun _ x k e => by
    cases x with
    | x p => exact ⟨h _, by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | send c _ => exact ⟨e, by omega, fun _ => trivial⟩⟩
theorem narrow_steps (c : Q ⊕ Spot → Bool) (n : ℕ) (e : ∀ x, ¬ o x → (c (.inl x)).toNat ≤ n) :
    (narrow I R α ok ask rd).Steps (Ask.isOra o) c (fun _ => True) n :=
  ⟨fun _ => trivial, fun | .x _, _, u, _ => (u rfl).elim | .send y _, _, u, _ => ⟨e y u, fun _ => trivial⟩, fun _ _ _ => trivial⟩
theorem forwards (tl : Tools) {I' Q' α' D : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o' : Q' → Bool} {data : L.σ → D} {ans c}
    (ne : Nonempty L.σ) (p : L.Reads o o' data ans c) (s : L.Steps o (onBelow o') (fun _ => True) 0)
    (f : ∀ i, Law.Calls (onBelow (!o' ·)) (L.first i) 0) (g : ∀ x s, ¬ o x → Law.Calls (onBelow (!o' ·)) (L.host x s) 1)
    (l : ∀ a s, Law.Calls (onBelow (!o' ·)) (L.last a s) 0) {A} {v : Gains} {N} (b : v.Bounds o A) (n : Sends o A N) :
    (v.under c 0).Bounds o' (L.run A) ∧ Sends o' (L.run A) N := by
  have P := tl.passes _ _ _ _ _ _ _ _ L o o' c (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c p).1
  refine ⟨P.1 ne A v _ (by simpa using (tl.owns _ _ _ _ _ _ _ _ L o _ A N n).1 _ 0 s) b,
    P.2.1 A _ ((tl.owns _ _ _ _ _ _ _ _ L o _ A N n).2.1 (fun _ m => m) N ⟨fun i => ?_, fun x s m e => ?_, fun a s m => Law.calls_mono (l a s) (Nat.zero_le _)⟩)⟩
  · exact Law.spends_of_calls (f i) (Nat.zero_le _) fun _ _ u => by omega
  · exact Law.spends_of_calls (g x s e) (by omega) fun _ _ u => by omega
end
end Rime.Estimates.Wide
