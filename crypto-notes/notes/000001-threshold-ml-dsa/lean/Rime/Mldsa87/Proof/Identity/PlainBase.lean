import Rime.Mldsa87.Proof.Identity.Carry
import Rime.Mldsa87.Proof.Identity.Form
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell
open Rime.Identity (unformat scheme hedged GivesUp strip)
variable {I Q α I' Q' α' Z β σ K S : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem alike_sign (τ : (x : Q) → Prog Q (fun _ => S) S) (mk : K → Q) (q : PMF K)
    (hτ : ∀ r, τ (mk r) = .draw q fun r' => .ask (mk r') .ret) (k : S → Prog (Q ⊕ Z) (Two (fun _ => S) V) α)
    (h : ∀ v, Alike (k v) ((k v).via (beside τ))) :
    Alike (.draw q fun r => .ask (.inl (mk r)) k) ((.draw q fun r => .ask (.inl (mk r)) k : Prog (Q ⊕ Z) (Two (fun _ => S) V) α).via
      (beside τ)) := by
  have e : ((.draw q fun r => .ask (.inl (mk r)) k : Prog (Q ⊕ Z) (Two (fun _ => S) V) α).via (beside τ)) =
      .draw q fun _ => .draw q fun r' => .ask (.inl (mk r')) fun v => (k v).via (beside τ) := by
    refine congrArg (Prog.draw q) (funext fun r => ?_)
    show (beside τ (.inl (mk r))).bind _ = _
    simp only [beside, hτ]; rfl
  rw [e]
  exact (Alike.draw q fun r _ => Alike.ask _ fun v => h v).trans (alike_const q _).symm

theorem asks_serve {c : Q → Prop} {c' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, c x → Keygen.Asks c' (h x s))
    {p : Prog Q R α} (a : Keygen.Asks c p) (s : σ) : Keygen.Asks c' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (a b) s
  | ask x k ih => exact asks_bind (u x s a.1) fun r => ih r.1 (a.2 r.1) r.2
theorem asks_aside {c : Q → Prop} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (a : Keygen.Asks (Sum.elim c fun _ => True) p) : Keygen.Asks c (aside ν p) := by
  unfold aside
  suffices ∀ T, Keygen.Asks c (p.serve (keeps ν) T) from asks_map _ (this _)
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun T b => ih b (a b) T
  | ask y k ih =>
    intro T
    rcases y with x | z
    · exact ⟨a.1, fun r => ih r (a.2 r) T⟩
    · show Keygen.Asks c ((keeps ν (.inr z) T).bind _)
      simp only [keeps]
      split
      · exact ih _ (a.2 _) T
      · exact fun v => ih v (a.2 v) _
theorem asks_run (L : Layer I R α I' R' α') {c : Q → Prop} {c' : Q' → Prop} {A : I → Prog Q R α}
    (first : ∀ i, Keygen.Asks (Sum.elim c' fun _ => True) (L.first i))
    (host : ∀ x s, c x → Keygen.Asks (Sum.elim c' fun _ => True) (L.host x s))
    (last : ∀ a s, Keygen.Asks (Sum.elim c' fun _ => True) (L.last a s)) (a : ∀ i, Keygen.Asks c (A i)) (i : I') :
    Keygen.Asks c' (L.run A i) :=
  asks_aside _ (asks_bind (first i) fun y => asks_bind (asks_serve host (a y.1) y.2) fun r => last r.1 r.2)
theorem leaves_serve' {K : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : ∀ x s, K s → Leaves (fun r => K r.2) (h x s))
    (p : Prog Q R α) (s : σ) (k : K s) : Leaves (fun r => K r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact k
  | draw q f ih => exact fun b => ih b s k
  | ask x f ih => exact leaves_bind (u x s k) fun r hr => ih r.1 r.2 hr
theorem leaves_aside {P : α → Prop} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Leaves P p) : Leaves P (aside ν p) := by
  unfold aside
  suffices ∀ T, Leaves (fun r => P r.1) (p.serve (keeps ν) T) from leaves_bind (this _) fun r hr => hr
  induction p with
  | ret a => exact fun _ => h
  | draw q k ih => exact fun T b => ih b (h b) T
  | ask y k ih =>
    intro T
    rcases y with x | z
    · exact fun r => ih r (h r) T
    · show Leaves _ ((keeps ν (.inr z) T).bind _)
      simp only [keeps]
      split
      · exact ih _ (h _) T
      · exact fun v => ih v (h v) _
theorem leaves_run (L : Layer I R α I' R' α') {P : α' → Prop} (K : L.σ → Prop) (A : I → Prog Q R α)
    (first : ∀ i, Leaves (fun y => K y.2) (L.first i)) (host : ∀ x s, K s → Leaves (fun r => K r.2) (L.host x s))
    (last : ∀ a s, K s → Leaves P (L.last a s)) (i : I') : Leaves P (L.run A i) :=
  leaves_aside _ (leaves_bind (first i) fun y k => leaves_bind (leaves_serve' host _ y.2 k) fun r hr => last r.1 r.2 hr)
end Rime.Mldsa87.Identity
