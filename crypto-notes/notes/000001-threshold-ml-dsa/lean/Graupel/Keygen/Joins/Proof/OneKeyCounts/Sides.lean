import Graupel.Keygen.Joins.Statement.OneKeyCounts
import Graupel.Proof.IdealKeygen.Resharing.Callers
import Graupel.Reshare.Strong.Proof.Generated.Costs
open Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: the calls of the four solvers -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides.Tally
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Whole (Pays costs_call costs_map costs_via costs_add costs_serve costs_ite costs_sample costs_of_calls)
section
variable {I I' Q Q' X β β' : Type} {R : Q → Type} {R' : Q' → Type} {S : Layer I R β I' R' β'} {w : Q → ℕ} {w' : Q' → ℕ} {a b n : ℕ}
theorem pays_passing (h : Pays S w' 0 w a b) (c : ℕ) : Pays (passing (X := X) S) (Sum.elim w' fun _ => c) 0 (Sum.elim w fun _ => c) a b := by
  refine ⟨fun i => costs_via ?_ (h.first i), fun x s => ?_, fun y s => costs_via ?_ (h.last y s)⟩
  · rintro (_ | _) <;> exact costs_call _ le_rfl
  · rcases x with x | x
    · exact costs_via (by rintro (_ | _) <;> exact costs_call _ le_rfl) (h.host x s)
    · exact costs_map (costs_call _ le_rfl)
  · rintro (_ | _) <;> exact costs_call _ le_rfl
theorem pays_run (h : Pays S w' 0 w a b) {A : I → Prog Q R β} (u : ∀ i, Whole.Costs w (A i) n) (i) : Whole.Costs w' (S.run A i) (a + (n + b)) := by
  refine costs_map (costs_serve (fun y T => ?_) (costs_add (h.first i) fun y => costs_add (costs_serve h.host (u _) _) fun _ => h.last ..) _)
  rcases y with y | z
  · exact costs_map (costs_call _ le_rfl)
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
theorem costs_both {o : Q → Bool} {p : Prog (Q ⊕ X) (Two R fun _ => Key) β} {k M d : ℕ} (each : ∀ x, w x ≤ k * (o x).toNat)
    (u : Law.Calls (Sum.elim o fun _ => false) p M) (v : Law.Calls Sum.isRight p d) : Whole.Costs (Sum.elim w fun _ => 1) p (k * M + d) := by
  induction p generalizing M d with
  | ret _ => trivial
  | draw q f ih => exact fun y m => ih y (u y m) (v y m)
  | ask x f ih =>
    have l : Sum.elim w (fun _ => 1) x ≤ k * (Sum.elim o (fun _ => false) x).toNat + x.isRight.toNat := by
      cases x; exacts [each _, Nat.le_add_left ..]
    have a := Nat.mul_le_mul_left k u.1; have b := v.1
    exact ⟨l.trans (add_le_add a b), fun r => (ih r (u.2 r) (v.2 r)).mono (by rw [Nat.mul_sub]; omega)⟩
end
variable {E : Evaluator} {L : Line} {kem : Kem} {Z : Type} {γ : Key → kem.CT → Z → Key} (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))
attribute [local irreducible] rings vault
theorem pays_kems (back) : Pays (toKems F C back) (fun _ => 1) 0 (Sum.elim (·.2.rate 0 1) fun _ => 1) 0 0 := by
  refine ⟨fun _ => costs_map (costs_closed _), fun x t => ?_, fun _ _ => trivial⟩
  rcases x with x | ⟨e, c, z⟩
  · exact costs_map (costs_vault (kem := kem.showing γ) (k := 1) (s := 0) (fun _ => costs_call _ le_rfl) (fun _ _ => costs_call _ le_rfl)
      (fun _ _ _ => costs_call _ le_rfl) le_rfl le_rfl x t.2)
  · exact costs_map (costs_ite (fun _ => trivial) (costs_call _ le_rfl))
theorem pays_both (back) : Pays (toBoth F C back) (fun _ => 1) 0 (Sum.elim (·.2.rate 1 2) fun _ => 1) 0 0 := by
  refine ⟨fun _ => costs_map (costs_closed _), fun x t => ?_, fun _ _ => trivial⟩
  rcases x with x | ⟨e, c, z⟩
  · refine costs_map (costs_vault (kem := kem.showing γ) (k := 0) (s := 1) (fun _ => costs_map (costs_sample _)) (fun _ _ => by exact trivial)
      (fun _ _ _ => ?_) le_rfl le_rfl x t.2)
    dsimp only [means]; split
    exacts [costs_call _ le_rfl, costs_call _ zero_le_one]
  · exact costs_map (costs_ite (fun _ => costs_call _ le_rfl) trivial)
theorem price_mark {b e k : ℕ} (h : max (8960 * 0 + 14504 * b) (512 * e + 0) ≤ k) (x) :
    AfterKeygen.price F 0 b e x ≤ Whole.byMark (AfterKeygen.isOracle F) 0 k x := by
  cases u : AfterKeygen.isOracle F x
  · exact (AfterKeygen.price_le F h x (by simp [u])).trans (if_neg (by simp [u])).ge
  · rcases x with (x | _) | _
    exacts [(if_pos u).trans_le (Nat.zero_le _), Nat.zero_le _, Nat.zero_le _]
attribute [local irreducible] Layer.run Law.Calls Whole.Costs in
theorem few {α : Type} {S : Layer (Given F) (AfterKeygen.Reply F) α (Issued L (kem.showing γ)) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool}
    (h : ∀ b e k, max (8960 * 0 + 14504 * b) (512 * e + 0) ≤ k → Pays S (·.2.rate b e) 0 (Whole.byMark (AfterKeygen.isOracle F) 0 k) 0 0)
    {A : Asking F α} {M d} (c : ∀ i, Law.Calls (Sum.elim (!AfterKeygen.isOracle F ·) fun _ => false) (A i) M ∧ Law.Calls Sum.isRight (A i) d) (back) :
    (∀ x, Asks ((toKems F C back).run ((passing S).run (blind A)) x) (2 ^ 9 * M + d)) ∧
      Asks ((toBoth F C back).run ((passing S).run (blind A)) ()) (2 ^ 14 * M + d) := by
  have up (b e k l) (i) := pays_run (pays_passing (h b e k l) 1) (A := blind A) (fun _ => costs_both (k := k) (fun x => by unfold Whole.byMark; cases AfterKeygen.isOracle F x <;> simp) (c _).1 (c _).2) i
  exact ⟨fun x => Law.calls_mono ((pays_run (pays_kems F C back) (up 0 1 (2 ^ 9) (by norm_num)) x).calls fun _ => le_rfl) (by omega),
    Law.calls_mono ((pays_run (pays_both F C back) (up 1 2 (2 ^ 14) (by norm_num)) ()).calls fun _ => le_rfl) (by omega)⟩
theorem raise {I I' Q Q' β β' : Type} {R : Q → Type} {R' : Q' → Type} {S : Layer I R β I' R' β'} {w u : Q → ℕ} {w' : Q' → ℕ} {a b : ℕ}
    (h : Pays S w' 0 w a b) (l : ∀ x, w x ≤ u x) (e : a = 0) (e' : b = 0) : Pays S w' 0 u 0 0 :=
  ⟨fun i => e ▸ h.first i, fun x s => (h.host x s).mono (l x), fun y s => e' ▸ h.last y s⟩
theorem asked : Counted := fun _ _ _ _ _ F C M d => by
  refine ⟨fun A c => few F C (fun b e k l => raise (AfterKeygen.pays_toStores F C (d := 0)) (price_mark F l) rfl rfl) c,
    fun n A c => few F C (fun b e k l => ?_) c⟩
  exact raise ((Strong.Counts.pays_front (d := 0) (k := k) (Strong.Front.single_generated F)).comp
    (raise (Strong.Generated.pays_toStores F C) (price_mark F l) rfl rfl)) (fun _ => le_rfl) rfl (by simp)
end Graupel.Reshare.Joins.Sides.Tally
