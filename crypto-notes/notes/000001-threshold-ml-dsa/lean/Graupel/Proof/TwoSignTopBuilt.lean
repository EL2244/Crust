import Graupel.Proof.SignTopBuilt
import Graupel.Proof.TwoLockCount
import Graupel.Proof.TwoSignLockParts
open Common.Hop Graupel.Reductions
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Holder Rowed Shaped Top answering code drawn planted planted_counts weigh_plant)
export Graupel (firstGood)
end Graupel.Proof.Two.Sign
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (tools)
open Common (onBelow Sends Layer)
open Common.Hop (Weigh)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Common.Law (Calls Spends)
open Graupel.Proof.Sign.Boxed (calls_read calls_written calls_fresh)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Z β γ ρ σ κ : Type} {R : Q → Type} {V : Z → Type} (C : Caps) (E : Engine)

variable {k n : ℕ}

theorem tabled_reads (rows : Holder → Prog Q R (Rowed E)) : (tabled C E rows).Reads Sign.Call.isOra (fun _ => false) (·.1.1)
    (fun P => answering fun
      | .inl z => call (Sum.inr (Sum.inl z)) | .inr z => P.read (fun z => call (Sum.inr (Sum.inr z))) z) fun _ => 1 := by
  refine ⟨fun s x h => ?_, fun P x k h => ?_⟩ <;> rcases x with (z | z) | x | x
  case refine_1.ora.inl => rfl
  case refine_1.ora.inr => exact Functor.map_map ..
  case refine_2.ora.inl => exact ⟨le_rfl, fun _ => trivial⟩
  case refine_2.ora.inr => exact weigh_plant P (fun z => weigh_side (V := Sign.Top.Ans E) (Sum.inr z) le_rfl) z
  all_goals cases h
theorem tabled_first (rows : Holder → Prog Q R (Rowed E)) (mark : Q ⊕ Top → Bool) (n)
    (h : ∀ k, Calls mark ((rows k).via fun x => call (Sum.inl x) : Prog _ (Two R (Sign.Top.Ans E)) _) n) (i) :
    Calls mark ((tabled C E rows).first i) n :=
  drawn fun _ => drawn fun k => calls_le (m := 0) (h k) (fun _ => trivial) le_rfl
theorem tabled_shaped (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) :
    Shaped (tabled C E rows) Sign.Call.isOra (fun _ => false) (·.1.1) (fun _ => 1) (fun _ => True) 35 ∧
      ∀ B, Sends (fun _ => false) ((tabled C E rows).run B) 1 := by
  have a := planted_counts (R := R) C E (Sum.elim (fun _ => false) fun _ => true) 1 fun _ => le_rfl
  have b := planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine ⟨⟨⟨_, tabled_reads C E rows⟩, fun i => spends_of (P := fun _ => True) (Law.calls_mono (tabled_first C E rows _ 0
    (fun _ => Lock.calls_none (r := fun x => call (Sum.inl x)) (fun _ => calls_call _ le_rfl) _) i) (Nat.zero_le _)) (leaves_true _), fun x s h _ =>
    Sign.Counts.hosting (code := planted C E) (key := (·.2.1.pk)) (Inv := fun _ => True) a x h s (leaves_true _),
    fun o s _ => (a s.1).forges s.1.2.1.pk o s.2⟩, fun B =>
    (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tabled_reads C E rows)).1).2.1 B _ ?_⟩
  exact Lock.own_of (tabled C E rows) _ _ (fun _ => 0) 1 (fun i => Law.spends_of_calls (tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk x hx s.2)) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
    (fun o s k => Law.calls_mono ((b s.1).forges s.1.2.1.pk o s.2) (Nat.zero_le _)) B
end Graupel.Proof.Two.Sign
