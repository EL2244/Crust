import Graupel.Proof.SignCoreGrow
import Graupel.Proof.SignTopBuilt
open Common.Hop Graupel.Lock
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (tools)
open Common (onBelow Sends Layer Nothing)
open Common.Hop (Weigh)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Common.Law (Calls Spends)
open Graupel.Proof.Sign.Boxed (calls_read calls_written calls_fresh calls_arm)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q α : Type} {R : Q → Type} (C : Caps) (E : Engine)

variable (make : GeneratorSeed → Prog Q R (Streams × E.Block))
theorem marking_use (mark : Q ⊕ Mid → Bool) (d) (h : ∀ z, (mark (.inr z)).toNat ≤ d) (k) :
    Counts (real C E (γ := Batch) (ρ := Dig) (fun z => call (Sum.inr (Sum.inl z))) (marking C E make k).ora
      (fun _ _ _ => pure none) k.1) mark d (33 * d) (35 * d) :=
  real_counts (fun z => show Calls mark (call (Sum.inr (Sum.inl z)) : Prog _ (Two R Mid.Ans) _) d from ⟨h _, fun _ => trivial⟩)
    (more := fun _ _ _ => pure none) (fun _ _ _ => trivial) le_rfl _
theorem locking_counts (mark : Lock.Call (setup C E) ⊕ Empty → Bool) (d e w) (h : ∀ z, (mark (.inl (.oracle z))).toNat ≤ d)
    (m : ∀ x, ¬ x.isOracle → (mark (.inl x)).toNat ≤ e) (l : 6 * d + e ≤ w) (k) : Counts (locking C E k) mark d (e + d) w := by
  have up (z : Inner) : Calls mark (call (Sum.inl (Call.oracle (S := setup C E) z)) : Prog _ (LockReply C E) _) d :=
    ⟨h z, fun _ => trivial⟩
  exact ⟨fun s => calls_read s up, fun _ _ _ => Law.calls_mono (calls_fresh ..) (Nat.zero_le _), fun _ _ _ _ => trivial,
    fun x mu b s => calls_add (p := call (Sum.inl (Call.challenge ..))) (calls_call _ (m _ (by simp [Call.isOracle])))
      fun _ => calls_written s up k x mu b _ _, fun x _ _ _ => calls_le (p := call (Sum.inl (Lock.Call.lock ..))) (m := d)
      (calls_call _ (m _ (by simp [Call.isOracle]))) (fun _ => Law.calls_map.2 (calls_covered up ..)) (by omega), by omega, by omega⟩
theorem start_small {κ β : Type} (k : κ) : Small C (k, (Tries.start : Tries β), fun _ => none) := ⟨by simp, Nat.zero_le _⟩
theorem simulating_shaped {o' c} (up last) (w : ∀ z k, Weigh o' k (up z) (c k))
    (h : ∀ z, Calls (Sum.elim o' fun _ => true) (up z) 1) (l : ∀ o s, Calls (Sum.elim o' fun _ => true) (last o s) 18) :
    Shaped (simulating C E (R := R) (α := α) up last) Call.isOra o' (·.2.2) c (Small C) 18 := by
  refine ⟨⟨fun set => answering (reading up set), fun s x h => ?_, fun T x k h => ?_⟩, fun _ k _ => start_small C k,
    fun x s hx i => Counts.hosting (code := simulated C E up) (key := (·.pk)) (Inv := Small C) (simulated_counts h le_rfl) x hx s
      (leaves_mono (serve_grows (simulated_writes C E up s.1) ..) fun r g => g.small i), fun o s _ => l o s⟩ <;>
    rcases x with z | x | x <;> try cases h
  exacts [Functor.map_map .., weigh_reading T (w · k) z]
end Graupel.Proof.Sign
