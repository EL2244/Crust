import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Whole.Coins.Marking
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common Shared.Gauss
open Shared.Gauss.Top (Owed)
variable {ι L Z β γ I Q α T : Type} {V : Z → Type} {R : Q → Type}

abbrev Cell (ι L : Type) := ι × ℕ × L × PMF ℕ
abbrev Numbered (ι L : Type) (V : Z → Type) := Prog (Cell ι L ⊕ Z ⊕ Empty) (Two (fun _ => ℕ) (Two V Nothing))
theorem value_mem (p : PMF β) (n : ℕ) : value p n ∈ p.support := by
  unfold value; split
  · next h => exact h.choose_spec.1
  · exact p.support_nonempty.some_mem
theorem Marks.spends {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {p' : Keyed ι L V β} (h : Marks p p') {n : ℕ} {P : β → Prop}
    (hp : Law.Spends (Sum.elim (fun _ => false) fun _ => true) p n fun y _ => P y) (k : ι → ℕ) :
    Law.Spends (Sum.elim (fun _ => false) fun _ => true) (p'.serve ((number ι L).inner V) k) n fun y _ => P y.1 := by
  induction h generalizing n k with
  | ret b => exact hp
  | ask z _ ih => exact ⟨hp.1, fun r => ih r (hp.2 r) k⟩
  | fresh p _ ih => exact fun b hb => ih b (hp b hb) k
  | keyed p c l _ ih => exact ⟨Nat.zero_le _, fun r => ih _ (hp _ (value_mem p r)) _⟩
  | cut p q f _ ih =>
    exact ih (fun a ha b hb => hp _ ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, (PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩⟩)) k
def moved (p : Prog (Empty ⊕ Z) (Two Nothing V) β) : Numbered ι L V β := (raise p).via fun z => call (Sum.inr (Sum.inl z))
theorem Marks.plain {q : Prog (Empty ⊕ Z) (Two Nothing V) β} {f : β → γ} {p' : Keyed ι L V γ} (h : Marks (f <$> q) p') {n : ℕ}
    (hq : Weigh (fun _ => false) 1 q n) (k : ι → ℕ) :
    p'.serve ((number ι L).inner V) k = (fun b => (f b, k)) <$> moved q := by
  induction q generalizing n p' with
  | ret b => cases h; rfl
  | draw p g ih => exact hq.elim
  | ask y g ih =>
    rcases y with e | z
    · exact e.elim
    · cases h with
      | ask _ h => exact congrArg (Prog.ask (Sum.inr (Sum.inl z))) (funext fun r => ih r (h r) (hq.2 r))
theorem weigh_moved {q : Prog (Empty ⊕ Z) (Two Nothing V) β} {k n : ℕ} (h : Weigh (fun _ => false) k q n) :
    Weigh (fun _ => false) k (moved (ι := ι) (L := L) q) n := by
  induction q generalizing n with
  | ret b => trivial
  | draw p g ih => exact h
  | ask y g ih =>
    rcases y with e | z
    · exact e.elim
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Marking.owed {Γ : Game I R α} (m : Marking ι L Γ) {o : Q → Bool} {data : Γ.σ → T} {fits c w e}
    (h : Owed Γ o (fun _ => false) data fits c w e) : Owed m.solver o (fun _ => false) (data ·.1) fits c w e := by
  obtain ⟨ans, Inv, φ, r, u, f⟩ := h
  refine ⟨fun t x => moved (ans t x), fun s => Inv s.1, fun s => φ s.1, ⟨fun s x hx => ?_, fun t x k hx => weigh_moved (r.weigh t x k hx)⟩,
    ⟨fun i => ?_, fun x s hx hs => ?_, fun a s hs => ?_⟩, fun s => f s.1⟩
  · have := (r.host s.1 x hx ▸ m.marks.2.1 x s.1 : Marks _ _).plain (r.weigh _ x 1 hx) s.2
    exact (congrArg (_ <$> ·) this).trans (Functor.map_map ..)
  · exact Law.spends_map.2 (m.marks.1.spends (P := fun y => Inv y.2 ∧ φ y.2 ≤ e) (u.first ()) _)
  · exact Law.spends_map.2 ((m.marks.2.1 x s.1).spends (P := fun y => Inv y.2 ∧ φ y.2 ≤ φ s.1 + e) (u.host x s.1 hx hs) _)
  · exact Law.calls_bind.2 (((m.marks.2.2 a s.1).spends (P := fun _ => True) (Law.calls_iff.1 (u.last a s.1 hs)) _).imp
      fun _ _ _ => trivial)
end MoulinUnaided.Whole.Draws
