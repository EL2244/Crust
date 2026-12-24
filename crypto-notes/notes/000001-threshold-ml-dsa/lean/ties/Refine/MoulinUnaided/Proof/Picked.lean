import Refine.MoulinUnaided.Statement.Online
import Common.Regularity.Proof.CellsBall
import Common.LowBits.Proof.Prog
/-! # Programs on a fixed function H, and what the pick gives -/
noncomputable section
namespace Refine.MoulinUnaided
open Common _root_.Moulin _root_.MoulinUnaided Finset
variable {H : Bytes → Out} {α β : Type}

theorem Gives.pure (a : α) : Gives H (pure a) a := rfl
theorem Gives.call (y : Bytes) : Gives H (call y) (H y) := rfl
theorem Gives.unique {p : Prog Bytes (fun _ => Out) α} {a b : α} (h : Gives H p a) (h' : Gives H p b) : a = b := by
  have e : (PMF.pure a).support = (PMF.pure b).support := by rw [← h, ← h']
  simpa using e
theorem Gives.bind {p : Prog Bytes (fun _ => Out) α} {f : α → Prog Bytes (fun _ => Out) β} {a b}
    (h : Gives H p a) (h' : Gives H (f a) b) : Gives H (p >>= f) b := by
  rw [Gives, LowBits.fixed_bind, h, PMF.pure_bind]; exact h'
theorem Gives.map {p : Prog Bytes (fun _ => Out) α} {a} (f : α → β) (h : Gives H p a) : Gives H (f <$> p) (f a) :=
  h.bind (f := fun a => Pure.pure (f a)) (.pure _)
theorem Gives.each : ∀ {n : ℕ} {f : Fin n → Prog Bytes (fun _ => Out) α} {a : Fin n → α},
    (∀ i, Gives H (f i) (a i)) → Gives H (each n f) a
  | 0, _, a, _ => by rw [show a = Fin.elim0 from funext (·.elim0)]; exact .pure _
  | n + 1, f, a, h => by
    refine (h 0).bind ((Gives.each fun i => h i.succ).bind ?_)
    rw [show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]
    exact .pure _

theorem gives_pick (A mu w) : Gives H (pick call A mu w)
    ((firstPassing fun j => sampleInBall (H (take 48 (H (hashPoint A mu w j))))).map fun j =>
      ⟨ranked A w j, take 48 (H (hashPoint A mu w j)), sampleInBall (H (take 48 (H (hashPoint A mu w j))))⟩) :=
  (Gives.each fun j => (Gives.call (hashPoint A mu w j)).map (take 48)).bind
    ((Gives.each fun _ => (Gives.call _).map sampleInBall).bind (.pure _))
/-- A pick is one of the 16 commitment hashes, with its challenge. -/
theorem pick_some {A mu w p} (h : Gives H (pick call A mu w) (some p)) :
    (∃ j, p.ct = take 48 (H (hashPoint A mu w j))) ∧ p.c = sampleInBall (H p.ct) := by
  obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 (h.unique (gives_pick A mu w)).symm
  have e1 := congrArg Moulin.Pick.ct e
  have e2 := congrArg Moulin.Pick.c e
  dsimp only at e1 e2
  exact ⟨⟨j, e1.symm⟩, by rw [← e1, ← e2]⟩
theorem pick_small {A mu w p} (h : Gives H (pick call A mu w) (some p)) (k : Fin 256) : |p.c k| ≤ 1 := by
  rw [(pick_some h).2]; exact Regularity.abs_sampleInBall_le _ k
end Refine.MoulinUnaided
