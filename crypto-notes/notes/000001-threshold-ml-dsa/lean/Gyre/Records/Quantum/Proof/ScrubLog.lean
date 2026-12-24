import Gyre.Records.Quantum.Proof.ScrubBase
/-! # A run reads its list of digests as a set

Honest code only adds to the list, the host reads it only to see whether it clashes, and the rule for winning asks only for entries. So two lists with the same entries
give the same chance of a win. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Function Prog
open Finset hiding val
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted.Scrub (val val_seq val_le_one Close close_read close_guess close_each fills)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

/-- The two lists have the same entries. -/
def LogEq (l l' : Log p π) : Prop := ∀ e, e ∈ l ↔ e ∈ l'
theorem LogEq.clash {l l' : Log p π} (e : LogEq l l') : Clash l ↔ Clash l' := by simp only [Clash, e _]
theorem LogEq.split {l l' : Log p π} (e : LogEq l l') (z : Seeds p.N π) (m : Mem p π) : Split z m l ↔ Split z m l' := by
  simp only [Split, Released, e _]
theorem LogEq.append {l l' : Log p π} (e : LogEq l l') (k : Log p π) : LogEq (k ++ l) (k ++ l') := fun a => by
  simp only [List.mem_append, e a]

section Code
variable (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π)
theorem serve_append' (c : Code p π α) (b : Book p.N π) (k l : Log p π) : c.serve (hostL z ν inlaid m) (b, k ++ l) =
    (fun y => (y.1, y.2.1, y.2.2 ++ l)) <$> c.serve (hostL z ν inlaid m) (b, k) := by
  induction c using Prog.induction_do generalizing b k with
  | hp a => rfl
  | hs β q f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases x with x | x
    · simp only [hostL, bind_map_left, ih]
    · have e (v) : logOf x v (k ++ l) = logOf x v k ++ l := by cases x <;> rfl
      simp only [hostL, bind_map_left, e, ih]
theorem serve_append (c : Code p π α) (b : Book p.N π) (l : Log p π) : c.serve (hostL z ν inlaid m) (b, l) =
    (fun y => (y.1, y.2.1, y.2.2 ++ l)) <$> c.serve (hostL z ν inlaid m) (b, []) := serve_append' z ν inlaid m c b [] l
theorem inside_append (c : Code p π α) (k l : Log p π) : inside z ν inlaid m (logged c (k ++ l)) =
    (fun y => ((y.1.1, y.1.2 ++ l), y.2)) <$> inside z ν inlaid m (logged c k) := by
  rw [inside_hostL, inside_hostL, serve_append', Functor.map_map, Functor.map_map]
end Code

variable (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem tail_append (n x M o m sid e) (k l : Log p π) : dealTail g z ω enc n x M o m sid e (k ++ l) =
    (fun y => (y.1, y.2.1, y.2.2 ++ l)) <$> dealTail g z ω enc n x M o m sid e k := by
  simp only [dealTail, inside_append, _root_.map_bind, Functor.map_map]
variable [Inhabited π.kem.EK]
theorem moveAt_append (mv : Move p π) (m : Mem p π) (l : Log p π) : moveAt g z ω enc mat Γ H E mv m l =
    (fun y => (y.1, y.2.1, y.2.2 ++ l)) <$> moveAt g z ω enc mat Γ H E mv m [] := by
  rcases moveAt_cases enc mat Γ H E mv m with ⟨n, M, a, o, x, -, -, h⟩ | ⟨-, h⟩
  · rw [h, h, dealAt_tail, dealAt_tail, ← List.nil_append l, inside_append, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨⟨_ | y, k⟩, b⟩
    · rfl
    · exact tail_append g z ω enc n x M o _ y.1 y.2 k l
  · rw [h, h, otherAt, otherAt, ← List.nil_append l, inside_append, Functor.map_map, Functor.map_map]; rfl
/-- One step of the host on two lists with the same entries is one program, whose two lists again have the same entries. -/
theorem host_logEq (x : In p π ⊕ Move p π) (m : Mem p π) {l l' : Log p π} (e : LogEq l l') :
    ∃ B : Tabs p π ((Two In.Out (fun _ => Sent p π) x × Mem p π) × Log p π),
      host g z ω enc mat Γ H E x (m, l) = (fun y => (y.1.1, y.1.2, y.2 ++ l)) <$> B ∧
      host g z ω enc mat Γ H E x (m, l') = (fun y => (y.1.1, y.1.2, y.2 ++ l')) <$> B := by
  rcases x with x | mv
  · refine ⟨(fun y => ((y.1, y.2.1), [])) <$> host g z ω enc mat Γ H E (.inl x) (m, []), ?_, ?_⟩ <;>
      simp only [host_read, Functor.map_map, List.nil_append]
  · have st {l l' : Log p π} (e : LogEq l l') (m : Mem p π) : Stop z (m, l) ↔ Stop z (m, l') := or_congr_left e.clash
    by_cases hc : Stop z (m, l)
    · exact ⟨pure (({}, m), []), host_stop _ _ _ _ _ _ _ _ mv hc, host_stop _ _ _ _ _ _ _ _ mv ((st e m).1 hc)⟩
    · refine ⟨(fun y => if Stop z (y.2.1, y.2.2 ++ l) then (({}, { m with book := y.2.1.book }), y.2.2) else ((y.1, y.2.1), y.2.2)) <$>
        moveAt g z ω enc mat Γ H E mv m [], ?_, ?_⟩
      · rw [host_move _ _ _ _ _ _ _ _ mv hc, moveAt_append, Functor.map_map, Functor.map_map]
        refine congrArg (· <$> _) (funext fun y => ?_)
        unfold settle; dsimp only; split <;> rfl
      · rw [host_move _ _ _ _ _ _ _ _ mv (mt (st e m).2 hc), moveAt_append, Functor.map_map, Functor.map_map]
        refine congrArg (· <$> _) (funext fun y => ?_)
        unfold settle; simp only [st (e.append y.2.2)]; split <;> rfl
theorem run_logEq (g' : Stage) (NG N : ℕ) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (m : Mem p π)
    {l l' : Log p π} (e : LogEq l l') (U) :
    val law₂ (A.serve (host g z ω enc mat Γ H E) (m, l)) (fun y => Common.ind (Wins g' z H E NG N y.1 y.2)) U ≤
      val law₂ (A.serve (host g z ω enc mat Γ H E) (m, l')) (fun y => Common.ind (Wins g' z H E NG N y.1 y.2)) U := by
  induction A using Prog.induction_do generalizing m l l' U with
  | hp a =>
    simp only [val, serve_pure, lawWith_pure, mean_pure, Wins, e.clash, e.split]; rfl
  | hs β q f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, val_seq]
    exact mean_mono _ fun r _ => ih _ m e _
  | hc x f ih =>
    obtain ⟨B, h, h'⟩ := host_logEq g z ω enc mat Γ H E x m e
    simp only [serve_seq, serve_call, h, h', bind_map_left, val_seq]
    exact mean_mono _ fun r _ => ih _ _ (e.append _) _
end Gyre.Records.Typed.Lifted.Scrub
