import Gyre.Records.Quantum.Proof.StaysAsks
/-! # Each term of Below is the advantage of a named circuit -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (played cca_same atMost_law)
open Gyre.Engine (stockLayer mlweLayer run_codeLayer run_stock run_mlwe euf_same mlwe_same atMost_of)
variable {p : Setup} {π : Primitives}

theorem forger_run [Inhabited π.sig.Sig] (i : Party p) (B : Client p.N π) : (forgerLayer i).run B = forger p.C B i := by
  funext vk
  rw [forgerLayer, run_codeLayer, bind_map_left]
  refine congrArg _ (funext fun z₀ => ?_)
  refine congrArg₂ (· >>= ·) (congrArg (fun h => Prog.serve h _ _) (funext fun x => funext fun u => ?_)) (funext fun r => rfl)
  cases x <;> rfl
theorem distinguisher_run (i : Tag π.seats) (l : Slot π) (B : Client p.N π) : (distinguisherLayer i l).run B = distinguisher p.C B i l := by
  funext x
  rw [distinguisherLayer, run_codeLayer, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun z₀ => ?_)
  rw [bind_map_left]
  rfl
theorem joins : Joins := by
  intro p π _ _ enc mat H E A NG N L a q d h caps ha W n m on cl B
  have sends : Sends Sum.isLeft A.shadow a := by
    unfold Sends
    rw [show (fun x : In p π ⊕ Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
  obtain ⟨so, sc, -⟩ := staysQuantum p π enc mat H E NG N L
  have as := asks p π enc mat H E A.shadow NG N L a ha
  refine ⟨fun g => ?_, fun g τ => ?_, fun i => ?_, fun i l => ?_⟩
  · have s := so g _ _ _ _ (stockLayer H E L pure) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (k : Online.Key) : Quantum.Same (Online.toStock W L (online enc mat H E g N A.shadow) k)
        (played (β' := Bytes × Sig) A (on g) (stockLayer H E L pure) n k) := by
      have := s.2 k; rw [run_stock] at this; exact this
    exact ⟨euf_same (W.mldsa true Stock.key L 55) _ e, s.1, fun k => atMost_of (as.1 g k) (e k)⟩
  · have s := so g _ _ _ _ (mlweLayer H E L false τ) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    exact ⟨mlwe_same _ _ fun x y => by have := s.2 (x, y); rwa [run_mlwe] at this, s.1⟩
  · have s := sc _ _ _ _ (forgerLayer i) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (k : π.sig.PK) : Quantum.Same (forger p.C B i k) (played A cl (forgerLayer i) m k) := by
      have := s.2 k; rw [forger_run] at this; simp only [Nat.one_mul] at this; exact this
    exact ⟨euf_same π.sig _ e, by simpa [m] using s.1, fun k => atMost_law (as.2.1 i k) (e k)⟩
  · have s := sc _ _ _ _ (distinguisherLayer i l) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (x : π.kem.EK × π.kem.CT × Key) : Quantum.Same (distinguisher p.C B i l x) (played A cl (distinguisherLayer i l) m x) := by
      have := s.2 x; rw [distinguisher_run] at this; simp only [Nat.one_mul] at this; exact this
    exact ⟨cca_same π.kem _ e, by simpa [m] using s.1, fun x => atMost_law (as.2.2 i l x) (e x)⟩
theorem byCircuits_of (hq : AgainstQuantum) : ByCircuits := by
  intro p π _ _ enc mat H E A NG N L a q d h hp hL caps ha W n m on cl
  obtain ⟨j₁, j₂, j₃, j₄⟩ := joins p π enc mat H E A NG N L a q d h caps ha
  have := hq p π enc mat H E A NG N L a q d h hp hL caps ha
  simp only [Below, linkTerms, fun g => (j₁ g).1, fun g τ => (j₂ g τ).1, fun i => (j₃ i).1, fun i l => (j₄ i l).1] at this
  exact this
theorem countSizes : CountSizes := by
  intro p a h hN hT ha hh
  have hb : busy p ≤ 2 ^ 25 := (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right hN 2) 2)).trans (by norm_num)
  have hs : spent p ≤ 2 ^ 37 + 2 ^ 30 := by unfold spent; omega
  have h₁ := Nat.mul_le_mul hs (Nat.add_le_add_right ha 2)
  have h₂ := Nat.mul_le_mul hb (Nat.add_le_add_right ha 2)
  rw [hT]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
end Gyre.Records.Typed.Lifted
