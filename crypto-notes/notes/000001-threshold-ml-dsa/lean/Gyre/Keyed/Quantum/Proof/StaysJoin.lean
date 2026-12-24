import Gyre.Keyed.Quantum.Proof.StaysAsks
import Gyre.Engine.Proof.QuantumStock
/-! # Each term of Below is the advantage of a named circuit -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog Quantum
variable {p : Setup} {π : Primitives}

theorem forger_run [Inhabited π.sig.Sig] (i : Party p) (B : Client p.N π) : (forgerLayer i).run B = forger p.C B i := by
  funext vk
  rw [forgerLayer, run_codeLayer, bind_map_left]
  refine congrArg _ (funext fun z₀ => ?_)
  refine congrArg₂ (· >>= ·) (congrArg (fun h => Prog.serve h _ _) (funext fun x => funext fun u => ?_)) (funext fun r => rfl)
  cases x <;> rfl
theorem distinguisher_run (i l : Party p) (B : Client p.N π) : (distinguisherLayer i l).run B = distinguisher p.C B i l := by
  funext x
  rw [distinguisherLayer, run_codeLayer, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun z₀ => ?_)
  rw [bind_map_left]
  rfl
theorem cca_same {Q : Type} {R : Q → Type} {K : Type} [Fintype K] [Nonempty K] (kem : Kem Q R K) (E : Env Q R)
    {D D' : kem.EK × kem.CT × K → Prog (Q ⊕ kem.CT) (Two R fun _ => Option K) Prop} (e : ∀ x, Quantum.Same (D x) (D' x)) :
    kem.cca E D = kem.cca E D' := by
  unfold Kem.cca
  dsimp only
  congr 1 <;> exact Prog.Same.pr (Prog.Same.right _ fun k => Prog.Same.right _ fun c => Prog.Same.right _ fun u => Prog.Same.via (e _) _) E
theorem atMost_law {Q α : Type} {R : Q → Type} {c : Q → Bool} {P P' : Prog Q R α} {n : ℕ} (hP : Law.Calls c P n)
    (e : Quantum.Same P P') : AtMost c P' n := fun σ h s y hy => by
  rw [← e] at hy
  obtain ⟨m, hm⟩ := lawWith_inv_calls (Inv := fun m (u : σ × ℕ) => u.2 + m ≤ n) (fun x u m l i r hr => by
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    show u.2 + (c x).toNat + (m - (c x).toNat) ≤ n
    omega) hP (s := (s, 0)) (by simp) y hy
  omega
theorem joins : Joins := by
  intro p π _ enc mat H E A NG N L a q d h caps ha W n m on cl B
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
  intro p π _ enc mat H E A NG N L a q d h hp hT hr he hL caps ha W n m on cl
  obtain ⟨j₁, j₂, j₃, j₄⟩ := joins p π enc mat H E A NG N L a q d h caps ha
  have := hq p π enc mat H E A NG N L a q d h hp hT hr he hL caps ha
  simp only [Below, fun g => (j₁ g).1, fun g τ => (j₂ g τ).1, fun i => (j₃ i).1, fun i l => (j₄ i l).1] at this
  exact this
theorem countSizes : CountSizes := by
  intro p a h hN ha hh
  have hb : busy p = 5832 := by rw [busy, hN]; norm_num
  rw [hb, hN]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
end Gyre.Keyed.Typed.Lifted
