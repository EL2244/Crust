import Gyre.Band.Records.Quantum.Proof
import Gyre.Band.Engine.Main
import Gyre.Records.Quantum.Proof.StaysJoin
/-! # The solvers with wide masks are circuits around the adversary's own -/
noncomputable section
namespace Gyre.Band.Records.Lifted
open Common Classical Finset Gyre.Records Gyre.Records.Typed Gyre.Records.Typed.Lifted Quantum
open Gyre.Engine (euf_same atMost_of reduce_eq)
open Gyre.Keyed (Key Nil closed Digest Long)
open Gyre.Keyed.Typed.Lifted (played law_serve cca_same atMost_law)
open Gyre.Keyed.Typed.Lifted.Busy (closed')
open Gyre.Band.Engine (band)

theorem staysQuantum : StaysQuantum := fun p π _ _ enc mat H E NG N L =>
  ⟨fun g => (online_frugal enc mat H E band Band.Engine.ask g N).stays, client_stays enc mat H E band NG N,
    (Engine.Main.staysQuantum p H E 0 N).2.2 L, (Typed.Lifted.staysQuantum p π enc mat H E NG N L).2.2.2.2⟩
theorem asks : Asks := by
  intro p π _ _ enc mat H E 𝒜 NG N L a ha B
  have lead {Q α β : Type} {R : Q → Type} {o : Q → Bool} (c : Prog Empty Nil α) {f : α → Prog Q R β} {n} (h : ∀ a, Law.Calls o (f a) n) :
      Law.Calls o (closed c >>= f) n := Law.calls_bind.2 (Law.spends_of_calls (closed' c 0).law (Nat.zero_le _) fun a m l => Law.calls_mono (h a) l)
  refine ⟨fun g => Band.asksOnce' _ L N _ (starts_banded enc mat H E g N 𝒜), fun i vk => lead _ fun z => ?_, fun i l x => lead _ fun z => lead _ fun y => ?_⟩
  · refine (Law.calls_map (f := fun r : _ × _ × Option (Bytes × π.sig.Sig) => r.2.2.getD ([], default))).2 ?_
    refine Law.calls_mono (law_serve (k := 1) (fun x s => .map (calls_serveWith true false _ _ _ (fun j m => ?_) (fun _ _ => .pure _ _) x _))
      (client_keys enc mat H E true false band NG N 𝒜 ha _) _) (by simp)
    exact .ite (closed' _ _) (.ite (.pure _ _) (.call_one _))
  · refine Law.calls_map.2 ?_
    refine Law.calls_mono (law_serve (o' := Sum.isRight) (k := 1) (fun x s => calls_serveWith false true _ _ _ (fun j m => closed' _ _)
      (fun _ _ => .ite (.map (.call_one _)) (.pure _ _)) x s) (client_keys enc mat H E false true band NG N 𝒜 ha _) _) (by simp)
theorem joins : Joins := by
  intro p π _ _ enc mat H E A NG N L a q d h caps ha W n m on cl B S
  have sends : Sends Sum.isLeft A.shadow a := by
    unfold Sends
    rw [show (fun x : Typed.In p π ⊕ Typed.Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
  obtain ⟨so, sc, -⟩ := staysQuantum p π enc mat H E NG N L
  have as := asks p π enc mat H E A.shadow NG N L a ha
  refine ⟨fun g => ?_, fun i => ?_, fun i l => ?_⟩
  · have s := so g _ _ _ _ S (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (k : Online.Key) : Quantum.Same (toStock W L (banded enc mat H E g N A.shadow) k)
        (played (β' := Bytes × Sig) A (on g) S n k) := by
      have := s.2 k; rw [Band.Engine.run_stock] at this; exact this
    exact ⟨euf_same (W.mldsa true Stock.key L 55) _ e, s.1, fun k => atMost_of (as.1 g k) (e k)⟩
  · have s := sc _ _ _ _ (forgerLayer i) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (k : π.sig.PK) : Quantum.Same (forger p.C B i k) (played A cl (forgerLayer i) m k) := by
      have := s.2 k; rw [forger_run] at this; simp only [Nat.one_mul] at this; exact this
    exact ⟨euf_same π.sig _ e, by simpa [m] using s.1, fun k => atMost_law (as.2.1 i k) (e k)⟩
  · have s := sc _ _ _ _ (distinguisherLayer i l) (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
    have e (x : π.kem.EK × π.kem.CT × Key) : Quantum.Same (distinguisher p.C B i l x) (played A cl (distinguisherLayer i l) m x) := by
      have := s.2 x; rw [distinguisher_run] at this; simp only [Nat.one_mul] at this; exact this
    exact ⟨cca_same π.kem _ e, by simpa [m] using s.1, fun x => atMost_law (as.2.2 i l x) (e x)⟩
theorem joinsHigh_of (high : FromHighBits) : JoinsHigh := by
  intro p π _ _ enc mat H E A NG N L a q d h r pre R fair hL caps ha W n on B S
  have sends : Sends Sum.isLeft A.shadow a := by
    unfold Sends
    rw [show (fun x : Typed.In p π ⊕ Typed.Move p π => !x.isLeft) = Sum.isRight from funext fun x => by cases x <;> rfl]; exact ha
  obtain ⟨so, -, -⟩ := staysQuantum p π enc mat H E NG N L
  obtain ⟨b, c⟩ := high p π enc mat H E A.shadow NG N L a r pre R _ _ _ _ fair hL
    (by unfold collisions collisionBound; positivity) (by positivity) (by positivity)
    (by unfold Typed.Lifted.chains chainBound; positivity) (meets_shadow A caps ha)
  have s (g) := so g _ _ _ _ S (inferInstanceAs (IsEmpty Empty)) A q d h a caps sends
  have e (g) (k : Online.Key) : Quantum.Same (LowBits.reduce W pre R r (toStock W L (banded enc mat H E g N A.shadow)) k)
      (played (β' := Bytes × Sig) A (on g) S n k) := by
    have := (s g).2 k; rw [Band.Engine.run_stock] at this
    have z := reduce_eq H E pre R r (toStock W L (banded enc mat H E g N A.shadow)) k
    exact z ▸ this
  refine ⟨?_, fun g => ⟨(s g).1, fun k => atMost_of (c g k) (e g k)⟩⟩
  have : ∀ g, W.euf65 false L (LowBits.reduce W pre R r (toStock W L (banded enc mat H E g N A.shadow))) =
      W.euf65 false L (played (β' := Bytes × Sig) A (on g) S n) := fun g => euf_same (W.mldsa false Stock.key L 55) _ (e g)
  simp only [← this]
  exact b
end Gyre.Band.Records.Lifted
