import Runs.End
/-! The quantum bound with calls in superposition counted apart. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Join Processor
open Problems (Y)
open OnProgram (entry fine)

def Hybrid {X : Type} (run : X → Exec) (off : X → Cmd → Nat) (red : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → QRed) : Prop :=
  ∀ strong G A x (q s k n : Nat) (e : Rat), 0 < e → Quant.Plain A → A.Budget (fun c => off c.2 c.1) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (fun _ => 0) 1 s → s ≤ q → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isSign) 0 n → let c := all q k n
    succ run strong (A.den fun U => (lift U).mapQ (·, x)) ≤ lsum (List.range k) (fun g =>
      (1 + e) * ((1 + 1 / 2 ^ 60) * (red G A g).den.adv strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 396 +
        (c : Rat) ^ 3 / 2 ^ 448) + (1 + 1 / e) * (s : Rat) ^ 2 / 2 ^ 254)
theorem hybrid_leaky : Hybrid (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduceQ := fun strong G A x q s k n e he hP _ hq hs l hk hn => by
  have h := through_bud (fun _ _ a => (a, ())) hP hq hs hk hn
  rw [Leaky.J.wins_unit, ← through_id, through_den _ x fun _ _ => rfl]
  refine Rat.le_trans (Leaky.J.to_one strong _ (den_budget _ (Join.lift_free fun _ => rfl) h.make)) (lsum_le fun g _ => ?_)
  show Processor.wins Leaky.step1 {} _ (Leaky.one _ g) ≤ _
  rw [Leaky.J.one_den]
  exact Leaky.J.key_quantum (Leaky.J.bud_one h g) (by unfold all; omega) (by unfold all; omega) strong he
theorem hybrid_binary {X : Callee Bool Entry} (hX : Plays (signer entry) entry X) :
    Hybrid X (unfit (signer entry) entry) (reduceMQ entry (binShows entry)) := fun strong G A x q s k n e he hP h0 hq hs l hk hn => by
  have h := through_bud (toMachine (binShows entry)) hP hq hs hk hn
  have hB := fun i => (OnBinary.carried i).1
  refine Rat.le_trans (to_program fine hB hX _ _ (Free.den_free x h0)) ?_
  rw [through_den _ x fun _ _ => rfl]
  refine Rat.le_trans (to_keys (fine_opened fine) strong _ (den_budget _ (Join.lift_free fun _ => rfl) h.make)) (lsum_le fun g _ => ?_)
  rw [one_den]
  exact key_quantum (h.one (fine_opened fine) g) (by unfold all; omega) (by unfold all; omega) strong he
end MlDsa.Signer
