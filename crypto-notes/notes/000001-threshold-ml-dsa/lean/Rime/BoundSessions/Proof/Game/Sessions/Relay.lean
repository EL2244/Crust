import Common.Hops.Proof.Eval
import Common.Hops.Proof.PassTop
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop.Pass (bounds_layer)

namespace Small
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
theorem calls_run (a : Q → Bool) (c : Q' → Bool) (w : ℕ) (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0)
    (host : ∀ x s, Law.Calls (onBelow c) (L.host x s) (w * (a x).toNat)) (last : ∀ b s, Law.Calls (onBelow c) (L.last b s) 0)
    {A : I → Prog Q R α} {n : ℕ} (h : ∀ i, Law.Calls a (A i) n) (i : I') : Law.Calls c (L.run A i) (w * n) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, Law.Calls a p n →
      Law.Calls (onBelow c) ((p.serve L.host s).bind fun r => L.last r.1 r.2) (w * n) := by
    induction p with
    | ret b => exact fun s _ _ => Law.calls_mono (last b s) (Nat.zero_le _)
    | draw p f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      exact Law.spends_of_calls (host x s) (Nat.mul_le_mul_left _ u.1) fun r m l =>
        Law.calls_mono (ih r.1 r.2 _ (u.2 _)) (by rw [Nat.mul_sub]; exact l)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Law.spends_of_calls (first i) (Nat.zero_le _) fun y m l =>
    Law.calls_mono (all _ _ _ (h _)) l))) _
theorem bounds_run (s₀ : L.σ) (o : Q → Bool) (o' : Q' → Bool) (pro : L.Profile o o' id)
    (first : ∀ i, Law.Calls (onBelow o') (L.first i) 0) (host : ∀ x s, ¬ o x → Law.Calls (onBelow o') (L.host x s) 0)
    (last : ∀ b s, Law.Calls (onBelow o') (L.last b s) 0) {A : I → Prog Q R α} {v : Gains} (h : v.Bounds o A) :
    v.Bounds o' (L.run A) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, L.Mine o (onBelow o') p s n := by
    induction p with
    | ret b => exact fun s _ => Law.calls_mono (last b s) (Nat.zero_le _)
    | draw p f ih => exact fun s n b _ => ih b s n
    | ask x f ih =>
      intro s n
      unfold Layer.Mine
      split_ifs with hx
      · exact fun r => ih r s n
      · exact Law.spends_of_calls (host x s hx) (Nat.zero_le _) fun r m _ => ih _ _ _
  exact bounds_layer (n₀ := 0) s₀ pro (fun i => Law.spends_of_calls (first i) le_rfl fun y m _ => all _ _ _) h
end

end Small

end Rime.BoundSessions.Model
