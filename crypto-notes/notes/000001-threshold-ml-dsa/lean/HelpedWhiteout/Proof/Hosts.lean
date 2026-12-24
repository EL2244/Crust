import HelpedWhiteout.Proof.Pass
import HelpedWhiteout.Proof.PassSim
/-! # The calls of the reductions -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function HelpedWhiteout.Pass
variable {G : Setting} {w q n : ℕ} {I Q α σ : Type} {R : Q → Type}
namespace Pass

theorem beside_hashes (h : (x : Q) → σ → PMF (R x × σ)) {p : Flurry.Beside R α} (hp : Law.Calls Sum.isLeft p n) (s : σ) :
    Law.Calls (fun _ => true) (Flurry.beside h p s) n := by
  refine Law.calls_map.2 (Law.calls_mono (calls_serve (k := 1) (fun x s => ?_) hp s) (one_mul _).le)
  cases x
  exacts [Law.calls_map.2 (calls_one _), calls_sample _]
theorem toMlwe_hashes (M : Flurry.Machine) {D : Flurry.Hinted Prop} (h : ∀ A t, Law.Calls Sum.isLeft (D A t) n) (a b) :
    Law.Calls (fun _ => true) (M.toMlwe D a b) n := fun _ _ => beside_hashes M.answer (h ..) _
theorem deferred_hashes (ρ : Flurry.Row) {D : Nonces.Player I α} {A t} (h : Law.Calls Sum.isLeft (D A t) n) :
    Law.Calls Sum.isLeft (Nonces.deferred ρ D A t) n := by
  refine Law.calls_map.2 (Law.calls_mono (calls_serve (k := 1) (fun x s => ?_) h _) (one_mul _).le)
  rcases x with y | i | ⟨i, c⟩
  exacts [Law.calls_map.2 (calls_one _), Law.calls_map.2 (calls_sample _), calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) trivial]
theorem apart_hashes (ρ : Flurry.Row) {D : Nonces.Player I α} {A t} (h : Law.Calls Sum.isLeft (D A t) n) (s) :
    Law.Calls (fun _ => true) (Nonces.apart ρ D s A t) n := by
  refine Law.calls_mono (calls_via (k := 1) (deferred_hashes ρ h) fun x => ?_) (one_mul _).le
  cases x
  exacts [calls_one _, Law.calls_map.2 (calls_sample _)]
/-- The counts for any caller of the sessions with `q` oracle calls and `n` requests. -/
theorem caller_calls {B : Sessions.Caller G w} (h : ∀ i, Law.Calls Sessions.Call.isAsk (B i) q) (s : Sends Sessions.Call.isAsk B n)
    {m : ℕ} (l : q + 2 * n + 7 * w ≤ m) (a1 a2 a t) : Law.Calls (fun _ => true) (Sessions.toKey a1 a2 B a t) m ∧
    Law.Calls (fun _ => true) (Sessions.toSis B a t) m ∧ Law.Calls Sum.isRight (Sessions.player Sessions.won B a.2 t) n := by
  have hashes (α : Type) (E A t) : Law.Calls Sum.isLeft (Sessions.player (α := α) E B A t) m :=
    Law.calls_mono (Sessions.calls_player (a := 1) (e := 0) (fun y => by cases y <;> exact le_rfl) (.inr rfl) h s E A t) (by omega)
  exact ⟨toMlwe_hashes _ (fun A t => deferred_hashes G.row (hashes _ _ A t)) a t, fun _ _ => apart_hashes _ (hashes _ _ a.2 t) _,
    Sessions.Plan.asks G w n B s _ _ a.2 t⟩
end Pass
theorem hosts : Hosts := fun G _ => ⟨desk_profile _, outer_profile _, fun _ => Sessions.sim_profile, fun q qS _ s h =>
  caller_calls (front_asks s h) (front_sends s) (by unfold hashes Sessions.mine; nlinarith [Nat.zero_le (G.N * (requests G qS + 1))])⟩
end HelpedWhiteout
