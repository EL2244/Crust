-- Counterpart under static corruption: `MoulinHelped.Proof.TopCallsProfiles`.
import MoulinHelped.Adaptive.Static.Proof.Top
import MoulinHelped.Adaptive.Static.Proof.TopCallsFirst
import MoulinHelped.Adaptive.Static.Proof.TopCallsHost
open MoulinMajority.IdealSigner MoulinHelped.Adaptive.Sim
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open MoulinHelped.Adaptive.Fast.Top
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_sample calls_one weigh_below)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {α : Type}

section
variable {e : Call → Bool} {A B : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha hb
theorem counts_sim : (Sim.hooks : Hooks G OverIdeal).Counts e A (32 * B) where
  lift p n h := calls_boxed ha h
  leaves p P h := leaves_via h
  wide h := by
    show Law.Calls e (if h then pure 0 else viaIdeal drawWideMask) 0
    split
    · trivial
    · have := calls_boxed ha (Law.calls_map.2 (calls_sample (n := 0) _) : Law.Calls (fun _ => true) drawWideMask 0)
      rwa [Nat.mul_zero] at this
  before r x s hs := spends_before ha hb r x s hs
  pad r f x s hs := spends_pad ha hb r f x s hs
theorem spends_sim_host (x : Move G) (z : GameState G) (hz : z.1.Oks ∧ z.2.Tame) :
    Law.Spends e (host (mode Sim.hooks firstCommit) x z) (A * 1024 + 32 * B) fun y _ => y.2.1.Oks ∧ y.2.2.Tame :=
  spends_host (counts_sim ha hb) firstCommit (F := 8 * B) (fun w r κ hr => calls_first hb w r κ hr) (by omega) x z hz
omit hb in
theorem calls_last (o : Win) (s : State G) : Law.Calls e (Sim.last o s) A := by
  cases o with
  | forged _ _ _ => trivial
  | key _ _ => trivial
  | shareModP _ _ => trivial
  | shareModQ no x =>
    simp only [Sim.last]
    cases s.stored[no]? with
    | none => trivial
    | some y =>
      have := calls_boxed ha (calls_one (c := fun _ => true) (Ora.a y.2.1.rho))
      rw [Nat.mul_one] at this
      exact Law.calls_map.2 this
end
theorem spends_lowered {c : Call ⊕ Empty → Bool} {p : OverIdeal α} {n : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends (fun y => c (.inl y)) p n P) : Law.Spends c (lowered p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem steps_sim {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulator G).Steps Move.isOra c (fun z => z.1.Oks ∧ z.2.Tame) w where
  first _ := calm_init
  host x s _ hs := spends_lowered (spends_up (spends_sim_host (e := fun y => c (.inl y)) ha hb x s hs) hw
    fun _ _ _ h _ => h)
  last o s _ := Law.calls_iff.2 (spends_lowered (Law.calls_iff.1 (Law.calls_mono (calls_last (e := fun y => c (.inl y)) ha o s.2)
    (by omega))))
def ansSim (_ : Unit) : (x : Move G) → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) x.Reply
  | .online (.ora z) => call (Sum.inl (Call.ora z))
  | .online .look => pure ([], [], [])
  | .online (.next ..) => pure .quiet
  | .online (.sign ..) => pure .quiet
  | .online (.fastSign ..) => pure .quiet
  | .online (.fastNext ..) => pure .quiet
  | .online (.peek ..) => pure .other
  | .look => pure ([], 0)
  | .start .. => pure .quiet
  | .reply .. => pure .quiet
  | .abort _ => pure .quiet
theorem reads_sim : (simulator G).Reads Move.isOra Call.isOra (fun _ => ()) ansSim id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · cases x with
    | online y => cases y <;> first | rfl | cases h
    | _ => cases h
  · cases x with
    | online y => cases y <;> first | exact weigh_below rfl le_rfl | cases h
    | _ => cases h
theorem profiles : Profiles := fun G => ⟨⟨ansSim, reads_sim⟩, _,
  steps_sim (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
  steps_sim (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)⟩
end MoulinHelped.Adaptive
