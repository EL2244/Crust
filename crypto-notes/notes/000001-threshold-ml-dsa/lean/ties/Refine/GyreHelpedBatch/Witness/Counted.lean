import Refine.GyreHelpedBatch.Witness.PlayPublic
import Refine.GyreHelpedBatch.Witness.PlayStep
import Refine.GyreHelpedBatch.Witness.HashedSigns
import Refine.GyreHelpedBatch.Statement.Play.Oracle
import GyreHelped.Engine.Witness.Relay.Counts
/-! # The counts of the games on the code are met by forgers that make moves -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Classical Finset Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query
open _root_.GyreHelped.Engine.Witness (Prg relayKey relayKey_calls card_first)
variable {c : Scene} (w : Engine.Witness.Own c.p lock) (r : Run c.p)

theorem key_counts : (relayKey GyreHelped.expand slots w r).Calls (· matches .coin _) 21 ∧
    (relayKey GyreHelped.expand slots w r).Calls (· matches .oracle _) 0 ∧
    (relayKey GyreHelped.expand slots w r).Calls (fun | .keygen (.inl j) _ => decide (j ∈ c.p.first) | _ => false) 1 := by
  refine ⟨(relayKey_calls (a := 1) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp),
    (relayKey_calls (a := 0) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp),
    (relayKey_calls (a := 0) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) r
      (fun _ => rfl) fun _ _ => rfl).mono ?_⟩
  refine le_trans (le_of_eq ?_) (card_first (p := c.p))
  rw [card_eq_sum_ones, ← filter_mem_eq_inter.trans (univ_inter c.p.first), sum_filter]
  simp only [mul_zero, add_zero]
  exact sum_congr rfl fun j _ => by by_cases h : j ∈ c.p.first <;> simp [h]
theorem then_calls {Q α β γ : Type} {R : Q → Type} {o : Q → Bool} {o' : Move c.p lock → Bool} {g : (mv : Move c.p lock) → Prog Q R mv.Reply}
    {q : Prg c.p lock α} {u : Prog Q R β} {m n : ℕ} (out : γ) (hg : ∀ mv, (g mv).Calls o (o' mv).toNat) (hq : q.Calls o' m) (hu : u.Calls o n) :
    ((q.via g >>= fun _ => u) >>= fun _ => pure out).Calls o (m + n) :=
  Prog.Calls.bind_le (b := 0) (((Prog.Calls.via (k := 1) (fun mv => by rw [one_mul]; exact hg mv) hq).mono (by omega)).bind fun _ => hu)
    (fun _ => trivial) le_rfl

theorem Witness.asks_calls (o : Ask c → Bool) (l : List (Ask c)) : (Witness.asks l).Calls o l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine Prog.Calls.bind_le (b := l.length) ((Prog.Calls.call a).mono (Bool.toNat_le _)) (fun _ => ?_) (by simp [add_comm])
    exact ih.bind_le (b := 0) (fun _ => True.intro) le_rfl
/-- **The forger of `played` and `played_three` is within counts**: those of the relay and the length of its list. -/
theorem Witness.counted (l : List (Ask c)) (out : Run c.p × Bytes × Bytes) :
    Bounds (((relayKey GyreHelped.expand slots w r).via Witness.pass >>= fun _ => Witness.asks l) >>= fun _ => pure out)
      (21 + l.length) (0 + l.length) (0 + l.length) (1 + l.length) (0 + l.length) (0 + l.length) := by
  obtain ⟨a, b, d⟩ := key_counts w r
  refine ⟨then_calls out ?_ a (asks_calls ..), then_calls out ?_ b (asks_calls ..), then_calls out ?_ (.none _ 0) (asks_calls ..),
    then_calls out ?_ d (asks_calls ..), then_calls out ?_ (.none _ 0) (asks_calls ..), then_calls out ?_ (.none _ 0) (asks_calls ..)⟩
  all_goals
    intro mv
    unfold Witness.pass
    split
    · exact (Prog.Calls.call _).mono (by cases mv <;> first | exact le_rfl | (rename_i x _ _; cases x <;> exact le_rfl))
    · trivial
/-- **A forger of the game on the public call is within counts**: it relays a key generation and makes one public call. -/
theorem Witness.public_counted (f : Public.First c) (out : Run c.p × Bytes × Bytes) :
    Public.Bounds (((relayKey GyreHelped.expand slots w r).via Witness.passOn >>= fun _ =>
      call (R := Public.Query.Reply) (.inr f)) >>= fun _ => pure out) (21 + 0) (0 + 0) (0 + 0) (1 + 0) (0 + 0) (0 + 0) := by
  obtain ⟨a, b, d⟩ := key_counts w r
  refine ⟨then_calls out ?_ a (.call_zero rfl 0), then_calls out ?_ b (.call_zero rfl 0), then_calls out ?_ (.none _ 0) (.call_zero rfl 0),
    then_calls out ?_ d (.call_zero rfl 0), then_calls out ?_ (.none _ 0) (.call_zero rfl 0), then_calls out ?_ (.none _ 0) (.call_zero rfl 0)⟩
  all_goals
    intro mv
    unfold Witness.passOn
    split
    · exact (Prog.Calls.call _).mono (by cases mv <;> first | exact le_rfl | (rename_i x _ _; cases x <;> exact le_rfl))
    · trivial

theorem Hashed.Witness.asks_calls (o : Hashed.Query c → Bool) (l : List (Hashed.Query c)) : (Hashed.Witness.asks l).Calls o l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine Prog.Calls.bind_le (b := l.length) ((Prog.Calls.call a).mono (Bool.toNat_le _)) (fun _ => ?_) (by simp [add_comm])
    exact ih.bind_le (b := 0) (fun _ => True.intro) le_rfl
/-- **The forgers of `Hashed.Witness.played` and `shown_keys` are within counts.** -/
theorem Hashed.Witness.counted (l : List (Hashed.Query c)) (out : Run c.p × Bytes × Bytes) :
    Hashed.Bounds ((Hashed.Witness.relay c r >>= fun _ => Hashed.Witness.asks l) >>= fun _ => pure out)
      (0 + l.length) (21 + l.length) (0 + l.length) (1 + l.length) (0 + l.length) (0 + l.length) := by
  obtain ⟨a, -, d⟩ := key_counts (Play.Witness.own c) r
  refine ⟨then_calls out ?_ (.none _ 0) (asks_calls ..), then_calls out ?_ a (asks_calls ..), then_calls out ?_ (.none _ 0) (asks_calls ..),
    then_calls out ?_ d (asks_calls ..), then_calls out ?_ (.none _ 0) (asks_calls ..), then_calls out ?_ (.none _ 0) (asks_calls ..)⟩
  all_goals
    intro mv
    unfold Hashed.Witness.pass
    split
    · exact (Prog.Calls.call _).mono (by cases mv <;> first | exact le_rfl | (rename_i x _ _; cases x <;> exact le_rfl))
    · trivial
end Refine.GyreHelpedBatch.Play
