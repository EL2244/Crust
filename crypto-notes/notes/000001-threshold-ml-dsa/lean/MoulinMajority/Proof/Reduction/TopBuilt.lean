import Moulin.Proof.Chain.TopBuilt
import MoulinMajority.Model.Reduction
open Common.Hop Shared.Gauss Shared.Gauss.Core Moulin.Proof.Chain
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common
open Common (Nothing)
open Shared.Gauss.Core (calls_map calls_recompute calls_if leaves_any leaves_ite leaves_via leaves_mono)
attribute [local irreducible] least moved first
variable {α : Type}

section Hash
variable {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
include h
theorem calls_use (C r s pk u t) : Law.Calls c (use C H r s pk u t) 34 := by
  cases u with
  | block no a => simp only [use]; exact calls_if (fun _ _ _ _ => trivial) trivial
  | commit no i m Wq =>
    simp only [use]; split
    · exact calls_if (calls_add (n := 2) (m := 32) (calls_digest h ..) fun _ =>
        calls_add (m := 0) (calls_steer h ..) fun _ => trivial) trivial
    · trivial
  | test no i x => trivial
  | release no i => trivial
end Hash
theorem calls_step (C x k) : Law.Calls (fun _ => true) (step C x k) 34 := by
  cases x with
  | mask j rid => simp only [step]; exact calls_if (fun _ _ => trivial) trivial
  | seed j => simp only [step]; split; exacts [fun _ _ => trivial, trivial]
  | sums j => simp only [step]; split; exacts [⟨by simp, fun _ _ _ => trivial⟩, trivial]
  | publish => simp only [step]; split; exacts [⟨by simp, fun _ _ _ => trivial⟩, trivial]
  | use u => simp only [step]; split; exacts [Core.calls_map _ (calls_use (fun _ => calls_one _) ..), trivial]
theorem calls_answer (C x l) : Law.Calls (fun _ => true) (answer C (step C) x l) 34 := by
  cases x with
  | ora z => exact Core.calls_map _ (Law.calls_mono (calls_one _) (by omega))
  | key cls => simp only [answer]; exact calls_if (fun _ _ => trivial) trivial
  | under κ x => simp only [answer]; split; exacts [Core.calls_map _ (calls_step ..), trivial]
theorem calls_below {c : IdealSigner.Call ⊕ Empty → Bool} {p : Box.X α} {n k : ℕ} (h : Law.Calls (fun _ => true) p n)
    (l : ∀ z, (c (.inl (.ora z))).toNat ≤ k) : Law.Calls c (below p) (k * n) :=
  calls_via h fun z => calls_call _ (by simpa using l z)
theorem calls_moves {Q : Type} {R : Q → Type} {c : Q → Bool} (C ω x k) : Law.Calls c (keygenFree (R := R) C ω x k) 0 := by
  cases x with
  | mask j rid => simp only [keygenFree]; exact calls_if (fun _ _ => trivial) trivial
  | seed j =>
    simp only [keygenFree]; split
    · refine Core.calls_map _ ?_; cases (if j = 0 then ω else none); exacts [fun _ _ => trivial, trivial]
    · trivial
  | sums j => simp only [keygenFree]; split; exacts [fun _ _ => trivial, trivial]
  | publish => trivial
  | use u => trivial
theorem calls_core {c : Ask ⊕ Box.Ora → Bool} {n : ℕ} (C x s) (hx : ¬ IdealSigner.Call.isOra x)
    (l : ∀ y, ¬ Ask.isOra y → (c (.inl y)).toNat ≤ n) : Law.Calls c ((keyFree C).host x s) n := by
  obtain ⟨A, ω, k⟩ := s
  rcases x with z | cls | ⟨_ | κ, x⟩
  · exact (hx rfl).elim
  · trivial
  · rcases k with _ | k
    · cases x <;> first | trivial | exact ⟨l _ nofun, fun _ => trivial⟩
    · cases x with
      | use u => exact ⟨l _ nofun, fun _ => trivial⟩
      | publish =>
        simp only [keyFree]; split
        · exact ⟨l _ nofun, fun | some _ => fun _ _ => trivial | none => trivial⟩
        · trivial
      | _ => exact Core.calls_map _ (Law.calls_mono (calls_moves ..) (Nat.zero_le _))
  · cases k <;> trivial

theorem calls_simulate (C r pk T u x) : Law.Calls (fun _ => true) (simulate C r pk T u x) 18 := by
  obtain ⟨t, set⟩ := x
  cases u with
  | block no a => simp only [simulate]; exact calls_if (fun _ _ => trivial) trivial
  | commit no i m Wq =>
    simp only [simulate]; split
    · refine calls_if (calls_add (n := 2) (m := 16) (calls_digest (calls_read _) ..) fun _ =>
        calls_add (n := 0) (m := 16) (calls_sample _) fun _ =>
        calls_add (n := 16 * 1) (m := 0) (calls_each fun _ => Core.calls_map _ (calls_read ..)) fun c =>
          calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) ?_ fun _ => trivial) trivial
      cases first c; exacts [fun _ _ => trivial, trivial]
    · trivial
  | test no i x => simp only [simulate]; split; exacts [fun _ _ => trivial, trivial]
  | release no i => simp only [simulate]; split; exacts [calls_if (fun _ _ => trivial) trivial, trivial]
theorem calls_reply (C x s) : Law.Calls (fun _ => true) (reply (simulate C) x s) 18 := by
  cases x with
  | hashCall y => exact Core.calls_map _ (Law.calls_mono (calls_read ..) (by omega))
  | publish cls rho => trivial
  | use u => simp only [reply]; split; exacts [Core.calls_map _ (calls_simulate ..), trivial]

theorem simulate_grows (C r pk T u x) : Leaves (fun v => ∀ y ∈ v, Grows C x y.2) (simulate C r pk T u x) := by
  obtain ⟨t, set⟩ := x
  cases u with
  | block no a => simp only [simulate]; exact leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact .inl ⟨rfl, rfl⟩) fun _ => nofun
  | commit no i m Wq =>
    simp only [simulate]; split
    · refine leaves_ite (fun l => leaves_bind (leaves_digest ..) fun mu e => leaves_any _ fun _ => leaves_any _ fun _ =>
        leaves_any _ fun _ => leaves_any _ fun _ => ?_) fun _ => nofun
      rintro _ ⟨⟩; exact .inr ⟨l, mu, _, _, _, _, e, rfl, rfl⟩
    · exact nofun
  | test no i x => simp only [simulate]; split; exacts [fun _ => by rintro _ ⟨⟩; exact .inl ⟨rfl, rfl⟩, nofun]
  | release no i =>
    simp only [simulate]; split
    exacts [leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact .inl ⟨rfl, rfl⟩) fun _ => nofun, nofun]
theorem reply_grows (C x s) : Leaves (fun v => v.2.A = s.A ∧ v.2.T = s.T ∧
    Grows C (s.tries, s.set) (v.2.tries, v.2.set)) (reply (simulate C) x s) := by
  cases x with
  | hashCall y => exact leaves_map _ fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | publish cls rho => simp only [reply]; split_ifs <;> exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | use u =>
    simp only [reply]; split
    · exact leaves_bind (simulate_grows ..) fun
        | none, _ => ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
        | some y, h => ⟨rfl, rfl, h y rfl⟩
    · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
theorem reply_small (C x s) (h : Chain.Small C s) : Leaves (fun v => Chain.Small C v.2) (reply (simulate C) x s) := by
  refine leaves_mono (reply_grows C x s) fun v ⟨_, _, g⟩ => ?_
  rcases g with ⟨a, b⟩ | ⟨l, mu, r, A, wt, o, -, a, b⟩ <;> dsimp only at a b <;> unfold Chain.Small <;> rw [a, b]
  · exact h
  · refine ⟨(put_small ..).trans ((add_le_add h.1 le_rfl).trans (le_of_eq ?_)), l⟩
    simp only [List.length_cons]; push_cast; ring

def ansOne (_ : Unit) : (x : IdealSigner.Call) → Prog (IdealSigner.Call ⊕ Empty) (Two IdealSigner.Call.Reply Nothing) x.Reply
  | .ora z => call (Sum.inl (IdealSigner.Call.ora z)) | .key _ => pure none | .under .. => pure none
def ansCore (d : Mat × Omega) : (x : IdealSigner.Call) → Prog (Ask ⊕ Box.Ora) (Two Ask.Reply Box.Ora.Ans) x.Reply
  | .ora (.h y) => call (Sum.inl (Ask.hashCall y))
  | .ora (.a rho) => if rho = rhoOf d.2 then pure d.1 else call (Sum.inr (Box.Ora.a rho))
  | .ora (.tie rid ω) => call (Sum.inr (Ora.tie rid ω))
  | .key _ => pure none | .under .. => pure none
theorem reads_one (C κ) : (oneKey C κ).Reads IdealSigner.Call.isOra IdealSigner.Call.isOra (fun _ => ()) ansOne id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_below rfl le_rfl | cases h
theorem reads_core (C) : (keyFree C).Reads IdealSigner.Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) ansCore (max · 1) := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x <;> first | rfl | cases h
    simp only [keyFree, ansCore]; split_ifs <;> rfl
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x
    · exact weigh_below rfl (le_max_left ..)
    · exact weigh_if trivial (weigh_side _ (le_max_right ..))
    · exact weigh_side _ (le_max_right ..)
    all_goals cases h
theorem profiles : Profiles := by
  intro C
  refine ⟨fun κ => ⟨⟨_, reads_one C κ⟩, ⟨fun _ => trivial, fun x s h _ => spends_any ?_, fun _ _ _ => trivial⟩,
      ⟨fun _ => trivial, fun x s h _ => spends_any ?_, fun _ _ _ => trivial⟩⟩,
    ⟨_, reads_core C⟩,
    ⟨fun _ _ _ => trivial, fun x s h _ => spends_any (calls_core C x s h fun y e => by cases y <;> first | exact (e rfl).elim | exact le_rfl), fun _ _ _ => trivial⟩,
    ⟨fun _ _ _ => trivial, fun x s h _ => spends_any (calls_core C x s h fun y _ => Bool.toNat_le _), fun _ _ _ => trivial⟩,
    ⟨fun s x h => ?_, fun t x k h => ?_⟩, ⟨fun i => small_start .., fun x s h hs => ?_, fun a s _ => ?_⟩,
    ⟨fun s x h => ?_, fun t x k h => ?_⟩, ⟨fun i => small_start .., fun x s h hs => ?_, fun a s _ => ?_⟩⟩
  · rcases x with z | cls | ⟨j, x⟩
    · exact (h rfl).elim
    · exact calls_if ⟨Nat.zero_le _, fun _ => trivial⟩ (calls_below (k := 1) (calls_answer ..) fun _ => le_rfl)
    · exact calls_if ⟨Nat.zero_le _, fun _ => trivial⟩ (calls_below (k := 1) (calls_answer ..) fun _ => le_rfl)
  · rcases x with z | cls | ⟨j, x⟩
    · exact (h rfl).elim
    · exact calls_if ⟨le_rfl, fun _ => trivial⟩ (Law.calls_mono (calls_below (k := 0) (calls_answer ..) fun _ => le_rfl) (by omega))
    · exact calls_if ⟨le_rfl, fun _ => trivial⟩ (Law.calls_mono (calls_below (k := 0) (calls_answer ..) fun _ => le_rfl) (by omega))
  · cases x <;> first | exact Hop.via_map .. | cases h
  · cases x <;> first | exact weigh_plain (plain_read ..) | cases h
  · exact spends_of (Core.calls_through _ (fun _ => calls_one _) (calls_reply ..)) (leaves_via _ (reply_small C x s hs))
  · exact Core.calls_through _ (fun _ => calls_one _) (Law.calls_mono (calls_ending ..) (by omega))
  · cases x <;> first | exact Hop.via_map .. | cases h
  · cases x <;> first | exact weigh_upper .. | cases h
  · exact spends_of (Core.calls_through _ (fun _ => calls_one _) (calls_reply ..)) (leaves_via _ (reply_small C x s hs))
  · refine Core.calls_through _ (fun _ => calls_one _) ?_
    split
    · exact Core.calls_map _ (Law.calls_mono (calls_recompute (calls_read _) ..) (by omega))
    · trivial
end MoulinMajority.Reduction
