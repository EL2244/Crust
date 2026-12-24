import MoulinMajority.Model.AllKeys
import MoulinMajority.Proof.Reduction.TopBuilt
open Common.Hop MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common (Layer Nothing)
open Shared.Gauss.Core (calls_map calls_if)

def ansBare (t : Chain.Cover) : (x : Call) → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) x.Reply
  | .ora (.h y) => below (Chain.read t y)
  | .ora (.a rho) => call (Sum.inl (Call.ora (.a rho)))
  | .ora (.tie rid ω) => call (Sum.inl (Call.ora (.tie rid ω)))
  | .key _ => pure none
  | .under .. => pure none
theorem reads_bare (C : Caps) : (toBare C).Reads Call.isOra Call.isOra (·.2) ansBare id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x <;> first | rfl | cases h
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x
    · show Weigh Call.isOra k (below (Chain.read t y)) k
      unfold Chain.read; cases t y
      · exact ⟨rfl, le_rfl, fun _ => trivial⟩
      · trivial
    · exact weigh_below rfl le_rfl
    · exact weigh_below rfl le_rfl
    all_goals cases h
theorem calls_bare_use {c : Call ⊕ Empty → Bool} {k : ℕ} (hc : ∀ y, (c (.inl (.ora (.h y)))).toNat ≤ k) (C r pk T u x) :
    Law.Calls c (below (simulate C r pk T u x)) (k * 18) :=
  calls_via (calls_simulate ..) fun y => calls_call _ (by simpa using hc y)
theorem calls_bare {c : Call ⊕ Empty → Bool} {n k : ℕ} (C : Caps) (x : Call) (s) (hx : ¬ Call.isOra x)
    (hm : ∀ y, ¬ Call.isOra y → (c (.inl y)).toNat ≤ n)
    (hop : ∀ κ z, (c (.inl (.ora z))).toNat + (c (.inl (.under κ .publish))).toNat ≤ n)
    (hk : ∀ y, (c (.inl (.ora (.h y)))).toNat ≤ k) (hkn : k * 18 ≤ n) :
    Law.Calls c ((toBare C).host x s) n := by
  rcases x with z | cls | ⟨κ, x⟩
  · exact (hx rfl).elim
  · exact ⟨hm _ nofun, fun _ => trivial⟩
  · cases x with
    | seed j => cases j <;> exact ⟨hm _ nofun, fun _ => trivial⟩
    | publish =>
      refine ⟨hm _ nofun, fun v => ?_⟩
      dsimp only
      split
      · split_ifs
        · refine ⟨?_, fun _ => trivial⟩
          have := hop κ (.a (Seen.rho ‹_›)); omega
        · trivial
      · trivial
    | use u =>
      show Law.Calls c (match s.1[κ]? with
        | some k@{ live := some (pk, T), .. } => if Room C (s.1.map (·.attempts)) u then
          (fun | some x => (some x.1, s.1.set κ { k with attempts := x.2.1 }, x.2.2) | none => (none, s)) <$>
            below (simulate C k.cls.row pk T u (k.attempts, s.2))
          else pure (none, s)
        | _ => pure (none, s)) n
      split
      · split_ifs
        · exact Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_bare_use hk ..) hkn)
        · trivial
      · trivial
    | _ => exact ⟨hm _ nofun, fun _ => trivial⟩
theorem bare_profile : Profile := fun C =>
  ⟨⟨_, reads_bare C⟩,
    ⟨fun _ => trivial, fun x s h _ => Chain.spends_any (calls_bare (k := 1) C x s h
      (fun y e => by show (Call.isOra y).toNat ≤ 18; rw [Bool.eq_false_iff.2 e]; decide)
      (fun _ _ => Nat.le_of_ble_eq_true rfl) (fun _ => Bool.toNat_le _) (by norm_num)), fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x s h _ => Chain.spends_any (calls_bare (k := 0) C x s h
      (fun _ _ => Bool.toNat_le _) (fun _ _ => Nat.le_of_ble_eq_true rfl) (fun _ => Nat.le_of_ble_eq_true rfl)
      (by norm_num)), fun _ _ _ => trivial⟩⟩
end MoulinMajority.AllKeys
