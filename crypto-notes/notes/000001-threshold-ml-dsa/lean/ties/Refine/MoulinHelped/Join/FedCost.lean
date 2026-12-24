import Common.Hops.Proof.ToolsHold
import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Game
open Common.Hop MoulinHelped
/-! # What the relay costs

The relay answers a call of an oracle with that call, and a message with at most two messages and two calls of oracles. -/
noncomputable section
namespace Refine.Helped.Fed
open Classical Function Shared.Games Common
open Common (Layer Sends Gains onBelow)
variable {G : Setup} {α β γ Q : Type} {R : Q → Type}

theorem calls_free {c : Q → Bool} {x : Q} {f : R x → Prog Q R γ} {n : ℕ} (hx : c x = false) (h : ∀ r, Law.Calls c (f r) n) :
    Law.Calls c (Prog.ask x f) n := ⟨by simp [hx], fun r => by simpa [hx] using h r⟩
theorem calls_one {c : Q → Bool} {x : Q} {f : R x → Prog Q R γ} {n : ℕ} (h : ∀ r, Law.Calls c (f r) n) :
    Law.Calls c (Prog.ask x f) (n + 1) :=
  ⟨by cases c x <;> simp, fun r => Law.calls_mono (h r) (by cases c x <;> simp)⟩
theorem calls_ret {c : Q → Bool} {a : γ} {n : ℕ} : Law.Calls c (Prog.ret a : Prog Q R γ) n := trivial
theorem calls_below {c : Q → Bool} {p : Prog Q R γ} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onBelow (Z := Empty) c) (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Empty) (Two R Nothing) _)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

variable (k : Kit G)
theorem relayed_ora (x : Call G) (s) : Law.Calls ByteMove.isOra (relayed k x s) 2 := by
  obtain ⟨n, l⟩ := s
  cases x <;> simp only [relayed, Law.map_eq, bind, pure, call, Prog.bind, Option.elim] <;>
    repeat' first
      | exact calls_ret | (refine calls_free rfl fun _ => ?_) | (refine calls_one fun _ => ?_) | split | simp only [Prog.bind]
theorem relayed_msgs (x : Call G) (s) : Law.Calls (!ByteMove.isOra ·) (relayed k x s) 2 := by
  obtain ⟨n, l⟩ := s
  cases x <;> simp only [relayed, Law.map_eq, bind, pure, call, Prog.bind, Option.elim] <;>
    repeat' first
      | exact calls_ret | (refine calls_free rfl fun _ => ?_) | (refine calls_one fun _ => ?_) | split | simp only [Prog.bind]

theorem relay_profile : (relay k α).Profile Call.isOra ByteMove.isOra id := by
  rintro (z | f | _ | _ | _ | _ | _) s hx <;> simp [Call.isOra] at hx
  · exact ⟨call (Sum.inl (ByteMove.ora z)), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · exact ⟨call (Sum.inl (ByteMove.fn f)), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem relay_own {c : ByteMove G → Bool} (hc : ∀ x s, Law.Calls c (relayed k x s) 2) {A : Adversary G α} {M : ℕ}
    (hM : Sends Call.isOra A M) : (relay k α).Own Call.isOra (onBelow c) A (2 * M) :=
  (tools.owns _ _ _ _ _ _ _ _ (relay k α) Call.isOra (onBelow c) A M hM).2.1 (fun _ m => 2 * m) _
    ⟨fun _ => le_rfl, fun x s m _ => Law.spends_of_calls (calls_below (hc x s)) (by omega) fun _ _ h => by omega,
      fun _ _ _ => trivial⟩
/-- The relay's attacker sends at most two messages for a message. -/
theorem relay_sends {A : Adversary G α} {M : ℕ} (hM : Sends Call.isOra A M) : Sends ByteMove.isOra ((relay k α).run A) (2 * M) :=
  (tools.passes _ _ _ _ _ _ _ _ (relay k α) Call.isOra ByteMove.isOra id (relay_profile k)).2.1 A _ (relay_own k (relayed_msgs k) hM)
/-- Gains pass through the relay, which adds at most two calls for a message. -/
theorem relay_gains {A : Adversary G α} {M : ℕ} {v : Gains} (hv : v.Bounds Call.isOra A) (hM : Sends Call.isOra A M) :
    (v.under id (2 * M)).Bounds ByteMove.isOra ((relay k α).run A) :=
  (tools.passes _ _ _ _ _ _ _ _ (relay k α) Call.isOra ByteMove.isOra id (relay_profile k)).1 ⟨({}, [])⟩ A v _
    (relay_own k (relayed_ora k) hM) hv
/-- The relay's attacker calls the oracles at most n + 2 M times. -/
theorem relay_calls {A : Adversary G α} {n M : ℕ} (hn : ∀ i, Law.Calls Call.isOra (A i) n) (hM : Sends Call.isOra A M) (i) :
    Law.Calls ByteMove.isOra ((relay k α).run A i) (n + 2 * M) := by
  have mine (p : Prog (Call G) Call.Reply α) : ∀ n M s, Law.Calls Call.isOra p n → Law.Calls (!Call.isOra ·) p M →
      (relay k α).Mine (fun _ => false) (onBelow fun x => !!ByteMove.isOra x) p s (n + 2 * M) := by
    induction p with
    | ret a => exact fun _ _ _ _ _ => trivial
    | draw p f ih => exact fun n M s h h' b hb => ih b n M s (h b hb) (h' b hb)
    | ask x f ih =>
      intro n M s h h'
      have e : (fun x : ByteMove G => !!x.isOra) = ByteMove.isOra := funext fun x => Bool.not_not _
      have a1 := h.1; have a2 := h'.1
      unfold Layer.Mine
      rw [if_neg Bool.false_ne_true]
      have w : Law.Calls ByteMove.isOra (relayed k x s) (if x.isOra then 1 else 2) := by
        split
        · rcases x with z | f | _ | _ | _ | _ | _ <;> first | exact calls_one fun _ => calls_ret | simp_all [Call.isOra]
        · exact relayed_ora k x s
      refine Law.spends_of_calls (calls_below (e ▸ w)) ?_ fun r m l =>
        Pass.mine_mono (ih r.1 _ _ r.2 (h.2 r.1) (h'.2 r.1)) ?_
      all_goals cases hx : x.isOra <;> simp [hx] at a1 a2 ⊢ <;> first | omega | (simp [hx] at l; omega)
  have := Pass.sends_layer (L := relay k α) (o := fun _ => false) (o' := fun x => !ByteMove.isOra x) (c := id) (A := A)
    (fun _ _ h => nomatch h) (m := n + 2 * M) (fun i => mine (A i) n M _ (hn i) (hM i)) i
  simpa only [Bool.not_not] using this
end Refine.Helped.Fed
