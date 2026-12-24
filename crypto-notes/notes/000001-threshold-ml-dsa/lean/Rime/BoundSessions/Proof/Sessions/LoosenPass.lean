import Common.Hops.Proof.SolverShape
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Finset Shared.Games Common Rime.Tool
variable {ρ : Row} {W : World ρ.n} {c : Dealt.Call (Lower ρ W) ⊕ Cell ρ → Bool} {a b : ℕ}
section
variable (ha : ∀ z, (c (.inr z)).toNat ≤ a) (hb : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ b)
include ha in
theorem calls_tags (i k S n lab) : Law.Calls c (Masked.tags (W := W) (pairs i k) i S n lab) (ρ.n * (a + a)) := by
  have p (j u) : Law.Calls c (pairs (W := W) i k j u) a := calls_ite (calls_call _ (ha _)) (calls_pure _)
  refine calls_each fun j => calls_ite ?_ (calls_pure _)
  refine calls_add (p ..) fun _ => ?_
  split_ifs
  exacts [Law.calls_map.2 (p ..), Law.calls_map.2 (p ..), calls_pure _]
include hb in
theorem calls_below (x) (h : ¬ x.isOra) : Law.Calls c (below x) b := calls_call _ (hb x h)
include ha hb
theorem calls_request (i free k n x s) : Law.Calls c (request (W := W) i free k n x s) (4 * ρ.n * a + b) := by
  have one (y l) : Law.Calls c (below (.request i l free y)) (4 * ρ.n * a + b) :=
    Law.calls_mono (calls_below hb _ nofun) (Nat.le_add_left ..)
  cases x with
  | offer => rw [request]; exact Law.calls_map.2 (one ..)
  | commit u salt S hds => rw [request]; exact calls_ite (Law.calls_map.2 (one ..)) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [request]; split
    · refine calls_ite (calls_le (m := ρ.n * (a + a) + (ρ.n * (a + a) + 0)) (calls_below hb _ nofun) (fun r => ?_) (by nlinarith)) (calls_pure _)
      split
      · exact calls_add (calls_tags ha ..) fun _ => calls_add (calls_tags ha ..) fun _ => calls_pure _
      · exact calls_pure _
    · exact calls_pure _
  | sign u sd t =>
    rw [request]; split
    · exact Law.calls_mono (calls_add (calls_tags ha ..) fun _ => calls_ite (Law.calls_map.2 (calls_below hb _ nofun)) (calls_pure _))
        (by nlinarith)
    · exact calls_pure _
theorem calls_host (x s) (h : ¬ x.isOra) : Law.Calls c (host (W := W) x s) (4 * ρ.n * a + b) := by
  cases x with
  | s x => exact absurd rfl h
  | f y => exact absurd rfl h
  | request i l free y => exact Law.calls_map.2 (calls_request ha hb ..)
  | _ => exact Law.calls_map.2 (Law.calls_mono (calls_below hb _ nofun) (Nat.le_add_left ..))
theorem steps : (loosen ρ W).Steps Dealt.Call.isOra c (fun _ => True) (4 * ρ.n * a + b) :=
  ⟨fun _ => trivial, fun x s h _ => spends_of (calls_host ha hb x s h) (leaves_true _), fun _ _ _ => trivial⟩
end
def ans (_ : Unit) : (x : Dealt.Call (Upper ρ W)) → U ρ W x.Reply
  | .s x => below (.s x) | .f y => below (.f y) | .tries => pure none | .deal _ => pure none | .load .. => pure false
  | .name .. => pure () | .request .. => pure (none, [])
theorem reads : (loosen ρ W).Reads Dealt.Call.isOra Dealt.Call.isOra (fun _ => ()) ans id := by
  refine ⟨fun s x h => ?_, fun _ x k h => ?_⟩ <;> cases x <;> try cases h
  exacts [rfl, rfl, weigh_below rfl le_rfl, weigh_below rfl le_rfl]
theorem profile : (loosen ρ W).Profile Dealt.Call.isOra Dealt.Call.isOra id :=
  (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads).1
theorem mine (p : Prog (Dealt.Call (Upper ρ W)) Dealt.Call.Reply Dealt.Output) :
    ∀ s m, (loosen ρ W).Mine Dealt.Call.isOra (onBelow Dealt.Call.isOra) p s m := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun s m b _ => ih b s m
  | ask x k ih =>
    intro s m
    by_cases h : x.isOra
    · exact (if_pos h).mpr fun r => ih r s m
    · exact (if_neg h).mpr (Law.spends_of_calls (calls_host (a := 0) (b := 0) (fun _ => le_rfl)
        (fun y o => (congrArg Bool.toNat (eq_false_of_ne_true o)).le) x s h) (Nat.zero_le _) fun r j _ => ih r.1 r.2 j)
theorem passed (B : Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Upper ρ W)) Dealt.Call.Reply Dealt.Output) :
    (∀ v : Gains, v.Bounds Dealt.Call.isOra B → v.Bounds Dealt.Call.isOra ((loosen ρ W).run B)) ∧
    ∀ N, Sends Dealt.Call.isOra B N → Sends Dealt.Call.isOra ((loosen ρ W).run B) N := by
  have P := tools.passes _ _ _ _ _ _ _ _ (loosen ρ W) _ _ id profile
  refine ⟨fun v hv => ?_, fun N h => P.2.1 B N ((tools.owns _ _ _ _ _ _ _ _ _ _ _ B N h).2.1 (fun _ m => m) N
    ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩)⟩
  · have := P.1 ⟨⟨0, 0, fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩⟩⟩ B v 0 (fun i => mine (B i) _ _) hv
    simpa [Gains.under] using this
  · exact Law.spends_of_calls (calls_host (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) x s o)
      (by omega) fun _ j e => by omega
theorem leads (j : ℕ) (adds : Prop) :
    ShapedAbove (loosen ρ W) Dealt.Call.isOra Dealt.Call.isOra (fun _ => ()) (fun _ => True) id (4 * ρ.n) 1 j adds := by
  have s := steps (W := W) (c := Sum.elim Dealt.Call.isOra fun _ => true) (a := 1) (b := 0) (fun _ => le_rfl)
    fun y o => (congrArg Bool.toNat (eq_false_of_ne_true o)).le
  have s' := steps (W := W) (c := onBelow (!Dealt.Call.isOra ·)) (a := 0) (b := 1) (fun _ => le_rfl) fun _ _ => Bool.toNat_le _
  rw [mul_one, add_zero] at s; rw [mul_zero, zero_add] at s'
  refine ⟨ans, fun _ => True, reads, s, s', fun _ _ => trivial, fun _ => ⟨fun H _ code =>
    ⟨fun z => code _, fun _ z e => e, fun _ x h => .inl ?_⟩, fun y hy => ?_⟩⟩
  · cases x <;> try cases h
    exacts [⟨.s _, id, rfl, rfl, fun _ => rfl⟩, ⟨.f _, id, rfl, rfl, fun _ => rfl⟩]
  · cases y with
    | s x => exact ⟨.s x, rfl, rfl⟩
    | f y => exact ⟨.f y, rfl, rfl⟩
    | _ => cases hy
end Rime.BoundSessions.Loosen
