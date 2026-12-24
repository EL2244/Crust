import Refine.RangeKeys.Proof.Game.Rules
import RangeKeys.Proof.Compose
import RangeKeys.Proof.FullMore
/-! # The reduction keeps a quantum adversary quantum -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

open Refine.Nilas.Code (up)
open Common.Hop
variable {Y : Setting}

theorem calls_up' {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    Law.Calls (Sum.elim o fun _ : Empty => true) (up p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem small_code : Small Move.isPoint (Move.Reply (Y := Y)) :=
  small_of_kinds [Out, Dig × Cover Y.G, Bits × Op] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by
      cases x with
      | point z => cases z <;> simp [Open.point]
      | _ => cases hx
theorem passOn_point (z : Open Y) : ∃ y, ∃ e : Two Full.Move.Reply (fun _ : Empty => Unit) (Sum.inl y) = (Move.point z).Reply,
    passOn () (.point z) = .ask (Sum.inl y) fun v => .ret (cast e v) := by
  cases z <;> exact ⟨_, rfl, rfl⟩
theorem staysQuantum : StaysQuantum := fun Y E => by
  refine ⟨fun T a k grp x s hx => ?_, (layer E).σ, (layer E).ν, (layer E).first, (layer E).host, (layer E).last, ?_⟩
  · cases x with
    | point z => exact ⟨.ret (T z.point), trivial, rfl⟩
    | _ => cases hx
  have ready : _root_.RangeKeys.Compose.Ready (layer E) Move.isPoint Full.Move.isHash (fun _ => ()) (fun _ => True) passOn [] 1 (Y.f + 3) 1 := by
    refine ⟨fun k => max k 1, fun _ => True, rfl, le_rfl, ⟨fun s x hx => ?_, fun t x k hx => ?_⟩, ⟨fun i => trivial, fun x s hx _ => ?_,
      fun _ _ _ => trivial⟩, fun _ _ => trivial, ⟨fun z => z.elim, fun z => z.elim⟩, _root_.RangeKeys.Full.small_full,
      .inr (.inr ⟨fun t x hx => ?_, le_rfl⟩)⟩
    · cases x with
      | point z => cases z <;> rfl
      | _ => cases hx
    · cases x with
      | point z =>
        obtain ⟨y, c, e⟩ := passOn_point z
        rw [e]
        refine ⟨?_, le_max_left .., fun _ => trivial⟩
        cases z <;> cases e <;> rfl
      | _ => cases hx
    · rw [Bool.not_eq_true] at hx
      have c : Law.Calls (Sum.elim Full.Move.isHash fun _ : Empty => true) (up (keeping x s)) (Y.f + 3) :=
        calls_up' (Prog.Calls.map (f := fun v : x.Reply × Hall Y Local => (v.1, v.2, s.2)) (((by simpa [hx] using (relay_calls s.2.1 s.2.2 x s.1).1) : Prog.Calls Full.Move.isHash (relay s.2.1 s.2.2 x s.1)
          ((Y.f + 3) * x.isSent.toNat)).mono (by have := Bool.toNat_le x.isSent; calc (Y.f + 3) * x.isSent.toNat ≤ (Y.f + 3) * 1 := Nat.mul_le_mul_left _ this
            _ = Y.f + 3 := Nat.mul_one _))).law
      exact Law.spends_of_calls c le_rfl fun _ _ _ => trivial
    · cases x with
      | point z =>
        obtain ⟨y, c, e⟩ := passOn_point z
        refine .inr ⟨.inl y, c, ?_, e⟩
        cases z <;> cases e <;> rfl
      | _ => cases hx
  have : Nonempty (Forgery Y.G) := ⟨⟨Refine.Nilas.Code.keyOf (fun _ => Classical.ofNonempty) [], [], E, fun _ => [], [], []⟩⟩
  have e : toFull (Y := Y) E = (layer E).run := funext fun A => (run_layer E A).symm
  exact e ▸ ready.reduction small_code

end Refine.RangeKeys.Code
