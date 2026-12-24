import Gyre.Async.Witness.Chance.Base
import Gyre.Async.Witness.Chance.ChanceRun
import Gyre.Async.Witness.Strong.Base
open Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Base.Cover Gyre.Async.JoinRun.Kg Gyre.Async.Game.Wit Classical Filter

section
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)}
theorem held_enc {y} (hy : y ∈ p.keysIn u c σ) {b} (hb : b ∈ y.2) : ∃ m, b = p.enc m := by
  obtain ⟨⟨s, st, pub⟩, -, e⟩ := List.mem_filterMap.1 hy
  cases st <;> cases e
  obtain ⟨w, -, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨fact, -, hb⟩ := List.mem_filterMap.1 hb
  split at hb
  · split at hb
    · exact ⟨_, (Option.some.inj hb).symm⟩
    · cases hb
  · cases hb
def plainOut : Forgery := ⟨[0], take 48 0, 0, fun _ => false⟩
theorem plainOut_verify (k : Key) :
    (Arith.verify (fun x => pure ((0 : Bytes → Common.Out) x)) k.rho k.A k.t plainOut : Coin.P Bool) = pure true := by
  simp only [Arith.verify, Arith.recompute, plainOut, Pi.zero_apply]
  simp [infNorm]
theorem plainOut_hints : Circuit.hints plainOut.h ≤ 55 := by simp [Circuit.hints, plainOut]
variable (he : ∀ m, p.enc m = []) {y} (hy : y ∈ p.keysIn u c σ)
include he hy
theorem plainOut_forged : forged (fun x => pure ((0 : Bytes → Common.Out) x)) (p.keysIn u c σ) plainOut = pure true := by
  obtain ⟨b, e, hb⟩ := Coupling.forged_iff 0 plainOut (p.keysIn u c σ)
  rw [e, hb.2 ⟨y, hy, ⟨plainOut_verify _, plainOut_hints⟩, fun h => let ⟨m, e⟩ := held_enc hy h; nomatch e.trans (he m)⟩]
theorem plainOut_strong : Strong.Forged p u 0 c σ plainOut := by
  refine ⟨y, hy, Strong.valid_of (plainOut_verify _) plainOut_hints, ?_⟩
  rintro ⟨s, r, pub, rd, -, -, -, h⟩
  have e := congrArg Forgery.msg (Strong.eq_only h)
  rw [Strong.only_msg, he] at e
  exact nomatch e
end

theorem occurs_of : Ran → Occurs := by
  let _ := Pick.zero
  rintro ⟨n, g, k, acts, σ, run, y, hy, hn⟩
  let _ := Fintype.ofFinite (GaloisField q 48)
  have he : ∀ m, (capped n g k).enc m = [] := fun _ => rfl
  have near : Tendsto (cut ones) atTop (Cover.near ones) := by
    have h := cut_near ones_lies.fixed
    rwa [show plain ones = ones from funext fun x => by cases x <;> rfl] at h
  refine ⟨capped n g k, 0, 0, fun _ => script plainOut acts, acts.length, capped_ok n g k, fun _ => rfl,
    script_bounded _ _, ?_⟩
  generalize capped n g k = p at run hy he ⊢
  filter_upwards [near.eventually (run_loc p 0 pub0 ones 0 0 0 acts .init).ev] with S e
  rw [run] at e
  obtain ⟨σ', run', e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  rw [← e] at hy
  have pos {last} := played_pos p 0 0 S (u := pub0) (f := plainOut) (last := last) rfl run'
  have fails {ok : Public → Ctx Fq _ ℕ → State ℕ _ → Key → Bytes → Prop} (h : ∀ u c σ k, ¬ ok u c σ k [0]) :
      0 < Coin.Pr (Approval.fails p 0 0 S (fun _ => script plainOut acts) ok) :=
    pos (last := fun u c σ f => pure (decide (∃ y ∈ p.keysIn u c σ,
      Arith.verify (fun x => pure ((0 : Bytes → Common.Out) x)) y.1.rho y.1.A y.1.t f = pure true ∧
        Circuit.hints f.h ≤ 55 ∧ ¬ ok u c σ y.1 f.msg)))
      (congrArg pure (decide_eq_true ⟨y, hy, plainOut_verify _, plainOut_hints, h _ _ _ _⟩))
  refine ⟨pos (last := fun u c σ f => heldKey (fun x => pure ((0 : Bytes → Common.Out) x)) (p.keysIn u c σ) f)
      (congrArg pure (List.any_eq_true.2 ⟨y, hy, by simpa using hn⟩)),
    pos (last := fun u c σ f => forged (fun x => pure ((0 : Bytes → Common.Out) x)) (p.keysIn u c σ) f)
      (plainOut_forged he hy),
    pos (last := fun u c σ f => pure (decide (Strong.Forged p u 0 c σ f)))
      (congrArg pure (decide_eq_true (plainOut_strong he hy))), fails ?_, fails ?_⟩
  · rintro u c σ k ⟨s, i, m, js, ⟨-, -, e⟩, -⟩
    exact nomatch (he m).symm.trans e
  · rintro u c σ k ⟨s, i, m, j, ⟨-, -, e⟩, -⟩
    exact nomatch (he m).symm.trans e

theorem idle (L : Type) [Field L] [Algebra Fq L] [Fintype L] : Idle L := fun p H Ex S _ ok =>
  ⟨played_zero p H Ex S (last := fun u c σ f => heldKey (fun x => pure (H x)) (p.keysIn u c σ) f) fun _ _ => rfl,
    played_zero p H Ex S (last := fun u c σ f => forged (fun x => pure (H x)) (p.keysIn u c σ) f) fun _ _ => rfl,
    played_zero p H Ex S (last := fun u c σ f => pure (decide (Strong.Forged p u H c σ f))) fun _ _ =>
      congrArg pure (decide_eq_false fun ⟨_, h, _⟩ => nomatch h),
    played_zero p H Ex S (last := fun u c σ f => pure (decide (∃ y ∈ p.keysIn u c σ,
      Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true ∧ Circuit.hints f.h ≤ 55 ∧ ¬ ok u c σ y.1 f.msg)))
      fun _ _ => congrArg pure (decide_eq_false fun ⟨_, h, _⟩ => nomatch h)⟩
end Gyre.Async.Digests.Witness
