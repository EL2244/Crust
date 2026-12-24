import Refine.PingoHelped.Statement.AheadDesk
import Refine.PingoHelped.Proof.Desk.Mu
import Refine.PingoHelped.Proof.Desk.Picks
/-! # Helpers ahead: a session keeps its mu, and the code's steering meets the premises of scored -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)

theorem stays_set {σ : Type} {I : σ → Prop} {t : σ} (h : I t) : PingoHelped.Stays I (set t : Q σ PUnit) := fun _ _ => h
theorem stays_lift {σ β : Type} {I : σ → Prop} (x : Except Abort β) : PingoHelped.Stays I (liftExcept x : Q σ β) := fun _ h => by rw [Q.run_lift]; exact h
theorem stays_orFail {σ β : Type} {I : σ → Prop} (e) (x : Option β) : PingoHelped.Stays I (orFail e x : Q σ β) := fun _ h => by rw [Q.run_orFail]; exact h
theorem stays_whole {σ β : Type} {I : σ → Prop} (b) (p : P β) : PingoHelped.Stays I (whole b p : Q σ β) := stays_lift _
theorem opens_stays {Γ : Family} (H : Holder Γ) (m D n) {β μ} (f : Asked → Q Asked β) (h : ∀ s : Asked, s.mu = μ → PingoHelped.Stays (fun s : Asked => s.mu = μ) (f s)) :
    PingoHelped.Stays (fun s : Asked => s.mu = μ) (H.opens' m D n >>= f) := fun s hs => by
  unfold Holder.opens'
  rw [bind_assoc, Q.get_bind, bind_assoc, Q.must_bind]
  split
  · rw [bind_assoc, Q.must_bind]
    split
    · rw [pure_bind]; exact h s hs s hs
    · exact hs
  · exact hs
theorem keepsMu : KeepsMu := by
  refine fun Γ H D m => ⟨fun x ctx msg y e => ?_, fun y steer k O w => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold Holder.asks at e
    split at e
    · split at e <;> cases e
      assumption
    · cases e
  all_goals
    first | unfold Holder.revealed | unfold Holder.scored | unfold Holder.proved | unfold Holder.coined | unfold Holder.folded | unfold Holder.summed
    refine opens_stays _ _ _ _ _ (fun s hs => ?_) y rfl
    repeat' first
      | with_reducible refine Stays.bind ?_ fun _ => ?_
      | with_reducible exact Stays.must _ _
      | with_reducible exact Stays.pure _
      | with_reducible exact stays_lift _
      | with_reducible exact stays_whole _ _
      | with_reducible exact stays_orFail _ _
      | ((with_reducible refine stays_set ?_); exact hs)
      | ((with_reducible apply Stays.modify); exact fun _ h => by first | exact h | (split <;> exact h))
      | with_reducible refine Stays.each _ _ (fun _ _ => ?_) _
      | split
      | dsimp only
theorem ownPicks : OwnPicks := by
  intro hw g r k hr hk ht
  obtain ⟨steer, hp, -⟩ := PingoHelped.ownPicks hw g r k hr hk ht
  have d2 : 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16 :=
    (by decide +kernel : ∀ r ∈ PingoHelped.rows, 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16) r hr.2
  have hs := steers hw _ k _ r.dev2 hr.1.dev2 d2.1 d2.2.1 hk
  rw [ht] at hs
  replace hs : SteersAs g.steering k r.dev2 := (spec_ok g.steering).1 hs
  refine ⟨fun mu l => (steer mu l).filter fun c => decide (∀ v ∈ c.c.val, |v.val| ≤ 1), fun mu cells h1 h2 => ?_,
    fun mu l c hc => by simpa using (Option.mem_filter_iff.1 hc).2⟩
  obtain ⟨o, e, -, hb⟩ := spec_imp_exists (Ow.steer_code hs mu cells g.d.row.active (hr.1.active ▸ d2.2.2) h1 h2)
  have := hp mu cells h1 h2
  rw [e] at this ⊢
  obtain ⟨h3, h4⟩ := (spec_ok _).1 this
  refine (spec_ok _).2 ⟨?_, h4⟩
  dsimp only
  rw [← h3]
  rcases o with _ | c
  · rfl
  · rw [Option.filter_some, if_pos (decide_eq_true (hb c rfl))]

end Refine.PingoHelped.Ahead
