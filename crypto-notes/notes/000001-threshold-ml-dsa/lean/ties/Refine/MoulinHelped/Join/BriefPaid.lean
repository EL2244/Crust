import Refine.MoulinHelped.Join.BriefSpec
import Refine.MoulinHelped.Join.SettleLocal
import Refine.MoulinHelped.Join.Step
import Refine.MoulinHelped.Proof.OraclesFips
import Refine.MoulinHelped.Proof.Short.Flow
import Refine.MoulinHelped.Proof.Sign.Choose
import MoulinHelped.Proof.DepositPad.Top
open MoulinMajority MoulinHelped MoulinHelped.DepositPad
/-! # What a link owes cancels in each round of a four-round phase -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.Helped.Sign (chosen liveOf)
variable {G : Setup} (X : Tables)

/-- The game's challenges are short, and come on the attempts that it names. -/
theorem served_fair (s : State G) (a : OnlineRun G) (r A mu wt) :
    Fair (.offsets r A mu wt) (Tables.valueOf X.ora (s.serve a (.offsets r A mu wt))).1 := by
  let L : Line := ⟨⟨0, 0, 0⟩, none, none⟩
  let H : Here G := { l := { party := a.party, task := a.transcript.task, parts := [], runBelow := .inr 0, first := 0, keys := fun _ => 0 } }
  have st (w) : GivesOn X L (pickOffset r (fun y => query (.ora (.h y))) A mu w) (.ok (Steer.steerOf r X.core.H A mu w)) := by
    rw [X.core_H_fun]
    exact Ev.bind' (Ev.each' _ _ fun _ => Ev.map' _ (Ev.ora' _)) (Ev.bind' (Ev.each' _ _ fun _ => Ev.map' _ (Ev.ora' _)) (Ev.pure' _))
  have one := Ev.map' (X := X) (l := L) (fun (v : Fin 32 → Option Moulin.Proof.Pick) τ => if h : τ < 32 then v ⟨τ, h⟩ else none)
    (Ev.each' 32 (f := fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
      (fun τ => (wt τ).elim none (Steer.steerOf r X.core.H A mu)) fun τ => by
        cases wt τ
        exacts [Ev.pure' _, st _])
  have e : next X ((serve a.own.2 (.offsets r A mu wt)).run H).run L = .done (.ok (_, H)) L := Ev.bind' one (Ev.pure' _)
  have := (serve_ends X a.own.2 s a (.offsets r A mu wt) (fun _ _ h => by cases h) H L).2.symm.trans e
  simp only [Next.done.injEq, Except.ok.injEq, Prod.mk.injEq, and_true] at this
  intro τ y hy
  rw [this] at hy
  dsimp only at hy
  split at hy
  · rcases c : wt τ with _ | w <;> rw [c] at hy
    · cases hy
    · exact ⟨nofun, letI := X.ext; Sign.steer_small hy⟩
  · cases hy
theorem add_turn (a x y : Vals) : a + (x + y) = a + y + x := by abel
/-- The rounds of a phase on a ready batch, whose link owes e. -/
theorem paid_first {t : MoulinHelped.Task G} {i : Party G} {e : Vals} {p : ReadyBatch} {o : OutputShares} {ts : List ℕ} (mu : Bytes) (rise : ts.Pairwise (· < ·))
    (low : ∀ τ ∈ ts, τ < 32 ∧ τ < t.attempts) (pk u v) : Paid t i e (ready t i p o) (repaid t i p o e) 0 pk u v
      (.send (Short.first p ts) (Short.after1 t ((t.signers.sort (· ≤ ·)).idxOf i) p ts mu)) := by
  have R (l : Link G) (h1 : l.task = t) (h2 : l.party = i) (h3 : l.owed = e) (c w x z) (W : Wave ts c) :
      Rounds l p ts c w x z (ready t i p o) (repaid t i p o e) := by
    subst h1 h2 h3
    exact fields G l p ts c w x z o _ W (fun τ m => (low τ m).2) (add_sub_cancel_left ..).symm
  have none' : Wave ts fun _ => none := ⟨rise, fun τ m => (low τ m).1, fun _ h => absurd rfl h, fun _ _ h => nomatch h⟩
  refine ⟨trivial, Iff.rfl, fun r r' h => by unfold Short.after1; rw [h], fun l h1 h2 h3 _ x => ⟨?_, fun r pick fair => ?_⟩⟩
  · have := (R l h1 h2 h3 _ 0 0 0 none').1.2 x
    subst h1 h2; rw [add_turn]; exact this
  have W : Wave ts (chosen pick) := ⟨rise, fun τ m => (low τ m).1, fun τ h => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun c : pick τ = none => h (by rw [chosen, c]; rfl)
      have := (fair τ y hy).1
      by_contra m
      exact this (by rw [Short.digits, List.idxOf?_eq_none_iff.2 m]; rfl),
    fun τ c h => by obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h; exact (fair τ y hy).2⟩
  unfold Short.onPicks
  by_cases ne : liveOf ts pick = []
  · rw [if_pos ne]; trivial
  rw [if_neg ne]
  refine ⟨trivial, Iff.rfl, fun r r' h => by unfold Short.after2; rw [h], fun l h1 h2 h3 _ x => ⟨?_, fun r₂ => ?_⟩⟩
  · have := (R l h1 h2 h3 _ r.sum 0 0 W).2.1.2 x
    subst h1 h2; rw [add_turn]; exact this
  refine ⟨trivial, Iff.rfl, fun r r' h => by unfold Short.after3; rw [h], fun l h1 h2 h3 h4 x => ⟨?_, fun r₃ => ?_⟩⟩
  · have := ((R l h1 h2 h3 _ r.sum r₂.sum 0 W).2.2.1 (h4 rfl)).1.2 x
    subst h1 h2; rw [add_turn]; exact this
  refine ⟨?_, ?_, fun _ _ _ => rfl, fun l' h1 h2 h3 _ x => ⟨?_, fun _ => trivial⟩⟩
  · trivial
  · have := ((R l h1 h2 h3 _ r.sum r₂.sum r₃.sum W).2.2.1 (h4 rfl)).2 x
    subst h1 h2; rw [add_turn]; exact this
  · have := (R l' h1 h2 h3 _ r.sum r₂.sum r₃.sum W).2.2.2.2 x
    subst h1 h2; rw [add_turn]; exact this
end Refine.Helped
