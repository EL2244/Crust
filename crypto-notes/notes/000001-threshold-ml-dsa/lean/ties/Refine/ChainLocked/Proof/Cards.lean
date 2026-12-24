import Refine.ChainLocked.Proof.Chains
import Refine.Freshet.Proof.Round
/-! # The cards that a node keeps were recorded -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite epochOf IsLast)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress
open Refine.RangeKeys.Spec (cut)
variable {S : Suite} {O : Oracles} {L : ℕ} {blocks : Set Block}

namespace Kept
/-- A recorded card names its epoch. -/
theorem served_eq {e k : ℕ} {x : Bytes} (he : e < 2 ^ 64) (h : Recorded S O blocks e x) (hk : Spec.served x = some k) : k = e := by
  obtain ⟨y, -, -, r, hr, rfl⟩ := h
  obtain ⟨τ, m, read, -, -, n, -⟩ := vouched_iff.1 hr
  generalize y.payload.tail = w at *
  simp only [readTerms] at read
  split_ifs at read with short
  generalize keyCount _ _ _ _ = q at read
  rcases q with _ | q <;> simp only [bind, Except.bind, pure, Except.pure] at read
  · cases read
  split_ifs at read with cutoff
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj read)
  have note : cut w (64 + 1) w[64]!.val = y.header.domain.1 ++ be 8 e := (congrArg Terms.note e1).trans n
  have len : w[64]!.val = 56 := by
    have := congrArg List.length note
    rw [Refine.RangeKeys.cut_length, List.length_append, be_length, y.header.domain.2] at this
    omega
  rw [len] at note e2 cutoff short
  rw [Spec.served] at hk
  split_ifs at hk
  have last : cut (w.take r.1) 113 8 = be 8 e := by
    have := cut_take w [] (e := r.1) (a := 113) (n := 8) (by omega) (by omega)
    rw [List.append_nil] at this
    rw [this, show cut w 113 8 = (cut w (64 + 1) 56).drop 48 by simp [cut, List.drop_take], note,
      List.drop_left' y.header.domain.2]
  rw [← Option.some.inj hk, numberAt, last, be, List.reverse_reverse, number_le, Nat.mod_eq_of_lt (by omega)]
theorem chain_parts (hL : 2 ≤ L) {x l b k} (inside : ∀ y ∈ x :: l, y ∈ blocks) (rises : Rising (x :: l))
    (h : along S O L (x :: l) = some (b, k)) : (b.running ≠ [] → Recorded S O blocks (epochOf L (x.header.height + 1)) b.running) ∧
      Backed S O blocks b := by
  have t : Tells S O L (x :: l) (x.header.height + 1) b := by
    obtain ⟨⟨a, j⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
    have t := tells hL l x a j rises ha
    rcases after_cases h with ⟨c, e, -⟩ | ⟨c, p, -, rfl⟩
    exacts [(t.inside hL c e).2, t.last hL c p]
  have small : epochOf L (x.header.height + 1) + 1 < 2 ^ 64 := by
    have := x.header.height.2
    have : epochOf L (x.header.height + 1) ≤ (x.header.height + 1) / 2 := Nat.div_le_div_left hL (by omega)
    omega
  have runs (n : b.running ≠ []) : Recorded S O blocks (epochOf L (x.header.height + 1)) b.running := by
    obtain ⟨y, hy, c⟩ := t.running.1 n
    exact ⟨y, inside y hy, c.2.1, t.runningIs y hy c⟩
  refine ⟨runs, List.forall_mem_cons.2 ⟨or_iff_not_imp_left.2 fun n => ⟨_, by omega, runs n⟩,
    List.forall_mem_singleton.2 (or_iff_not_imp_left.2 fun n => ?_)⟩⟩
  obtain ⟨y, hy, e, p⟩ := t.next.1 n
  exact ⟨_, small, y, inside y hy, p, t.nextIs y hy e p⟩
end Kept
open Kept

theorem cards (S O) : Cards S O := by
  intro L blocks hL
  refine ⟨fun stored good => ?_, fun r h => ⟨fun y => ?_, fun e => ?_, fun x l b k inside rises walk => ?_,
    fun base seen rooted within hd z K a ha tall => ?_⟩⟩
  · refine List.foldlRecOn (motive := fun c : ℕ → Option Bytes => ∀ e, ∀ card ∈ c e, Recorded S O blocks e card) _ _ (by simp)
      fun c hc x hx e card hcard => ?_
    simp only [Records.withCard] at hcard
    split_ifs at hcard with names
    swap; · exact hc e card hcard
    cases hcard
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨one, two⟩ := good s (Option.mem_toList.1 hs)
    have : x = [] ∨ ∃ e < 2 ^ 64, Recorded S O blocks e x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [one _ (by simp), one _ (by simp), two _ (by simp), two _ (by simp)]
    rcases this with rfl | ⟨k, hk, shown⟩
    · cases names
    · exact served_eq hk shown names ▸ shown
  · unfold Records.step
    dsimp only
    split
    · exact h
    · cases (r.blocks y.header.parent.1).bind fun a => a.board.after S O L y.seats y.header y.payload <;> exact h
  · unfold Records.stalled
    split <;> exact h
  · obtain ⟨runs, backed⟩ := chain_parts hL inside rises walk
    refine ⟨backed, fun z a K e card hc => ?_⟩
    simp only [Records.resume] at hc
    split_ifs at hc with below here
    · exact h e card hc
    · cases hc; exact here.1 ▸ runs here.2
    · cases hc
  · obtain ⟨x, l, k, -, made, -, high, rises, -, walk, -⟩ := rooted z a ha
    obtain ⟨runs, backed⟩ := chain_parts hL (fun y hy => within y (made y hy)) rises walk
    refine ⟨backed, fun e card hc => ?_⟩
    simp only [Records.finalized] at hc
    split_ifs at hc with here none old
    · cases hc
    · cases hc; rw [here, tall, high]; exact runs none
    · cases hc
    · exact h e card hc

end Refine.ChainLocked
