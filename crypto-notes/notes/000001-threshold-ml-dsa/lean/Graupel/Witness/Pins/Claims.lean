import Graupel.Witness.Pins.Spec
import Graupel.Witness.Reuse.Real
import Quantum.Proof.BaseServe
/-! # Graupel: the notes follow the replies, and the caps leave room -/
noncomputable section
namespace Graupel.Pins
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Graupel.Reuse (random_mono fixed_mono)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α : Type}

/-- The corrupt parties are those of C, and each step has the notes of its reply. -/
def Kept (C : Finset Party) (w : Log (scheme F T N)) : Prop :=
  (∀ i, w.Corrupt i ↔ i ∈ C) ∧ ∀ i run x o n, .step i run x o n ∈ w.events → n = notes o
theorem answer_notes (w : Conf F T N) (i run x) : Sure g ((model F T N).answer (.step i run x) w) fun r =>
    r.2.log = w.log ∨ ∃ o, r.2.log = w.log.add (.step i run x o (notes o)) := by
  rw [Model.answer]
  split_ifs
  swap; · exact .inl rfl
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => y.1.2 = notes y.1.1)
    (by rintro (_ | e); exacts [rfl, e.elim]) (Sure.via (g := g) (fun _ => sure_call.2 rfl) ?_)) ?_
  · cases input (State.secrets (w.state i)) x
    exacts [rfl, sure_map.2 (sure_all _ fun _ => rfl)]
  · rintro ⟨⟨⟨o, n⟩, _⟩, _⟩ ⟨e, -⟩
    obtain rfl : n = notes o := e
    exact .inr ⟨o, rfl⟩
theorem plays_kept (p : Player F T N α) : ∀ w : Conf F T N, Kept C w.log → Plays g p w fun r => Kept C r.2.log := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun w u b _ => ih b w u
  | ask x k ih =>
    intro w u
    cases x with
    | oracle z => exact ih _ w u
    | corrupt i => exact sure_bind.2 (sure_pure.2 (by rw [if_neg fun c => c.1]; exact ih _ w u))
    | ideal c x => exact x.elim
    | step i run x =>
      refine Sure.bind (answer_notes w i run x) fun r e => ih _ _ ?_
      rcases e with e | ⟨o, e⟩ <;> rw [e]
      · exact u
      refine ⟨fun j => corrupt_add.trans (u.1 j), fun _ _ _ _ _ m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      exacts [by cases m; rfl, u.2 _ _ _ _ _ m]
theorem sent {w : Log (scheme F T N)} (k : Kept C w) {y c r} (h : w.Released y c r) : Sent F T N w y c r := by
  obtain ⟨_, rfl, run, s, x, o, n, m, note⟩ := h
  obtain rfl := k.2 _ _ _ _ _ m
  cases o <;> simp only [notes, List.not_mem_nil, List.mem_singleton] at note
  cases note
  exact ⟨run, x, _, _, _, s, m⟩
theorem counted : Counted := fun E F T N C A few => by
  have play g : Sure g ((model F T N).play C A) fun r => Kept C r.2.log :=
    sure_bind.2 (sure_map.2 (sure_deal.mono (by
      rintro _ ⟨D, rfl, -⟩
      exact plays_kept _ (D.start F C) ⟨(shape_start D).corrupt, fun _ _ _ _ _ m => by simp [Dealt.start] at m⟩)))
  refine random_mono fun g => fixed_mono ((play g).mono ?_)
  rintro ⟨⟨h, msg, σ⟩, w⟩ k
  by_cases same : h = ⟨w.log.pub.pk, committee T N⟩
  swap; · exact (fixed_zero (sure_map.2 (sure_all _ fun _ u => same u.2.1))).trans_le zero_le
  subst same
  refine le_of_le_of_eq (fixed_mono (sure_all _ fun ok => ?_)) (congrArg (fixed g · True) (LawfulMonad.bind_assoc ..).symm)
  refine (Classical.em _).elim (fun u => (PMF.coe_le_one ..).trans_eq (fixed_one ?_).symm) fun u => (fixed_zero (p := .ret _) u).trans_le zero_le
  obtain ⟨v, -, no, left⟩ := u
  have sh : Shape w.log.pub C _ w.log.Started w.log := ⟨rfl, le_rfl, k.1, fun _ _ _ => id⟩
  refine ⟨⟨v, .inl rfl, fun k l => ?_⟩, fun y _ l => ?_⟩
  · rw [reach_eq sh few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff sh ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · rw [line_eq sh no l]
    rintro ⟨r, ⟨-, named⟩, enough, all, -⟩
    by_cases some : ∃ c, Sent F T N w.log y c r
    · obtain ⟨c, m, good, miss⟩ := left y r named some
      exact miss (sent k (all c m ((honest_iff sh ..).2 good)))
    · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
      exact (mem_filter.1 m).2.elim (fun u => (some ⟨c, sent k u⟩).elim) fun bad => not_not.1 ((honest_iff sh ..).not.1 bad)
theorem blocks_le (w : Log (scheme F T N)) : blocks F T N w ≤ w.events.length * 8 := by
  refine (List.sum_le_card_nsmul _ 8 fun n m => ?_).trans (by simp)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 m
  split
  exacts [Fin.is_lt _, by omega]
theorem attempts_le (w : Log (scheme F T N)) : (attempts F T N w).ncard ≤ w.events.length * 56 := by
  let f : Event (scheme F T N) × Attempt → Digest × Attempt := fun y => (match y.1 with
    | .step _ _ (.inl (.sign ⟨_, _, _, .inr b⟩)) .. => b.1 | _ => 0, y.2)
  refine (Set.ncard_le_ncard (t := ↑((w.events.toFinset ×ˢ univ).image f)) ?_).trans ?_
  · rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
    exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
  · rw [Set.ncard_coe_finset]
    exact card_image_le.trans (by simpa using List.toFinset_card_le _)
theorem room : Room := fun E F T N w i run => by
  refine ⟨fun short x => ?_, fun short none t => ⟨(blocks_le _).trans ?_, ?_⟩⟩
  · exact ⟨(blocks_le _).trans (by simp only [Log.add, List.length_cons]; omega),
      (attempts_le _).trans (by simp only [Log.add, List.length_cons]; omega)⟩
  · simp only [Log.add, List.length_cons]; omega
  · rw [show attempts F T N _ = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨j, r, q, _, s, _⟩ =>
      (started_add s).elim (none j r q) fun e => nomatch e.2.2]
    simp
theorem covers : Covers := fun E F T N A qH M b => by
  refine ⟨funext fun y => (Quantum.shadow_after ..).trans (bind_pure (A y)), ?_, fun y => ?_⟩
  · show ∑ z : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · exact Quantum.caps_after.2 (Law.spends_of_calls (b y).1 le_rfl fun _ _ _ => trivial)
theorem claims : Claims := ⟨counted, room, covers⟩
end Graupel.Pins
