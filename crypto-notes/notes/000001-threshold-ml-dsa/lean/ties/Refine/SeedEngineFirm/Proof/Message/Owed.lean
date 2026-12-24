import Refine.SeedEngineFirm.Proof.Message.Put
import Refine.SeedEngineFirm.Proof.Message.Pads
/-! # The places that a party sends as parts -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors Gather
variable {x : Member} {r : run.Run} {a : Slice program.firm.Load}

theorem takes_eq (y : Party) (n : ℕ) : (loads y.plan n).flatMap (takes y) = (unpacked y.plan n).flatMap fun p => let s := step y.plan p
    if Sends s y.me ∧ ¬ IsList s ∧ ¬ IsBare y.plan p ∧ ¬ (y.plan.run ∧ s.ring = .Bit) then [p] else [] := by
  refine loads_flatMap _ _ (fun l hl => List.eq_nil_of_subset_nil (one_bundle hl ▸ takes_sub l)) fun p _ w => ?_
  rw [takes, one_single]
  refine if_congr ?_ rfl rfl
  rw [Owns, single_fields.1, single_fields.2]
  refine ⟨fun ⟨⟨q, e⟩, b, c⟩ => ?_, fun ⟨a, b, c, d⟩ => ⟨⟨p, ?_⟩, a, d⟩⟩
  · have nl : ¬ IsList (step y.plan p) := fun g => by rw [(single_list g).1] at e; cases e
    exact ⟨b, nl, fun g => (by rw [(single_bare nl g).1] at e; cases e), c⟩
  · cases run : y.plan.run
    exacts [(single_batch b c run).1, (single_run b c run).1]
theorem list_iff {P : Plan} {p w q : ℕ} : (single P p w).carry = .list q ↔ IsList (step P p) ∧ q = p := by
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => e ▸ (single_list c).1⟩
  unfold single at e
  dsimp only at e
  split_ifs at e with c
  cases e
  exact ⟨c, rfl⟩
theorem owes_eq (y : Party) (n : ℕ) : (loads y.plan n).flatMap (owes y) = (unpacked y.plan n).flatMap fun p => let s := step y.plan p
    if Sends s y.me ∧ IsList s ∧ ¬ IsLock s then [p] else [] := by
  refine loads_flatMap _ _ (fun l hl => List.eq_nil_of_subset_nil (one_bundle hl ▸ owes_sub l)) fun p _ w => ?_
  rw [owes, one_single, single_fields.2]
  exact if_congr ⟨fun ⟨⟨q, e, b⟩, c⟩ => ⟨c, (list_iff.1 e).1, (list_iff.1 e).2 ▸ b⟩, fun ⟨a, b, c⟩ => ⟨⟨p, list_iff.2 ⟨b, rfl⟩, c⟩, a⟩⟩ rfl rfl
theorem mem_ite {L : List ℕ} {c : ℕ → Prop} [DecidablePred c] {p : ℕ} : (p ∈ L.flatMap fun q => if c q then [q] else []) ↔ p ∈ L ∧ c p := by
  simp [List.mem_flatMap]
theorem mem_parted {p : ℕ} : p ∈ x.parted ↔ p ∈ (loads x.plan (x.done + 1)).flatMap (takes x.toParty) ++
    (loads x.plan (x.done + 1)).flatMap (owes x.toParty) := by
  rw [List.mem_append, takes_eq, owes_eq, mem_ite, mem_ite, Member.parted, unpacked, List.mem_filter, List.mem_filter, decide_eq_true_iff,
    decide_eq_true_iff]
  by_cases c : IsList (step x.plan p) <;> simp only [c, if_true, if_false, not_true, not_false_iff, true_and, false_and, and_false, or_false, false_or] <;> tauto

variable (h : FirmOk x.plan) (hd : x.done < rounds x.plan)
include h hd
theorem stars_parted : starsOf x.toParty x.parted = starsOf x.toParty ((loads x.plan (x.done + 1)).flatMap (takes x.toParty) ++
    (loads x.plan (x.done + 1)).flatMap (owes x.toParty)) := by
  have none {p} (hp : p ∈ unpacked x.plan (x.done + 1)) (c : IsList (step x.plan p)) : keptStar x.mem.points (step x.plan p) = [] := by
    have lt := (mem_unpacked h (by omega) hd hp).2.1
    refine keptStar_plain fun n e => ?_
    obtain ⟨j, c⟩ := c
    simp [((h.places _ (step_eq lt ▸ List.getElem_mem lt)).2.2.2.1 n e).1] at c
  have z : starsOf x.toParty ((loads x.plan (x.done + 1)).flatMap (owes x.toParty)) = [] := List.flatMap_eq_nil_iff.2 fun p hp => by
    rw [owes_eq, mem_ite] at hp
    exact none hp.1 hp.2.2.1
  have e : x.parted = (unpacked x.plan (x.done + 1)).filter fun p => Sends (step x.plan p) x.me ∧
      if IsList (step x.plan p) then ¬ IsLock (step x.plan p) else ¬ IsBare x.plan p ∧ ¬ (x.plan.run ∧ (step x.plan p).ring = .Bit) := by
    rw [unpacked, List.filter_filter]
    exact List.filter_congr fun p _ => by rw [← Bool.decide_and]; exact decide_eq_decide.2 (by tauto)
  unfold starsOf at z ⊢
  rw [List.flatMap_append, z, List.append_nil, takes_eq, List.flatMap_assoc, e, ← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList,
    List.flatMap_assoc]
  refine List.flatMap_congr fun p hp => ?_
  by_cases c : IsList (step x.plan p)
  · simp [Option.guard, c, none hp c]
  · simp only [Option.guard, c, if_false, not_false_iff, true_and, decide_eq_true_eq]
    split <;> rfl
theorem owed_iff : (∀ p ∈ places x.plan (x.done + 1), x.Owed p) ↔ Masked x.toParty ∧ ∀ p ∈ (loads x.plan (x.done + 1)).flatMap (takes x.toParty) ++
    (loads x.plan (x.done + 1)).flatMap (owes x.toParty), Own x.mem (step x.plan p) (x.mem.handed p) := by
  refine ⟨fun o => ⟨fun p hp => (o p hp).1, fun p hp => ?_⟩, fun ⟨m, o⟩ p hp => ⟨m p hp, fun c => ?_⟩⟩
  · have c := mem_parted.2 hp
    have hp := (List.mem_filter.1 c).1
    have := (o p hp).2 c
    unfold Gather.Own
    split <;> rename_i k
    · simpa only [k] using this
    · refine ⟨mask_there h hd (fun p hp => (o p hp).1) hp k, ?_⟩
      split at this
      exacts [(k _ ‹_›).elim, this]
  · have := o p (mem_parted.1 c)
    unfold Gather.Own at this
    split <;> rename_i k
    · simpa only [k] using this
    · split at this
      exacts [(k _ ‹_›).elim, this.2]
theorem own_size (me : x.me ∈ allTargets x.plan) : ((loads x.plan (x.done + 1)).map (listBytes x.me)).sum = ownSize x.toParty := by
  rw [loads_sum _ (fun p => ownBytes (step x.plan p) x.me) (fun l hl => ?_) fun p hp w => ?_, unpacked, ownSize]
  · have : ∀ p ∈ places x.plan (x.done + 1), (step x.plan p).packed ≠ none → ownBytes (step x.plan p) x.me = 0 := fun p hp c => by
      rcases (sends_packed h me ((h.toFramed.mem_places (by omega) hd).1 hp).1 (Option.isSome_iff_ne_none.2 c)).2.2 with k | k <;> simp [ownBytes, k]
    generalize places x.plan (x.done + 1) = L at this
    induction L with
    | nil => rfl
    | cons p L ih =>
      have ih := ih fun q hq => this q (by simp [hq])
      by_cases c : (step x.plan p).packed = none
      · rw [List.filter_cons_of_pos (by simpa using c), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using c), List.map_cons, List.sum_cons, this p (by simp) c, Nat.zero_add, ih]
  · obtain ⟨-, s, e, -⟩ := bundles_places hl
    exact if_neg fun ⟨⟨_, c⟩, _⟩ => by rw [e] at c; cases c
  · have cut := no_cut h (mem_unpacked h (by omega) hd hp).2.1
    simp only [listBytes, list_iff, single_fields.2, ownBytes, Sends, exists_and_left, exists_eq, and_true]
    by_cases c : IsList (step x.plan p)
    · rw [(single_list c).2.2]
      obtain ⟨j, k | k⟩ := id c <;> simp [c, k]
    · rw [if_neg fun g => c g.1]
      cases k : (step x.plan p).kind <;> first | exact (c ⟨_, .inl k⟩).elim | exact (c ⟨_, .inr k⟩).elim | exact (cut _ k).elim | exact (ite_self 0).symm

/-- The pads on the parts of plain places. -/
theorem pad_spec (W : Words64) (B : Below) {L : List ℕ} (R : Core r (cleared x.toParty L)) {s} (e : r.firm = some s) (ec : s.crew = x.crew)
    (hc : ∀ c ∈ x.crew, Manned x.plan.terms c ∧ x.plan.run = false) (n : Usize) (hn : n.val = x.done + 1)
    (F : List.Forall₂ IsLoad a.val (loads x.plan (x.done + 1))) (parts : Slice (Option terms.Part)) : let all := loads x.plan (x.done + 1)
    Parted all (fun i => Owns x.toParty all[i]!) (countAt x.plan (x.done + 1)) parts.val (fun i => x.part ((one all[i]!).headD 0)) →
    run.firm.Run.pad_all r n a parts ⦃ u => Parted all (fun i => Owns x.toParty all[i]!) (countAt x.plan (x.done + 1)) u.val fun i =>
      x.padded all i ((one all[i]!).headD 0) ⦄ := by
  intro all hp
  unfold Member.padded
  cases ek : x.crew with
  | none =>
    unfold run.firm.Run.pad_all
    simp only [state_eq e, bind_tc_ok, ec, ek]
    exact (spec_ok _).2 hp
  | some c =>
    obtain ⟨man, run⟩ := hc c ek
    have em : r.me.val = x.me := R.fixed.2.1
    have has : (fun i => Owns x.toParty all[i]!) = Has all r.me.val := funext fun i => by simp [Owns, Has, run, em]
    rw [has] at hp ⊢
    refine spec_mono (pad_all_spec W B r (Core.me_lt32 (x := cleared x.toParty L) h.toFramed R) e (ec.trans ek) n F (paddable h (by omega) hd run _)
      (fun l hl => man.pairs ▸ senders_lt h (by omega) hd hl) parts hp) fun u hu => hu.congr fun i hi ⟨⟨p, ep⟩, _⟩ => ?_
    obtain ⟨-, p2, p3, -⟩ := plain_not_list (l := (loads x.plan (x.done + 1))[i]!) (by rw [getElem!_pos _ i hi]; exact List.getElem_mem hi) ep
    have eo : one (loads x.plan (x.done + 1))[i]! = [p] := by rw [one, ep]
    simp only [all, Option.elim_some, padTo, countAt, eo, List.headD_cons, p2, p3, em, hn,
      show bytes r.setup.val = x.setup from R.fixed.2.2.1, show bytes r.g.val = x.g from R.view.1]

end Refine.SeedEngineFirm.Proof.Message
