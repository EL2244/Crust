import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeRipe
import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Proof.Honest.Pair.Ranks
import Refine.SeedEngineFirm.Proof.Message.Plain
import Refine.SeedEngineFirm.Proof.Dispute.Sites
/-! # The log of the desk -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys}
open Honest (Beside)
variable {D D' : Desk} {m out : List Bytes}

/-- The log has one list of good messages for each step so far. -/
structure Filed (P : Plan) (D : Desk) : Prop where
  length : D.log.length = D.views.length ∧ D.views.length ≤ rounds P + 1
  join : D.next = some 0 ∧ D.views.length ≤ 1 ∨ D.views ≠ [] ∧ D.log[0]!.length = (ranks P).length ∧ ∀ n ∈ D.next, 1 ≤ n ∧ (n ≤ rounds P → D.views.length = n)
  rounds : ∀ r, 1 ≤ r → r < D.log.length → D.log[r]!.length = (ranks P).length ∧ Desk.Good P r D.log[r]!
theorem naming_ok' {bad : ℕ → Prop} {next} (e : Desk.naming P D bad next = (.ok out, D')) : next = (.ok out, D') := (Honest.Pair.naming_ok e).2
theorem filed_step (F : Filed P D) (e : coordinateFirm P D m = (.ok out, D')) : Filed P D' := by
  unfold coordinateFirm at e
  split at e
  · cases e
  rename_i r er
  have c : ¬ (m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r) := fun c => by rw [if_pos c] at e; cases e
  rw [if_neg c] at e
  have lm : m.length = (ranks P).length := not_not.1 fun t => c (.inl t)
  dsimp only at e
  generalize hy : (if D.views = [] then _ else _ : Desk) = y at e
  generalize ha : (if r = 0 then _ else _ : Desk.Move) = a at e
  obtain ⟨res, z⟩ := a
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rcases F.join with ⟨n0, v1⟩ | ⟨ne, l0, nx⟩
  · obtain rfl : r = 0 := Option.some.inj (er.symm.trans n0)
    have ly : y.log.length = 1 ∧ y.views.length = 1 ∧ y.commits = D.commits := by
      have := F.length.1
      rw [← hy]
      split
      · rename_i q; simp [q] at this; simp [this]
      · rename_i q; have := List.length_pos_of_ne_nil q; exact ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
    have py : y.passed = none := by rw [← hy]; split <;> rfl
    rw [if_pos rfl] at ha
    replace ha := naming_ok' ha
    split at ha
    · rename_i q
      cases ha
      exact ⟨⟨by simp [ly], by simp [ly]⟩, .inl ⟨by simp [py, ← ly.2.2, q, Except.toBool], by simp [ly]⟩, fun r a b => by simp [ly] at b; omega⟩
    · rename_i q
      cases naming_ok' ha
      refine ⟨⟨by simp [ly], by simp [ly]⟩, .inr ⟨List.ne_nil_of_length_pos (by simp [ly]), by simp [ly, lm], fun n hn => ?_⟩,
        fun r a b => by simp [ly] at b; omega⟩
      dsimp only at hn
      split at hn <;> cases hn
      rw [if_neg fun t => q (ly.2.2.trans t.2)]
      exact ⟨le_rfl, fun _ => ly.2.1⟩
  obtain ⟨r1, lv⟩ := nx r er
  rw [if_neg ne] at hy
  subst hy
  rw [if_neg (by omega)] at ha
  have next (b : Prop) {i : Decidable b} {j : Decidable (r = 0 ∧ D.commits = [])} (n) (hn : n ∈ @ite _ b i (some (@ite _ _ j 0 (r + 1))) none) : n = r + 1 := by
    split at hn <;> cases hn
    exact if_neg (by omega)
  split at ha
  · rename_i le
    obtain ⟨_, c⟩ | ⟨g, -, c⟩ := Desk.round_cases (P := P) (x := { D with passed := none }) (m := m) (r := r) <;> rw [c] at ha
    · cases ha
    obtain ⟨_, c⟩ | ⟨o, b, c, -⟩ := Desk.ending_cases (P := P) (x := { D with passed := none }) (m := m) (r := r) <;> rw [c] at ha <;> cases ha
    have ll := F.length.1
    have := lv le
    have snoc (i) (hi : i < D.log.length) : (D.log ++ [m])[i]! = D.log[i]! := by rw [bang hi, bang (by simp; omega), List.getElem_append_left hi]
    refine ⟨⟨by simp [Desk.after, ll], by simp [Desk.after]; omega⟩, .inr ⟨by simp [Desk.after], (congrArg _ (snoc 0 (by omega))).trans l0,
      fun n hn => by rw [next _ n hn]; exact ⟨by omega, fun _ => by simp [Desk.after]; omega⟩⟩, fun i a b => ?_⟩
    change i < (D.log ++ [m]).length at b
    change (D.log ++ [m])[i]!.length = _ ∧ Desk.Good P i (D.log ++ [m])[i]!
    by_cases q : i < D.log.length
    · rw [snoc i q]; exact F.rounds i a q
    · obtain rfl : i = r := by simp at b; omega
      rw [bang b, List.getElem_append_right (by omega)]
      simpa using And.intro lm g
  · cases naming_ok' (naming_ok' ha)
    exact ⟨F.length, .inr ⟨ne, l0, fun n hn => by dsimp only at hn ⊢; have := next _ n hn; omega⟩, F.rounds⟩
theorem filed_answer (F : Filed P D) {b} (e : Honest.answer P D m b = (.ok out, D')) : Filed P D' := by
  unfold Honest.answer coordinateWith at e
  split at e
  · exact filed_step F e
  split at e
  · cases e
  · exact filed_step (D := { D with more := b }) ⟨F.length, F.join, F.rounds⟩ e
theorem beside_good {o} (h : Beside aes k x D o) : Safe.Good x := by
  induction h with
  | start c s q held P coins x out h _ _ e => exact start_good h e
  | «open» id coins names P x h e => exact open_good h e
  | send x D out y _ e ih => exact (send_fine ih).2 _ e
  | reply x D out m b replies D' a _ _ _ e ih => exact (take_fine ih _).2 _ e
  | grow x D P y _ h e ih => have := grow_good (aes := aes) (k := k) ih h; rwa [e] at this
  | settle x D _ ih => exact settle_good ih
  | gift x D y _ g _ ih => exact gift_good ih g
  | pour x D t Q s u y _ S A e ih => have := pour_good (j := x.me) ih S A; rwa [e] at this
  | given x D o i v _ _ ih => exact ih
theorem ends_plan {α : Type} (a : Member.Move α) : (Member.ends a).2.plan = a.2.plan := by obtain ⟨_ | _, _⟩ := a <;> rfl
theorem send_plan (G : Safe.Good x) {a} (e : x.send aes k = .ok a) : a.2.plan = x.plan := by
  unfold Member.send at e
  iterate 2
    split at e
    · cases halts_pure.1 e; rfl
  split at e
  · obtain ⟨t, q⟩ := Safe.reveal_keeps x
    cases halts_pure.1 e
    rw [ends_plan]
    generalize x.reveal = r at q
    obtain ⟨_ | out, y⟩ := r <;> dsimp only at q <;> subst q <;> rfl
  split at e
  · cases q : x.round aes k <;> rw [q] at e <;> cases e
    rw [ends_plan]; exact (round_keeps G ‹_› q).1
  · cases halts_pure.1 e; rfl
theorem take_plan {reply a} (e : x.take aes k reply = .ok a) : a.2.plan = x.plan := by
  unfold Member.take at e
  split at e
  swap
  · cases halts_pure.1 e; rfl
  rename_i c
  obtain ⟨z, q, rfl⟩ : ∃ z, (if x.now = .Joining then x.joining aes k reply else x.taken reply) = .ok z ∧
      a = if z.2.phase = x.phase then Member.ends z else z := by
    generalize (if x.now = .Joining then x.joining aes k reply else x.taken reply) = r at e
    cases r <;> cases e; exact ⟨_, rfl, rfl⟩
  suffices z.2.plan = x.plan by split; exacts [(ends_plan _).trans this, this]
  split at q
  · unfold Member.joining at q
    split at q
    · obtain ⟨t, e'⟩ := takeRoot_keeps x reply
      cases halts_pure.1 q; rw [e']
    split at q
    · cases halts_pure.1 (need_bind.1 q).2; rfl
    · cases halts_pure.1 q; rfl
  · exact (taken_phase (c.2.resolve_left ‹_›) q).1
theorem open_run {id names coins} (e : Member.open aes k id names P coins = .ok x) : x.plan.run = true := by
  unfold Member.open Online.start at e
  split at e
  swap
  · cases e
  rename_i c
  dsimp only at e
  generalize hz : Online.room _ P = z at e
  obtain ⟨m, q⟩ := masks_keeps (aes := aes) (k := k) z 0
  have : z.plan = P := hz ▸ rfl
  generalize Online.masks aes k z 0 = a at e q
  obtain ⟨_ | _, y⟩ := a <;> cases e
  dsimp only at q
  simp [Member.fresh, q, this, c.2.1]
theorem grow_run {y} (e : x.grow aes k P = (.ok (), y)) : y.plan.run = true := by
  unfold Member.grow Online.grow at e
  split at e
  swap
  · cases e
  split at e
  swap
  · cases e
  rename_i c
  obtain ⟨m, q⟩ := masks_keeps (aes := aes) (k := k) (x.toOnline.room P) x.plan.regions.val.length
  generalize Online.masks aes k _ _ = a at e q
  obtain ⟨_ | _, z⟩ := a <;> cases e
  dsimp only at q; subst q
  exact c.2.2.runs.1
theorem pour_audit {t j u y} (e : x.pour t j u = (.ok (), y)) : IsAudit x.plan ∧ y.plan = x.plan := by
  unfold Member.pour at e
  split at e
  swap
  · cases e
  rename_i c
  exact ⟨c.2.1, (congrArg (·.2.plan) e).symm.trans (ends_plan _)⟩
theorem beside_filed {o} (h : Beside aes k x D o) (b : x.plan.run = false) : Filed x.plan D := by
  induction h with
  | start c s q held P coins x out h _ _ e => exact ⟨⟨rfl, Nat.zero_le _⟩, .inl ⟨rfl, Nat.zero_le _⟩, fun _ _ t => absurd t (Nat.not_lt_zero _)⟩
  | «open» id coins names P x h e => exact nomatch (open_run e).symm.trans b
  | send x D out y r e ih => have p := send_plan (beside_good r) e; rw [p] at b ⊢; exact ih b
  | reply x D out m c replies D' a r _ e t ih => rw [take_plan t] at b ⊢; exact filed_answer (ih b) e
  | grow x D P y _ h e ih => exact nomatch (grow_run e).symm.trans b
  | settle x D _ ih =>
    have p : x.settle.2.plan = x.plan := by unfold Member.settle; rw [ends_plan]; split <;> rfl
    rw [p] at b ⊢; exact ih b
  | gift x D y r g _ ih => obtain ⟨m, e, -⟩ := gift_grows (beside_good r).1.1 g; rw [e] at b ⊢; exact ih b
  | pour x D t Q s u y r S A e ih => rw [(pour_audit e).2] at b ⊢; exact ih b
  | given x D o i v _ _ ih => exact ⟨(ih b).length, (ih b).join, (ih b).rounds⟩
theorem rank_at (P : Plan) {j : ℕ} (h : j < (listed (preparers P)).length) : Dispute.rank P (listed (preparers P))[j] = j := by
  have s := listed_sorted (preparers P)
  have e : listed (preparers P % 2 ^ (listed (preparers P))[j]) = (listed (preparers P)).take j := by
    refine List.Pairwise.eq_of_mem_iff (listed_sorted _) (s.sublist (List.take_sublist ..)) fun i => ?_
    rw [mem_listed, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨a, b, c⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (mem_listed.2 ⟨a, c⟩)
      refine ⟨n, lt_min (not_le.1 fun t => ?_) hn, rfl⟩
      rcases t.eq_or_lt with rfl | t
      exacts [lt_irrefl _ b, lt_asymm b (List.pairwise_iff_getElem.1 s _ _ h hn t)]
    · rintro ⟨n, hn, rfl⟩
      have := mem_listed.1 (List.getElem_mem (lt_min_iff.1 hn).2)
      exact ⟨this.1, List.pairwise_iff_getElem.1 s _ _ _ h (lt_min_iff.1 hn).1, this.2⟩
  rw [Dispute.rank, ← listed_length, e, List.length_take_of_le h.le]
/-- A full log holds all messages. -/
theorem Filed.logged (h : FirmOk P) (b : P.run = false) (F : Filed P D) (full : D.views.length = Batch.rounds P + 1) :
    (∀ m ∈ D.log, m.length = (members (preparers P)).card) ∧ Dispute.Logged P fun r j => (D.log.getD r []).getD j [] := by
  have ll := F.length.1
  have two := (batch_tally h b).2.2.1
  have get (r j : ℕ) : (D.log.getD r []).getD j [] = (D.log[r]!)[j]! := by simp [List.getD, List.getElem!_eq_getElem?_getD]; rfl
  refine ⟨fun m hm => ?_, fun u hu => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [← Desk.ranks_card h, ← bang hi]
    rcases Nat.eq_zero_or_pos i with rfl | p
    exacts [(F.join.resolve_left fun t => by omega).2.1, (F.rounds i p hi).1]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  have mj := (Honest.Pair.mem_ranks h).2 hj
  have ho := Honest.Pair.holder_eq h hj
  refine ⟨fun r r1 r2 => ?_, fun p hp c hc s => ?_⟩
  · dsimp only
    rw [rank_at P hj, get, ← ho]
    exact not_not.1 ((F.rounds r r1 (by omega)).2 j mj).1
  obtain ⟨r1, r2⟩ := round_in (h.steps p hp)
  obtain ⟨e, hi, kind⟩ := Dispute.carrier_cases hc
  have el : c.load = (loads P (step P p).round.val)[c.i]! := by rw [Dispute.Carrier.load, e]
  have := ((F.rounds _ r1 (by omega)).2 j mj).2
  have ok : Desk.partAt P D.log[(step P p).round.val]! (step P p).round.val c.i j ≠ none := fun n =>
    this ⟨c.i, e ▸ hi, Desk.mem_sendersAt.2 ⟨mj, by rw [ho, ← el]; exact s⟩, n⟩
  rw [Desk.partAt, ← el, ho, ← e] at ok
  rw [Option.isSome_iff_ne_none, Dispute.vectorOf, rank_at P hj, get]
  rcases kind with ⟨q, -⟩ | ⟨s, q, -⟩
  · have np : ¬ c.load.Packed := fun ⟨_, t⟩ => by rw [q] at t; cases t
    have := (Message.plain_not_list (P := P) (el ▸ bang_mem (e ▸ hi)) q).2.1
    rw [if_neg (by rintro (t | ⟨_, t⟩ | t); exacts [np t, (nomatch q.symm.trans t), (nomatch b.symm.trans t.2.1)]), Desk.sole, Load.places, q, this] at ok
    rw [if_neg np]; exact ok
  · rw [if_pos (.inl ⟨s, q⟩)] at ok
    rw [if_pos ⟨s, q⟩]; exact ok

end Refine.SeedEngineFirm.Proof.Bridge
