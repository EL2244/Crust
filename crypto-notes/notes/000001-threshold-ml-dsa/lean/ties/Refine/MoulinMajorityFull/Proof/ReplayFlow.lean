import Refine.MoulinMajorityFull.Proof.PackedDealFits
import Refine.MoulinMajorityFull.Proof.ReplayForm
import MoulinMajority.Proof.LinkCountField
import MoulinMajority.Proof.Packed.CallFlow
open Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch lockAt)
variable {G : Setup} {α : Type} {t : MoulinMajority.Task G} {j : Party G} {γ : List (MoulinMajority.Got G)} {n : ℕ}

inductive Pre : PreCommit G Unit → PreCommit G (PrepResult G) → Prop
  | commit {s k} : s.step = .commit → Pre (.done ()) (.send s k)
  | fail : Pre .fail .fail
  | send {s k k'} : (∀ r l, Pre (k r l) (k' r l)) → Pre (.send s k) (.send s k')
theorem Pre.bind (p : PreCommit G α) {f g} (h : ∀ a, Pre (f a) (g a)) : Pre (p >>= f) (p >>= g) := by
  induction p with
  | done a => exact h a
  | fail => exact .fail
  | send s k ih => exact .send fun r l => ih r l
  | ask x => exact x.elim
theorem bind_done (p : PreCommit G α) : p >>= PartySteps.done = p := by
  induction p with
  | done a => rfl
  | fail => rfl
  | send s k ih => exact congrArg (PartySteps.send s) (funext fun r => funext fun l => ih r l)
  | ask x => exact x.elim
theorem pre_party (hG : G.Ok) (hb : Batch t) : Pre (toCommit t j) (t.plan.party t j) := by
  have new : t.receivers = ∅ := hb.old.new
  unfold toCommit Plan.party
  refine Pre.bind _ fun _ => ?_
  by_cases k0 : t.slots = 0
  swap
  · rw [if_pos k0, if_pos k0]
    rw [toCommitPacked, PackedRun.engine_split ⟨hG, hb.1, k0⟩]
    exact Pre.bind _ fun _ => .commit rfl
  have hb : Plain t := ⟨hb, k0⟩
  rw [if_neg (not_not.2 hb.k), if_neg (not_not.2 hb.k), hb.cands, hb.audits]
  refine Pre.bind _ fun _ => ?_
  rw [if_pos new]
  unfold Plan.engine
  refine Pre.bind _ fun ⟨r, _⟩ => Pre.bind _ fun _ => Pre.bind _ fun ⟨out, seen, n⟩ => ?_
  dsimp only
  conv_lhs => rw [← bind_done (t.plan.check t j seen n)]
  exact Pre.bind _ fun _ => .commit rfl
theorem Pre.send_of {p : PreCommit G Unit} {s k} (h : Pre p (.send s k)) (u : s.step ≠ .commit) : ∃ k', p = .send s k' ∧ ∀ r l, Pre (k' r l) (k r l) := by
  cases h with
  | commit e => exact (u e).elim
  | send e => exact ⟨_, rfl, e⟩
theorem sends_round (hG : G.Ok) (hb : Batch t) {γ : List (Broadcast G)} {i s k} (h : (t.plan.party t i).after (heardOf γ) = .send s k)
    (hn : γ.length < lockAt t) (j : Party G) : ∃ s k, (t.plan.party t j).after (heardOf γ) = .send s k ∧ s.step = .other ∧ s.spread = false ∧
      (γ.length = 0 → s.lists = false) ∧ (t.slots = 0 → γ.length = 1 → ∀ o, (s.body o).entry = 0) := by
  have F := ByteBlame.Road.staged G t hG hb
  obtain ⟨s', k', e⟩ := F.same i j γ s k h
  obtain ⟨sp, -, lk, one⟩ := F.fly j γ s' k' e
  refine ⟨s', k', e, ?_, sp, fun z => ?_, one⟩
  · by_cases k0 : t.slots = 0
    · obtain ⟨σ, st, rfl⟩ := (member_fly k0).1 ⟨k', e⟩
      cases σ <;> first | rfl | (have := lk.1 rfl; omega)
    · obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ⟨hG, hb.1, k0⟩ e
      rw [lockAt, if_neg k0] at hn
      rw [sentAt_step, if_neg (by omega)]
  · obtain rfl := List.length_eq_zero_iff.1 z
    have : (t.plan.party t j).after (heardOf []) = .send {} _ := PartySteps.st_after_nil _
    cases e.symm.trans this; rfl
theorem squared (hG : G.Ok) (hb : Batch t) {γ : List (Broadcast G)} {i s k g} (h : (t.plan.party t i).after (heardOf γ) = .send s k)
    (e : γ[2]? = some g) : #g.audited = t.audits ∧ g.audited ⊆ range t.candidates := by
  by_cases k0 : t.slots = 0
  swap
  · obtain ⟨-, go, -⟩ := Call.stage_fly stages ⟨hG, hb.1, k0⟩ h
    have := go 3 (List.getElem?_eq_some_iff.1 e).1
    simpa only [Test, if_true, Call.replyOf, List.getD_eq_getElem?_getD, Nat.add_one_sub_one, e, Option.getD_some] using this
  have hb : Plain t := ⟨hb, k0⟩
  obtain ⟨σ, st, -⟩ := (member_fly hb.k).1 ⟨k, h⟩
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩ <;> cases e
  simp only [heardOf, List.map_cons, Plan.stage, hb.batch.old.new, if_true, Plan.engineStage] at st
  split_ifs at st with c
  rw [hb.cands, hb.audits]; exact c.2

def Thin (f : Form) : Prop := f.length ≤ 8 ∧ ∀ x ∈ f, x.2 ≤ 2 ^ 30
theorem Thin.size {f : Form} (h : Thin f) : f.size ≤ 2 ^ 37 := by
  refine (List.sum_le_card_nsmul _ (2 ^ 34) ?_).trans (by rw [List.length_map, smul_eq_mul]; have := h.1; omega)
  simp only [List.mem_map]
  rintro _ ⟨x, hx, rfl⟩
  have := h.2 x hx
  have w : x.2 * MoulinMajority.width x.1 ≤ 2 ^ 30 * 44 := Nat.mul_le_mul this (by unfold MoulinMajority.width; split <;> omega)
  omega
def Narrow : MoulinMajority.Field G → Prop | .sum _ f | .toCoordinator _ f | .list f => Thin f | .echo _ _ _ f more => Thin f ∧ Thin (f ++ more) | _ => True
theorem per_le (a b : ℕ) : ceilDiv a b ≤ a := by
  unfold ceilDiv
  rcases b with _ | b
  · simp
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by simp only [Nat.succ_mul, Nat.mul_succ]; omega))
theorem plan_small (hb : Plain t) : t.attempts ≤ 32 ∧ t.plan.k1 ≤ 2 ^ 16 ∧ t.plan.k2 ≤ 2 ^ 22 ∧ t.plan.signs + t.plan.masks ≤ 2 ^ 22 ∧
    t.plan.kept ≤ 2 ^ 22 ∧ t.plan.keptModQ ≤ 2 ^ 22 := by
  obtain ⟨e, he, k1⟩ := t.plan.k1_pow
  have k2 := per_le t.plan.products t.plan.k1
  obtain ⟨S, key, K, rfl⟩ := hb.form
  have := hb.batch.1.2.2.2.2.1
  refine ⟨this, k1 ▸ Nat.pow_le_pow_right (by decide) he, k2.trans ?_, ?_, ?_, ?_⟩ <;> simp only [Task.plan] <;> omega
theorem narrow (hG : G.Ok) (hb : Batch t) (hn : n ≤ lockAt t) : (t.rounds.getD n []).length ≤ 4 ∧ ∀ f ∈ t.rounds.getD n [], Narrow f := by
  obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb
  · obtain ⟨a, b, c, -⟩ := plan_small ⟨hb, rfl⟩
    change n ≤ 16 at hn
    simp only [Task.attempts] at a
    interval_cases n <;> simp [Task.rounds, checkRounds, Narrow, Thin] <;> omega
  · have a := hb.1.2.2.2.2.1
    have b := k1_le (plan (Task.batch S key ⟨K, k + 1, w⟩ : MoulinMajority.Task G)); have c := k2_le ⟨hG, hb.1, Nat.succ_ne_zero k⟩
    have d := (Linking.Count.audits_le (t := (Task.batch S key ⟨K, k + 1, w⟩ : MoulinMajority.Task G)) (a.trans (by decide))).2
    change n ≤ 17 at hn
    simp only [Task.rounds]
    generalize plan _ = P, openedIn _ 11 = u, Task.candidates _ = v at b c d ⊢
    generalize P.k1 = x, P.k2 = y at b c ⊢
    refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Narrow f) ?_ (by simp)
    simp only [List.forall_mem_cons, List.not_mem_nil, List.length_cons, List.length_nil, Narrow, Thin, List.cons_append, List.nil_append,
      List.append_nil, IsEmpty.forall_iff, implies_true, and_true, true_and]
    repeat' apply And.intro
    all_goals omega
theorem packed_short (ok : Ok t) {m} (h : 2 ≤ m ∧ m ≤ 11) (b : Message G) : ((packing t j m b).flatMap fun x => MoulinMajority.pack [x.1] x.2).length ≤ 2 ^ 50 := by
  obtain ⟨-, -, -, -, -, k1, -, c1, -, -, t1, T1⟩ := bounds ok
  obtain ⟨a1, a2, a3, -⟩ := counts_le ok
  have cv := coverings_le ok
  have hB : polysPerVector t ≤ 11 * 128 * 32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ c1) t1
  have seats (d) : (holders t d).length ≤ 128 := by
    have := (card_le_card ok.task.1).trans (Linking.Count.card_on ok.setup _)
    have := card_le_card t.keepers_subset
    unfold holders; rw [length_sort]; split_ifs <;> omega
  have told (x : Bool × Bool × ℕ) (u : x.2.2 ≤ 2 ^ 26) : (toldAt t j x).length ≤ 2 ^ 33 :=
    (Linking.Count.flat_le (n := 2 ^ 26) fun _ _ => by
      rw [List.length_map]; exact (List.length_filter_le ..).trans (by rw [List.length_range]; exact (per_le ..).trans u)).trans
      (by have := seats x.1; omega)
  have : (packing t j m b).length ≤ 4 ∧ ∀ x ∈ packing t j m b, x.1.2 ≤ 2 ^ 33 := by
    unfold packing; split_ifs
    · refine ⟨by simp, fun x u => ?_⟩
      obtain rfl := List.mem_singleton.1 u
      obtain ⟨h2, h11⟩ := h
      interval_cases m <;> simp [openedIn, Packed.ahead, zeroed, roots] <;> omega
    · refine ⟨by simp [vectors], fun x u => ?_⟩
      rcases List.mem_append.1 u with u | u
      · obtain ⟨y, m, rfl⟩ := List.mem_map.1 u
        refine told y ?_
        simp only [vectors, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simpa [gives]
      · obtain rfl := List.mem_singleton.1 u
        exact (Nat.mul_le_mul ((Nat.sub_le _ _).trans k1) cv).trans (by decide)
  refine (Linking.Count.flat_le (n := 2 ^ 40) fun x u => ?_).trans (by have := this.1; omega)
  have := this.2 x u
  have w : x.1.2 * MoulinMajority.width x.1.1 ≤ 2 ^ 33 * 44 := Nat.mul_le_mul this (by unfold MoulinMajority.width; split <;> omega)
  rw [Byte.pack_length]; simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem thin_deal (hb : Plain t) (b : Bool) : Thin (dealForm t b) := by
  obtain ⟨-, a, c, d, e, f⟩ := plan_small hb
  have : (t.plan.count t b).1 ≤ 2 ^ 30 ∧ (t.plan.count t b).2 ≤ 2 ^ 30 := by
    obtain ⟨S, key, K, rfl⟩ := hb.form
    cases b <;> simp only [Plan.count, if_true, Bool.false_eq_true, if_false] <;> omega
  refine ⟨by simp [dealForm], ?_⟩
  simp only [dealForm, List.forall_mem_cons]
  exact ⟨(per_le ..).trans this.1, (per_le ..).trans this.2, nofun⟩
end Refine.MoulinMajorityFull.Coordinator.Again
