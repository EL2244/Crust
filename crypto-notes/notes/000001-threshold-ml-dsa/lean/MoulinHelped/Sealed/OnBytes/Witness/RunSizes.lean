import MoulinHelped.Sealed.OnBytes.Witness.RunFormats
import MoulinHelped.Proof.CallFlowLists
import MoulinHelped.Proof.LinkCoreAll
/-! # The messages of the run have the lengths of their rounds -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold MoulinMajority
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {N : Setting Tri Unit} {key : KeyInfo} {j : Sit}

theorem body_congr {l l' : Link Tri} (a : l.task = l'.task) (c : l.party = l'.party) (e : l.fields = l'.fields) (b o) {tags : Sit → Mac} (z : ∀ i ≠ l.party, tags i = 0)
    (nd : ∀ g ∈ l.fields, Linking.Field.Tags g → l.party ∉ g.targets l.task l.party) : body l b o tags = body l' b o 0 := by
  unfold body
  rw [← a, ← c, ← e]
  refine List.flatMap_congr fun g m => ?_
  have tg (u : Linking.Field.Tags g) : ((g.targets l.task l.party).flatMap fun i => List.ofFn (tags i)) =
      (g.targets l.task l.party).flatMap fun i => List.ofFn ((0 : Sit → Mac) i) :=
    List.flatMap_congr fun i v => by rw [z i fun w => nd g (List.mem_filter.1 m).1 u (w ▸ v)]; rfl
  cases g <;> first | rfl | exact congrArg _ (tg rfl)
theorem length_flat {α : Type} (L : List α) (u : α → Bytes) (n : ℕ) (h : ∀ a ∈ L, (u a).length = n) : (L.flatMap u).length = n * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons]; ring
theorem not_self (key : KeyInfo) (j : Sit) : j ∉ (tb key).partyList.erase j := fun u => ((sort_nodup _ _).mem_erase_iff.1 u).1 rfl
/-- The bytes of a party's part of a field, where o bytes go to the coordinator alone. -/
def partSize (t : Task Tri) (i : Sit) (o : ℕ) : Field Tri → ℕ
  | g@(.deal d) => (dealForm t d).size * (g.targets t i).length
  | .sum _ x => if t.receivers = ∅ then x.size else if i ∈ t.parties then MoulinHelped.Form.size (x.take 2) else MoulinHelped.Form.size (x.drop 2)
  | .toCoordinator _ x => x.size
  | .octets _ => o
  | g@(.batched _ x) => MoulinHelped.Form.size [x] + 32 * (g.targets t i).length
  | g@(.echo ..) => (g.entry t i).size + 32 * (g.targets t i).length
  | g => (g.entry t i).size
theorem body_size (l : Link Tri) (np : ∀ n, .packed n ∉ l.fields) (b : Message Tri) (o : Bytes) (tags : Sit → Mac) : (body l b o tags).length =
    ((l.fields.filter (l.party ∈ ·.senders l.task)).map (partSize l.task l.party o.length)).sum := by
  rw [body, List.length_flatMap]
  refine congrArg _ (List.map_congr_left fun g m => ?_)
  have tg (L : List Sit) : (L.flatMap fun j => List.ofFn (tags j)).length = 32 * L.length := length_flat _ _ _ fun _ _ => List.length_ofFn
  cases g
  case deal => exact length_flat _ _ _ fun _ _ => Byte.pack_length ..
  case packed => exact (np _ (List.mem_filter.1 m).1).elim
  case octets => rfl
  case sum => simp only [partSize]; split_ifs <;> exact Byte.pack_length ..
  case batched => exact List.length_append.trans (congrArg₂ _ (Byte.pack_length ..) (tg _))
  case echo => exact List.length_append.trans (congrArg₂ _ (Byte.pack_length ..) (tg _))
  all_goals exact Byte.pack_length ..
theorem round_facts (hk : key.committee = 0) (j : Sit) : ∀ n < 19, (∀ g ∈ rd key n, Linking.Field.Tags g → j ∉ g.targets (tb key) j) ∧ (∀ m, .packed m ∉ rd key n) ∧
    (2 ≤ n → n ≠ 3 → ∀ S, .octets S ∉ rd key n) ∧ (2 ≤ n → ((rd key n).map (partSize (tb key) j 256)).sum ≤ 2 ^ 25 - 48) := by
  have ns := not_self key j
  have three : ((tb key).partyList.erase j).length ≤ 3 := List.length_erase_le.trans (by rw [olds_three (t := tb key) (.inr ⟨key, hk, rfl⟩)]; rfl)
  refine rd_cases key (fun n F => (∀ g ∈ F, Linking.Field.Tags g → j ∉ g.targets (tb key) j) ∧ (∀ m, .packed m ∉ F) ∧
    (2 ≤ n → n ≠ 3 → ∀ S, .octets S ∉ F) ∧ (2 ≤ n → (F.map (partSize (tb key) j 256)).sum ≤ 2 ^ 25 - 48)) ?_ hk
  refine ⟨?_, ?_, ?_, ?_, fun n m _ _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ⟨by simp [Linking.Field.Tags, Field.targets, ns], by simp, by simp, fun two => ?_⟩
  iterate 2 omega
  all_goals
    simp only [partSize, show (tb key).receivers = ∅ from rfl, Field.entry, Field.targets, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    (try split_ifs) <;> simp only [MoulinHelped.Form.size, width, groups_tb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append, List.append_nil, if_true, Bool.false_eq_true, if_false] <;> omega
/-- From round 3 on the length of a body is fixed and fits a stream. -/
theorem body_facts (hk : key.committee = 0) (j : Sit) (n) (hn : n < 19) : (∀ g ∈ rd key n, Linking.Field.Tags g → j ∉ g.targets (tb key) j) ∧
    ∀ l : Link Tri, l.task = tb key → l.party = j → l.fields = rd key n → 2 ≤ n → ∀ b (o o' : Bytes) tags, (n = 3 → o.length = 256) → o'.length = 256 →
    (body l b o tags).length = (body l {} o' 0).length ∧ (body l b o tags).length ≤ 2 ^ 25 - 48 := by
  obtain ⟨a, np, no, sz⟩ := round_facts hk j n hn
  refine ⟨a, fun l lt lp lf two b o o' tags ho ho' => ?_⟩
  have e : (body l b o tags).length = (body l {} o' 0).length := by
    rw [body_size l (lf ▸ np), body_size l (lf ▸ np)]
    refine congrArg _ (List.map_congr_left fun g hg => ?_)
    have hg := (List.mem_filter.1 hg).1
    cases g
    case octets => exact (ho (by_contra fun u => no two u _ (lf ▸ hg))).trans ho'.symm
    all_goals rfl
  refine ⟨e, ?_⟩
  rw [e, body_size l (lf ▸ np), ho', lt, lp, lf]
  exact ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans (sz two)
theorem code_eq (hk : key.committee = 0) {past : List (Broadcast Tri)} (h1 : 1 ≤ past.length) (h : past.length < 18) (b : Message Tri) (seeds : Fin 64 → Dig) {tags : Sit → Mac}
    (z : ∀ i ≠ j, tags i = 0) (hs : past.length = 2 → ∀ c : Fin 64, (b.seeds c).isSome ↔ c.val < 4) :
    ∃ u, List.ofFn (N.wire.code (tb key) j past ({ b with seeds := fun _ => none }, fun c => (b.seeds c).map fun _ => seeds c, tags)) =
      body (linkAt (tb key) (past.length + 1) j) b u 0 := by
  obtain ⟨nd, sz⟩ := body_facts hk j (past.length + 1) (by omega)
  obtain ⟨lt, lf⟩ := link_at key (past.length + 1) j
  set u := (List.finRange 64).flatMap fun c : Fin 64 => ((b.seeds c).map fun _ => seeds c).elim [] List.ofFn
  obtain ⟨a, c⟩ := sz _ lt rfl lf (by omega) b u (List.replicate (64 * (tb key).audits) 0) tags (fun v => by
    rw [List.length_flatMap, List.map_congr_left (g := fun c : Fin 64 => if c.val < 4 then 64 else 0) fun c _ => ?_]
    · decide +kernel
    have := hs (by omega) c
    cases e : b.seeds c <;> rw [e] at this <;> simp at this <;> simp [this]) (List.length_replicate ..)
  have e : N.wire.size (tb key) j past = (body (linkAt (tb key) (past.length + 1) j) b u tags).length := (min_eq_left (a ▸ c)).trans a.symm
  refine ⟨u, Eq.trans (List.ext_getElem (by rw [List.length_ofFn, e]) fun k h1 h2 => ?_) (body_congr rfl rfl rfl b u z (by rw [lf, lt]; exact nd))⟩
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2
/-- In round 4 a party shows the audited seeds. -/
theorem seeds_shown {r₁ r₂ r₃ : Broadcast Tri} {s k} (e : ((tb key).plan.party (tb key) j).after [(r₁, r₁.list), (r₂, r₂.list), (r₃, r₃.list)] = .send s k) (hk : key.committee = 0) (o)
    (c : Fin 64) : ((s.body o).seeds c).isSome ↔ c.val ∈ r₃.audited := by
  obtain ⟨σ, st, rfl⟩ := (member_fly rfl).1 ⟨k, e⟩
  have deep : ∀ e live, Linking.Core.Deep Linking.Core.Short ((tb key).plan.program e live) 7 := fun _ _ => Linking.Core.deep_batching _ _ _ le_rfl _
  have ro : j ∈ (tb key).rounders := List.mem_toFinset.2 (ByteMove.Two.Script.Kind.dealers (.inr ⟨key, hk, rfl⟩) j)
  simp only [Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
  split_ifs at st with sq
  split at st
  · cases st
  · cases st
    have z : (tb key).attempts ≠ 0 := show 4 ≠ 0 by decide
    simp [Plan.sentAt, Plan.audit, z, ro]
  · rename_i out seen γ' e'
    have := ByteBlame.Road.reach_deep (deep _ _) e'
    simp at this; omega
end MoulinHelped.Sealed.OnBytes.Run
