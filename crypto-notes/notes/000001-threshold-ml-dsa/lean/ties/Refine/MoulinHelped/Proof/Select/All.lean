import Refine.MoulinHelped.Proof.Decode.Fields
import Refine.MoulinHelped.Proof.Select.Life
import Refine.MoulinHelped.Proof.Select.New
import Refine.MoulinHelped.Proof.Select.Note
import Refine.MoulinHelped.Proof.Select.Once
import Refine.MoulinHelped.Proof.Select.Widen
open MoulinMajority MoulinHelped
/-! # pick, and the claims on the selector -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t attempts : ℕ} {σ : ℕ → Party G}

/-- Each turn of pick settles one more party, and its steps are the game's. -/
theorem pick_spec (Φ : Fields) (R : Committee G ρ n t σ) (P : select.Selector) (a : List (Party G)) (linked : Slice U8) (h : Sound n t (G.f ρ) attempts P) (hl : Indexed n linked.val) :
    select.Selector.pick P linked ⦃ o P' => Sound n t (G.f ρ) attempts P' ∧ (∀ k ∈ o, Given n attempts P' k) ∧
      (∃ a', (∀ k ∈ o, a' = partiesOf σ k.allowed.val) ∧
        Picks ρ (partiesOf σ linked.val).toFinset (planner σ P a) (o.map (partiesOf σ ·.parties.val)) P'.bounded (planner σ P' a')) ∧
      (P'.bounded = true → Hard n t P') ⦄ := by
  have hn := h.sizes.2.2.2.2.2.2.2.1
  have hl' := hl.mono hn
  unfold select.Selector.pick
  step as ⟨T0, e0⟩
  unfold select.Selector.pick_loop
  refine loop.spec_decr_nat (fun x => 128 - #(bits x.2)) (fun x => Sound n t (G.f ρ) attempts x.1 ∧ bits x.2 ⊆ Icc 1 n ∧ ∃ a₁, ∀ o b p',
    Picks ρ ((bits x.2).image σ) (planner σ x.1 a₁) o b p' → Picks ρ (partiesOf σ linked.val).toFinset (planner σ P a) o b p') _ _ _ ?_
    ⟨h, e0 ▸ hl.nums_subset, a, fun o b p' x => by rwa [partiesOf_toFinset, ← e0]⟩
  rintro ⟨Q, T⟩ ⟨h1, h2, a₁, h3⟩
  dsimp only at h1 h2 h3
  simp only [select.Selector.pick_loop.body]
  refine spec_bind (pick_once_spec R Q h1 a₁) ?_
  rintro ⟨o, Q1⟩ ⟨o1, o2, o3, o4⟩
  rw [uncurry_apply_pair]
  rcases o with _ | k
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    refine (spec_ok _).2 ⟨o1, by simp, ⟨a₁, by simp, h3 _ _ _ ?_⟩, fun x => (o3 x).2.2⟩
    show Picks ρ _ _ none Q1.bounded (planner σ Q1 a₁)
    cases hb : Q1.bounded
    · obtain ⟨z, hz⟩ := o4 hb
      rw [show planner σ Q1 a₁ = ((planner σ Q a₁).pick ρ z).1 by rw [hz]; rfl]
      exact .none z (by rw [hz]; rfl)
    · rw [(o3 hb).2.1]; exact .stop
  have hb : Q1.bounded = false := by
    cases hb : Q1.bounded
    exacts [rfl, absurd (o3 hb).1 (by simp)]
  obtain ⟨z, hz⟩ := o4 hb
  obtain ⟨g, -⟩ := o2 k rfl
  have z1 : planner σ Q1 (partiesOf σ k.allowed.val) = ((planner σ Q a₁).pick ρ z).1 := by rw [hz]; rfl
  have z2 : ((planner σ Q a₁).pick ρ z).2 = some (partiesOf σ k.parties.val) := by rw [hz]; rfl
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine spec_bind (widens G ρ n t σ attempts Q1 k R o1 g) ?_
  rintro ⟨W, _, _⟩ ⟨w1, -, w3, -⟩
  dsimp only at w1 w3
  rw [z1] at w1
  have sW : Indexed n W.val := fun s m => g.allowed.1 s (w3.subset m)
  have hr : (nums W.val).Pairwise (· < ·) := (List.pairwise_cons.1 g.allowed.2.1).2.sublist (w3.sublist.map _)
  simp only [uncurry_apply_pair]
  have s1 : Indexed 128 (alloc.vec.Vec.deref W).val := deref_val _ ▸ sW.mono hn
  step as ⟨S, eS⟩
  step as ⟨nT, eT⟩
  step as ⟨A, eA⟩
  have eA' : bits A = (nums W.val).toFinset \ bits T := by
    rw [show A = S &&& ~~~T from UScalar.eq_of_val_eq (by rw [eA, eT]), bits_and_not, eS, deref_val]
  have mem {s : U8} (hs : s ∈ W.val) : σ s.val ∈ (bits T).image σ ↔ s.val ∈ bits T := R.mem_image h2 (sW.mem hs)
  split_ifs with hA
  · refine (spec_ok _).2 ⟨o1, fun k' x => (o2 k' x).1, ⟨_, by rintro _ ⟨⟩; rfl, h3 _ _ _ ?_⟩, fun x => by simp [hb] at x⟩
    dsimp only
    rw [hb, z1]
    refine .some z z2 fun i hi => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (w1 ▸ hi : i ∈ partiesOf σ W.val)
    rw [hA, bits_zero, eq_comm, sdiff_eq_empty_iff_subset] at eA'
    exact (mem hs).2 (eA' (List.mem_toFinset.2 (List.mem_map_of_mem hs)))
  · step as ⟨v, ev⟩
    have ev' : nums v.val = (nums W.val).filter (· ∉ bits T) := by
      rw [ev, eA']
      refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_sort _ _) ((hr.imp le_of_lt).filter _) ?_
      rw [List.perm_ext_iff_of_nodup (sort_nodup _ _) ((hr.imp ne_of_lt).filter _)]
      intro i; simp
    have hv : (partiesOf σ W.val).filter (· ∉ (bits T).image σ) = partiesOf σ v.val := by
      rw [partiesOf_eq v.val, ev', partiesOf, nums, List.filter_map, List.filter_map, List.map_map]
      exact congrArg _ (List.filter_congr fun s hs => by simp only [Function.comp, mem hs])
    have hv2 : Indexed n v.val := fun s hs => by
      have : s.val ∈ nums v.val := List.mem_map_of_mem hs
      rw [ev'] at this
      exact mem_Icc.1 (sW.nums_subset (List.mem_toFinset.2 (List.mem_filter.1 this).1))
    have hv3 : v.val.Nodup := List.Nodup.of_map (·.val) (show (nums v.val).Nodup from ev ▸ sort_nodup _ _)
    refine spec_bind (note_spec Φ G ρ n t σ attempts Q1 (partiesOf σ k.allowed.val) k.parties.val _ { silent := partiesOf σ v.val } R o1 g.indexed g.clear
      ⟨⟨rfl, by simp [Indexed]⟩, ⟨rfl, by simp⟩, ⟨rfl, hv2, hv3⟩, trivial⟩) fun Q2 ⟨n1, n2, _⟩ => ?_
    step as ⟨T1, eT1⟩
    have eT1' : bits T1 = bits T ∪ (nums W.val).toFinset := by rw [bits_or_of eT1, eA', union_sdiff_self_eq_union]
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 (mt bits_eq_empty.1 hA)
    rw [eA', mem_sdiff] at hs
    refine ⟨n1, eT1' ▸ union_subset h2 sW.nums_subset, ⟨partiesOf σ k.allowed.val, fun o b p' x => h3 _ _ _ (.again z z2 w1 ?_ ?_)⟩, ?_⟩
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs.1)
      exact ⟨_, List.mem_map_of_mem hs', fun y => hs.2 ((mem hs').1 y)⟩
    · rwa [hv, ← z1, ← n2, partiesOf_toFinset, ← image_union, ← eT1']
    · have : bits T ⊂ bits T1 := eT1' ▸ (ssubset_iff_of_subset subset_union_left).2 ⟨s, mem_union_right _ hs.1, hs.2⟩
      have := card_lt_card this
      have := card_bits T1
      omega

theorem exists_committee (hG : G.Ok) (hn : 1 ≤ n) (h : (G.members ρ).image G.point = Icc 1 n) : ∃ σ, Committee G ρ n (G.minBatch ρ) σ := by
  have ex (s) (hs : s ∈ Icc 1 n) : ∃ i ∈ G.members ρ, G.point i = s := mem_image.1 (h ▸ hs)
  haveI : Nonempty (Party G) := ⟨(ex 1 (mem_Icc.2 ⟨le_rfl, hn⟩)).choose⟩
  choose! σ h1 h2 using ex
  refine ⟨σ, hG, Subset.antisymm (fun i hi => ?_) (image_subset_iff.2 h1), h2, rfl, hn⟩
  have hp : G.point i ∈ Icc 1 n := h ▸ mem_image_of_mem _ hi
  exact mem_image.2 ⟨_, hp, (hG.2 ρ).1.injOn (h1 _ hp) hi (h2 _ hp)⟩
theorem plan_reads (P : select.Selector) : select.Selector.impl.named P = ok P.named.deref ∧ select.Selector.impl.pairs P = ok P.pairs.deref ∧
    select.Selector.impl.queue P = ok P.queue.deref ∧ select.Selector.impl.suspects P = ok P.suspects.deref ∧
    select.Selector.impl.wide P = ok P.wide ∧ select.Selector.impl.failed P = ok P.failed ∧
    select.Selector.impl.bounded P = ok P.bounded := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
open Polynomial in
theorem decode_one {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K) (xs ys : Slice F) (degree errors : Usize)
    (hx : A.Good xs.val) (hy : A.Good ys.val) (hd : (xs.val.map A.val).Nodup) (hn : degree.val + 2 * errors.val + 2 ≤ Usize.max) :
    decode.decode I xs ys degree errors ⦃ r => ∀ a ∈ r, ∀ B : K[X], B.natDegree ≤ degree.val →
      MoulinMajority.Judge.misses B (A.pts xs.val ys.val) ≤ errors.val → B = A.poly a.val ⦄ := by
  refine spec_mono (decode_spec A xs ys degree errors hx hy hd hn) ?_
  rintro r h a rfl B h1 h2
  obtain ⟨-, l1, l2, l3, l4⟩ := h
  have e : (A.pts xs.val ys.val).length = xs.val.length := by simp [Arith.pts, l2]
  refine Judge.within_unique (f := degree.val) ?_ (by omega) h1 ?_ (h2.trans (by omega)) (l4.trans (by omega))
  · rwa [Arith.pts, List.map_fst_zip (by simp [l2])]
  · exact natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hk; omega)
theorem plan_meets : PlanMeets :=
  ⟨with_spec, signed_spec, note_spec fields, fun _ _ _ _ _ _ P a linked R h hl => pick_spec fields R P a linked h hl⟩
theorem judge_plan_all : JudgeMeets ∧ JudgeRefuses ∧ PlanMeets ∧ Lives ∧ BoundedOnCode ∧ SureOnCode :=
  ⟨judge_meets fields, judge_refuses, plan_meets, lives_of plan_meets, bounded_of plan_meets, sure_of plan_meets⟩
end Refine.Helped.Plan
