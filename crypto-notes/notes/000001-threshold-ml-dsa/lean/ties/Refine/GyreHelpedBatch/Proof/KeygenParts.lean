import Refine.GyreHelpedBatch.Proof.KeygenBase
import Refine.GyreHelpedBatch.Proof.LinkForget
import Refine.GyreHelpedBatch.Proof.Image
/-! # The short calls of key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem inTurn_at (l : ℕ) (f : ℕ → Deal.Form → Fq) (odd : Bool) {c : ℕ} : ∀ m, c < m →
    (inTurn l m f).getD (2 * c + odd.toNat) 0 = f c (if odd then .level l else .share)
  | m + 1, h => by
    have hl := Forms.inTurn_length l m f
    have ho : odd.toNat ≤ 1 := Bool.toNat_le odd
    rw [Forms.inTurn_succ, List.append_assoc]
    by_cases e : c < m
    · rw [List.getD_append _ _ _ _ (by omega), inTurn_at l f odd m e]
    · obtain rfl : c = m := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
      cases odd <;> rfl
theorem bytes_eq (v w : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v w = ok (decide (v.val = w.val)) := by
  have all : ∀ l l' : List U8, l.length = l'.length →
      List.allM (fun x : U8 × U8 => match x with | (a, b) => core.cmp.PartialEqU8.eq a b) (l.zip l') = ok (decide (l = l')) := by
    intro l
    induction l with
    | nil => rintro (_ | _) h <;> simp_all <;> rfl
    | cons a l ih =>
      rintro (_ | ⟨b, l'⟩) h
      · simp at h
      have ih := ih l' (by simpa using h)
      by_cases c : a = b <;> simp_all [List.allM] <;> rfl
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact all _ _ ‹_›
  · rw [decide_eq_false fun e => ‹¬ _› (congrArg List.length e)]
theorem Committee.fields {c : keygen.Committee} {d : Committee} (hc : Committee.of c = d) : c.holders.val = d.N ∧ c.threshold.val = d.T ∧
    c.helpers.val = d.M ∧ c.corrupt.val = d.h ∧ c.lanes.val = d.k ∧ c.level.val = d.l ∧ c.shared = d.shared := by
  rw [← hc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable [Wide] {w : Member} {c : keygen.Committee} (hc : Committee.of c = w.c)
theorem k_values : keygen.K_VALUES ⦃ r => r.val = 3124 ⦄ := by
  have := Wide.max
  have : key.V_LEN.val = 284 := by simp [key.V_LEN]
  unfold keygen.K_VALUES
  step as ⟨r, h⟩
  omega
theorem valid_spec (c : keygen.Committee) : c.valid ⦃ b => (Committee.of c).Valid ↔ b = true ⦄ := by
  have := Wide.max
  have m : key.MOST.val = 1024 := by simp [key.MOST]
  have m' : key.MOST_HELPERS.val = 128 := by simp [key.MOST_HELPERS]
  unfold keygen.Committee.valid
  refine WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ 1 ≤ c.threshold.val ∧ c.threshold.val ≤ c.holders.val ∧ c.holders.val ≤ 1024 ∧
    c.helpers.val ≤ 128 ∧ c.corrupt.val ≤ c.helpers.val ∧ c.level.val ≤ c.helpers.val) ?_ fun a ha => ?_
  · split_ifs <;> refine (spec_ok _).2 ?_ <;> simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
  refine WP.spec_bind (Pₘ := fun b : Bool => b = true ↔ a = true ∧ 2 ≤ c.helpers.val ∧ 1 ≤ c.lanes.val ∧ c.lanes.val ≤ c.corrupt.val + 1 ∧
    c.lanes.val ≤ c.level.val ∧ 2 * c.corrupt.val + c.lanes.val + c.level.val - 2 < c.helpers.val) ?_ fun s hs => ?_
  · split
    · have := ha.1 ‹_›
      split
      swap
      · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)
      split
      · step as ⟨i, hi⟩
        split
        · split
          · step as ⟨i1, h1⟩
            step as ⟨i2, h2⟩
            step as ⟨i3, h3⟩
            step as ⟨i4, h4, _⟩
            simp only [decide_eq_true_eq, ‹a = true›, true_and]
            scalar_tac
          · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)
        · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)
      · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)
    · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; exact fun h => ‹¬ _› h.1)
  rw [ha] at hs
  unfold Committee.Valid Committee.of
  dsimp only
  split
  · have := hs.1 ‹_›
    split
    · rename_i sh
      simp only [sh, forall_const]
      split
      · split
        · step as ⟨i, hi⟩
          split
          · step as ⟨i1, h1⟩
            step as ⟨i2, h2⟩
            simp only [decide_eq_true_eq]
            have e1 : 2 ≤ c.threshold.val := by scalar_tac
            have e2 : c.helpers.val = c.holders.val := congrArg UScalar.val ‹c.helpers = c.holders›
            have e3 : i.val = c.threshold.val := congrArg UScalar.val ‹i = c.threshold›
            rw [show i1 ≥ i2 ↔ i2.val ≤ i1.val from Iff.rfl]
            omega
          · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, iff_false]; scalar_tac)
        · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, iff_false]; scalar_tac)
      · exact (spec_ok _).2 (by simp only [Bool.false_eq_true, iff_false]; scalar_tac)
    · rename_i sh
      exact (spec_ok _).2 (by simp only [sh, Bool.false_eq_true, false_implies, and_true, iff_true]; omega)
  · rename_i n
    refine (spec_ok _).2 ?_
    simp only [Bool.false_eq_true, iff_false]
    exact fun h => n (hs.2 (by omega))
theorem tagged_spec (tag : U8) (body : Slice U8) (h : Small body.val) : keygen.tagged tag body ⦃ r => r.val = tag :: body.val ⦄ := by
  have := Wide.max
  unfold GyreHelped.Small at h
  unfold keygen.tagged
  step as ⟨i, hi⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity U8 i) tag (by simp; omega) as ⟨o, ho⟩
  refine spec_mono (extend_spec' core.clone.CloneU8 (fun _ => rfl) o body (by rw [ho]; simp; omega)) fun r hr => ?_
  rw [hr, ho]; rfl
theorem elements_spec {v : ℕ → Fq} {m : ℕ} (s : Slice U32) (n : Usize) (hs : Holds s.val ((List.range m).map v)) (h : 11 * n.val ≤ m)
    (hn : n.val < 2 ^ 32) : keygen.elements s n ⦃ r => HoldsF r.val (ofFn fun e : Fin n.val => elem fun b => v (e.val * 11 + b.val)) ⦄ := by
  have := Wide.max
  unfold keygen.elements keygen.elements_loop
  refine spec_mono (push_loop _ (fun e a => IsF a (elem fun b => v (e * 11 + b.val))) _ _ rfl ?_ ?_)
    fun r h => holdsF_ofFn h.1 fun e => h.2 e e.2
  · intro e it it' x he en hx
    simp only [keygen.elements_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    step with at_spec s i hs (by rw [List.length_map, List.length_range]; omega) as ⟨a, ha⟩
    step as ⟨x', hx'⟩
    refine ⟨a, x', ?_, hx', rfl⟩
    convert ha using 3 with b
    have := b.2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range]
    congr 1; omega
  · intro it it' x en
    simp [keygen.elements_loop.body, en]
theorem half_spec {l m : ℕ} {f : ℕ → Deal.Form → Fq} (s : Slice U32) (odd : Bool) (n : Usize) (hs : Holds s.val (inTurn l m f))
    (h : n.val ≤ m) (hm : m < 2 ^ 32) : keygen.half s odd n ⦃ r =>
      Holds r.val ((List.range n.val).map fun c => f c (if odd then .level l else .share)) ⦄ := by
  have := Wide.max
  have hl := hs.length
  rw [Forms.inTurn_length] at hl
  have ho : odd.toNat ≤ 1 := Bool.toNat_le odd
  unfold keygen.half keygen.half_loop
  refine spec_mono (push_loop _ (fun c a => Is a (f c (if odd then .level l else .share))) _ _ rfl ?_ ?_) fun r h => holds_range h.1 h.2
  · intro c it it' x hc en hx
    have e := UScalar.cast_fromBool_val_eq .Usize odd
    simp only [keygen.half_loop.body, en, bind_tc_ok, Std.lift]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with slice_get s j (by omega) as ⟨a, ha⟩
    step as ⟨x', hx'⟩
    refine ⟨a, x', ?_, hx', rfl⟩
    rw [ha, ← inTurn_at l f odd m (by omega), show 2 * c.val + odd.toNat = j.val by omega]
    exact hs.getD (by omega)
  · intro it it' x en
    simp [keygen.half_loop.body, en]
theorem hand_body_spec {a b d} (im : Slice U8) (rho : Array U8 32#usize) (t u v : Slice U32) (hi : im.val.length = 17886) (ht : Holds t.val a)
    (hu : Holds u.val b) (hv : Holds v.val d) (h : a.length < 2 ^ 23 ∧ b.length < 2 ^ 23 ∧ d.length < 2 ^ 23) : keygen.hand_body im rho t u v ⦃ r =>
      bytes r.val = bytes im.val ++ bytes rho.val ++ three a ++ three b ++ three d ∧ Small r.val ⦄ := by
  have := Wide.max
  unfold keygen.hand_body
  simp only [Std.lift, bind_tc_ok]
  step as ⟨o₀, ho₀⟩
  have l00 : o₀.val = im.val := by simp [ho₀]
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o₀ rho.to_slice (by rw [l00, hi]; simp; omega) as ⟨o, ho⟩
  rw [l00] at ho
  have l0 : o.val.length = 17918 := by simp [ho, hi]
  step with bytes_of_spec t ht (by unfold GyreHelped.Small; omega) as ⟨p, hp⟩
  have l1 : p.val.length = 3 * a.length := by rw [← bytes_length, hp, three_length]
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o p.deref (by rw [deref_val]; omega) as ⟨o1, h1⟩
  step with bytes_of_spec u hu (by unfold GyreHelped.Small; omega) as ⟨p2, hp2⟩
  have l2 : p2.val.length = 3 * b.length := by rw [← bytes_length, hp2, three_length]
  rw [deref_val] at h1
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o1 p2.deref (by rw [deref_val, h1, List.length_append]; omega) as ⟨o2, h2⟩
  step with bytes_of_spec v hv (by unfold GyreHelped.Small; omega) as ⟨p3, hp3⟩
  have l3 : p3.val.length = 3 * d.length := by rw [← bytes_length, hp3, three_length]
  rw [deref_val] at h2
  refine spec_mono (extend_spec' core.clone.CloneU8 (fun _ => rfl) o2 p3.deref (by rw [deref_val, h2, h1, List.length_append, List.length_append]; omega)) fun r hr => ?_
  rw [hr, deref_val, h2, h1]
  refine ⟨by simp only [bytes_append, hp, hp2, hp3, ho, to_slice_val], ?_⟩
  simp only [GyreHelped.Small, List.length_append]
  omega
theorem distinct_spec (keys : Slice (alloc.vec.Vec U8)) : keygen.distinct keys ⦃ b => b = true ↔ (owned keys.val).Nodup ⦄ := by
  have len : keys.len.val = keys.val.length := by simp
  have top : keys.val.length ≤ Usize.max := keys.property
  unfold keygen.distinct keygen.distinct_loop0
  refine spec_mono (all_loop _ (fun p => ∀ q, p + 1 ≤ q → q < keys.val.length → keys.val[p]!.val ≠ keys.val[q]!.val) _ _ true (by simp) ?_ ?_)
    fun b h => h.trans ?_
  · intro p it it' x _ hp e
    simp only [keygen.distinct_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    have inner : keygen.distinct_loop0_loop0 ⟨i, keys.len⟩ keys x p ⦃ b => b = true ↔ x = true ∧
        ∀ q, i.val ≤ q → q < keys.len.val → keys.val[p.val]!.val ≠ keys.val[q]!.val ⦄ := by
      unfold keygen.distinct_loop0_loop0
      refine all_loop _ (fun q => keys.val[p.val]!.val ≠ keys.val[q]!.val) _ _ x (by omega) ?_ ?_
      · intro q it it' z _ hq e
        simp only [keygen.distinct_loop0_loop0.body, e, bind_tc_ok]
        step with slice_get keys p (by omega) as ⟨u, hu⟩
        step with slice_get keys q (by omega) as ⟨v, hv⟩
        simp only [bytes_eq, bind_tc_ok, decide_eq_true_eq]
        rw [← hu, ← hv]
        split <;> rename_i c
        · exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
        · exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
      · intro it it' z e
        simp [keygen.distinct_loop0_loop0.body, e]
    step with inner as ⟨b, hb⟩
    exact ⟨b, rfl, by rw [hb, hi, len]⟩
  · intro it it' x e
    simp [keygen.distinct_loop0.body, e]
  · rw [List.Nodup, List.pairwise_iff_getElem, len]
    simp only [owned, List.length_map, List.getElem_map, ne_eq, bytes_inj, true_and]
    refine ⟨fun h i j hi hj ij => ?_, fun h i _ hi j ij hj => ?_⟩
    · have := h i (by simp) hi j ij hj
      rwa [getElem!_pos _ i hi, getElem!_pos _ j hj] at this
    · rw [getElem!_pos _ i hi, getElem!_pos _ j hj]
      exact h i j hi hj ij
include hc
theorem parties_spec : c.parties ⦃ r => r.val = w.c.parties ⦄ := by
  have := Wide.max
  have b := w.bounds
  obtain ⟨a1, -, a3, -, -, -, a7⟩ := Committee.fields hc
  unfold keygen.Committee.parties Committee.parties
  rw [a7]
  split
  · exact (spec_ok _).2 a1
  · step as ⟨r, hr⟩
    omega
theorem is_helper_eq (p : Usize) : c.is_helper p = ok (decide (p.val < w.c.M)) := by
  rw [← (Committee.fields hc).2.2.1]
  simp [keygen.Committee.is_helper]
theorem is_holder_eq (p : Usize) : c.is_holder p = ok (decide (w.c.IsHolder p.val)) := by
  obtain ⟨-, -, a3, -, -, -, a7⟩ := Committee.fields hc
  unfold keygen.Committee.is_holder Committee.IsHolder
  simp only [← a3, ← a7]
  cases c.shared <;> simp
theorem holder_party_spec (i : Usize) (h : i.val < w.c.N) : c.holder_party i ⦃ r => r.val = w.c.holder i.val ⦄ := by
  have := Wide.max
  have b := w.bounds
  obtain ⟨-, -, a3, -, -, -, a7⟩ := Committee.fields hc
  unfold keygen.Committee.holder_party Committee.holder
  rw [a7]
  split
  · exact (spec_ok _).2 rfl
  · step as ⟨r, hr⟩
    omega
theorem holder_of_spec (p : Usize) (h : w.c.IsHolder p.val) (hp : p.val < w.c.parties) :
    c.holder_of p ⦃ r => r.val < w.c.N ∧ w.c.holder r.val = p.val ⦄ := by
  obtain ⟨-, -, a3, -, -, -, a7⟩ := Committee.fields hc
  unfold keygen.Committee.holder_of Committee.holder
  unfold Committee.IsHolder at h
  unfold Committee.parties at hp
  rw [a7]
  split <;> rename_i s
  · rw [if_pos s] at hp
    exact (spec_ok _).2 ⟨hp, rfl⟩
  · rw [if_neg s] at hp
    have := h.resolve_left s
    step as ⟨r, hr, _⟩
    omega
theorem dealt_values_spec (p : Usize) : c.dealt_values p ⦃ r => r.val = w.c.count p.val ⦄ := by
  have := Wide.max
  have : levels.BLIND.val = 16 := by simp [levels.BLIND]
  unfold keygen.Committee.dealt_values Committee.count
  simp only [is_helper_eq hc, is_holder_eq hc, bind_tc_ok, decide_eq_true_eq]
  split_ifs <;> (try step with k_values as ⟨k, hk⟩) <;> (try simp only [bind_tc_ok]) <;> step as ⟨r, hr⟩ <;> scalar_tac
theorem handed_spec : c.handed ⦃ r => r.val = w.c.handed ⦄ := by
  have := Wide.max
  have b := w.bounds
  have : key.N1.val = 1280 := by simp [key.N1]
  have a1 := (Committee.fields hc).1
  unfold keygen.Committee.handed keygen.SIGMA_VALUES Committee.handed
  step as ⟨i, hi⟩
  have e : i.val = 2816 := hi
  step as ⟨j, hj⟩
  rw [e] at hj
  step as ⟨r, hr⟩
  omega
theorem committee_bytes : c.bytes ⦃ r => bytes r.val = w.c.bytes ⦄ := by
  have := Wide.max
  have b := w.bounds
  have v := w.valid.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := Committee.fields hc
  unfold keygen.Committee.bytes keygen.Committee.shape keygen.Committee.bytes_loop
  simp only [Std.lift, bind_tc_ok]
  generalize hs : Array.make 6#usize _ _ = s
  have es : nats s.val = [w.c.N, w.c.T, w.c.M, w.c.h, w.c.k, w.c.l] := by rw [← hs, made]; simp [nats, *]
  refine WP.spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = ((nats s.val).take k).flatMap (le 4) ∧ o.val.length = 4 * k)
    (fun o : alloc.vec.Vec U8 => bytes o.val = (nats s.val).flatMap (le 4) ∧ o.val.length = 24) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun o ho => ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < 6 := hi
    have g := nats_get es (i := i.val) hi
    simp only [keygen.Committee.bytes_loop.body, e, bind_tc_ok, Std.lift]
    step with array_get s i hi as ⟨a, ha⟩
    have lt : a.val < 2 ^ 32 := by
      rw [ha, g]
      have : ∀ z ∈ [w.c.N, w.c.T, w.c.M, w.c.h, w.c.k, w.c.l], z < 2 ^ 32 := by simp; omega
      rw [List.getD_eq_getElem _ _ hi]; exact this _ (List.getElem_mem _)
    step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o (core.num.U32.to_le_bytes (UScalar.cast .U32 a)).to_slice (by simp; omega) as ⟨o', h'⟩
    refine ⟨_, rfl, ?_, by simp [h', h2]; omega⟩
    rw [h', bytes_append, h1, to_slice_val, le_cast a lt, List.take_succ_eq_append_getElem (by rw [es]; exact hi), List.flatMap_append,
      ha, nats_get (x := nats s.val) rfl (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rintro it it' o e ⟨h1, h2⟩
    simp only [keygen.Committee.bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], h2⟩
  step as ⟨r, hr⟩
  rw [hr, bytes_append, ho.1, es, Committee.bytes, a7]
  cases w.c.shared <;> rfl
/-- The public value of a key, which exists exactly if ExpandA ends. -/
theorem public_of_spec {ρ : Rho} {τ : Vec 6 Fq} {κ : Dig} (rho) (t : Slice U32) (kid) (hr : bytes rho.val = ofFn ρ) (ht : Holds t.val (ofFn τ))
    (hk : bytes kid.val = ofFn κ) : keygen.public_of rho t kid c ⦃ r => match r with
      | .Ok p => expand ρ ≠ none ∧ IsPublic p (w.c.setting w.valid (ρ, (expand ρ).getD 0) τ κ)
      | .Err e => e = .Rule ∧ expand ρ = none ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := Committee.fields hc
  unfold keygen.public_of keygen.Committee.shape
  simp only [bind_tc_ok]
  step with makesPublic rho t kid _ as ⟨o, ho⟩
  cases o with
  | some p =>
    obtain ⟨P, hP, e1, e2, e3, e4⟩ := ho
    obtain ⟨A, hA, -, eA⟩ := hP.matrix
    have r1 : P.a.1 = ρ := List.ofFn_injective (by rw [← hP.rho, e1, hr])
    have r2 : P.t = τ := List.ofFn_injective (hP.t.right_unique (e2 ▸ ht))
    have r3 : P.kid = ofFn κ := by rw [← hP.kid, e3, hk]
    have r4 : expand ρ = some P.a.2 := by rw [expand, ← r1, Option.mem_def.1 hA, ← eA]; rfl
    have r5 := hP.shape
    rw [← e4, made] at r5
    simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true, a1, a2, a3, a4, a5, a6] at r5
    have : P = w.c.setting w.valid (ρ, (expand ρ).getD 0) τ κ := by
      rw [r4]
      obtain ⟨⟨_, _⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := P
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := r5
      dsimp only at r1 r2 r3
      subst r1 r2 r3
      rfl
    simp only [core.option.Option.ok_or, branch_Ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨by rw [r4]; simp, this ▸ hP⟩
  | none =>
    simp only [core.option.Option.ok_or, branch_Err, bind_tc_ok, residual_Err]
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    by_contra n
    refine ho ⟨w.c.setting w.valid (ρ, 0) τ κ, hr, ht, by rw [made]; simp [nats, Committee.setting, *], ?_⟩
    show (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn ρ)).isSome = true
    rw [Option.isSome_iff_ne_none]
    exact fun e => n (by rw [expand, e]; rfl)
variable [X : Streams] {O : Oracles} (hX : Draws X O) (hL : Levels)
include hX hL
theorem party_seeds_spec (p : Usize) (hp : p.val < w.c.parties) : c.seeds p ⦃ r =>
    nats r.val = (cycle w.c.M (if p.val < w.c.M then p.val + 1 else p.val - w.c.M) w.c.h).map (·.val) ∧
    ∀ (b : Fin w.c.M) (b' : Usize), b'.val = b → levels.is_seeded r.deref b' ⦃ z => z = true ↔ b ∈ w.c.seeds p.val ⦄ ⦄ := by
  have b := w.bounds
  obtain ⟨-, -, a3, a4, -, -, a7⟩ := Committee.fields hc
  unfold keygen.Committee.seeds
  simp only [is_helper_eq hc, is_holder_eq hc, bind_tc_ok, decide_eq_true_eq]
  have first : (if w.c.IsHolder p.val then c.holder_of p else ok 0#usize) ⦃ r => r.val < 2 ^ 32 ∧ (¬ p.val < w.c.M → r.val = p.val - w.c.M) ⦄ := by
    split <;> rename_i s
    · refine spec_mono (holder_of_spec hc p s hp) fun r ⟨h1, h2⟩ => ⟨by omega, fun n => ?_⟩
      unfold Committee.holder at h2
      unfold Committee.parties at hp
      split at h2 <;> rename_i u
      · have := b.2.2.2.2.2.2.2.2.2.2.2.2 u; omega
      · omega
    · exact (spec_ok _).2 ⟨by simp, fun n => absurd (.inr (by omega)) s⟩
  step with first as ⟨k, k1, k2⟩
  refine spec_mono (Forms.seeded_spec c.helpers c.corrupt p k _ (by omega) (by omega) (by omega) k1) fun r hr => ?_
  have e : nats r.val = (cycle w.c.M (if p.val < w.c.M then p.val + 1 else p.val - w.c.M) w.c.h).map (·.val) := by
    rw [hr, a3, a4]
    by_cases u : p.val < w.c.M
    · simp only [u, decide_true, if_true]
    · simp only [u, decide_false, Bool.false_eq_true, if_false, k2 u]
  exact ⟨e, fun j j' hj => spec_mono (Forms.is_seeded_spec r.deref (by rw [deref_val, e]) j j' hj) fun z hz =>
    hz.trans (Forms.mem_cycle (by omega) j)⟩
theorem party_sent_spec (y : Party w.c) (p b' : Usize) (b : Fin w.c.M) (hp : p.val < w.c.parties) (hb : b'.val = b) :
    c.sent p b' ⦃ r => r.val = (y.sent O w p.val 0 b).length ∧ r.val ≤ 6280 ⦄ := by
  have := Wide.max
  have self : w.c.helper p.val = some b ↔ p = b' := by
    unfold Committee.helper
    split
    · exact ⟨fun e => UScalar.eq_of_val_eq (by rw [hb, ← Option.some.inj e]), fun e => congrArg some (Fin.ext ((congrArg UScalar.val e).trans hb))⟩
    · exact ⟨nofun, fun e => absurd b.2 (by rw [← hb, ← e]; assumption)⟩
  unfold keygen.Committee.sent Party.sent Deal.formSent
  split
  · rw [if_pos (.inr (self.2 ‹_›))]; exact (spec_ok _).2 ⟨rfl, by simp⟩
  step with party_seeds_spec hc hX hL p hp as ⟨v, _, hv⟩
  step with hv b b' hb as ⟨z, hz⟩
  split
  · rw [if_pos (.inl (hz.1 ‹_›))]; exact (spec_ok _).2 ⟨rfl, by simp⟩
  rw [if_neg fun h => h.elim (fun h => ‹¬ z = true› (hz.2 h)) fun h => ‹¬ p = b'› (self.1 h), List.length_mapIdx]
  step with dealt_values_spec hc p as ⟨i, hi⟩
  have : w.c.count p.val ≤ 3140 := by unfold Committee.count; split_ifs <;> omega
  step as ⟨r, hr⟩
  have l := Forms.inTurn_length w.c.l (w.c.count p.val) fun c f =>
    (Deal.formPoly (w.c.seeds p.val) 0 (fun a => y.stream O w p.val a) c f).eval (helperPt b)
  exact ⟨(show r.val = 2 * w.c.count p.val by omega).trans l.symm, by omega⟩
end

variable [Wide] [X : Streams] {O : Oracles} {w : Member} {y : Party w.c} {x : keygen.Party}
theorem links_eq {l} (h : x.links = some l) : keygen.Party.impl.links x = ok (.Ok l) := by
  simp [keygen.Party.impl.links, h, gyre_helped.core.option.Option.as_deref, core.option.Option.ok_or,
    core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
/-- Forgetting keeps the fixed fields, the step, the keys and the pair keys. -/
theorem party_forget_spec (x : keygen.Party) : x.forget_run ⦃ x' => x'.committee = x.committee ∧ x'.geo = x.geo ∧ x'.me = x.me ∧
    x'.task = x.task ∧ x'.run = x.run ∧ x'.step = x.step ∧ x'.kid = x.kid ∧ x'.public = x.public ∧ x'.holder_key = x.holder_key ∧
    x'.helper_key = x.helper_key ∧ x'.links.map (·.lasting) = x.links.map (·.lasting) ⦄ := by
  have l0 : keygen.Party.forget_run_loop0 ⟨0#usize, x.dealt.len⟩ x.dealt ⦃ _ => True ⦄ := by
    unfold keygen.Party.forget_run_loop0
    refine index_loop _ (fun _ (v : alloc.vec.Vec _) => v.val.length = x.dealt.val.length) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e h
      have hi : i.val < v.val.length := by scalar_tac
      simp only [keygen.Party.forget_run_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨a, back, _, hb⟩
      simp only [wipe32, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp [hb, h]⟩
    · intro it it' v e _
      simp only [keygen.Party.forget_run_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  have l1 : keygen.Party.forget_run_loop1 ⟨0#usize, x.sigma.len⟩ x.sigma ⦃ _ => True ⦄ := by
    unfold keygen.Party.forget_run_loop1
    refine index_loop _ (fun _ (v : alloc.vec.Vec _) => v.val.length = x.sigma.val.length) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e h
      have hi : i.val < v.val.length := by scalar_tac
      simp only [keygen.Party.forget_run_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨a, back, _, hb⟩
      rw [wipe_list (d := Array.repeat 11#usize 0#u32) (fun _ => rfl), bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp [hb, h]⟩
    · intro it it' v e _
      simp only [keygen.Party.forget_run_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  unfold keygen.Party.forget_run
  simp only [wipe_bytes, wipe32, bind_tc_ok]
  step with l0 as ⟨v⟩
  step with l1
  split <;> rename_i e
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [e]⟩
  · step with forget_run_spec as ⟨l, hl⟩
    simp [e, hl]
theorem party_open_spec {v} (x : keygen.Party) (points : alloc.vec.Vec U32) (hv : Holds points.val v) (h : Small v) :
    x.open points ⦃ r x' => Sent r (19 :: wire v) ∧ x' = { x with opened := points } ⦄ := by
  unfold keygen.Party.open
  simp only [Std.lift, bind_tc_ok]
  step
  step as ⟨u, hu⟩
  step with put_bytes_spec u (Array.make 1#usize [keygen.OPEN]).to_slice (by simp [hu]) (by simp) as ⟨u1, h1⟩
  have l1 : u1.out.val.length = 1 := by simpa [hu] using congrArg List.length h1
  step with put_values_spec u1 points.deref (by omega) (by rwa [deref_val]) h as ⟨u2, h2⟩
  step as ⟨r, hr⟩
  rw [Sent, hr, h2, h1, hu, to_slice_val, made]
  simp [keygen.OPEN]; rfl
variable (hX : Draws X O)
include hX
theorem seal_mac_spec (key run) (a b : Usize) (stage : U32) (d) (body : Slice U8) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) (h : Small body.val) :
    keygen.seal_mac key run (a, b) stage d body ⦃ r => bytes r.val = ofFn (O.short (label "seal")
      [bytes key.val, bytes run.val, le 4 a.val, le 4 b.val, le 4 stage.val, bytes d.val, bytes body.val]) ⦄ := by
  unfold keygen.seal_mac hash.short
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hX.short _ _ ⟨by simp [GyreHelped.Small, Array.make], by simpa [GyreHelped.Small, Array.make] using h⟩) fun r hr => ?_
  rw [hr]
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, le_cast a ha, le_cast b hb, u32_to_le]
  congr 2
theorem parties_digest (keys : Slice (alloc.vec.Vec U8)) (kl : keys.val.length ≤ 1152) (hs : ∀ k ∈ keys.val, k.val.length < 2 ^ 21) :
    keygen.listed keys ⦃ r => bytes r.val = partiesOf O (owned keys.val) ⦄ := by
  have := Wide.max
  have := c_key
  have len : keys.len.val = keys.val.length := by simp
  unfold keygen.listed hash.digest
  step as ⟨i, hi⟩
  have l0 (a : alloc.vec.Vec U8) (ha : a.val = []) : keygen.listed_loop ⟨0#usize, keys.len⟩ keys a ⦃ r =>
      bytes r.val = (owned keys.val).flatten ∧ r.val.length ≤ keys.val.length * 2 ^ 21 ⦄ := by
    unfold keygen.listed_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = ((owned keys.val).take k).flatten ∧ o.val.length ≤ k * 2 ^ 21)
      _ _ _ _ (by simp) ⟨by simp [ha], by simp [ha]⟩ ?_ ?_
    · rintro p it it' o hp e ⟨h1, h2⟩
      simp only [keygen.listed_loop.body, e, bind_tc_ok]
      step with slice_get keys p (by omega) as ⟨v, hv⟩
      rw [getElem!_pos _ _ (by omega)] at hv
      have := hs v (hv ▸ List.getElem_mem _)
      step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o v.deref (by rw [deref_val]; omega) as ⟨o', h'⟩
      rw [deref_val] at h'
      refine ⟨_, rfl, ?_, by rw [h', List.length_append]; omega⟩
      rw [h', bytes_append, h1, List.take_succ_eq_append_getElem (by simp [owned]; omega), hv]
      simp [owned]
    · rintro it it' o e ⟨h1, h2⟩
      simp only [keygen.listed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [owned])], len ▸ h2⟩
  step with l0 _ (with_capacity_val _) as ⟨a, a1, a2⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]; omega⟩) fun d hd => ?_
  rw [hd]
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, a1]
  rfl
theorem run_name_spec (task) (c : keygen.Committee) (keys : Slice (alloc.vec.Vec U8)) (hc : Committee.of c = w.c) (ht : bytes task.val = w.task)
    (hk : owned keys.val = (List.range w.c.parties).map w.keys) (hs : ∀ k ∈ keys.val, k.val.length < 2 ^ 21) :
    keygen.run_name task c keys ⦃ r => bytes r.val = w.run O ⦄ := by
  have b := w.bounds
  have kl := cells_len hk
  unfold keygen.run_name hash.digest
  simp only [Std.lift, bind_tc_ok]
  step with committee_bytes hc as ⟨v, hv⟩
  have vl : v.val.length = 25 := by rw [← bytes_length, hv]; simp [Committee.bytes]
  step with parties_digest hX keys (by omega) hs as ⟨d, hd⟩
  refine spec_mono (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]; omega⟩) fun r hr => ?_
  rw [hr]
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, hd, hv, ht, hk]
  rfl
omit X hX in
/-- The image that a party forms from the public value that it holds. -/
theorem party_image {x : keygen.Party} {p} (e : x.public = some p) (hp : IsPublic p (y.setting w)) :
    x.image ⦃ r => ∃ v, r = .Ok v ∧ bytes v.val = keyImage y.rho y.t ⦄ := by
  unfold keygen.Party.image
  simp only [e, gyre_helped.core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref,
    show core.option.Option.ok_or (some p) Abort.Step = ok (.Ok p) from rfl, branch_Ok, bind_tc_ok]
  exact WP.spec_bind (image_spec hp) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
theorem party_absorb (x : keygen.Party) (b : Slice U8) (hb : Small b.val) (hd : bytes x.dg.val = y.dg) :
    x.absorb b ⦃ x' => ∃ a, x' = { x with dg := a } ∧ bytes a.val = (y.absorb O w (bytes b.val)).dg ⦄ := by
  unfold keygen.Party.absorb hash.digest
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], ?_⟩) fun r hr => (spec_ok _).2 ⟨r, rfl, ?_⟩
  · simpa [GyreHelped.Small, Array.make] using hb
  · rw [hr]
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, hd]
    rfl
theorem batch_task_spec (what : Slice U8) (h : Small what.val) : x.batch_task what ⦃ r =>
    bytes r.val = ofFn (O.short (label "keygen-batch") [bytes x.run.val, bytes what.val]) ⦄ := by
  unfold keygen.Party.batch_task hash.short
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hX.short _ _ ⟨by simp [GyreHelped.Small, Array.make], by simpa [GyreHelped.Small, Array.make] using h⟩) fun r hr => ?_
  rw [hr]
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val]
  congr 2
theorem seal_spec {v} (stage : U32) (points : alloc.vec.Vec U32) (hs : Unmoved O w x) (hl : Lasts w y x) (hd : bytes x.dg.val = y.dg)
    (hv : Holds points.val v) (h : v.length ≤ 2000) : x.seal stage points ⦃ r x' => ∃ m, r = .Ok m ∧
      Sent m (20 :: wire v ++ y.macs O w stage.val y.dg (three v)) ∧ x' = { x with sealed := points } ⦄ := by
  obtain ⟨l, el, hl⟩ := hl
  have b := w.bounds
  have sz := hs.sizes
  have me := hs.me
  have ll := cells_len hl
  have sm : Small v := by unfold GyreHelped.Small; omega
  unfold keygen.Party.seal
  simp only [Std.lift, bind_tc_ok, links_eq el, branch_Ok]
  step
  step with bytes_of_spec points.deref (by rwa [deref_val]) sm as ⟨body, hb⟩
  have bl : body.val.length = 3 * v.length := by rw [← bytes_length, hb, three_length]
  step as ⟨u, hu⟩
  step with put_bytes_spec u (Array.make 1#usize [keygen.SEAL]).to_slice (by simp [hu]) (by simp) as ⟨u1, h1⟩
  have l1 : u1.out.val.length = 1 := by simpa [hu] using congrArg List.length h1
  step with put_values_spec u1 points.deref (by omega) (by rwa [deref_val]) sm as ⟨u2, h2⟩
  have l2 : u2.out.val.length < 2 ^ 20 := by
    have := congrArg List.length h2
    rw [List.length_append, wire_length, bytes_length, bytes_length] at this; omega
  have loop : keygen.Party.seal_loop ⟨0#usize, x.committee.helpers⟩ x.me x.run x.dg stage body u2 l ⦃ u3 =>
      bytes u3.out.val = bytes u2.out.val ++ y.macs O w stage.val y.dg (three v) ⦄ := by
    unfold keygen.Party.seal_loop
    refine index_loop _ (fun k (s : wire.Writer × links.Links) => s.2 = l ∧ s.1.out.val.length = u2.out.val.length + 32 * k ∧
      bytes s.1.out.val = bytes u2.out.val ++ (List.range k).flatMap fun a =>
        if a = w.me then List.replicate 32 0 else y.mac O w w.me a stage.val y.dg (three v)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
    · rintro a it it' ⟨s, l'⟩ ha e ⟨g0, g1, g2⟩
      obtain rfl : l = l' := g0.symm
      dsimp only at g1 g2
      simp only [keygen.Party.seal_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index]
      refine WP.spec_bind (Pₘ := fun z : links.Links × Array U8 32#usize => z.1 = l ∧ bytes z.2.val =
        if a.val = w.me then List.replicate 32 0 else y.mac O w w.me a.val stage.val y.dg (three v)) ?_ ?_
      · split <;> rename_i c
        · exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by rw [c, me]), zero_mac]⟩
        · step with vec_get l.lasting a (by omega) as ⟨k, hk⟩
          step with seal_mac_spec hX k x.run x.me a stage x.dg body.deref (by omega) (by omega)
            (by rw [deref_val, GyreHelped.Small]; omega) as ⟨m, hm⟩
          rw [if_neg fun q => c (UScalar.eq_of_val_eq (q.trans me.symm)), hm, hk, cells_get hl (by omega), hs.run, me, hd, deref_val, hb,
            Party.mac, if_pos rfl]
      · rintro ⟨l2, m⟩ ⟨g3, hm⟩
        obtain rfl : l = l2 := g3.symm
        dsimp only at hm ⊢
        step as ⟨m', hm'⟩
        step with put_bytes_spec s m'.to_slice (by omega) (by simp) as ⟨s', hs'⟩
        refine ⟨_, rfl, rfl, ?_, ?_⟩
        · have := congrArg List.length hs'
          simp at this ⊢; omega
        · show bytes s'.out.val = _
          rw [hs', g2, to_slice_val, hm', hm, List.range_succ, List.flatMap_append, List.append_assoc]
          simp
    · rintro it it' ⟨s, l'⟩ e ⟨_, _, g2⟩
      simp only [keygen.Party.seal_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [Party.macs, ← sz.2.2.1]; exact g2⟩
  step with loop as ⟨u3, h3⟩
  step as ⟨r, hr⟩
  refine ⟨r, rfl, ?_⟩
  rw [Sent, hr, h3, h2, h1, hu, to_slice_val, made]
  simp [keygen.SEAL]; rfl
theorem form_coin_spec {s : X.Stream} {f : ℕ → Fq} (h : Yields X s f) : keygen.uniform_array s ⦃ a _ => IsCoin a fun c => f c ⦄ := by
  unfold keygen.uniform_array keygen.uniform_array_loop
  refine index_loop _ (fun k (s : X.Stream × Array U32 16#usize) => Yields X s.1 (fun n => f (n + k)) ∧
    ∀ j < k, Is s.2.val[j]! (f j)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s1, a⟩ hj e ⟨h1, h2⟩
    have hj' : j.val < 16 := by simpa using hj
    simp only [keygen.uniform_array_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have draw := Yields.next (X := X) (s := s1) (f := f) (k := j.val) h1
    step with draw as ⟨v, s2, g1, g2⟩
    step as ⟨a', ha⟩
    refine ⟨_, rfl, g2, fun i hi => ?_⟩
    simp only [ha, Array.set_val_eq]
    rw [get_set (by simpa using hj')]
    split_ifs with c
    · exact c ▸ g1
    · exact h2 i (by omega)
  · rintro it it' ⟨s1, a⟩ e ⟨_, h2⟩
    simp only [keygen.uniform_array_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holds_ofFn (by simp) fun c => h2 c c.2⟩
end Refine.GyreHelpedBatch
