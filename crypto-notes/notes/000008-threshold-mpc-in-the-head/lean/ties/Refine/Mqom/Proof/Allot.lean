import Refine.Mqom.Proof.Signer
import Mathlib.Data.Finset.Card
/-! The allotted quorum -/
namespace Refine.Mqom
open Faest hiding Params PK byte
open Selection.Protocol hiding K Rule
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold

/-- Entry `j` precedes entry `i` in a stable sort. -/
def before (h : Nat → Nat) (j i : Nat) : Bool := h j < h i || (h j == h i && j < i)
def rankOf (h : Nat → Nat) (m i : Nat) : Nat := (List.range m).countP (before h · i)

theorem rank_lt {h m i j} (hi : i < m) (hij : before h i j ∨ j = m) :
    rankOf h m i < if j = m then m else rankOf h m j := by
  have key (p : Nat → Bool) (hp : ∀ k, before h k i → p k) (hpi : p i) : rankOf h m i < (List.range m).countP p := by
    simp only [rankOf, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_lt_card ⟨fun k hk => by simp_all, fun hs => ?_⟩
    simpa [before] using hs (show i ∈ _ by simp [hi, hpi])
  split
  · simpa using key (fun _ => true) (fun _ _ => rfl) rfl
  · exact key _ (fun k hk => by simp [before] at *; omega) (by simp_all)

theorem count_rank (h : Nat → Nat) {m t : Nat} (ht : t ≤ m) : ((List.range m).filter (rankOf h m · < t)).length = t := by
  have inj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, rankOf h m i = rankOf h m j → i = j := fun i hi j hj e => by
    have hi := Finset.mem_range.1 hi; have hj := Finset.mem_range.1 hj
    have := rank_lt (h := h) (j := j) hi; have := rank_lt (h := h) (j := i) hj
    simp [before, hi.ne, hj.ne] at *; omega
  have onto := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range m) (t := Finset.range m) (fun i _ => rankOf h m i)
    (fun i hi => by simpa using rank_lt (j := m) (Finset.mem_range.1 hi) (.inr rfl)) (fun i j hi hj => inj i hi j hj) le_rfl
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Finset.card_range t]
  refine Finset.card_bij (fun i _ => rankOf h m i) (by simp) (fun i hi j hj => inj i (by simp_all) j (by simp_all)) fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := onto r (by simp at *; omega)
  exact ⟨i, by simp_all, rfl⟩

theorem rank_spec (l : Slice U128) (i : Usize) (hi : i.val < l.val.length) :
    rule.rank l i ⦃ r => r.val = rankOf (l.val[·]!.val) l.val.length i.val ⦄ := by
  unfold rule.rank rule.rank_loop
  refine index_loop _ (fun k (r : Usize) => r.val = rankOf (l.val[·]!.val) k i.val ∧ r.val ≤ k) _ _ _ _ (by simp)
    (by simp [rankOf]) ?_ ?_
  · rintro j it it' r hj e ⟨hr, hr'⟩
    have hj' : j.val < l.val.length := by simpa using hj
    simp only [rule.rank_loop.body, e, bind_tc_ok, rankOf, List.range_succ, List.countP_append] at hr ⊢
    step as ⟨x, hx⟩; step as ⟨y, hy⟩
    have hb : before (l.val[·]!.val) j.val i.val = (x.val < y.val || (x.val == y.val && j.val < i.val)) := by
      simp [before, hx, hy, hi, hj']
    simp only [List.countP_singleton, hb, ← hr]
    step* <;> refine ⟨_, rfl, ?_⟩ <;> simp [*] <;> scalar_tac
  · rintro it it' r e ⟨hr, -⟩
    simpa [rule.rank_loop.body, e] using hr

theorem occurs' : Occurs := by
  intro P seeded _ corrupt k r id pub i h hp ht hf hx me hi hc
  obtain ⟨Q, hQ⟩ := exists_setOf r.sharing.holders
  let G := protocol P seeded 32 k.threshold.val corrupt
  let sid : Sid G := ⟨bits id.val, G.members Q⟩
  have len : sid.signers.length = (ones r.sharing.holders).length := by rw [hQ.ones, List.length_map]; rfl
  refine ⟨(List.finRange 32).map fun j => (.pair (G.pair i j), dig k.pair_keys.val[j.val]!),
    { sessions := [(sid, (pub, zeros, zeros), .replicate _ (prf.coins (dig r.seed) (pkOf P k.public_key, sid, i)))] }, sid,
    h, ⟨me, Thr.mem_members.2 (hQ.get i ▸ hi), hc⟩, ⟨rfl, ⟨Q, hQ, rfl⟩, ⟨by rw [hf.2.1], ht, le_rfl⟩, ?_⟩,
    ⟨pub, (zeros, zeros), _, by simp, hx, Vector.getElem_replicate _⟩, fun j hj => ?_⟩
  · have := hf.2.2
    rw [List.countP_eq_length_filter] at this
    simpa [Sid.wellFormed, len] using ⟨Thr.members_nodup (G := G) Q, this⟩
  · have : j.val < k.pair_keys.val.length := Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun l => by
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf.1 (Nat.pow_le_pow_right (by decide) l))
      rw [hQ.get j, Thr.mem_members.1 hj] at this
      cases this) hp
    refine ⟨_, List.getElem?_eq_getElem this, fun _ hji => ?_⟩
    rw [← getElem!_pos k.pair_keys.val j.val this]
    have (l : List (Fin 32)) (hl : j ∈ l) : (l.map fun j => (KeyName.pair (G.pair i j), dig k.pair_keys.val[j.val]!)).lookup
        (.pair (G.pair i j)) = some (dig k.pair_keys.val[j.val]!) := by
      induction l with
      | nil => cases hl
      | cons a l ih =>
        by_cases e : j = a
        · simp [e]
        · have : G.pair i j ≠ G.pair i a := fun h => by rcases Thr.pair_eq.1 h with h | h <;> simp_all
          rw [List.map_cons, List.lookup_cons, show (_ == _) = false by simpa, ih (by simpa [e] using hl)]
    exact this _ (List.mem_finRange j)

theorem allots' : Allots := by
  intro P seeded _ n t corrupt id s sid h
  have ⟨nd, ht, hm⟩ := h.nodup
  have := usize_big
  have hs := h.sizes
  suffices rule.allotted id s ⦃ q => ∃ f : Nat → Nat, ∀ j, q.val.testBit j ↔
      ∃ i, ∃ hi : i < sid.signers.length, rankOf f sid.signers.length i < t ∧ sid.signers[i].val = j ⦄ by
    obtain ⟨q, e, f, hq⟩ := spec_imp_exists this
    have hQ : SetOf q (Vector.ofFn fun j : Fin n => q.val.testBit j) := fun j => by
      by_cases hj : j < n
      · simp [Vector.getD, hj]
      · simpa [Vector.getD, hj] using Bool.eq_false_iff.2 fun h => let ⟨i, hi, _, e⟩ := (hq j).1 h; hj (e ▸ sid.signers[i].isLt)
    have perm : (listed (Vector.ofFn fun j : Fin n => q.val.testBit j)).Perm
        (((List.finRange sid.signers.length).filter fun i => rankOf f sid.signers.length i.val < t).map fun i => sid.signers[i.val]) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
        (((List.nodup_finRange _).filter _).map fun _ _ e => Fin.ext (nd.getElem_inj_iff.1 e))).2 fun j => ?_
      simp [hq, Fin.exists_iff, Fin.ext_iff]
    have len : (listed (Vector.ofFn fun j : Fin n => q.val.testBit j)).length = t := by
      rw [perm.length_eq, List.length_map]
      refine .trans ?_ (count_rank f ht)
      rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
      rfl
    refine ⟨q, _, e, hQ, Thr.quorum_iff.2 ⟨len.ge, fun i hi => ?_⟩, len⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (perm.mem_iff.1 hi)
    exact List.getElem_mem _
  unfold rule.allotted
  step as ⟨l, hl⟩
  rw [h.ones] at hl
  have ll : l.val.length = sid.signers.length := by simpa using congrArg List.length hl
  have : rule.allotted_loop0 ⟨0#usize, l.len⟩ id l (alloc.vec.Vec.with_capacity U128 l.len) ⦃ v => v.val.length = l.val.length ⦄ := by
    refine index_loop _ (fun k (v : alloc.vec.Vec U128) => v.val.length = k) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' v hi e hv
      simp only [rule.allotted_loop0.body, e, bind_tc_ok, Std.lift, tf_core.shake.tagged_hash, tf_core.shake.Xof.bytes]
      step*
      exact ⟨_, rfl, by simp [*]⟩
    · intro it it' v e hv
      simpa [rule.allotted_loop0.body, e] using hv
  step with this as ⟨v, hv⟩
  have : rule.allotted_loop1 ⟨0#usize, l.len⟩ s.threshold l v 0#u32 ⦃ q => ∀ j, q.val.testBit j ↔ ∃ i, ∃ hi : i < sid.signers.length,
      rankOf (v.val[·]!.val) sid.signers.length i < t ∧ sid.signers[i].val = j ⦄ := by
    refine index_loop _ (fun k (q : U32) => ∀ j, q.val.testBit j ↔ ∃ i < k, ∃ hi : i < sid.signers.length,
      rankOf (v.val[·]!.val) sid.signers.length i < t ∧ sid.signers[i].val = j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' q hi e hq
      have hi' : i.val < sid.signers.length := by scalar_tac
      simp only [rule.allotted_loop1.body, e, bind_tc_ok, Std.lift]
      step with rank_spec as ⟨r, hr⟩
      · rw [deref_val]; omega
      rw [deref_val, hv, ll] at hr
      split
      · step as ⟨u, hu⟩
        have hu' : u.val = sid.signers[i.val].val := by
          have := List.getElem_of_eq hl (i := i.val) (by simpa [ll])
          rwa [List.getElem_map, List.getElem_map, ← hu] at this
        have : sid.signers[i.val].val < n := sid.signers[i.val].isLt
        step as ⟨w, hw⟩
        refine ⟨_, rfl, fun j => ?_⟩
        have : w.val = 2 ^ u.val := by
          rw [hw, Nat.one_shiftLeft, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits],
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show u.val < 32 by omega))]
        have hr : rankOf (v.val[·]!.val) sid.signers.length i.val < t := by scalar_tac
        simp only [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hq, this, Nat.testBit_two_pow, decide_eq_true_eq, hu',
          Nat.exists_lt_succ_right, hi', hr, exists_true_left, true_and]
      · have hr : ¬ rankOf (v.val[·]!.val) sid.signers.length i.val < t := by scalar_tac
        simp only [spec_ok]
        exact ⟨_, rfl, fun j => by simp only [hq, Nat.exists_lt_succ_right, hr, false_and, exists_false, or_false]⟩
    · intro it it' q e hq
      simp only [rule.allotted_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun j => (hq j).trans ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, hi, h⟩ => ⟨i, by scalar_tac, hi, h⟩⟩⟩
  step with this as ⟨q, hq⟩
  rw [Std.lift, bind_tc_ok]
  refine spec_mono (set_from_bytes_spec _) fun x hx => ⟨(v.val[·]!.val), ?_⟩
  rwa [show x = q from (UScalar.eq_equiv_bv_eq ..).2 (toBits_injective (hx.trans (u32_to_le q)))]

end Refine.Mqom
