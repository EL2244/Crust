import Refine.Pingo.Proof.Bound.Prove
import Refine.Pingo.Proof.Late
import Refine.Pingo.Statement.LateSteps
/-! # Sizes and masked entries of a proof under late binding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes leafOf)
open _root_.Pingo.Relation (Entry)
namespace Late.Pv
open Pingo.Pv
abbrev lsz : List ℕ := listOf Entry.size (size ·)
theorem lsz_length : lsz.length = 327 := by simp [lsz, listOf, order]
theorem lsz_small : ∀ k ∈ lsz, k ≤ 63 := by
  intro k hk
  simp only [lsz, listOf, List.mem_append, List.mem_ofFn] at hk
  rcases hk with (hk | ⟨l, rfl⟩) | hk
  · exact sizes_small k (List.mem_of_mem_take hk)
  · unfold size; split_ifs <;> omega
  · exact sizes_small k (List.mem_of_mem_drop hk)
theorem lsz_drop : lsz.drop 274 = sizes.drop 258 := List.drop_left' (by simp [order])
theorem lsz_take : (lsz.take 274).take 258 = sizes.take 258 := by
  rw [List.take_take, lsz, listOf, List.append_assoc]; exact List.take_left' (by simp [order])
theorem piece_prefix (f : Flow) (m : List ℕ) (n e : ℕ) (h : e < n) : piece f (m.take n) e = piece f m e := by
  simp only [piece, place, List.take_take, Nat.min_eq_left h.le, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem sizes_late : names.bound.sizes true ⦃ v n => nats v.val = lsz ∧ n.val = 274 ⦄ := by
  unfold names.bound.sizes
  simp only [if_true, lift, bind_tc_ok]
  step with Late.sizes_spec as ⟨a, ha⟩
  step as ⟨v, hv⟩
  step with leaf_spec as ⟨n, hn⟩
  exact ⟨by rw [hv, to_slice_val, ha], hn⟩
theorem entries_val : relation.late.ENTRIES ⦃ n => n.val = 327 ⦄ := by
  unfold relation.late.ENTRIES
  have := @usize_big
  have : params.LATER.val = 53 := by simp [params.LATER]
  step with leaf_spec as ⟨n, hn⟩
  step as ⟨m, hm⟩
  omega

variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c
theorem widths_late (v : Slice U8) (h : nats v.val = lsz) :
    Pingo.widths v.val key.group.val.d.extra = widths Γ ∧ Narrow v.val key.group.val.d.extra ∧ v.length = 327 := by
  have e : Pingo.widths v.val key.group.val.d.extra = widths Γ := by rw [Pingo.widths, h, c.row.1.extra]; rfl
  refine ⟨e, fun n hn => ?_, by simpa [lsz_length] using congrArg List.length h⟩
  rw [e] at hn
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := lsz_small k hk
  have := c.row.bounds.extra
  omega
theorem widths_le : (widths Γ).sum ≤ 327 * 120 := by
  have := c.row.bounds.extra
  refine (List.sum_le_card_nsmul _ 120 fun n hn => ?_).trans (by rw [widths, List.length_map, show (listOf Entry.size (size ·)).length = 327 from lsz_length, smul_eq_mul])
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := lsz_small k hk
  omega
theorem proof_len_late {ℓ} (hl : IsLayout K ℓ) : names.bound.proof_len key.group.val.d ℓ true ⦃ r => r.val = proofLength K ∧ r.val < 2 ^ 32 ⦄ := by
  have mx := c.words.max
  have ws := widths_le c
  have top : Nat.clog 2 ℓ.attempts.val ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [hl.2]; exact c.size.le)
  unfold names.bound.proof_len
  step with depth_spec c.words ℓ.attempts (by have := c.size; have := hl.2; omega) as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with sizes_late as ⟨v, n, hv, _⟩
  obtain ⟨w1, w2, w3⟩ := widths_late c (alloc.vec.Vec.deref v) (by rw [deref_val]; exact hv)
  step with masked_len_spec c.words _ _ (by omega) w2 as ⟨u, hu⟩
  rw [w1] at hu
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  step as ⟨e, he⟩
  step as ⟨g, hg⟩
  step as ⟨r, hr⟩
  rw [proofLength, Signer.depth, ← hl.2]
  omega
theorem late_known (x : Slice U8) (hx : x.length ≤ 95) :
    session.bound.late_known key x true ⦃ KnownIs K "pingo/late" (bytes x.val) (sizes.drop 258) 19 ⦄ := by
  unfold session.bound.late_known
  step with sizes_late as ⟨v, n, hv, hn⟩
  have lv : v.val.length = 327 := by simpa [lsz_length] using congrArg List.length hv
  step as ⟨s, hs, ls⟩
  have n8 : nats s.val = sizes.drop 258 := by rw [hs, ← lsz_drop, ← hv, hn]; simp [nats, List.map_drop]
  have f19 : params.FOLD.val = 19 := by simp [params.FOLD]
  have nl : Named session.LATE "pingo/late" := by unfold session.LATE; exact named' _ (by simp)
  rw [← n8, ← f19]
  exact known_is c nl _ s params.FOLD hx
    (fun u hu => sizes_small _ (List.mem_of_mem_drop (i := 258) (by rw [← n8]; exact List.mem_map_of_mem hu))) (by scalar_tac) (by omega)

/-- The mask of entry i. -/
def maskAt (K : Signer Γ) (x nm : Bytes) (i : ℕ) : ℤ := if i < 274 then value (without K.j fun U => piece (K.ofSet "pingo/early" x U) (lsz.take 274) i)
  else value (without K.j fun U => piece (K.ofSet "pingo/late" nm U) (sizes.drop 258) (i - 274))
theorem masked_all (x nm : Bytes) (early late) (v : Slice I128) (he : KnownIs K "pingo/early" x (lsz.take 274) 0 early)
    (hl : KnownIs K "pingo/late" nm (sizes.drop 258) 19 late) (lv : v.val.length = 327) (small : ∀ y ∈ v.val, |y.val| ≤ 2 ^ 120) :
    session.bound.late.masked_all v early late ⦃ r => ints r.val.val =
      (List.range 327).map fun i => (ints v.val)[i]! - (listOf Entry.centre (centre ·))[i]! + maskAt K x nm i ⦄ := by
  set G := (List.range 327).map fun i => (ints v.val)[i]! - (listOf Entry.centre (centre ·))[i]! + maskAt K x nm i with hG
  have lG : G.length = 327 := by simp [hG]
  have cs : ∀ i < 327, |(listOf Entry.centre (centre ·))[i]!| ≤ 2 ^ 31 := fun i hi => by
    have side : ∀ e : Entry, |e.centre| ≤ 2 ^ 31 := by decide +kernel
    have rad : ∀ l < 16, |centre l| ≤ 2 ^ 31 := by decide +kernel
    rw [listOf_at]
    split_ifs
    · obtain ⟨e, rfl⟩ := index_onto i (by omega); rw [order_get]; exact side e
    · exact rad _ (by omega)
    · obtain ⟨e, he⟩ := index_onto (i - 16) (by omega); rw [← he, order_get]; exact side e
  have l274 : (lsz.take 274).length = 274 := by simp [lsz_length]
  have l53 : (sizes.drop 258).length = 53 := by simp [sizes_length]
  have le : early.ints.val.length = 274 := by
    have := congrArg List.length he.1
    rwa [ints_length, List.length_map, List.length_range, l274] at this
  have ll : late.ints.val.length = 53 := by
    have := congrArg List.length hl.1
    rwa [ints_length, List.length_map, List.length_range, l53] at this
  have big := @usize_big
  unfold session.bound.late.masked_all session.bound.late.masked_all_loop
  step with entries_val as ⟨n, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with entries_val as ⟨n', hn⟩
  refine index_loop _ (fun k (w : zeroize.Zeroizing (alloc.vec.Vec I128)) => ints w.val.val = G.take k) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, ints]) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < 327 := by omega
    have wl : w.val.val.length = i.val := by simpa [lG, hi.le] using congrArg List.length hw
    simp only [session.bound.late.masked_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩
    have ep : (ints v.val)[i.val]! = p.val := by rw [ints_get _ _ (by omega), hp]
    step with centre_spec i hi as ⟨q, hq⟩
    have := abs_le.1 (small p (hp ▸ List.getElem_mem _))
    have := abs_le.1 (cs i hi)
    step as ⟨t, ht⟩
    step with leaf_spec as ⟨lf, hlf⟩
    have fin (u t1 : I128) (eu : u.val = maskAt K x nm i.val) (e1 : t1.val = t.val + u.val) (v1 : alloc.vec.Vec I128) (h1 : v1.val = w.val.val ++ [t1]) :
        ints v1.val = G.take (i.val + 1) := by
      rw [h1, List.take_add_one, ← hw, List.getElem?_eq_getElem (by omega)]
      simp only [ints, List.map_append, List.map_cons, List.map_nil, Option.toList_some, hG, List.getElem_map, List.getElem_range]
      rw [e1, ht, hq, eu, ← ep]; rfl
    split
    · rename_i lt
      have lt : i.val < 274 := by scalar_tac
      step as ⟨u, hu⟩
      have eu := List.getElem_of_eq he.1 (i := i.val) (by rw [ints_length]; omega)
      simp only [ints, List.getElem_map, List.getElem_range] at eu
      have := abs_lt.1 (mask_small c "pingo/early" x (lsz.take 274) (fun k h => lsz_small k (List.mem_of_mem_take h)) i.val (by omega))
      rw [← eu, ← hu] at this
      step as ⟨t1, ht1⟩
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, fin u t1 (by rw [maskAt, if_pos lt, ← eu, hu]) ht1 v1 hv1⟩
    · rename_i lt
      have lt : ¬ i.val < 274 := by scalar_tac
      step with leaf_spec as ⟨lf', hlf'⟩
      step as ⟨j, hj⟩
      step as ⟨u, hu⟩
      have eu := List.getElem_of_eq hl.1 (i := j.val) (by rw [ints_length]; omega)
      simp only [ints, List.getElem_map, List.getElem_range] at eu
      have := abs_lt.1 (mask_small c "pingo/late" nm (sizes.drop 258) (fun k h => sizes_small k (List.mem_of_mem_drop h)) j.val (by omega))
      rw [← eu, ← hu] at this
      step as ⟨t1, ht1⟩
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, fin u t1 (by rw [maskAt, if_neg lt, show i.val - 274 = j.val by omega, ← eu, hu]) ht1 v1 hv1⟩
  · intro it it' w e hw
    simp only [session.bound.late.masked_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, hn, List.take_of_length_le lG.le]⟩
omit c in
/-- The masked entries are the leaf, and then the later entries of the plain order. -/
theorem masked_eq (K : Signer Γ) (pid : Bytes) (b : ℕ) (nm : Bytes) (x : latent.Fixed) (ρ : List ℤ) (y : Entry → ℤ) (V : Relation.Sent)
    (h1 : ∀ e, y (.inl e) = leafOf x e) (h2 : ∀ e, V.later e = y (.inr e) - e.centre +
      value (without K.j fun U => piece (K.ofSet "pingo/late" nm U) (sizes.drop 258) (e.index - 258))) :
    ((List.range 327).map fun i => (listOf y (rounded ρ))[i]! - (listOf Entry.centre (centre ·))[i]! + maskAt K (input pid [b, K.party K.j]) nm i) =
      leaf K pid b x ρ ++ (order (Sum.elim V.leaf V.later)).drop 258 := by
  have side : ∀ e : Entry, (e.index < 258 ↔ e.isLeft) := by decide +kernel
  refine List.ext_getElem (by simp [leaf, order_length]) fun i g1 g2 => ?_
  have hi : i < 327 := by simpa using g1
  rw [List.getElem_map, List.getElem_range, show (listOf y (rounded ρ))[i]! = _ from listOf_at y (fun n : ℕ => (ρ[n]! + 2 ^ 99) / 2 ^ 100) i, listOf_at, maskAt]
  split_ifs with a a' a''
  · obtain ⟨e, rfl⟩ := index_onto i (by omega)
    rcases e with e | e
    swap; · exact absurd ((side _).1 a) (by simp)
    rw [List.getElem_append_left (by simp [leaf, order_length]; omega)]
    simp only [leaf]
    rw [List.getElem_append_left (by simp [order_length]; omega), List.getElem_take, ← getElem!_pos, order_get, order_get, order_get, h1]
    simp only [← piece_prefix _ (lsz.take 274) 258 _ a, lsz_take]; rfl
  · omega
  · rw [List.getElem_append_left (by simp [leaf, order_length]; omega)]
    simp only [leaf]
    rw [List.getElem_append_right (by simp [order_length]; omega), List.getElem_ofFn]
    simp only [List.length_take, order_length, show min 258 311 = 258 from rfl, rounded]
    unfold radiusPieces
    simp only [show 258 + (i - 258) = i by omega]
  · obtain ⟨e, he⟩ := index_onto (i - 16) (by omega)
    rcases e with e | e
    · exact absurd ((side (.inl e)).2 rfl) (by omega)
    rw [List.getElem_append_right (by simp [leaf, order_length]; omega), List.getElem_drop, ← getElem!_pos,
      show 258 + (i - (leaf K pid b x ρ).length) = i - 16 by simp [leaf, order_length]; omega, ← he, order_get, order_get, order_get,
      show i - 274 = Entry.index (.inr e) - 258 by omega]
    exact (h2 e).symm
omit c in
theorem entries_some {d r} (hr : OnRow d r) (X : Squares.Secrets) (P) (ρ : Fin 16 → ℤ) (g : X.Passes r P ∧ (List.ofFn ρ)[X.shell P]! = X.radius) :
    entriesOf X r P ρ = some ⟨X.kappa, fun e => written X r P (.inl e), fun e => written X r P (.inr e), X.sums⟩ := by
  obtain ⟨s, hs, q, q1, q2⟩ : ∃ s, entriesOf X r P ρ = some s ∧ written X r P = s.entry ∧ X.kappa = s.kappa ∧ X.sums = s.sums := by
    refine ⟨_, by rw [entriesOf, if_pos g.2, show X.entries r P = some (X.filled r P) from if_pos g.1, Option.map_some], funext fun e => ?_, rfl, rfl⟩
    have := congrFun (En.coded_pass hr g.1) e
    rcases e with e | e
    · exact this
    · cases e <;> first | rfl | exact this
  rw [hs, q, q1, q2]; rfl
omit c in
theorem masked_later (K : Signer Γ) (pid b ct k a) (S : Relation.Shared ℤ) (e) (h : Γ.seat K.j b a = K.j) :
    (S.masked (Relation.masks K.j (K.masks pid b ct k a))).later e = S.later e - e.centre +
      value (without K.j fun U => piece (K.ofSet "pingo/late" (input ct [k, K.party K.j]) U) (sizes.drop 258) (e.index - 258)) := by
  simp only [Relation.Shared.masked, Relation.masks, Relation.Shared.map, Signer.masks, h]

end Late.Pv
end Refine.Pingo
