import Refine.Pingo.Proof.Claim.Whole
import Refine.PingoHelped.Proof.Low.ClaimLists
import Refine.PingoHelped.Statement.Parts
/-! # The claim of the relation -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Finset
open _root_.Pingo.Relation (Entry Shared Leaf Later Rule)
open Cl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem claim_upto {d r st nm P} (hd : OnRow d r) (hp : IsPublic st nm P) (s : Shared F) (b x kappa sums : Slice Fe) {w : Fin 37 → F}
    {W : ℕ → F} (hW : ∀ ρ : Rule, W ρ.index = w (.ofNat _ ρ.index)) (ub : Upto b.val 37 W) {X} (hx : Upto x.val 311 X) (hX : ∀ e : Entry, X e.index = s.entry e)
    (hk : Holds kappa.val (List.ofFn s.kappa)) (hs : Holds sums.val (List.ofFn s.sums)) {x0 v} (h0 : Is x0 v) :
    relation.claim d st b x kappa sums x0 ⦃ c => IsClaim c (Folding.claimOf r P s v w) ⦄ := by
  obtain ⟨-, -, pc, pc1, pm, pm1, psh, pse⟩ := hp
  obtain ⟨κ, hκ, uk⟩ : ∃ κ : ℕ → F, (∀ t : Fin 128, κ t = s.kappa t) ∧ Upto kappa.val 128 κ := ⟨_, fun t => dif_pos t.2, upto_ofFn hk⟩
  obtain ⟨S, hS, us⟩ : ∃ S : ℕ → F, (∀ t : Fin 13, S t = s.sums t) ∧ Upto sums.val 13 S := ⟨_, fun t => dif_pos t.2, upto_ofFn hs⟩
  have l (e : Later) : s.later e = X e.index := (hX (.inr e)).symm
  have big := @usize_big
  have bt := row_small hd
  have db := hd.1.Bt
  have W_ (i : Usize) (n : ℕ) (e : i.val = n) (h : n < 37) : Slice.index_usize b i ⦃ r => Is r (W n) ⦄ := e ▸ ub.slice i (by omega)
  have X_ (i : Usize) (n : ℕ) (e : i.val = n) (h : n < 311) : Slice.index_usize x i ⦃ r => Is r (X n) ⦄ := e ▸ hx.slice i (by omega)
  have w0 := W_ relation.rule.NORM 0 (by simp [relation.rule.NORM]) (by omega)
  have w1 := W_ relation.rule.RANK 1 (by simp [relation.rule.RANK]) (by omega)
  have w2 := W_ relation.rule.RADIUS 2 (by simp [relation.rule.RADIUS]) (by omega)
  have w3 := W_ relation.rule.PAD_LONG 3 (by simp [relation.rule.PAD_LONG]) (by omega)
  have w4 := W_ relation.rule.PAD_SHORT 4 (by simp [relation.rule.PAD_SHORT]) (by omega)
  have w5 := W_ relation.rule.PRODUCT 5 (by simp [relation.rule.PRODUCT]) (by omega)
  have w6 := W_ relation.rule.GAP 6 (by simp [relation.rule.GAP]) (by omega)
  have w7 := W_ relation.rule.BOUND 7 (by simp [relation.rule.BOUND]) (by omega)
  unfold relation.claim
  step with small_is 4#u64 4 rfl as ⟨four, h4⟩
  replace h4 : Is four 4 := h4
  step with X_ params.at.RADIUS 274 (by simp [params.at.RADIUS]) (by omega) as ⟨radius, hrad⟩
  step with X_ params.at.PAD 275 (by simp [params.at.PAD]) (by omega) as ⟨pad, hpad⟩
  step with X_ params.at.PRODUCT 276 (by simp [params.at.PRODUCT]) (by omega) as ⟨product, hpro⟩
  step with X_ params.at.GAP 277 (by simp [params.at.GAP]) (by omega) as ⟨gap, hgap⟩
  step with zeros 256#usize 256 rfl as ⟨full, lfull, uf⟩
  step with uk.slice 0#usize (by simp) as ⟨f, hf⟩
  step with uf.write 0#usize (by simp) as ⟨_, back, hback⟩
  obtain ⟨b1, b2⟩ := hback f _ hf
  step with loop0 uk (b1.trans lfull) (b2.congr le_rfl fun i _ => by
    simp only [Function.update_apply]; split_ifs <;> first | rfl | omega | (subst_vars; rfl) | simp_all) as ⟨full2, l2, u2⟩
  have hwhole : Holds (alloc.vec.Vec.deref full2).val (List.ofFn (Relation.whole s.kappa)) :=
    Upto.holds (by rw [deref_val, List.length_ofFn]; exact u2) (by rw [deref_val, List.length_ofFn]; exact l2) fun i hi => by
      have hi : i < 256 := by rwa [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, Relation.whole]
      split_ifs with c1 c2
      · exact hκ ⟨i, c1⟩
      · exact congrArg Neg.neg (hκ ⟨256 - i, by omega⟩)
      · rfl
  step with spin_spec _ st.c 256#usize hwhole pc pc1 (by simp) as ⟨k, hkc⟩
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at hkc
  step with adjoint_is st.c pc pc1 as ⟨a, ha⟩
  step with spin_spec (alloc.vec.Vec.deref k) a params.KAPPA (a := s.kc P) (by rw [deref_val]; exact hkc) ha (fun k => by
    unfold Relation.adjoint; split; exact pc1 _; rw [abs_neg]; exact pc1 _) (by simp [params.KAPPA]) as ⟨form, hform⟩
  obtain ⟨G, hG, ug⟩ : ∃ G : ℕ → F, (∀ t : Fin 128, G t = s.form P (t.castLE (by omega))) ∧ Upto form.val 128 G := by
    have := hform.upto
    rw [show params.KAPPA.val = 128 by simp [params.KAPPA], List.length_take, List.length_ofFn] at this
    refine ⟨_, fun t => ?_, this⟩
    have := t.2
    rw [getElem!_pos _ _ (by rw [List.length_take, List.length_ofFn]; omega), List.getElem_take, List.getElem_ofFn]
    rfl
  step with push_is hkc (by rw [List.length_ofFn]; norm_num) hpad as ⟨k1, hk1⟩
  have hkey : Holds (alloc.vec.Vec.deref k1).val (List.ofFn (s.key P)) := by
    rw [deref_val, Shared.key, List.ofFn_succ', l, List.concat_eq_append, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    exact hk1
  step with turn_spec _ st.rotation hkey pm pm1 as ⟨turned, hturn⟩
  obtain ⟨T, hT, ut⟩ : ∃ T : ℕ → F, (∀ t : Fin 257, T t = ∑ i, P.matrix i t * s.key P i) ∧ Upto turned.val 257 T :=
    ⟨_, fun t => dif_pos t.2, upto_ofFn hturn⟩
  step with WIDTH_spec as ⟨i, _⟩
  step with WIDTH_spec as ⟨i1, _⟩
  have nil (n) : Holds (alloc.vec.Vec.with_capacity Fe n).val [] := ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩
  step with w0 as ⟨f1, hf1⟩
  step with mul_is h4 hf1 as ⟨norm, hnorm⟩
  step with loop1 ub hx (nil i) (nil i1) (by simp) (by simp) ut hnorm as ⟨xs1, ys1, a1, c1⟩
  step with w3 as ⟨f2, hf2⟩
  step with w4 as ⟨f3, hf3⟩
  step with add_is hf2 hf3 as ⟨f4, hf4⟩
  step with mul_is h4 hf4 as ⟨pads, hpads⟩
  step with loop2 a1 c1 (by simp) (by simp) uk ug hpads as ⟨xs2, ys2, a2, c2⟩
  step with push_is a2 (by simp) hpad as ⟨xs3, a3⟩
  step with mul_is hpads hpad as ⟨f5, hf5⟩
  step with push_is c2 (by simp) hf5 as ⟨ys3, c3⟩
  step with w0 as ⟨f6, hf6⟩
  step with w1 as ⟨f7, hf7⟩
  step with neg_is hf7 as ⟨f8, hf8⟩
  step with w2 as ⟨f9, hf9⟩
  step with neg_is hf9 as ⟨f10, hf10⟩
  step with w3 as ⟨f11, hf11⟩
  step with w4 as ⟨f12, hf12⟩
  step with neg_is hf12 as ⟨f13, hf13⟩
  step as ⟨s3, hs3⟩
  step with roots hx a3 c3 (by simp) (by simp) hf6 hf8 hf10 hf11 hf13 s3.len (by simp [hs3]) as ⟨xs4, ys4, next, hn, a4, c4⟩
  step with X_ next 308 hn (by omega) as ⟨f14, hf14⟩
  step as ⟨i3, hi3⟩
  step with X_ i3 309 (by omega) (by omega) as ⟨f15, hf15⟩
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_tc_ok,
    show (Array.make 3#usize [gap, f14, f15]).val = [gap, f14, f15] by simp]
  step with loop4 ub a4 c4 (by simp) (by simp) hgap hf14 hf15 as ⟨xs5, ys5, a5, c5⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have v4 : i4.val = r.Bt := by rw [hi4, ← db]; simp
  have v5 : i5.val = r.Bt := by rw [hi5, ← db]; simp
  have sq : (0 : ℤ) ≤ (r.Bt : ℤ) * r.Bt ∧ (r.Bt : ℤ) * r.Bt < 2 ^ 40 := ⟨by positivity, by
    have : (r.Bt : ℤ) < 2 ^ 20 := by exact_mod_cast bt
    nlinarith [Int.natCast_nonneg r.Bt]⟩
  have m45 : i4.val * i5.val = (r.Bt : ℤ) * r.Bt := by rw [v4, v5]
  step as ⟨b2', hb2⟩
  rw [m45] at hb2
  step with signed_is d.tolerance _ hd.1.theta as ⟨tol, htol⟩
  step with w0 as ⟨f16, hf16⟩
  step with NORM_spec as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step with NORM_spec as ⟨i8, hi8⟩
  have m78 : i7.val * i8.val = 268960000 := by rw [hi7, hi6, hi8]; rfl
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step with small_is i11 268960001 (by rw [hi11, IScalar.hcast_val_eq, hi10, hi9, m78]; rfl) as ⟨f17, hf17⟩
  step with mul_is hf16 hf17 as ⟨f18, hf18⟩
  step with w1 as ⟨f19, hf19⟩
  step with sub_is hf18 hf19 as ⟨f20, hf20⟩
  step with w2 as ⟨f21, hf21⟩
  step with sub_is hf20 hf21 as ⟨f22, hf22⟩
  step with w3 as ⟨f23, hf23⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step with signed_is i13 (4 * (r.Bt * r.Bt) + 1) (by omega) as ⟨f24, hf24⟩
  step with mul_is hf23 hf24 as ⟨f25, hf25⟩
  step with add_is hf22 hf25 as ⟨f26, hf26⟩
  step with w4 as ⟨f27, hf27⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step with signed_is i15 (4 * (r.Bt * r.Bt) - 1) (by omega) as ⟨f28, hf28⟩
  step with small_is 8#u64 8 rfl as ⟨f29, hf29⟩
  step with mul_is hf29 hpad as ⟨f30, hf30⟩
  step with sub_is hf28 hf30 as ⟨f31, hf31⟩
  step with mul_is hf27 hf31 as ⟨f32, hf32⟩
  step with add_is hf26 hf32 as ⟨f33, hf33⟩
  step with w5 as ⟨f34, hf34⟩
  step with mul_is hf34 hpro as ⟨f35, hf35⟩
  step with add_is hf33 hf35 as ⟨f36, hf36⟩
  step with w7 as ⟨f37, hf37⟩
  step with mul_is htol htol as ⟨f38, hf38⟩
  step as ⟨i16, hi16⟩
  step with X_ i16 310 (by omega) (by omega) as ⟨f39, hf39⟩
  step with sub_is hf38 hf39 as ⟨f40, hf40⟩
  step with mul_is hf37 hf40 as ⟨f41, hf41⟩
  step with add_is hf36 hf41 as ⟨z, hz⟩
  step with loop5 hx as ⟨e0, he0⟩
  obtain ⟨E, E0, E1, hE⟩ : ∃ E : ℕ → F, E 0 = 1 - ∑ l ∈ range 15, X (259 + l) ∧ (∀ l, 0 < l → E l = X (258 + l)) ∧
      ∀ l : Fin 16, E l = s.e l := by
    refine ⟨fun l => if l = 0 then 1 - ∑ l ∈ range 15, X (259 + l) else X (258 + l), rfl, fun l h => if_neg h.ne', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Shared.e, Fin.cons_zero, l, Later.index, Fin.val_zero, if_true]
      rw [Fin.sum_univ_eq_sum_range (fun i => X (259 + i)) 15]
    · simp only [Shared.e, Fin.cons_succ, l, Later.index, Fin.val_succ, Nat.succ_ne_zero, if_false]
      congr 1; omega
  step with loop6 ub hx a5 c5 (by simp) (by simp) hz (E0 ▸ he0) E1 as ⟨xs6, ys6, z1, bound, en, a6, c6, hz1, hbound, hend⟩
  replace hbound : Is bound s.lastRank := hbound.congr (by
    rw [Shared.lastRank, ← Fin.sum_univ_eq_sum_range (fun l => E l * (Scores.start l - 1)) 16]; simp only [hE])
  replace hend : Is en s.lastRadius := hend.congr (by
    rw [Shared.lastRadius, ← Fin.sum_univ_eq_sum_range (fun l => E l * Scores.ends l) 16]; simp only [hE])
  step as ⟨i17, hi17⟩
  step with small_is i17 P.sent.val (by rw [hi17, ← pse]; simp) as ⟨f42, hf42⟩
  have sb : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  step as ⟨i18, hi18⟩
  step with small_is i18 (2 ^ 13) (by rw [hi18, sb]; simp [U64.size, U64.numBits]) as ⟨f43, hf43⟩
  step with X_ params.at.CARRY 291 (by simp [params.at.CARRY]) (by omega) as ⟨f44, hf44⟩
  step with mul_is hf43 hf44 as ⟨f45, hf45⟩
  step with sub_is hf42 hf45 as ⟨sc, hsc⟩
  step with loop7 ub hx a6 c6 (by simp) (by simp) us hz1 hsc as ⟨xs7, ys7, z2, sc2, a7, c7, hz2, hsc2⟩
  have hβ (i : Fin 13) : S i - 2 * X (278 + i) = s.beta i := by rw [Shared.beta, hS, l]; rfl
  replace hsc2 : Is sc2 (s.score P) := hsc2.congr (by
    rw [Shared.score, ← Fin.sum_univ_eq_sum_range (fun l => 2 ^ l * (S l - 2 * X (278 + l))) 13, l]
    simp only [hβ, Later.index]; push_cast; ring)
  step with w6 as ⟨f46, hf46⟩
  step as ⟨i19, hi19⟩
  step with small_is i19 (2 ^ 63) (by rw [hi19]; simp [U64.size, U64.numBits]) as ⟨f47, hf47⟩
  step with mul_is hf47 hsc2 as ⟨f48, hf48⟩
  step with sub_is hgap hf48 as ⟨f49, hf49⟩
  step with signed_is d.half _ hd.1.half as ⟨f50, hf50⟩
  step with sub_is hf49 hf50 as ⟨f51, hf51⟩
  step with mul_is hf46 hf51 as ⟨f52, hf52⟩
  step with add_is hz2 hf52 as ⟨z3, hz3⟩
  step with X_ params.at.U 257 (by simp [params.at.U]) (by omega) as ⟨f53, hf53⟩
  step with small_is st.shift _ rfl as ⟨f54, hf54⟩
  step with add_is hf53 hf54 as ⟨f55, hf55⟩
  have rb : params.RANK_BITS.val = 32 := by simp [params.RANK_BITS]
  step as ⟨i20, hi20⟩
  step with small_is i20 (2 ^ 32) (by rw [hi20, rb]; simp [U64.size, U64.numBits]) as ⟨f56, hf56⟩
  step with X_ params.at.WRAP 258 (by simp [params.at.WRAP]) (by omega) as ⟨f57, hf57⟩
  step with mul_is hf56 hf57 as ⟨f58, hf58⟩
  step with sub_is hf55 hf58 as ⟨rank, hrank⟩
  replace hrank : Is rank (s.rank P) := hrank.congr (by
    rw [Shared.rank, l, ← psh, show s.leaf .u = X 257 from (hX (.inl .u)).symm]; push_cast; rfl)
  step with push_is a7 (by simp) hrank as ⟨xs8, a8⟩
  step with w1 as ⟨f59, hf59⟩
  step with mul_is h4 hf59 as ⟨f60, hf60⟩
  step with sub_is hbound hrank as ⟨f61, hf61⟩
  step with mul_is hf60 hf61 as ⟨f62, hf62⟩
  step with push_is c7 (by simp) hf62 as ⟨ys8, c8⟩
  step with push_is a8 (by simp) hrad as ⟨xs9, a9⟩
  step with w2 as ⟨f63, hf63⟩
  step with mul_is h4 hf63 as ⟨f64, hf64⟩
  step with sub_is hend hrad as ⟨f65, hf65⟩
  step with mul_is hf64 hf65 as ⟨f66, hf66⟩
  step with w6 as ⟨f67, hf67⟩
  step with mul_is hf67 hpro as ⟨f68, hf68⟩
  step with add_is hf66 hf68 as ⟨f69, hf69⟩
  step with push_is c8 (by simp) hf69 as ⟨ys9, c9⟩
  step with push_is a9 (by simp) h0 as ⟨xs10, a10⟩
  step with push_is c9 (by simp) zero_is as ⟨ys10, c10⟩
  step with wipe_vec
  step with wipe_vec
  step with wipe_vec
  step with wipe_vec
  rw [xs_eq P s v hX hκ hE hβ] at a10
  rw [ys_eq P s (fun ρ => w (.ofNat _ ρ.index)) hX hW hT hG hE hβ] at c10
  have lx : (Relation.xs P s v).length = 437 := by
    simp only [Relation.xs, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  have ly : (Relation.ys P s fun ρ => w (.ofNat _ ρ.index)).length = 437 := by
    simp only [Relation.ys, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  refine ⟨_, _, a10, c10, lx, ly, fun i => ?_, fun i => ?_, hz3.congr ?_⟩
  · simp only [Folding.claimOf, Relation.X]
    split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  · simp only [Folding.claimOf, Relation.Y]
    split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  · rw [Folding.claimOf, z_eq (β := fun l => S l - 2 * X (278 + l)) r P s _ hX hW hE hβ]
    push_cast; ring

theorem claim_spec {d r st nm P} (hd : OnRow d r) (hp : IsPublic st nm P) (s : Shared F) (b x kappa sums : Slice Fe) {w : Fin 37 → F}
    (hb : Holds b.val (List.ofFn w)) {X} (hx : Upto x.val 311 X) (hX : ∀ e : Entry, X e.index = s.entry e)
    (hk : Holds kappa.val (List.ofFn s.kappa)) (hs : Holds sums.val (List.ofFn s.sums)) {x0 v} (h0 : Is x0 v) :
    relation.claim d st b x kappa sums x0 ⦃ c => IsClaim c (Folding.claimOf r P s v w) ⦄ :=
  claim_upto hd hp s b x kappa sums (fun ρ => by rw [dif_pos (rule_index ρ)]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (rule_index ρ)).symm)
    (upto_ofFn hb) hx hX hk hs h0

end Refine.PingoHelped
