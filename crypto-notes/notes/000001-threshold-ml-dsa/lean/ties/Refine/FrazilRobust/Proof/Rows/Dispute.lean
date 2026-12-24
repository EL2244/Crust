import Refine.FrazilRobust.Proof.Rows.Public
import Refine.FrazilRobust.Proof.Certificate.Preface
import Refine.Frazil.Proof.Garble.Facts
/-! # The case on a dispute -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open Refine.SeedEngine.Large (P plusSix minusSix lagrangeP_spec defaultSix_spec)
open Refine.SeedEngine.Proof (plusK_spec elK_zero)
open Refine.SeedEngineFirm (birthBytes)
variable {g : Group} {h : ℕ} {s : story.Story}

/-- The terms of the masks among some groups. -/
def maskTerms (y : Tale) (L : Fp) (l : List (Sheaf × Both)) : List Six := (l.filter (·.1.kind = 4)).map fun b => b.2.p.getD 0 0 * inSix (L * y.told b.1.position)
theorem counts_take (z : List Sheaf) (k : ℕ) : (countsOf (z.take k)).2 ≤ (countsOf z).2 := by
  conv_rhs => rw [← List.take_append_drop k z, Lists.countsOf_append]
  exact Nat.le_add_right ..
theorem counts_succ {z : List Sheaf} {k : ℕ} (hk : k < z.length) :
    (countsOf (z.take (k + 1))).2 = (countsOf (z.take k)).2 + z[k].count * if OverP z[k].kind then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hk, countsOf_concat]; split <;> simp
theorem masks_succ (y : Tale) (L : Fp) {z : List Sheaf} (w : Both) {k : ℕ} (hk : k < z.length) (h1 : z[k].kind = 4 → z[k].count = 1) :
    (maskTerms y L ((weighed z w).take (k + 1))).sum = (maskTerms y L ((weighed z w).take k)).sum +
      if z[k].kind = 4 then (w.p.drop (countsOf (z.take k)).2).getD 0 0 * inSix (L * y.told z[k].position) else 0 := by
  rw [List.take_succ_eq_append_getElem (by simpa [weighed] using hk), maskTerms, List.filter_append, List.map_append, List.sum_append, ← maskTerms]
  by_cases c : z[k].kind = 4 <;> simp [weighed, c, OverP, h1]
theorem add_all_spec [Ext] {aes} (S : Sound aes) (hp : Robust g.profile) (hy : (tale s).Public g h) (l : Slice story.Bunch) {z} (hl : l.val.map sheaf = z)
    (hz : z = (tale s).sheaves g.profile h) (v : Slice seed_engine.large.Six) (hv : RedSix v.val) {w : Both} (ew : elsSix v.val = w.p) (lw : w.p.length = (countsOf z).2)
    (c : U64) {L} (hc : IsP c L) {x p} (hx : IsShadow x [] [] p) : case.Shadow.add_all x (g.profile, s) l v c ⦃ r =>
      IsShadow r (z.flatMap ((tale s).rightsTold g.profile)) ((z.flatMap Tale.guarded).map (gap (tale s))) (p + (maskTerms (tale s) L (weighed z w)).sum) ⦄ := by
  have := huge S.words
  have t := Lists.small_counts hy.toSized
  have sum := sheaves_sum (tale s) g.profile hp h
  rw [← hz, ← countsOf_le] at sum
  have lz : z.length = l.val.length := by simp [← hl]
  have lv : v.val.length = w.p.length := by simp [← ew, Large.elsSix]
  simp only [case.Shadow.add_all, case.Shadow.add_all_loop, uncurry_apply_pair]
  refine spec_bind (numbers_told_spec S hy) fun told ht => ?_
  refine index_loop _ (fun k (y : case.Shadow × Usize) => y.2.val = (countsOf (z.take k)).2 ∧ IsShadow y.1 ((z.take k).flatMap ((tale s).rightsTold g.profile))
    (((z.take k).flatMap Tale.guarded).map (gap (tale s))) (p + (maskTerms (tale s) L ((weighed z w).take k)).sum)) _ _ _ _ (by simp)
    ⟨rfl, by simpa [maskTerms] using hx⟩ ?_ ?_
  · rintro i it it' ⟨y, a⟩ hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    have eb : z[i.val] = sheaf l.val[i.val] := by simp [← hl]
    have m : sheaf l.val[i.val] ∈ (tale s).sheaves g.profile h := by rw [← hz, ← eb]; exact List.getElem_mem _
    have up := counts_take z (i.val + 1)
    have f4 := (sheaf_facts m).2.2.2
    have ec : _ = _ + l.val[i.val].count.val * if OverP l.val[i.val].kind.val then 1 else 0 := eb ▸ counts_succ (show i.val < z.length by omega)
    dsimp only [sheaf] at h1 h2 f4
    simp only [case.Shadow.add_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi, over_eq, lift]
    refine spec_bind (from_spec v a (by omega)) fun u hu => spec_bind (add_spec S.words hp hy told.deref (by simpa using ht) _ m u
      (fun b hb => hv b (List.mem_of_mem_drop (hu ▸ hb))) (fun c4 e => ?_) c hc h2 ?_ ?_) fun y' hy' => ?_
    · have := congrArg List.length e
      rw [if_pos (show OverP _ from .inr c4), (f4 c4).2] at ec
      rw [hu, List.length_drop, List.length_nil] at this; omega
    · refine (length_flatMap_le _ _ 2 fun b _ => ?_).trans_lt (by simp; omega)
      unfold Tale.rightsTold; split_ifs <;> simp
    · rw [List.length_map]
      refine (length_flatMap_le _ _ 16 fun b hb => ?_).trans_lt (by simp; omega)
      have := (sheaf_facts (hz ▸ List.mem_of_mem_take hb)).2.1
      unfold Tale.guarded; split <;> simp; omega
    have e1 : (UScalar.cast_fromBool .Usize (decide (OverP l.val[i.val].kind.val))).val = if OverP l.val[i.val].kind.val then 1 else 0 := by split <;> simp [*]
    refine spec_bind (Usize.mul_spec (by rw [e1]; omega)) fun n hn => spec_bind (Usize.add_spec (by rw [hn, e1]; omega)) fun a' ha => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [ec, ha, hn, e1, h1]
    · rw [masks_succ _ _ _ (lz ▸ hi) (eb ▸ fun c => (f4 c).2), List.take_succ_eq_append_getElem (lz ▸ hi), List.flatMap_append, List.flatMap_append, List.map_append,
        List.flatMap_singleton, List.flatMap_singleton, eb, ← add_assoc, ← h1, ← ew, Large.elsSix, ← List.map_drop, ← hu]
      exact hy'
  · rintro it it' ⟨y, a⟩ e ⟨-, h⟩
    simp only [case.Shadow.add_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lz]), List.take_of_length_le (by simp [weighed, lz])] at h⟩
theorem sketched_spec {ψ b} (hψ : IsBoth ψ b) (others : Slice Usize) (j : Usize) (l1 : b.k.length = others.val.length) (l2 : b.p.length ≤ others.val.length)
    (k : seed_engine.k.K) {p y} (hp : IsSix p y) : case.sketched ψ (others, j) k p ⦃ a c => elK a = elK k + b.k.sum ∧
      IsSix c (y + (((nats others.val).zip b.p).map fun a => if j.val < a.1 then a.2 else -a.2).sum) ⦄ := by
  have := IsBoth.lengths hψ
  simp only [case.sketched, case.sketched_loop0, case.sketched_loop1, uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun n (x : seed_engine.k.K) => elK x = elK k + (b.k.take n).sum) (fun r => r.1 = ψ ∧ elK r.2 = elK k + b.k.sum) _ _ _
    (by simp) (by simp) ?_ ?_) fun ⟨ψ', a⟩ ⟨e, ha⟩ => ?_
  · intro i it it' x hi e hx
    have hi : i.val < ψ.k.val.length := by simp at hi; omega
    simp only [case.sketched_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi]
    refine spec_bind (plusK_spec _ _) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, hx, List.sum_take_succ _ _ (by omega), add_assoc]; simp [← IsBoth.k hψ, elsK]
  · intro it it' x e hx
    simp only [case.sketched_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [l1])] at hx⟩
  obtain rfl : ψ = ψ' := e.symm
  simp only [uncurry_apply_pair]
  generalize eL : ((nats others.val).zip b.p).map _ = L
  have lL : L.length = b.p.length := by simp [← eL, l2]
  refine spec_bind (index_loop _ (fun n (x : seed_engine.large.Six) => IsSix x (y + (L.take n).sum)) (IsSix · (y + L.sum)) _ _ _ (by simp) (by simpa using hp) ?_ ?_)
    fun c hc => (spec_ok _).2 ⟨ha, hc⟩
  · intro i it it' x hi e hx
    have hi : i.val < ψ.p.val.length := by simpa using hi
    have hi' : i.val < others.val.length := by omega
    have hs : IsSix ψ.p.val[i.val] b.p[i.val] := ⟨hψ.2 _ (List.getElem_mem hi), by simp [← IsBoth.p hψ, Large.elsSix]⟩
    have ei : L[i.val] = if j.val < others.val[i.val].val then b.p[i.val] else -b.p[i.val] := by simp [← eL, nats]
    simp only [case.sketched_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, sat _ i hi', List.sum_take_succ L i.val (by omega), ei, UScalar.lt_equiv]
    split
    · exact spec_bind (plusSix _ _ hx hs) fun y hy => (spec_ok _).2 ⟨_, rfl, add_assoc (G := Six) .. ▸ hy⟩
    · exact spec_bind (minusSix _ _ hx hs) fun y hy => (spec_ok _).2 ⟨_, rfl, by rwa [← add_assoc, ← sub_eq_add_neg]⟩
  · intro it it' x e hx
    simp only [case.sketched_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hx⟩
theorem sizes_eq {N : Usize} (a b : Array Usize N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b ⦃ r => r = true ↔ nats a.val = nats b.val ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice b.to_slice fun x y => by simp)
  rw [show core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok r by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq], spec_ok, h, Slice.eq_iff, to_slice_val, to_slice_val]
  exact ⟨congrArg _, nats_inj⟩
theorem bytes_small {y : Tale} {x : Feud} (hy : y.Told g h) (hx : x.d.length = 64 ∧ x.dl.length = 64) : (y.bytes x).length < 2 ^ 50 := by
  have t := Lists.small_counts hy.toSized
  have := hy.counts.1
  have := hy.hashes.1
  have := hy.numbers.1
  have := length_flatMap_le y.sources (birthBytes ·.birth) 171 fun s m => by rw [birth_length, body_length (hy.signers.2.2 s m).1]
  have := length_flatMap_le y.steps (fun s => le 1 s.masked ++ le 1 s.released) 2 fun _ _ => by simp
  have := length_flatMap_le (y.seats.zip y.hashes) (fun s => le 1 s.1.attempt.1 ++ le 1 s.1.attempt.2 ++ le 1 s.1.kit.1 ++ le 2 s.1.kit.2 ++ s.2) 53 fun a m => by
    simp [hy.hashes.2 _ (List.of_mem_zip m).2]
  simp only [Tale.bytes, List.length_append, le_length, Large.pack_length', hx, List.flatMap_cons, List.flatMap_nil, List.length_nil, List.length_zip] at *
  omega
theorem dispute_spec [Ext] {aes} (S : Sound aes) (hp : Robust g.profile) (t : Terms) (j : Usize) (hj : j.val < 32) (x : story.Quarrel) (sent ψ : story.Open) {a b}
    (hy : (tale s).Public g x.height.val) (ha : IsBoth sent a) (hb : IsBoth ψ b) :
    Runs IsCase (case.dispute (g, t, j) (s, x) sent ψ) (disputeShadow g t j.val (tale s) (feud x) a b) := by
  have W := S.words
  have := huge W
  have c := Lists.small_counts hy.toSized
  have sum := sheaves_sum (tale s) g.profile hp x.height.val
  have la := IsBoth.lengths ha
  have lb := IsBoth.lengths hb
  obtain ⟨sheet, e⟩ := new_returns t j none
  simp only [runs_iff, case.dispute, disputeShadow, uncurry_apply_pair, e, bind_tc_ok, sheetOn_eq e, lift, show (feud x).height = x.height.val from rfl,
    show (tale s).signers = s.signers.val from rfl]
  generalize ez : (tale s).sheaves g.profile x.height.val = z at sum
  refine .step (story_bunches W s (by omega) x.height g hp) fun l hl => .step (U32.ShiftLeft_spec 1#u32 j hj) fun i hi => .step (Proof.rising_spec _) fun o ho =>
    .step (counts_spec W l.deref (by rw [deref_val, hl, ez]; omega)) fun n hn => .step (sizes_eq _ _) fun f hf => ?_
  rw [Proof.rising_without hj hi.1 rfl rfl] at ho
  rw [deref_val, hl, ez] at hn
  rw [← countsOf_le] at sum
  have lo : o.val.length ≤ 32 := by rw [← nats_length, ho]; exact List.length_erase_le.trans (Proof.rising_le _)
  obtain ⟨u, v, en⟩ := List.length_eq_two.1 (show n.val.length = 2 from n.property)
  have ec : countsOf z = (u.val, v.val) := by simp [en, nats] at hn; rw [hn.1, hn.2]
  have e1 : (UScalar.cast_fromBool .Usize (decide (v > 0#usize))).val = if 0 < v.val then 1 else 0 := by split <;> simp [*]
  obtain ⟨m, em, hm⟩ := spec_imp_exists (Usize.mul_spec (x := o.len) (y := UScalar.cast_fromBool .Usize (decide (v > 0#usize))) (by rw [e1]; split <;> simp <;> omega))
  obtain ⟨r, er, hr⟩ := spec_imp_exists (U32.ShiftRight_spec s.signers j hj)
  have bit := SeedEngineFirm.Proof.has_bit (b := r &&& 1#u32) hr.1 rfl
  have ev : n.index_usize 1#usize = ok v := by simp [Array.index_usize, en]
  simp only [← ho, ec, nats_length, en] at hf sum ⊢
  have ef : f = true ↔ (a.k.length, a.p.length) = (u.val, v.val) := by simp [hf, nats, la]
  have zero : (r &&& 1#u32).val = (0#u32).val ↔ ¬ s.signers.val.testBit j.val := by
    rw [← bit, UScalar.eq_equiv, UScalar.val_and, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod]; simp
  rw [show (if f = true then ok (ψ, decide (ψ.k.len = o.len)) else ok (ψ, false)) = ok (ψ, decide (f = true ∧ b.k.length = o.val.length)) by
    cases f <;> simp [UScalar.eq_equiv, lb]]
  simp only [bind_tc_ok, uncurry_apply_pair, ev, em, er, zero, decide_eq_true_eq, ef, bne_iff_ne, ne_eq, UScalar.eq_equiv, hm, e1, vec_len_val, lb, mul_ite, mul_one, mul_zero]
  refine .test (fun ⟨c1, c2, c3, c4⟩ => ?_) fun c => by split_ifs <;> simp_all
  rw [if_pos ⟨c1, c2⟩, if_neg (not_not.2 c3), if_neg (not_not.2 c4)]
  refine .rich fun w ew => ?_
  obtain ⟨w1, w2⟩ := weights_length ew
  obtain ⟨a1, a2⟩ := Prod.mk.inj c1
  refine .step (weights_spec W x n _ _ w (by simp [en, nats]) (by omega) ew) fun o' hw => .step (lagrangeP_spec _ j hj) fun L hL =>
    .step (open_under ha hw (a1.trans w1.symm) (a2.trans w2.symm).le) fun ⟨k, q⟩ ⟨hk, hq⟩ => .step defaultSix_spec fun z0 h0 => .step (minusSix _ _ h0 hq) fun p0 hp0 =>
    .step (add_all_spec S hp hy l.deref (by rw [deref_val, hl, ez]) ez.symm _ (w := w) (by simpa using hw.2) (by simpa using IsBoth.p hw) (by rw [w2, ec]) L hL
      ⟨rfl, nofun, rfl, hp0⟩) fun y hy' => .step (sketched_spec hb o.deref j (by simpa using c2) (by rw [c3, deref_val]; split <;> omega) k hy'.rest) fun ⟨k1, p1⟩ ⟨hk1, hp1⟩ =>
    .step (zeros_spec _ _ rfl _) fun v0 hv0 => .step defaultSix_spec fun z1 h1 => .step (zeros_spec _ _ rfl _) fun v1 hv1 => ?_
  unfold gap at hy'
  rw [zero_sub, neg_add_eq_sub, deref_val, maskTerms] at hp1
  simp only [bothRows, List.map_map, Function.comp_def, List.map_id', List.map_const', into_vec_val]
  rw [dataK_of (v := v0) (by simp [hv0, elsK, ← hy'.right]), dataK_of hy'.right, dataSix_of (v := v1) (fun a ha => List.eq_of_mem_replicate (hv1 ▸ ha) ▸ h1.1)
    (by have := congrArg List.length hy'.gaps; simp [Large.elsSix] at this; simp [hv1, Large.elsSix, h1.2, this]), dataSix_of hy'.red hy'.gaps,
    show dataK [_] = .K (vec [k1]) by rw [dataK, List.map_singleton, asK_of (hk1.trans (by rw [hk]))],
    show dataSix [_] = .Large (vec [p1]) by rw [dataSix, List.map_singleton, asSix_of hp1]]
  refine .both (P := Matches (· = ·)) (by simpa using both_tracks sheet _ _ _ _ _ _ (decide (v > 0#usize))) ?_ ?_
  · rintro _ _ h
    obtain ⟨_, rfl, rfl⟩ := matches_ok' h
    have small := bytes_small (x := feud x) hy.toTold (by simp [feud])
    simp only [branch_ok, bind_tc_ok]
    refine .pure (spec_bind (story_encode W s x (hy.hashes.1.trans_le hy.seats.1) hy.numbers.2 small) fun c hc =>
      spec_bind (extend_spec _ _ (by rw [← hc, bytes_length] at small; simp [toVec_val]; omega)) fun d hd => (spec_ok _).2 ⟨?_, rfl⟩)
    simp [hd, hc, toVec_val, case.DISPUTE]; rfl
  · rintro _ _ h
    obtain rfl := matches_err' h
    simp

end Refine.FrazilRobust.Proof.Shadow
