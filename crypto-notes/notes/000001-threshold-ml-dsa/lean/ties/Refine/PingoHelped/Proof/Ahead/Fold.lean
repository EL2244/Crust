import Refine.PingoHelped.Proof.Ahead.FoldRows
/-! # Helpers ahead: both foldings -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead field ControlFlow
open Refine.Pingo.Cl (V push_is small_is signed_is grow order_at)
open _root_.Pingo.Relation (Entry)
variable {Γ : Family}

variable (hw : Words64) {d : params.Derived} {r : Coin.Row} (hd : OnRow d r)
include hw
theorem first_spec {p s} (h : IsShown p s) : fold.first p.st p.masked ⦃ h b => dig h = s.first.1 ∧ Holds b.val (ofFn s.first.2) ⦄ := by
  obtain ⟨hp, hm, lm, -⟩ := h
  have l : p.masked.length = 311 := by rw [← lm, ← hm]; simp [ints]
  obtain ⟨u, eu, hu, lu⟩ := spec_imp_exists (as_bytes_spec hw p.masked (by omega))
  have e : fold.first p.st p.masked = relation.first p.st (alloc.vec.Vec.deref u) := by
    unfold fold.first relation.first fold.begun relation.opening fold.LABEL relation.LABEL
    simp only [lift, bind_tc_ok, eu]
    rfl
  rw [e]
  exact Pingo.first_spec (laws hw) hp _ _ (by rw [deref_val, hu, hm]) (by simp; scalar_tac)
theorem start_spec (first : Digest) {x v} (h : Is x v) (i : Usize) : fold.start first x i ⦃ y => bytes y.val = secondStart (bytes first.val) v i.val ⦄ := by
  unfold fold.start
  simp only [lift, bind_tc_ok]
  step with encode_is h as ⟨p, hp⟩
  step as ⟨q, hq⟩
  refine spec_mono (digest_spec (laws hw) fold_named _ (by simp)) fun y hy => ?_
  have : byte fold.START = 11 := by unfold fold.START; rfl
  simpa [parts, hp, hq, this, secondStart] using hy
theorem halve_spec {c t} (hc : IsClaim c t) (h : Digest) (m : Slice field.Fe) {μ} (hm : Holds m.val μ) (hl : μ.length = 18) :
    fold.halve c h m ⦃ y => Holds y.val (halved μ 9 0 t.X t.Y (bytes h.val)) ⦄ :=
  halve_any hw (spans_of hc) 9 le_rfl (by norm_num) h m (hm.upto.congr (by omega) fun _ _ => rfl) (hm.length.trans hl)
theorem basis_spec (coin : Bool) : fold.Basis.new coin ⦃ b => coin = true → IsBasis b ⦄ := let _ := hw; basis_new coin
theorem at_spec {b} (hb : IsBasis b) (m : Slice field.Fe) {μ} (hm : Holds m.val μ) (hl : μ.length = 31) : fold.Basis.at b m ⦃ y => Holds y.val.val (onPowers μ) ⦄ :=
  let _ := hw; at_upto hb m (hl ▸ hm.upto)
theorem values_spec {b} (hb : IsBasis b) {c t} (hc : IsClaim c t) (m : Slice field.Fe) {μ} (hm : Holds m.val μ) (hl : 30 ≤ μ.length) :
    fold.Basis.values b c m ⦃ y => Holds y.val (firstPart t μ) ⦄ := let _ := hw; values_any hb hc m hm hl
theorem second_spec {b} (hb : IsBasis b) {c t} (hc : IsClaim c t) (m : Slice field.Fe) {μ} (hm : Holds m.val μ) {x v} (hx : Is x v) (h : Digest) (hl : μ.length = 10) :
    fold.Basis.second b c x h m ⦃ y => Holds y.val (secondPart t v (bytes h.val) μ) ⦄ := by
  unfold fold.Basis.second
  step with powers_spec hx as ⟨u, hu⟩
  step with at_point hb hu as ⟨w, hw'⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with folded_spec hc hw' as ⟨c1, hc1⟩
  exact halve_any hw hc1 5 (by omega) (by norm_num) h m (hm.upto.congr (by omega) fun _ _ => rfl) (hm.length.trans hl)
include hd
theorem claim_spec {st nm P} (hp : IsPublic st nm P) (b x κ sums : Slice field.Fe) {w X K S x0 v} (chi : U16) (hb : Holds b.val (ofFn w)) (hx : Holds x.val X)
    (lx : X.length = 311) (hk : Holds κ.val K) (lk : K.length = 128) (hs : Holds sums.val S) (ls : S.length = 13) (h0 : Is x0 v) :
    fold.claim d st b chi x κ sums x0 ⦃ c => IsClaim c (claimed r P w chi.val X K S v) ⦄ := by
  have _ := hw
  have whole : ∀ {n} {L : List F}, L.length = n → ofFn (fun t : Fin n => L[t.val]!) = L := fun {n L} h =>
    List.ext_getElem (by simp [h]) fun i _ h2 => by simp [h2]
  have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have := @usize_big
  unfold fold.claim
  step with PingoHelped.claim_spec hd hp (sharedOf X K S) b x κ sums hb (lx ▸ hx.upto) (fun e => by cases e <;> rfl)
    (by rwa [sharedOf, whole lk]) (by rwa [sharedOf, whole ls]) h0 as ⟨c, hc⟩
  unfold claimed
  generalize Folding.claimOf r P (sharedOf X K S) v w = t at hc ⊢
  obtain ⟨l1, l2, ux, uy, cz, z0⟩ := spans_of hc
  refine spec_bind (Pₘ := fun y => y.1 = c ∧ Is y.2 (∑ l ∈ Finset.range 13 with chi.val.testBit l, 2 ^ l * (1 - 2 * t.X (421 + l)))) ?_ ?_
  · unfold fold.claim_loop
    refine index_loop _ (fun k s => Is s (∑ l ∈ Finset.range k with chi.val.testBit l, 2 ^ l * (1 - 2 * t.X (421 + l)))) _ _ _ _ (by simp) zero_is ?_ ?_
    · intro l it it' s hl e hs
      rw [n] at hl
      simp only [fold.claim_loop.body, e, bind_tc_ok]
      step as ⟨i, hi, _⟩
      step as ⟨i1, hi1, _⟩
      have bit : i1 = 1#u16 ↔ chi.val.testBit l.val := by
        rw [UScalar.eq_equiv, hi1, UScalar.val_and, hi, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
        simp [Nat.and_one_is_mod]
      split <;> rename_i c1 <;> rw [bit] at c1
      · step as ⟨i2, hi2, _⟩
        have v2 : i2.val = 2 ^ l.val := by
          have : 2 ^ l.val < 2 ^ 13 := Nat.pow_lt_pow_right (by norm_num) hl
          rw [hi2, Nat.shiftLeft_eq, U64.size, U64.numBits]; simp; omega
        step with small_is i2 _ v2 as ⟨f, hf⟩
        step with places_spec.2 as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step with ux.read i4 (by omega) as ⟨f1, hf1⟩
        step with sub_is one_is hf1 as ⟨f2, hf2⟩
        step with places_spec.2 as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        step with ux.read i6 (by omega) as ⟨f3, hf3⟩
        step with sub_is hf2 hf3 as ⟨f4, hf4⟩
        step with mul_is hf hf4 as ⟨f5, hf5⟩
        step with add_is hs hf5 as ⟨s1, hs1⟩
        refine ⟨_, rfl, hs1.congr ?_⟩
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, if_pos c1, h4, h3, h6, h5]
        push_cast; ring
      · exact (spec_ok _).2 ⟨_, rfl, hs.congr (by rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, if_neg c1, add_zero])⟩
    · intro it it' s e hs
      simp only [fold.claim_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, n ▸ hs⟩
  rintro ⟨c1, mv⟩ ⟨rfl, hmv⟩
  dsimp only at hmv ⊢
  have g : relation.rule.GAP.val = 6 := by simp [relation.rule.GAP]
  step with (Cl.upto_ofFn hb).slice relation.rule.GAP (by omega) as ⟨f, hf⟩
  rw [g] at hf
  step as ⟨i, hi, _⟩
  step with small_is i (2 ^ 63) (by rw [hi]; simp [U64.size, U64.numBits]) as ⟨f1, hf1⟩
  step with mul_is hf hf1 as ⟨f2, hf2⟩
  step with mul_is hf2 hmv as ⟨f3, hf3⟩
  step with sub_is cz hf3 as ⟨f4, hf4⟩
  exact Spans.claim ⟨l1, l2, ux, uy, hf4.congr (by push_cast; rfl), z0⟩
theorem scaled_spec {st nm P} (hp : IsPublic st nm P) (b x κ sums : Slice field.Fe) {w X K S x0 v one o} (chi : U16) (hb : Holds b.val (ofFn w))
    (hx : Holds x.val X) (lx : X.length = 311) (hk : Holds κ.val K) (lk : K.length = 128) (hs : Holds sums.val S) (ls : S.length = 13) (h0 : Is x0 v)
    (h1 : Is one o) : fold.scaled d st b chi x κ sums x0 one ⦃ c => IsClaim c (scaled r P w chi.val X K S v o) ⦄ := by
  have : params.KAPPA.val = 128 := by simp [params.KAPPA]
  have : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have zero (n : ℕ) : Holds (.replicate n Fe.ZERO) (.replicate n 0) := ⟨fun _ m => (List.eq_of_mem_replicate m) ▸ zero_is.1, by simp [zero_is.2]⟩
  have cut (n : ℕ) (hn : n ≤ 311) : List.slice 0 n (Array.repeat 311#usize Fe.ZERO).to_slice.val = .replicate n Fe.ZERO := by
    rw [to_slice_val, Array.repeat_val, List.slice, List.drop_zero, List.take_replicate, Nat.sub_zero]
    exact congrArg (List.replicate · _) (Nat.min_eq_left hn)
  unfold fold.scaled
  step as ⟨s, es⟩
  step as ⟨s1, es1, _⟩
  step as ⟨s2, es2, _⟩
  step with claim_spec hw hd hp b s s1 s2 chi hb (X := .replicate 311 0) (by rw [es, to_slice_val, Array.repeat_val]; exact zero _) List.length_replicate
    (K := .replicate 128 0) (by rw [es1, ‹params.KAPPA.val = _›, cut _ (by omega)]; exact zero _) List.length_replicate
    (S := .replicate 13 0) (by rw [es2, ‹params.SCORE_BITS.val = _›, cut _ (by omega)]; exact zero _) List.length_replicate zero_is as ⟨o0, ho⟩
  have same : sharedOf (.replicate 311 0) (.replicate 128 0) (.replicate 13 0) = sharedOf [] [] [] := by
    have z (n i : ℕ) : (List.replicate n (0 : F))[i]! = ([] : List F)[i]! := by by_cases c : i < n <;> [(simp [c]; rfl); simp [c]]
    simp only [sharedOf, z]
  rw [claimed, same, ← claimed] at ho
  step with claim_spec hw hd hp b x κ sums chi hb hx lx hk lk hs ls h0 as ⟨c, hc⟩
  unfold scaled
  generalize claimed r P w chi.val X K S v = t at hc ⊢
  generalize claimed r P w chi.val [] [] [] 0 = u at ho ⊢
  obtain ⟨l1, l2, ux, uy, cz, z0⟩ := spans_of hc
  obtain ⟨-, -, vx, vy, oz, y0⟩ := spans_of ho
  step with sub_is h1 one_is as ⟨more, hm⟩
  have ln : (alloc.vec.Vec.len c.x).val = 437 := by simpa using l1
  let G (A B : ℕ → F) (k i : ℕ) := if i < k then A i + (o - 1) * B i else A i
  refine spec_bind (Pₘ := fun y => y.1 = o0 ∧ y.2.1.val.length = 437 ∧ y.2.2.val.length = 437 ∧ Upto y.2.1.val 437 (G t.X u.X 437) ∧
    Upto y.2.2.val 437 (G t.Y u.Y 437)) ?_ ?_
  · unfold fold.scaled_loop
    refine index_loop _ (fun k (y : V × V) => y.1.val.length = 437 ∧ y.2.val.length = 437 ∧ Upto y.1.val 437 (G t.X u.X k) ∧ Upto y.2.val 437 (G t.Y u.Y k))
      _ _ _ _ (by simp) ⟨l1, l2, ux, uy⟩ ?_ ?_
    · rintro i it it' ⟨p, q⟩ hi e ⟨lp, lq, up, uq⟩
      dsimp only at lp lq up uq
      rw [ln] at hi
      simp only [fold.scaled_loop.body, e, bind_tc_ok]
      have lo {A B} : G A B i.val i.val = A i.val := if_neg (by omega)
      have next {A B} (j : ℕ) : Function.update (G A B i.val) i.val (A i.val + (o - 1) * B i.val) j = G A B (i.val + 1) j := by
        by_cases c : j = i.val
        · subst c; simp [G]
        · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
      step with up.read i hi as ⟨f, hf⟩
      step with vx.read i hi as ⟨f1, hf1⟩
      step with mul_is hm hf1 as ⟨f2, hf2⟩
      step with add_is (hf.congr lo) hf2 as ⟨f3, hf3⟩
      step with up.write i hi as ⟨_, b1, hb1⟩
      step with uq.read i hi as ⟨f4, hf4⟩
      step with vy.read i hi as ⟨f5, hf5⟩
      step with mul_is hm hf5 as ⟨f6, hf6⟩
      step with add_is (hf4.congr lo) hf6 as ⟨f7, hf7⟩
      step with uq.write i hi as ⟨_, b2, hb2⟩
      exact ⟨_, rfl, (hb1 _ _ hf3).1.trans lp, (hb2 _ _ hf7).1.trans lq, (hb1 _ _ hf3).2.congr le_rfl fun j _ => next j,
        (hb2 _ _ hf7).2.congr le_rfl fun j _ => next j⟩
    · rintro it it' ⟨p, q⟩ e h
      simp only [fold.scaled_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, ln ▸ h⟩
  rintro ⟨o1, p, q⟩ ⟨rfl, lp, lq, up, uq⟩
  dsimp only at lp lq up uq ⊢
  step with mul_is hm oz as ⟨f, hf⟩
  step with add_is cz hf as ⟨f1, hf1⟩
  exact Spans.claim ⟨lp, lq, up.congr le_rfl fun i hi => if_pos hi, uq.congr le_rfl fun i hi => if_pos hi, hf1, fun i hi => by
    simp [(z0 i hi).1, (z0 i hi).2, (y0 i hi).1, (y0 i hi).2]⟩
omit hw hd in
theorem entries_val : params.ENTRIES ⦃ n => n.val = 311 ⦄ := by
  unfold params.ENTRIES
  have : params.LEAF.val = 258 := by simp [params.LEAF]
  have : params.LATER.val = 53 := by simp [params.LATER]
  have := @usize_big
  step as ⟨n, hn⟩
  omega
omit hw hd in
theorem unmasked_spec {p s} (hp : IsShown p s) (a : Usize) (u : Slice field.Fe) {U one v} (hu : Holds u.val U) (lu : 311 - a.val ≤ U.length) (h1 : Is one v) :
    fold.unmasked p.masked a u one ⦃ x => Holds x.val.val (unmasked s.masked a.val U v) ⦄ := by
  obtain ⟨-, hm, lm, bm, -⟩ := hp
  have l : p.masked.val.length = 311 := by rw [← lm, ← hm]; simp [ints]
  unfold fold.unmasked fold.unmasked_loop unmasked
  set G := fun e => ((s.masked[e]! + (order Entry.centre)[e]! : ℤ) : F) * v - if e < a.val then 0 else U[e - a.val]!
  step with entries_val as ⟨i, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with entries_val as ⟨n, hn⟩
  refine index_loop _ (fun k (x : zeroize.Zeroizing V) => Holds x.val.val ([] ++ (range k).map G)) _ _ _ _ (by simp)
    (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro j it it' x hj e g
    rw [hn] at hj
    obtain ⟨ε, hε⟩ := Cl.index_onto j.val hj
    simp only [fold.unmasked_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with tabled.2.1 ε j hε.symm as ⟨c, hc⟩
    have ey : s.masked[j.val]! = y.val := by rw [← hm, hy, ints, getElem!_pos (List.map ..) _ (by simpa [l]), List.getElem_map]
    have := abs_lt.1 (bm y.val (by rw [← hm, hy]; exact List.mem_map_of_mem (List.getElem_mem _)))
    have : 0 ≤ ε.centre ∧ ε.centre ≤ 2 ^ 31 := by
      rcases ε with ε | ε <;> cases ε <;> simp [Entry.centre, Relation.Leaf.centre, Relation.Later.centre]
    step as ⟨t, ht⟩
    step with signed_is t (s.masked[j.val]! + (order Entry.centre)[j.val]!) (by rw [ey, ← hε, order_at, ht, hc]) as ⟨f, hf⟩
    step with mul_is hf h1 as ⟨q, hq⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    show (if _ then _ else _) ⦃ _ ⦄
    split <;> rename_i c1 <;> simp only [UScalar.lt_equiv] at c1
    · step with push_is g (by simp; omega) (hq.congr (y := G j.val) (by simp only [G]; rw [if_pos c1, sub_zero])) as ⟨x1, hx1⟩
      exact ⟨_, rfl, grow _ G _ ▸ hx1⟩
    · step as ⟨k, hk, _⟩
      step with hu.upto.slice k (by omega) as ⟨f1, hf1⟩
      step with sub_is hq hf1 as ⟨q1, hq1⟩
      step with push_is g (by simp; omega) (hq1.congr (y := G j.val) (by simp only [G]; rw [if_neg c1, hk])) as ⟨x1, hx1⟩
      exact ⟨_, rfl, grow _ G _ ▸ hx1⟩
  · intro it it' x e g
    simp only [fold.unmasked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ g⟩
omit hw hd in
theorem holds_part {l : List Fe} {U} (h : Holds l U) (a n : ℕ) : Holds (l.drop a) (U.drop a) ∧ (a + n ≤ U.length → Upto ((l.drop a).take n) n ((U.drop a)[·]!)) := by
  have d : Holds (l.drop a) (U.drop a) := ⟨fun x m => h.1 x (List.mem_of_mem_drop m), by rw [List.map_drop, h.2]⟩
  refine ⟨d, fun c => ⟨by have := h.length; simp; omega, fun i hi => ?_⟩⟩
  have := d.upto.2 i (by simp; omega)
  rwa [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getElem!_eq_getElem?_getD]
theorem plain_spec {p s} (hp : IsShown p s) (lv : s.v.length = 19) (u κ : Slice field.Fe) {U K one v} (hu : Holds u.val U) (lu : U.length = 343)
    (hk : Holds κ.val K) (lk : K.length = 128) (h1 : Is one v) : fold.plain d p u κ one ⦃ y => Is y (applyPlain r s U K v) ⦄ := by
  have : params.FOLD.val = 19 := by simp [params.FOLD]
  have := @usize_big
  have := hu.length
  unfold fold.plain fold.opening
  step with first_spec hw hp as ⟨h, b, hh, hb⟩
  step with unmasked_spec hp 0#usize u hu (by simp; omega) h1 as ⟨x, hx⟩
  step with entries_val as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with entries_val as ⟨i2, hi2⟩
  step as ⟨masks, hm, lm⟩
  have um : Upto masks.val 19 ((U.drop 311)[·]!) := by
    rw [hm, List.slice, hi2, show i1.val - 311 = 19 by omega]; exact (holds_part hu 311 19).2 (by omega)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with entries_val as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨s2, h2, _⟩
  step as ⟨i5, hi5, _⟩
  step with um.slice i5 (by omega) as ⟨f, hf⟩
  step with scaled_spec hw hd hp.1 (alloc.vec.Vec.deref b) (alloc.vec.Vec.deref x.val) κ s2 p.chi (by rwa [deref_val]) (by rwa [deref_val])
    (by simp [unmasked]) hk lk (S := U.drop 330) (by rw [h2, show i4.val = 330 by omega]; exact (holds_part hu 330 0).1) (by simp [lu])
    (hf.congr (y := U[329]!) (by rw [show i5.val = 18 by omega]; simp)) h1 as ⟨c, hc⟩
  step as ⟨i6, hi6, _⟩
  step as ⟨s3, h3, l3⟩
  have u3 : Upto s3.val (2 * 9) ((U.drop 311)[·]!) := by
    refine ⟨by scalar_tac, fun j hj => ?_⟩
    rw [h3, List.slice, List.drop_zero, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD]
    exact um.2 j (by omega)
  rw [applyPlain, ← hh, ofFn_dig, ← hp.2.2.2.2.1]
  exact check_any hw (spans_of hc) 9 le_rfl (by norm_num) h p.folding s3 (hp.2.2.2.2.2.upto.congr (by omega) fun _ _ => rfl) u3 (by scalar_tac) h1
theorem check_spec {b} (hb : IsBasis b) {p s} (hp : IsShown p s) (lv : s.v.length = 30) {x ζ} (hx : Is x ζ) (h : Digest) (a u κ : Slice field.Fe) {A U K one v}
    (ha : Holds a.val A) (la : A.length = 11) (hu : Holds u.val U) (lu : U.length = 96) (hk : Holds κ.val K) (lk : K.length = 128) (h1 : Is one v) :
    fold.Basis.check b d p x h a u κ one ⦃ y => Is y (applyCoin r s ζ (bytes h.val) A U K v) ⦄ := by
  have : params.DIM.val = 257 := by simp [params.DIM]
  have n17 : fold.ROWS_OF_A.val = 17 := by simp [fold.ROWS_OF_A]
  have : fold.SECOND.val = 11 := by simp [fold.SECOND]
  have := wide16; have := points30; have := @usize_big
  have := hu.length
  have uu := hu.upto
  unfold fold.Basis.check fold.opening
  step with first_spec hw hp as ⟨h0, g, _, hg⟩
  step with entries_val as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨t, ht, _⟩
  step as ⟨s0, h0', _⟩
  step with unmasked_spec hp params.DIM s0 (U := U.drop 17) (by rw [h0', n17]; exact (holds_part hu 17 0).1) (by simp; omega) h1 as ⟨y, hy⟩
  rw [show params.DIM.val = 257 by omega] at hy
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨later, hm, lm⟩
  have um : Upto later.val 11 ((U.drop 72)[·]!) := by
    rw [hm, List.slice, show i2.val = 72 by omega, show i4.val - 72 = 11 by omega]; exact (holds_part hu 72 11).2 (by omega)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨s3, h3, _⟩
  step as ⟨i7, hi7, _⟩
  step with um.slice i7 (by omega) as ⟨f, hf⟩
  step with scaled_spec hw hd hp.1 (alloc.vec.Vec.deref g) (alloc.vec.Vec.deref y.val) κ s3 p.chi (by rwa [deref_val]) (by rwa [deref_val])
    (by simp [unmasked]) hk lk (S := U.drop 83) (by rw [h3, show i6.val = 83 by omega]; exact (holds_part hu 83 0).1) (by simp [lu])
    (hf.congr (y := U[82]!) (by rw [show i7.val = 10 by omega]; simp)) h1 as ⟨c, hc⟩
  rw [applyCoin, ← hp.2.2.2.2.1]
  generalize scaled r s.P s.first.2 p.chi.val _ K _ _ v = q at hc ⊢
  step with powers_spec hx as ⟨w0, hw0⟩
  step with at_point hb hw0 as ⟨w, hw'⟩
  step with folded_spec hc hw' as ⟨nx, hn⟩
  obtain ⟨l1, l2, ux, uy, -, z0⟩ := hn
  step with small_is 4#u64 4 rfl as ⟨f1, hf1⟩
  have g0 : relation.rule.NORM.val = 0 := by simp [relation.rule.NORM]
  step with (Cl.upto_ofFn hg).read relation.rule.NORM (by omega) as ⟨f2, hf2⟩
  rw [g0] at hf2
  step with mul_is hf1 hf2 as ⟨nm, hnm⟩
  replace hnm : Is nm (4 * s.first.2 0) := hnm.congr (by push_cast; rfl)
  let G (A : ℕ → F) (e : F) (k i : ℕ) := A i - if i < k then e * U[i]! else 0
  refine spec_bind (Pₘ := fun y => y.x.val.length = 30 ∧ y.y.val.length = 30 ∧ Upto y.x.val 30 (G (foldedX q ζ) 1 17) ∧
    Upto y.y.val 30 (G (foldedY q ζ) (4 * s.first.2 0) 17)) ?_ fun n1 ⟨m1, m2, vx, vy⟩ => ?_
  · unfold fold.Basis.check_loop0
    refine index_loop _ (fun k (y : relation.Claim) => y.x.val.length = 30 ∧ y.y.val.length = 30 ∧ Upto y.x.val 30 (G (foldedX q ζ) 1 k) ∧
      Upto y.y.val 30 (G (foldedY q ζ) (4 * s.first.2 0) k)) _ _ _ _ (by simp)
      ⟨l1, l2, ux.congr le_rfl fun _ _ => by simp [G], uy.congr le_rfl fun _ _ => by simp [G]⟩ ?_ ?_
    · intro j it it' y hj e ⟨lp, lq, up, uq⟩
      simp only [fold.Basis.check_loop0.body, e, bind_tc_ok]
      have next {A e} {E : F} (hE : E = e * U[j.val]!) (k : ℕ) : Function.update (G A e j.val) j.val (G A e j.val j.val - E) k = G A e (j.val + 1) k := by
        by_cases c : k = j.val
        · subst c; simp [G, hE]
        · rw [Function.update_of_ne c]; simp only [G, show k < j.val + 1 ↔ k < j.val by omega]
      step with up.read j (by omega) as ⟨e0, he0⟩
      step with uu.slice j (by omega) as ⟨e1, he1⟩
      step with sub_is he0 he1 as ⟨e2, he2⟩
      step with up.write j (by omega) as ⟨_, b1, hb1⟩
      step with uq.read j (by omega) as ⟨e3, he3⟩
      step with uu.slice j (by omega) as ⟨e4, he4⟩
      step with mul_is hnm he4 as ⟨e5, he5⟩
      step with sub_is he3 he5 as ⟨e6, he6⟩
      step with uq.write j (by omega) as ⟨_, b2, hb2⟩
      exact ⟨_, rfl, (hb1 _ _ he2).1.trans lp, (hb2 _ _ he6).1.trans lq, (hb1 _ _ he2).2.congr le_rfl fun k _ => next (one_mul _).symm k,
        (hb2 _ _ he6).2.congr le_rfl fun k _ => next rfl k⟩
    · intro it it' y e hy
      simp only [fold.Basis.check_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, n17 ▸ hy⟩
  have uv := lv ▸ hp.2.2.2.2.2.upto
  refine spec_bind (Pₘ := fun y => Is y (∑ m ∈ Finset.range 30, (basis (16 + m)).eval ζ * s.v[m]!)) ?_ fun sent hs => ?_
  · unfold fold.Basis.check_loop1
    refine index_loop _ (fun k y => Is y (∑ m ∈ Finset.range k, (basis (16 + m)).eval ζ * s.v[m]!)) _ _ _ _ (by simp) zero_is ?_ ?_
    · intro m it it' y hm e hy
      simp only [fold.Basis.check_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨k, ek⟩
      step with hw'.read k (by omega) as ⟨e0, he0⟩
      step with uv.slice m (by omega) as ⟨e1, he1⟩
      step with mul_is he0 he1 as ⟨e2, he2⟩
      step with add_is hy he2 as ⟨y1, hy1⟩
      exact ⟨_, rfl, hy1.congr (by rw [Finset.sum_range_succ, ek, wide16])⟩
    · intro it it' y e hy
      simp only [fold.Basis.check_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, points30 ▸ hy⟩
  step with mul_is hs h1 as ⟨f3, hf3⟩
  step with uu.slice t (by omega) as ⟨f4, hf4⟩
  step with add_is hf3 hf4 as ⟨f5, hf5⟩
  step as ⟨i8, hi8⟩
  step with hw'.read i8 (by omega) as ⟨f6, hf6⟩
  step with mul_is hf6 (spans_of hc).2.2.2.2.1 as ⟨f7, hf7⟩
  step with add_is hf5 hf7 as ⟨f8, hf8⟩
  rw [show t.val = 71 by omega, show i8.val = 46 by omega] at hf8
  step as ⟨i9, hi9, _⟩
  step as ⟨s6, h6, l6⟩
  have u6 : Upto s6.val (2 * 5) ((U.drop 72)[·]!) := by
    refine ⟨by scalar_tac, fun j hj => ?_⟩
    rw [h6, List.slice, List.drop_zero, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD]
    exact um.2 j (by omega)
  refine check_any hw (m := 30) ?_ 5 (by omega) (by norm_num) h a s6 (ha.upto.congr (by omega) fun _ _ => rfl) u6 (by scalar_tac) h1
  refine ⟨m1, m2, vx.congr le_rfl fun i _ => by simp only [G, one_mul], vy, hf8, fun i hi => ?_⟩
  exact ⟨by simp only [if_neg (show ¬ i < 17 by omega), sub_zero]; exact (z0 i hi).1, by simp only [if_neg (show ¬ i < 17 by omega), sub_zero]; exact (z0 i hi).2⟩
omit hw hd in
theorem foldings : Foldings := fun hw _ _ hd =>
  ⟨fun _ _ h => first_spec hw h, fun _ _ _ b x κ s _ chi _ _ _ _ _ hp hb hx lx hk lk hs ls h0 => claim_spec hw hd hp b x κ s chi hb hx lx hk lk hs ls h0,
    fun _ _ h m _ hc hm hl => halve_spec hw hc h m hm hl, fun _ _ u κ _ _ _ _ hp lv hu lu hk lk h1 => plain_spec hw hd hp lv u κ hu lu hk lk h1,
    IsBasis, spec_mono (basis_new true) fun _ h => h rfl, fun _ hb => ⟨fun m _ hm hl => at_spec hw hb m hm hl,
      fun _ _ m _ hc hm => ⟨values_any hb hc m hm, fun _ _ h hx hl => second_spec hw hb hc m hm hx h hl⟩,
      fun _ _ _ _ h a u κ _ _ _ _ _ hp lv hx ha la hu lu hk lk h1 => check_spec hw hd hb hp lv hx h a u κ ha la hu lu hk lk h1⟩⟩

end Refine.PingoHelped.Ahead
