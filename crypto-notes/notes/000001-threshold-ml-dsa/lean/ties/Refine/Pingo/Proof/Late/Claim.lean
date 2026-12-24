import Refine.Pingo.Proof.Late.Tables
import Refine.Pingo.Proof.Bound.Prove.Sealed
/-! # The claim, the prover and the point under late binding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open field ControlFlow Finset Cl Common.Threshold.Witness
open _root_.Pingo.Relation (Entry Shared Rule)
namespace Late
theorem first_spec (hx : Laws) {st nm P} (hp : IsPublic st nm P) (m : Slice U8) (v : List ℤ) (hm : bytes m.val = v.flatMap put16)
    (hl : m.length < 2 ^ 61) : relation.late.first st m ⦃ h b =>
      dig h = (folds 0 (.first ⟨nm, P.sent.val, v⟩)).1 ∧ Upto b.val.val 38 (weights nm P.sent.val v) ⦄ := by
  obtain ⟨p1, p2, -, -, -, -, -, pse⟩ := hp
  have op : relation.opening st m ⦃ s => Gives s (stream cshake "pingo/fold" [[0], nm, two P.sent.val, v.flatMap put16]) 0 ⦄ := by
    unfold relation.opening
    simp only [lift, bind_tc_ok]
    refine spec_mono (hx.xof _ _ label_named _ ?_) fun s hs => ?_
    · have : st.name.val.length < 2 ^ 56 := p2
      have : m.val.length < 2 ^ 61 := hl
      simp; omega
    · have e : bytes (core.num.U16.to_le_bytes st.sent).val = two P.sent.val := by rw [← pse, u16_to_le]; rfl
      simpa [parts, p1, hm, e, show byte 0#u8 = 0 from rfl] using hs
  unfold relation.late.first weights
  step with op as ⟨s, hs⟩
  generalize hf : stream cshake "pingo/fold" _ = f at hs
  simp only [lift, bind_tc_ok, Array.to_slice_mut, zeroize.Zeroizing.new]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  have en : relation.late.EQUATIONS ⦃ n => n.val = 38 ⦄ := by
    unfold relation.late.EQUATIONS
    have : relation.EQUATIONS.val = 37 := by simp [relation.EQUATIONS]
    step as ⟨n, hn⟩
    omega
  step with en as ⟨i, _⟩
  step with en as ⟨n, hn⟩
  have lp : relation.late.first_loop ⟨0#usize, n⟩ t ⟨alloc.vec.Vec.with_capacity Fe i⟩ ⦃ b =>
      Holds b.val.val ([] ++ (List.range 38).map fun i => drawF f (64 + 32 * i)) ⦄ := by
    unfold relation.late.first_loop
    refine index_loop _ (fun k (x : _ × zeroize.Zeroizing V) => Gives x.1 f (64 + 32 * k) ∧
      Holds x.2.val.val ([] ++ (List.range k).map fun i => drawF f (64 + 32 * i))) _ _ _ _ (by simp)
      ⟨by simpa using h3, by simp [Holds, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · intro i it it' ⟨s, b⟩ hi e ⟨g1, g2⟩
      simp only [relation.late.first_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step with field_spec s g1 as ⟨y, s1, hy, g3⟩
      step with push_is g2 (by simp; omega) hy as ⟨b1, hb⟩
      exact ⟨_, rfl, g3, grow _ (fun i => drawF f (64 + 32 * i)) _ ▸ hb⟩
    · intro it it' ⟨s, b⟩ e h
      simp only [relation.late.first_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h.2⟩
  step with lp as ⟨b, hb⟩
  refine ⟨?_, ?_⟩
  · simp only [dig, fixed]
    rw [back_val _ _ h1, h2, ← hf]
    rfl
  · have := hb.upto
    rw [List.nil_append, List.length_map, List.length_range] at this
    refine this.congr le_rfl fun i hi => ?_
    rw [getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_range]

theorem grown {l : List Fe} {n X} (h : Upto l n X) (hn : n < l.length) {y} (hy : Is y (X n)) : Upto (l.set n y) (n + 1) X := by
  refine ⟨by simpa using hn, fun j hj => ?_⟩
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_set]
  split
  · rename_i e; exact e ▸ hy
  · exact h.get (by omega) _

theorem claim_spec {d r st nm P} (hd : OnRow d r) (hp : IsPublic st nm P) (s : Shared F) (ρ : Fin 16 → F) (b x kappa sums : Slice Fe) {w}
    (hb : Upto b.val 38 w) (hx : Holds x.val (listOf s.entry ρ)) (hk : Holds kappa.val (List.ofFn s.kappa)) (hs : Holds sums.val (List.ofFn s.sums))
    {x0 v} (h0 : Is x0 v) : relation.late.claim d st b x kappa sums x0 ⦃ c => IsClaim c (claimOf r P s ρ v w) ⦄ := by
  have big := @usize_big
  have rd : relation.late.RADII.val = 258 := by simp [relation.late.RADII, params.LEAF]
  have pk : relation.late.PICK.val = 37 := by simp [relation.late.PICK, relation.EQUATIONS]
  have sp : relation.late.SHELL_PLACE.val = 405 := by simp [relation.late.SHELL_PLACE]
  have rp : relation.late.RANK_PLACE.val = 434 := by simp [relation.late.RANK_PLACE]
  have sh : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have lo : (order s.entry).length = 311 := by simp [order]
  have lx : x.val.length = 327 := by rw [hx.length]; simp [listOf, lo]
  have ux := hx.upto
  rw [← hx.length, lx] at ux
  unfold relation.late.claim
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, uncurry_apply_pair]
  have en : params.ENTRIES ⦃ n => n.val = 311 ⦄ := by
    unfold params.ENTRIES
    have : params.LEAF.val = 258 := by simp [params.LEAF]
    have : params.LATER.val = 53 := by simp [params.LATER]
    step as ⟨n, hn⟩
    omega
  step with en as ⟨i, _⟩
  step as ⟨s1, e1, _⟩
  step with extend_spec' Fe.Insts.CoreCloneClone (fun _ => rfl) (alloc.vec.Vec.with_capacity Fe i) s1 (by simp [alloc.vec.Vec.with_capacity]) as ⟨v2, e2⟩
  step with leaf_spec as ⟨n, hn⟩
  step as ⟨s2, e3, _⟩
  have e2' : v2.val = x.val.take 258 := by rw [e2, e1, rd]; simp [alloc.vec.Vec.with_capacity, List.slice]
  step with extend_spec' Fe.Insts.CoreCloneClone (fun _ => rfl) v2 s2 (by rw [e2', e3]; simp; omega) as ⟨v4, e4⟩
  have e4' : v4.val = x.val.take 258 ++ x.val.drop 274 := by rw [e4, e2', e3, hn]
  have h4 : Holds v4.val (order s.entry) := by
    refine ⟨fun y hy => hx.1 y ?_, ?_⟩
    · rcases List.mem_append.1 (e4' ▸ hy) with m | m
      exacts [List.mem_of_mem_take m, List.mem_of_mem_drop m]
    · rw [e4', List.map_append, List.map_take, List.map_drop, hx.2, listOf, List.append_assoc, List.take_left' (by simp [lo]),
        ← List.append_assoc, List.drop_left' (by simp [lo]), List.take_append_drop]
  have u4 := h4.upto
  rw [lo] at u4
  step with claim_upto hd hp s b (alloc.vec.Vec.deref v4) kappa sums (w := (w ·))
    (fun q => by rw [show (Fin.ofNat 37 q.index).val = q.index from Nat.mod_eq_of_lt (rule_index q)]) (hb.congr (by omega) fun _ _ => rfl)
    (by rw [deref_val]; exact u4) (fun e => order_at _ e) hk hs h0 as ⟨c, hc⟩
  generalize hg : Folding.claimOf r P s v (w ·) = g at hc
  obtain ⟨X, Y, cx, cy, l1, l2, ex, ey, cz⟩ := hc
  have up {l : List Fe} {X : List F} {G : ℕ → F} (c : Holds l X) (n : X.length = 437) (e : ∀ i, G i = X.getD i 0) : l.length = 437 ∧ Upto l 437 G :=
    ⟨c.length.trans n, (n ▸ c.upto).congr le_rfl fun i hi => by rw [e, getElem!_pos X i (by omega), List.getD_eq_getElem _ _ (by omega)]⟩
  have lp : relation.late.claim_loop ⟨0#usize, params.SHELLS⟩ b x c ⦃ c' => c'.z = c.z ∧
      (c'.x.val.length = 437 ∧ Upto c'.x.val 437 (claimOf r P s ρ v w).X) ∧ c'.y.val.length = 437 ∧ Upto c'.y.val 437 (claimOf r P s ρ v w).Y ⦄ := by
    unfold relation.late.claim_loop
    refine index_loop _ (fun k (c' : relation.Claim) => c'.z = c.z ∧ (c'.x.val.length = 437 ∧ Upto c'.x.val 437 fun i =>
      if i = 434 then g.X i - ∑ l ∈ range k, (least l : F) * g.X (405 + l) else g.X i) ∧ c'.y.val.length = 437 ∧ Upto c'.y.val 437 fun i =>
      if 405 ≤ i ∧ i < 405 + k then g.Y i + w 37 * (List.ofFn ρ)[i - 405]! else g.Y i) _ _ _ _ (by simp)
      ⟨rfl, ⟨(up cx l1 ex).1, (up cx l1 ex).2.congr le_rfl fun i _ => by simp⟩, (up cy l2 ey).1,
        (up cy l2 ey).2.congr le_rfl fun i _ => by rw [if_neg (by simp)]⟩ ?_ ?_
    · intro l it it' c' hl e ⟨z, ⟨a1, a2⟩, b1, b2⟩
      rw [sh] at hl
      simp only [relation.late.claim_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨i, hi⟩
      step with a2.read i (by omega) as ⟨e1, he⟩
      step with a2.read relation.late.RANK_PLACE (by omega) as ⟨f, hf⟩
      step with least_spec l hl as ⟨t, ht⟩
      step with small_is t _ rfl as ⟨f1, h1⟩
      replace h1 := h1.congr (y := (least l.val : F)) (by rw [← ht]; simp)
      step with mul_is h1 he as ⟨f2, h2⟩
      step with sub_is hf h2 as ⟨f3, h3⟩
      step with a2.write relation.late.RANK_PLACE (by omega) as ⟨_, bx, hbx⟩
      step as ⟨i2, hi2⟩
      step with b2.read i2 (by omega) as ⟨f4, h4⟩
      step with hb.slice relation.late.PICK (by omega) as ⟨f5, h5⟩
      step as ⟨i3, hi3⟩
      step with ux.slice i3 (by omega) as ⟨f6, h6⟩
      step with mul_is h5 h6 as ⟨f7, h7⟩
      step with add_is h4 h7 as ⟨f8, h8⟩
      step as ⟨i4, hi4⟩
      step with b2.write i4 (by omega) as ⟨_, by', hby⟩
      obtain ⟨p1, p2⟩ := hbx f3 _ h3
      obtain ⟨q1, q2⟩ := hby f8 _ h8
      refine ⟨_, rfl, z, p1.trans a1, p2.congr le_rfl fun j _ => ?_, q1.trans b1, q2.congr le_rfl fun j _ => ?_⟩
      · rw [rp, Function.update_apply, hi, sp]
        split_ifs with c1 c2 <;> first | rfl | omega | skip
        rw [c1, sum_range_succ]; ring
      · rw [Function.update_apply, hi4, hi2, hi3, sp, pk, rd]
        by_cases c : j = 405 + l.val
        · rw [if_pos c, if_neg (by omega), if_pos (by omega), c, Nat.add_sub_cancel_left, listOf, List.append_assoc]
          congr 2
          simp only [List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp [lo]), List.getElem?_append_left (by simp [lo]; omega)]
          simp [lo]
        · rw [if_neg c]; congr 1; apply propext; omega
    · intro it it' c' e ⟨z, a, b⟩
      simp only [relation.late.claim_loop.body, e, bind_tc_ok]
      rw [sh] at a b
      exact (spec_ok _).2 ⟨_, rfl, z, by simpa only [claimOf, hg] using a, by simpa only [claimOf, hg] using b⟩
  step with lp as ⟨c1, z, a1, a2, b1, b2⟩
  step with hb.slice relation.late.PICK (by omega) as ⟨f, hf⟩
  have ar : params.at.RADIUS.val = 274 := at_vals.2.2.2.1
  step with u4.read params.at.RADIUS (by omega) as ⟨f1, h1⟩
  step with mul_is hf h1 as ⟨f2, h2⟩
  step with add_is (z ▸ cz) h2 as ⟨f3, h3⟩
  have out {G G' : ℕ → F} {X : List F} (n : X.length = 437) (e : ∀ i, G' i = X.getD i 0) (a : ∀ i, 437 ≤ i → G i = G' i) (i) :
      G i = ((List.range 437).map G).getD i 0 := by
    by_cases c : i < 437
    · simp [List.getD_eq_getElem?_getD, c]
    · rw [a i (by omega), e, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
  refine ⟨_, _, Upto.holds (by simpa using a2) (by simpa using a1) fun i _ => by simp, Upto.holds (by simpa using b2) (by simpa using b1) fun i _ => by simp,
    by simp, by simp, out l1 ex fun i hi => ?_, out l2 ey fun i hi => ?_, h3.congr ?_⟩
  · simp only [claimOf, hg]; rw [if_neg (by omega)]
  · simp only [claimOf, hg]; rw [if_neg (by omega)]
  · simp only [claimOf, hg, pk, ar]; rw [show (order s.entry)[274]! = s.later .radius from order_at s.entry (.inr .radius)]

section
variable (hx : Laws) (hw : Words64) {d r st nm P} (hd : OnRow d r) (hp : IsPublic st nm P) (masked : Slice I128) (fold : Slice Fe) {μ}
  (hm : masked.length = 327) (hf : Holds fold.val μ) (hl : μ.length = 19)
include hx hw hd hp hm hf hl

theorem prove_spec (s : Shared ℤ) (ρ : Fin 16 → ℤ) (x : Slice I128) (w : relation.Witness) (ex : ints x.val = listOf s.entry ρ)
    (ek : IntsAre w.kappa.val s.kappa) (es : (nats w.sums.val).map Nat.cast = List.ofFn s.sums) : relation.late.prove d st w x masked fold ⦃ y =>
      Holds y.val.val (foldingOf r P nm (s.map Int.cast) (ρ ·) (ints masked.val) μ) ⦄ := by
  unfold relation.late.prove
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with as_bytes_spec hw masked (by omega) as ⟨v, hv, lv⟩
  step with first_spec hx hp (alloc.vec.Vec.deref v) _ (by rw [deref_val]; exact hv) (by simp; scalar_tac) as ⟨h, b, hh, hb⟩
  step as ⟨y, hy⟩
  have ey : (ints x.val).map (Int.cast : ℤ → F) = listOf (s.map (Int.cast : ℤ → F)).entry fun l => (ρ l : F) := by
    rw [ex, listOf, listOf, List.map_append, List.map_append, List.map_take, List.map_drop, List.map_ofFn,
      show (order s.entry).map (Int.cast : ℤ → F) = order (s.map Int.cast).entry from
        (List.map_map ..).trans (List.map_congr_left fun i _ => by simp only [Function.comp]; generalize Function.invFun Entry.index i = e; cases e <;> rfl)]
    rfl
  rw [ey] at hy
  have l0 : ∀ z, relation.late.prove_loop0 ⟨0#usize, params.KAPPA⟩ w.kappa z ⦃ k => Holds k.val.val (List.ofFn (s.map (Int.cast : ℤ → F)).kappa) ⦄ := fun z => by
    unfold relation.late.prove_loop0
    have n : params.KAPPA.val = 128 := by simp [params.KAPPA]
    refine index_loop _ (fun k (z : zeroize.Zeroizing (Std.Array Fe 128#usize)) => Upto z.val.val k fun j => ((w.kappa.val[j]!).val : F)) _ _ _ _
      (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · intro i it it' z hi e g
      rw [n] at hi
      simp only [relation.late.prove_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step with signed_is c (w.kappa.val[i.val]!).val (by rw [hc, ha, getElem!_pos w.kappa.val _ (by scalar_tac)]; simp) as ⟨u, hu⟩
      step as ⟨t, ht⟩
      exact ⟨_, rfl, by rw [ht]; simpa using grown g (by simpa using hi) hu⟩
    · intro it it' z e g
      simp only [relation.late.prove_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, Upto.holds (by rw [List.length_ofFn]; rwa [n] at g) (by rw [List.length_ofFn]; simp) fun j hj => ?_⟩
      have hj : j < 128 := by rwa [List.length_ofFn] at hj
      rw [List.getElem_ofFn, getElem!_pos _ _ (by simpa), intsAre_get ek j hj]; rfl
  step with l0 as ⟨k1, hk⟩
  have l1 : ∀ z, relation.late.prove_loop1 ⟨0#usize, params.SCORE_BITS⟩ w.sums z ⦃ k => Holds k.val.val (List.ofFn (s.map (Int.cast : ℤ → F)).sums) ⦄ := fun z => by
    unfold relation.late.prove_loop1
    have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    refine index_loop _ (fun k (z : zeroize.Zeroizing (Std.Array Fe 13#usize)) => Upto z.val.val k fun j => ((w.sums.val[j]!).val : F)) _ _ _ _
      (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · intro i it it' z hi e g
      rw [n] at hi
      simp only [relation.late.prove_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step with small_is c (w.sums.val[i.val]!).val (by rw [hc, ha, getElem!_pos w.sums.val _ (by scalar_tac)]; simp) as ⟨u, hu⟩
      step as ⟨t, ht⟩
      exact ⟨_, rfl, by rw [ht]; simpa using grown g (by simpa using hi) hu⟩
    · intro it it' z e g
      simp only [relation.late.prove_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, Upto.holds (by rw [List.length_ofFn]; rwa [n] at g) (by rw [List.length_ofFn]; simp) fun j hj => ?_⟩
      have hj : j < 13 := by simpa using hj
      have := congrArg (·[j]?) es
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show j < w.sums.val.length by simpa), List.getElem?_ofFn, dif_pos hj,
        Option.map_some, Option.some.injEq] at this
      rw [List.getElem_ofFn, getElem!_pos _ _ (by simpa)]
      show _ = ((s.sums ⟨j, hj⟩ : ℤ) : F)
      rw [← this, Int.cast_natCast]
  step with l1 as ⟨s2, hs⟩
  have full {N} (a : Std.Array Fe N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice Fe)) a () ⦃ s =>
      s = a.to_slice ⦄ := (spec_ok _).2 rfl
  step with full as ⟨s5, h5⟩
  step with full as ⟨s6, h6⟩
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  step as ⟨i, hi⟩
  step with hf.upto.slice i (by omega) as ⟨g, hg⟩
  rw [show i.val = 18 by omega] at hg
  step with claim_spec hd hp (s.map Int.cast) (ρ ·) (alloc.vec.Vec.deref b.val) (alloc.vec.Vec.deref y) s5 s6 (by rw [deref_val]; exact hb)
    (by rw [deref_val]; exact hy) (by rw [h5, to_slice_val]; exact hk) (by rw [h6, to_slice_val]; exact hs) hg as ⟨c, hc⟩
  refine spec_mono (Bound.Pv.fold_spec hx hc h fold hf hl) fun y hy => ?_
  unfold foldingOf
  dsimp only
  generalize claimOf r P _ _ _ _ = g at hy ⊢
  obtain ⟨t, a, e, ht⟩ := fixed_fold 9 0 g.X g.Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) (dig h)
  simp only [Nat.zero_add] at e
  have e' := (fixed_map ..).trans ((congrArg (PMF.map Prod.fst) e).trans (PMF.pure_map ..))
  rw [hh] at e'
  erw [sure_pure e']
  rw [listed, ht]
  exact hy

theorem point_spec (s : Shared F) (ρ sent v) (masks kappa : Slice Fe) (m sums) (hb' : ∀ x ∈ masked.val, |x.val| < 2 ^ 126) (hv : Holds sent.val v)
    (hk' : Holds masks.val m) (lm : m.length = 327)
    (he : listOf s.entry ρ = (listOf Entry.centre (centre ·)).mapIdx fun i c => (((ints masked.val)[i]! + c : ℤ) : F) - m[i]!)
    (hk : Holds kappa.val (List.ofFn s.kappa)) (hs : Holds sums.val (List.ofFn s.sums)) :
    relation.late.point d st masked sent masks fold kappa sums ⦃ y => Is y (pointOf r P nm s ρ (ints masked.val) v μ) ⦄ := by
  unfold relation.late.point
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with as_bytes_spec hw masked (by omega) as ⟨u, hu, lu⟩
  step with first_spec hx hp (alloc.vec.Vec.deref u) _ (by rw [deref_val]; exact hu) (by simp; scalar_tac) as ⟨h, b, hh, hb⟩
  have en : relation.late.ENTRIES ⦃ n => n.val = 327 ⦄ := by
    unfold relation.late.ENTRIES
    have : params.LATER.val = 53 := by simp [params.LATER]
    have := @usize_big
    step with leaf_spec as ⟨n, hn⟩
    step as ⟨k, hk⟩
    omega
  step with en as ⟨i, _⟩
  step with en as ⟨n, hn⟩
  have lc : (listOf Entry.centre (centre ·)).length = 327 := by simp [listOf, order]
  have bc : ∀ j : ℕ, (0 : ℤ) ≤ (listOf Entry.centre (centre ·))[j]! ∧ (listOf Entry.centre (centre ·))[j]! ≤ (2 : ℤ) ^ 31 := fun j => by
    have a : ∀ j : ℕ, (0 : ℤ) ≤ (order Entry.centre)[j]! ∧ (order Entry.centre)[j]! ≤ (2 : ℤ) ^ 31 := fun j => by
      by_cases c : j < 311
      · obtain ⟨ε, rfl⟩ := index_onto j c
        rw [order_at]
        rcases ε with ε | ε <;> cases ε <;> simp [Entry.centre, Relation.Leaf.centre, Relation.Later.centre]
      · rw [getElem!_neg _ _ (by simpa [order] using c)]; decide
    have b : ∀ l < 16, 0 ≤ centre l ∧ centre l ≤ 2 ^ 31 := by decide +kernel
    rw [listOf_at]
    split_ifs
    exacts [a _, b _ (by omega), a _]
  have lp : relation.late.point_loop ⟨0#usize, n⟩ masked masks ⟨alloc.vec.Vec.with_capacity Fe i⟩ ⦃ x =>
      Holds x.val.val ([] ++ (List.range 327).map ((listOf s.entry ρ)[·]!)) ⦄ := by
    unfold relation.late.point_loop
    refine index_loop _ (fun k (x : zeroize.Zeroizing V) => Holds x.val.val ([] ++ (List.range k).map ((listOf s.entry ρ)[·]!)))
      _ _ _ _ (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro j it it' x hj e g
      rw [hn] at hj
      have lm' : j.val < masked.val.length := by scalar_tac
      simp only [relation.late.point_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨a, ha⟩
      step with centre_spec j hj as ⟨c, hc⟩
      have := abs_lt.1 (hb' a (ha ▸ List.getElem_mem _))
      have := hc ▸ bc j.val
      step as ⟨t, ht⟩
      step with signed_is t _ rfl as ⟨f, hf'⟩
      step with hk'.upto.slice j (by omega) as ⟨f1, hf1⟩
      step with sub_is hf' hf1 as ⟨f2, hf2⟩
      step with push_is g (by simp; omega) (hf2.congr (y := (listOf s.entry ρ)[j.val]!) (by
        rw [he, getElem!_pos (List.mapIdx ..) _ (by simpa [lc] using hj), List.getElem_mapIdx, ht, hc, ha, ints,
          getElem!_pos (List.map ..) _ (by simpa), List.getElem_map, getElem!_pos (listOf ..) _ (by omega)])) as ⟨x1, hx1⟩
      exact ⟨_, rfl, grow _ ((listOf s.entry ρ)[·]!) _ ▸ hx1⟩
    · intro it it' x e g
      simp only [relation.late.point_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ g⟩
  step with lp as ⟨x, hx'⟩
  rw [List.nil_append, show (List.range 327).map ((listOf s.entry ρ)[·]!) = listOf s.entry ρ from
    List.ext_getElem (by simp [listOf, order]) fun i _ a => by rw [List.getElem_map, List.getElem_range, getElem!_pos (listOf s.entry ρ) i a]] at hx'
  step as ⟨s3, h3⟩
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  step as ⟨k, hk2⟩
  step with hf.upto.slice k (by omega) as ⟨g, hg⟩
  rw [show k.val = 18 by omega] at hg
  step with claim_spec hd hp s ρ (alloc.vec.Vec.deref b.val) (alloc.vec.Vec.deref x.val) kappa s3 (by rw [deref_val]; exact hb)
    (by rw [deref_val]; exact hx') hk (by rw [h3, to_slice_val]; exact hs) hg as ⟨c, hc⟩
  refine spec_mono (check_spec hx hc h sent fold hv hf hl) fun y hy => hy.congr ?_
  have lv := fixed_levels (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9 0
  simp only [Nat.zero_add] at lv
  have e : Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨⟨nm, P.sent.val, ints masked.val⟩, pairs v, v[18]!⟩) = pure
      ⟨fun i => digests (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) i, (folds 0 (.first ⟨nm, P.sent.val, ints masked.val⟩)).2,
        fun i => coinAt (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) i,
        folds 0 (.last (digests (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9) v[18]!)⟩ := by
    have : Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨⟨nm, P.sent.val, ints masked.val⟩, pairs v, v[18]!⟩) =
        Common.fixed (folds 0) (Folding.levels (S := shape 0) 9 0 (folds 0 (.first ⟨nm, P.sent.val, ints masked.val⟩)).1 (pairs v) >>= _) := rfl
    rw [this, fixed_bind, ← hh]
    exact (congrArg (PMF.bind · _) lv).trans (PMF.pure_bind ..)
  unfold pointOf
  dsimp only
  rw [sure_pure e]
end

theorem related (hx : Laws) : Relates := fun hw _ _ _ _ _ hd hp => ⟨fun _ _ radii _ hs h hρ => entries_spec hw hd hp hs h radii hρ,
  fun masked fold _ hm hf hl => ⟨prove_spec hx hw hd hp masked fold hm hf hl, point_spec hx hw hd hp masked fold hm hf hl⟩⟩

end Late
end Refine.Pingo
