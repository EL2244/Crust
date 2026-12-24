import Refine.Frazil.Proof.Keygen.Rounds
import Refine.Frazil.Proof.Keygen.Bytes
/-! # The later rounds of key generation, and the levels -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.profile (Profile)
open frazil.keygen (Layout Work)
open seed_engine (Abort)
open seed_engine.program (Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.SeedEngine.Large (P Fp RedP IsP resP)
open Refine.SeedEngine (q Fq Fit)
open Refine.Frazil.Proof
open Fips204 (ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix used)

variable {σ : Source} {p : Profile} {l : Layout} {r : Run} {h : Held} {w : Work}

theorem chosen_lt {u : List ℕ} {i j : ℕ} (e : chosen u = some (i, j)) : i < 6 ∧ j < 6 := by
  unfold chosen at e
  split at e
  · rename_i a b _ h
    have (x : ℕ) (hx : x ∈ (List.range 6).filter (u[·]! = 1)) : x < 6 := List.mem_range.1 (List.mem_filter.1 hx).1
    split at e
    · cases e; exact ⟨this _ (by rw [h]; simp), this _ (by rw [h]; simp)⟩
    · cases e
  · cases e
theorem pick_spec (H : Holds σ p 4 w h) (h1 : Has r (l.gamma.2, 128)) (h2 : Has r (l.spread.2, 1)) (h3 : Shows r (l.picked.2, 6))
    (h4 : Takes r .Large (l.masked.1, 2)) : keygen.pick l w r ⦃ y w' r' => Did σ p 5 r (values σ p l r h 5) y w' r' ⦄ := by
  unfold keygen.pick
  change (Run.wide r l.gamma.2 >>= _) ⦃ _ ⦄
  step with has_spec r _ h1 (by decide) as ⟨s, s1, s2, s3⟩
  step as ⟨a, ha⟩
  change (Run.wide r l.spread.2 >>= _) ⦃ _ ⦄
  step with has_spec r _ h2 (by decide) as ⟨t, t1, t2, t3⟩
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  change (Run.public_wide r l.picked.2 >>= _) ⦃ _ ⦄
  step with shows_spec r _ h3 (by decide) as ⟨u, u1, u2, u3⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  have hs : Hold [a, b] [(points r l.gamma.2)[0]!, (points r l.spread.2)[0]!] :=
    (hold_nil.snoc (ha ▸ s3 ▸ red_get s2 (by omega))).snoc (hb ▸ t3 ▸ red_get t2 (by omega))
  step with masks_spec u w.bits.val (alloc.slice.Slice.into_vec (Array.make 2#usize [a, b]).to_slice).slice h.bits _ _ u1 H.bits.1 H.bits.2
    (show Hold (Array.make 2#usize [a, b]).to_slice.val _ by rw [to_slice_val]; exact hs) as ⟨n, v, z, m, hm, lm, hn⟩
  change (Run.give_large r l.masked.1 _ >>= _) ⦃ _ ⦄
  have eu : (shown r l.picked.2).map ZMod.val = nats u.val := by rw [← u3]; exact (hold_self u2).symm
  simp only [values, eu]
  have lt' : ∀ i j, chosen (nats u.val) = some (i, j) → i < 6 ∧ j < 6 := fun _ _ => chosen_lt
  generalize chosen (nats u.val) = o at hn lt' ⊢
  rcases o with _ | ⟨i, j⟩
  · step with give_large_spec r l.masked.1 ⟨z⟩ h4 hm lm as ⟨r1, hr1⟩
    rw [if_neg fun c => hn (by rw [c]; rfl)]
    exact (spec_ok _).2 rfl
  · step with give_large_spec r l.masked.1 ⟨z⟩ h4 hn.2.2 rfl as ⟨r1, hr1⟩
    rw [if_pos (UScalar.eq_of_val_eq hn.1)]
    have lt := lt' i j rfl
    have lb : h.bits.length = 134 := H.bits.2
    refine (spec_ok _).2 ⟨rfl, hr1, hr1 ▸ (After.refl r).give h4 _, H.keys, H.covers, H.masks, ⟨hn.2.1, ?_⟩, H.level⟩
    simp [maskBits_length lb.ge lt.1, maskBits_length lb.ge lt.2, lb]

theorem cap_get {caps : Std.Array U64 2#usize} (hc : nats caps.val = [cap 0, cap 1]) (i : Usize) (hi : i.val < 2) :
    Array.index_usize caps i ⦃ x => x.val = cap i.val ∧ IsP x (cap i.val) ⦄ := by
  step as ⟨x, hx⟩
  have := congrArg (·[i.val]?) hc
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i.val < caps.val.length by simpa using hi), ← hx, Option.map_some] at this
  have e : x.val = cap i.val := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e <;> rw [e] at this ⊢ <;> exact Option.some.inj this
  exact ⟨e, by rw [e, P_eq]; unfold cap; split <;> decide, by rw [resP, e]⟩
theorem comparisons_spec (b d : Slice U64) (caps) (bits D : List Fp) (hb : Hold b.val bits) (lb : bits.length = 232) (hd : Hold d.val D)
    (ld : D.length = 2) (hc : nats caps.val = [cap 0, cap 1]) : keygen.comparisons b d caps ⦃ t =>
      let T := (List.range 2).foldl (init := (⟨49, []⟩ : Level)) fun T i =>
        (T.add (bits.drop (134 + 49 * i)) (D[i]!.val + 1)).add (bits.drop (134 + 49 * i)) (D[i]! - cap i).val
      IsLevel t T ∧ T.width = 49 ∧ T.rows.length = 4 ⦄ := by
  unfold keygen.comparisons
  step as ⟨t0, h0⟩
  unfold keygen.comparisons_loop
  have l1 := hb.length
  have l2 := hd.length
  refine index_loop _ (fun k t => let T := (List.range k).foldl (init := (⟨49, []⟩ : Level)) fun T i =>
      (T.add (bits.drop (134 + 49 * i)) (D[i]!.val + 1)).add (bits.drop (134 + 49 * i)) (D[i]! - cap i).val
    IsLevel t T ∧ T.width = 49 ∧ T.rows.length = 2 * k) _ _ _ _ (by decide) ⟨h0, rfl, rfl⟩ ?_ ?_
  · rintro i it it' t hi en ⟨g1, g2, g3⟩
    have hi' : i.val < 2 := hi
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range i.val) = T at g1 g2 g3 ⊢
    unfold keygen.comparisons_loop.body
    simp only [en, bind_tc_ok]
    have part (x : Slice U64) (j : Usize) (hx : x.val = b.val.drop j.val) (hj : j.val = 134 + 49 * i.val) :
        RedP (x.val.take 49) ∧ 49 ≤ x.val.length ∧ residues x.val = bits.drop (134 + 49 * i.val) :=
      ⟨fun y hy => hb.red y (List.mem_of_mem_drop (hx ▸ List.mem_of_mem_take hy)), by rw [hx]; simp; omega,
        by rw [hx, ← hb.eq, hj]; simp [residues]⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x, x1, x2⟩
    have px := part x i3 x1 (by omega)
    step as ⟨y, ey⟩
    have hy : IsP y D[i.val]! := ey ▸ hd.isP (by omega)
    have := hy.1
    have := P_eq
    step as ⟨y1, ey1⟩
    step with add_level t T g1 (by omega) (by omega) x y1 (g2 ▸ px.1) (g2 ▸ px.2.1) as ⟨t1, ht1⟩
    rw [px.2.2, ey1, val_of hy] at ht1
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨x', x1', x2'⟩
    have px' := part x' i8 x1' (by omega)
    step as ⟨y', ey'⟩
    step with cap_get hc i hi' as ⟨c, c1, c2⟩
    step with Refine.SeedEngine.Large.subP y' c (ey' ▸ hd.isP (by omega)) c2 as ⟨z, hz⟩
    step with add_level t1 _ ht1 (by show T.width ≤ _; omega) (by simp [Level.add]; omega) x' z (show RedP (x'.val.take T.width) from g2 ▸ px'.1)
      (show T.width ≤ _ from g2 ▸ px'.2.1) as ⟨t2, ht2⟩
    rw [px'.2.2, val_of hz] at ht2
    exact ⟨_, rfl, ht2, g2, by simp [Level.add]; omega⟩
  · intro it it' t en g
    unfold keygen.comparisons_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem verdict_spec (S : Sized p l) (caps) (hc : nats caps.val = [cap 0, cap 1]) (h1 : Has r (l.tests.val[5]!.2, 4)) (h2 : Shows r (l.masked.2, 2))
    (h3 : ∀ x ∈ l.verdict.1.val.zip [1, 1], Takes r .Large x) : keygen.verdict l caps r ⦃ r' => After r r' ∧
      r' = ((List.range 2).map fun i => large l.verdict.1.val[i]! [verdictBit (points r l.tests.val[5]!.2)[2 * i]!
        (points r l.tests.val[5]!.2)[2 * i + 1]! (shown r l.masked.2)[i]!.val (cap i)]).foldl give r ⦄ := by
  unfold keygen.verdict keygen.verdict_loop
  have la : l.verdict.1.val.length = 2 := l.verdict.1.property
  have l6 := S.2.2.2.2
  refine index_loop _ (fun k r' => After r r' ∧ r' = ((List.range k).map fun i => large l.verdict.1.val[i]!
    [verdictBit (points r l.tests.val[5]!.2)[2 * i]! (points r l.tests.val[5]!.2)[2 * i + 1]! (shown r l.masked.2)[i]!.val (cap i)]).foldl give r)
    _ _ _ _ (by decide) ⟨.refl r, rfl⟩ ?_ ?_
  · rintro i it it' r1 hi en ⟨A, g⟩
    have hi' : i.val < 2 := hi
    have mem : Takes r .Large (l.verdict.1.val[i.val], 1) := h3 _ (List.mem_iff_getElem.2 ⟨i.val, by simpa using hi', by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e <;> simp [e]⟩)
    unfold keygen.verdict_loop.body
    simp only [en, bind_tc_ok]
    change (Run.public_wide r1 l.masked.2 >>= _) ⦃ _ ⦄
    step with shows_spec r1 _ (A.shows h2).1 (by decide) as ⟨s, s1, s2, s3⟩
    rw [(A.shows h2).2] at s3
    step as ⟨d, ed⟩
    have hd : IsP d (shown r l.masked.2)[i.val]! := ed ▸ s3 ▸ red_get s2 (by omega)
    step as ⟨a, u, eu⟩
    have eu' : u = l.tests.val[5]!.2 := by rw [getElem!_pos l.tests.val 5 (by omega)]; exact congrArg Prod.snd eu
    subst eu'
    step with has_spec r1 _ (A.has h1).1 (by decide) as ⟨t, t1, t2, t3⟩
    rw [(A.has h1).2] at t3
    step as ⟨i1, e1⟩
    step as ⟨x, ex⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨y, ey⟩
    step with Refine.SeedEngine.Large.subP x y (ex ▸ red_get t2 (by omega)) (ey ▸ red_get t2 (by omega)) as ⟨z, hz⟩
    rw [t3, e1, e4, e3] at hz
    step with cap_get hc i hi' as ⟨c, c1, c2⟩
    simp only [lift, bind_tc_ok]
    have hb : IsP (UScalar.cast_fromBool .U64 (d < c)) (if (shown r l.masked.2)[i.val]!.val < cap i.val then 1 else 0) := by
      rw [← val_of hd, ← c1]
      by_cases e : d < c
      · rw [if_pos (show d.val < c.val from e), decide_eq_true e]; exact isP_one
      · rw [if_neg (show ¬ d.val < c.val from e), decide_eq_false e]; exact isP_zero
    step with Refine.SeedEngine.Large.addP z _ hz hb as ⟨b, eb⟩
    change (Array.index_usize l.verdict.1 i >>= _) ⦃ _ ⦄
    step as ⟨w1, ew⟩
    step with give_large_spec r1 w1 (alloc.slice.Slice.into_vec (Array.make 1#usize [b]).to_slice) (n := 1) (l := [_]) (A.takes (ew ▸ mem))
      (by rw [vec_of]; exact hold_nil.snoc eb) rfl as ⟨r2, hr2⟩
    refine ⟨_, rfl, hr2 ▸ A.give (ew ▸ mem) _, ?_⟩
    rw [List.range_succ, List.map_append, List.foldl_append, ← g, hr2, ew, List.map_singleton, getElem!_pos l.verdict.1.val i.val (by omega)]
    rfl
  · intro it it' r1 en g
    unfold keygen.verdict_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem give_spec (r1 : Run) (A : After r r1) (a : Factors) (t T) (ht : IsLevel t T) (h1 : T.width ≤ 64) (h2 : T.rows.length ≤ 64) (h3 : 2 ≤ T.width)
    (h4 : ∀ x ∈ a.val.map (·, T.rows.length * products T.width), Takes r .Large x) : keygen.give r1 a t ⦃ r' =>
      r' = [large a.val[0] (T.forms.map (·.1)), large a.val[1] (T.forms.map (·.2.1)), large a.val[2] (T.forms.map (·.2.2))].foldl give r1 ⦄ := by
  unfold keygen.give
  have la : a.val.length = 3 := a.property
  have mem (i : ℕ) (hi : i < 3) : Takes r .Large (a.val[i], T.rows.length * products T.width) := h4 _ (List.mem_map_of_mem (List.getElem_mem _))
  have lf := forms_length ht.width.2
  step with forms_level t T ht h1 h2 h3 as ⟨f, hf⟩
  step as ⟨a0, e0⟩
  step with give_large_spec r1 a0 f.left (A.takes (e0 ▸ mem 0 (by decide))) hf.1 (by simpa using lf) as ⟨r2, hr2⟩
  have A2 : After r r2 := hr2 ▸ A.give (e0 ▸ mem 0 (by decide)) _
  step as ⟨a1, e1⟩
  step with give_large_spec r2 a1 f.right (A2.takes (e1 ▸ mem 1 (by decide))) hf.2.1 (by simpa using lf) as ⟨r3, hr3⟩
  have A3 : After r r3 := hr3 ▸ A2.give (e1 ▸ mem 1 (by decide)) _
  step as ⟨a2, e2⟩
  refine spec_mono (give_large_spec r3 a2 f.linear (A3.takes (e2 ▸ mem 2 (by decide))) hf.2.2 (by simpa using lf)) fun r4 hr4 => ?_
  rw [hr4, hr3, hr2, e0, e1, e2]
  rfl

theorem level_spec (S : Sized p l) (r1 : Run) (A : After r r1) (t T) (ht : IsLevel t T) (d : ℕ) (hd : r.done.val = d)
    (sh : (T.width, T.rows.length) = if 2 ≤ d ∧ d ≤ 4 ∨ 7 ≤ d ∧ d ≤ 11 then shape (d - 1) else shape d)
    (h1 : ∀ w ∈ keptAt l d, Has r (w, formCount (d - 1))) (h2 : ∀ a ∈ factorsAt l d, ∀ x ∈ a.val.map (·, formCount d), Takes r .Large x) :
    keygen.level l t r1 ⦃ t' r' => let T' := (keptAt l d).elim T fun w => T.take (points r w)
      IsLevel t' T' ∧ (T'.width, T'.rows.length) = shape d ∧ r' = ((factorsAt l d).elim [] fun a => [large a.val[0] (T'.forms.map (·.1)),
        large a.val[1] (T'.forms.map (·.2.1)), large a.val[2] (T'.forms.map (·.2.2))]).foldl give r1 ⦄ := by
  unfold keygen.level
  simp only [Run.impl.done, bind_tc_ok, A.plan.2.1]
  obtain ⟨-, -, -, l3, l6⟩ := S
  have take (w : Wire) (hw : keptAt l d = some w) (c : 2 ≤ d ∧ d ≤ 4 ∨ 7 ≤ d ∧ d ≤ 11) :
      (do let s ← Run.wide r1 w; let t2 ← keygen.tree.Tree.take t s; ok (l, t2)) ⦃ y => y.1 = l ∧
        let T' := (keptAt l d).elim T fun w => T.take (points r w)
        IsLevel y.2 T' ∧ (T'.width, T'.rows.length) = shape d ⦄ := by
    rw [if_pos c] at sh
    have k := A.has (h1 w hw)
    have facts : 2 ≤ T.width ∧ T.width ≤ 64 ∧ T.rows.length ≤ 64 ∧ 0 < formCount (d - 1) ∧ T.rows.length * products T.width = formCount (d - 1) ∧
        ((T.width + 1) / 2, T.rows.length) = shape d := by
      rw [show T.width = _ from congrArg Prod.fst sh, show T.rows.length = _ from congrArg Prod.snd sh]
      have : d ≤ 11 := by omega
      interval_cases d <;> first | omega | decide
    step with has_spec r1 w k.1 facts.2.2.2.1 as ⟨s, s1, s2, s3⟩
    step with take_level t T ht facts.2.1 facts.2.2.1 facts.1 s s2 (by omega) as ⟨t', ht'⟩
    rw [hw, s3, k.2] at *
    exact ⟨ht', by simpa [Level.take] using facts.2.2.2.2.2⟩
  have keep (c : ¬ (2 ≤ d ∧ d ≤ 4 ∨ 7 ≤ d ∧ d ≤ 11)) : (ok (l, t) : Result _) ⦃ y => y.1 = l ∧
      let T' := (keptAt l d).elim T fun w => T.take (points r w)
      IsLevel y.2 T' ∧ (T'.width, T'.rows.length) = shape d ⦄ := by
    rw [if_neg c] at sh
    rw [keptAt, if_neg (by omega), if_neg (by omega)]
    exact (spec_ok _).2 ⟨rfl, ht, sh⟩
  have late (c : 7 ≤ d ∧ d ≤ 11) : (do
      let i ← r.done - 7#usize
      let (_, w) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Factors × Wire)) l.tests i
      let s ← Run.wide r1 w; let t2 ← keygen.tree.Tree.take t s; ok (l, t2)) ⦃ y => y.1 = l ∧
        let T' := (keptAt l d).elim T fun w => T.take (points r w)
        IsLevel y.2 T' ∧ (T'.width, T'.rows.length) = shape d ⦄ := by
    step as ⟨i, hi⟩
    step as ⟨a, w, e⟩
    refine take w ?_ (Or.inr c)
    rw [keptAt, if_neg (by omega), if_pos c, ← hd, ← hi, getElem!_pos l.tests.val i.val (by omega), ← e]
  refine spec_bind (Pₘ := fun y => y.1 = l ∧ let T' := (keptAt l d).elim T fun w => T.take (points r w)
    IsLevel y.2 T' ∧ (T'.width, T'.rows.length) = shape d) ?_ ?_
  · split_ifs
    · step as ⟨i, hi⟩
      step as ⟨a, w, e⟩
      refine take w ?_ (by scalar_tac)
      rw [keptAt, if_pos (by scalar_tac), ← hd, ← hi, getElem!_pos l.picks.val i.val (by scalar_tac), ← e]
    · exact late (by scalar_tac)
    · exact keep (by scalar_tac)
    · exact keep (by scalar_tac)
    · exact late (by scalar_tac)
    · exact keep (by scalar_tac)
    · exact keep (by scalar_tac)
  · rintro ⟨l1, t1⟩ ⟨rfl, g1, g2⟩
    dsimp only at g1 g2 ⊢
    generalize ((keptAt l1 d).elim T fun w => T.take (points r w)) = T' at g1 g2 ⊢
    have give (a : Factors) (ha : factorsAt l1 d = some a) (c : 1 ≤ d ∧ d ≤ 11) : (do let r2 ← keygen.give r1 a t1; ok (t1, r2)) ⦃ t' r' =>
        IsLevel t' T' ∧ (T'.width, T'.rows.length) = shape d ∧ r' = ((factorsAt l1 d).elim [] fun a => [large a.val[0] (T'.forms.map (·.1)),
          large a.val[1] (T'.forms.map (·.2.1)), large a.val[2] (T'.forms.map (·.2.2))]).foldl give r1 ⦄ := by
      have facts : 2 ≤ T'.width ∧ T'.width ≤ 64 ∧ T'.rows.length ≤ 64 ∧ T'.rows.length * products T'.width = formCount d := by
        rw [show T'.width = _ from congrArg Prod.fst g2, show T'.rows.length = _ from congrArg Prod.snd g2]
        have := c.1
        have := c.2
        interval_cases d <;> decide
      step with give_spec r1 A a t1 T' g1 facts.2.1 facts.2.2.1 facts.1 (facts.2.2.2 ▸ h2 a ha) as ⟨r2, hr2⟩
      rw [ha]
      exact ⟨g1, g2, hr2⟩
    have none (c : factorsAt l1 d = none) : (ok (t1, r1) : Result _) ⦃ t' r' =>
        IsLevel t' T' ∧ (T'.width, T'.rows.length) = shape d ∧ r' = ((factorsAt l1 d).elim [] fun a => [large a.val[0] (T'.forms.map (·.1)),
          large a.val[1] (T'.forms.map (·.2.1)), large a.val[2] (T'.forms.map (·.2.2))]).foldl Keygen.give r1 ⦄ := by
      rw [c]; exact (spec_ok _).2 ⟨g1, g2, rfl⟩
    have rest (c : ¬ (1 ≤ d ∧ d ≤ 3)) : (match r.done.val with
        | 4 => let (a, _) := l1.picked; do let r2 ← keygen.give r1 a t1; ok (t1, r2)
        | _ => if 6#usize ≤ r.done then if r.done ≤ 11#usize then do
              let i ← r.done - 6#usize
              let (a, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Factors × Wire)) l1.tests i
              let r2 ← keygen.give r1 a t1
              ok (t1, r2)
            else ok (t1, r1) else ok (t1, r1)) ⦃ t' r' =>
        IsLevel t' T' ∧ (T'.width, T'.rows.length) = shape d ∧ r' = ((factorsAt l1 d).elim [] fun a => [large a.val[0] (T'.forms.map (·.1)),
          large a.val[1] (T'.forms.map (·.2.1)), large a.val[2] (T'.forms.map (·.2.2))]).foldl Keygen.give r1 ⦄ := by
      split
      · exact give l1.picked.1 (by rw [factorsAt, if_neg c, if_pos (by omega)]) (by omega)
      · rename_i c4
        have c4 : d ≠ 4 := fun e => c4 (hd.trans e)
        split_ifs
        · step as ⟨i, hi⟩
          step as ⟨a, w, e⟩
          refine give a ?_ (by scalar_tac)
          rw [factorsAt, if_neg c, if_neg c4, if_pos (by scalar_tac), ← hd, ← hi, getElem!_pos l1.tests.val i.val (by scalar_tac), ← e]
        · exact none (by rw [factorsAt, if_neg c, if_neg c4, if_neg (by scalar_tac)])
        · exact none (by rw [factorsAt, if_neg c, if_neg c4, if_neg (by scalar_tac)])
    simp only [uncurry_apply_pair]
    by_cases c1 : 1#usize ≤ r.done
    · rw [if_pos c1]
      by_cases c3 : r.done ≤ 3#usize
      · rw [if_pos c3]
        step as ⟨i, hi⟩
        step as ⟨a, w, e⟩
        refine give a ?_ (by scalar_tac)
        rw [factorsAt, if_pos (by scalar_tac), ← hd, ← hi, getElem!_pos l1.picks.val i.val (by scalar_tac), ← e]
      · rw [if_neg c3]; exact rest (by scalar_tac)
    · rw [if_neg c1]; exact rest (by scalar_tac)

theorem flat_get (v : List Refine.Mldsa.Poly) {c j : ℕ} (hc : c < v.length) (hj : j < 256) :
    (v.flatMap (·.val))[256 * c + j]! = (v[c]!).val[j]! := by
  have := flatten_get (w := 256) (rows := v.map (·.val)) (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.property) c
    (by simpa using hc) j hj
  rw [List.flatMap_def, Nat.mul_comm, this, getElem!_pos (v.map _) c (by simpa using hc), getElem!_pos v c hc, List.getElem_map]
theorem public_key_spec (hp : Loose p) (S : Sized p l) (H : Holds σ p 13 w h) (h1 : HasRho r.store.publics.val l)
    (h2 : ∀ x ∈ sized p 1536 (l.t.val.map (·.1)), Takes r .Residue x) :
    keygen.public_key l w r ⦃ y r' => Did σ p 14 r (values σ p l r h 14) y w r' ⦄ := by
  unfold keygen.public_key
  have big := usize_big
  step with public_bits_spec r l h1 as ⟨s, hs⟩
  step with seed_of_spec s (hs ▸ h1) as ⟨ρ, hρ⟩
  rw [hs] at hρ
  step with Refine.Mldsa.try_expand_a_exact .MlDsa65 ρ as ⟨m, whole, m1, m2, m3⟩
  have eρ : bytes ρ.val = rhoIn r.store.publics.val l := hρ
  rw [eρ] at m1 m3
  simp only [values]
  rcases eA : expandA ml65 real used (rhoIn r.store.publics.val l) with _ | A
  · have : whole = false := m3.trans (congrArg Option.isSome eA)
    rw [if_neg (by simp [this])]
    exact (spec_ok _).2 rfl
  have : whole = true := m3.trans (congrArg Option.isSome eA)
  rw [if_pos this]
  have mA : IsMatrix m A := Refine.Mldsa.expandA_total eA ▸ m1
  set key : ℕ → Fq := fun i => h.opened i - σ.overQ 0 (σ.moving i) with hkey
  have hl := (show σ.Moved p h.opened w.masks from H.masks).long
  have ll : w.masks.long.val.length = 1 + movedLanes p := by simpa using congrArg List.length hl
  step as ⟨k, ek⟩
  have hk : nats k.val = Frazil.residues 2816 key := by
    have := congrArg (·[0]?) hl
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < w.masks.long.val.length by omega), ← ek,
      List.getElem?_range (show 0 < 1 + movedLanes p by omega), Option.map_some] at this
    exact Option.some.inj this
  have lk : k.val.length = 2816 := by simpa [nats, Frazil.residues] using congrArg List.length hk
  have gk (i : ℕ) (hi : i < 2816) : k.val[i]!.val = (key i).val := by
    have := congrArg (·[i]?) hk
    simp only [nats, Frazil.residues, List.getElem?_map, List.getElem?_eq_getElem (show i < k.val.length by omega),
      List.getElem?_range hi, Option.map_some] at this
    rw [getElem!_pos k.val i (by omega)]
    exact Option.some.inj this
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with Keys.flattened_mut (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice (by simp; omega) as ⟨z, back, lz, hback⟩
  step with places_spec 0#usize (by decide) as ⟨n, hn⟩
  have en : n.val = 1280 := hn
  step as ⟨x, x1, x2⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ z x (by simp [Slice.length, lz, x1]; omega) as ⟨y, hy⟩
  obtain ⟨l5, fl⟩ := hback y (by simp [hy, x1]; omega)
  have l5 : (back y).val.length = 5 := by simpa using l5
  have e1 : ((Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).from_slice (back y)).to_slice.val = (back y).val := by
    simp [Array.from_slice, l5]
  have g1 (c j : ℕ) (hc : c < 5) (hj : j < 256) : ((back y).val[c]!).val[j]!.val = (key (256 * c + j)).val := by
    rw [← flat_get _ (by omega) hj, fl, hy, x1, ← gk _ (by omega), getElem!_pos _ _ (by simp; omega), getElem!_pos k.val _ (by omega)]
    simp
  step with Refine.Mldsa.times_spec m A _ (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice mA
    (by rw [e1]; exact ⟨l5.ge, fun c hc j hj => (g1 c j hc hj).trans_lt (ZMod.val_lt _)⟩) (by simp) as ⟨t, t1, t2, t3⟩
  have l6 : t.val.length = 6 := by simpa using t3.1
  have ev : vq (back y).val 5 = polys 5 key := Vector.ext fun c hc => Vector.ext fun j hj => by
    simp only [vq, polys, Refine.Mldsa.rq, Vector.getElem_ofFn, g1 c j hc hj, ZMod.natCast_zmod_val]
  rw [e1, ev] at t2
  set T : Std.Array Refine.Mldsa.Poly 6#usize := (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice t with hT
  have eT : T.val = t.val := by simp [hT, Array.from_slice, l6]
  have g2 (i : ℕ) (hi : i < 1536) : ((T.val.flatMap fun x : Refine.Mldsa.Poly => x.val)[i]! : U32).val =
      ((((matrixVectorNTT A ((polys 5 key).map ntt)).map intt)[i / 256]!)[i % 256]!).val := by
    have a1 : i / 256 < 6 := by omega
    have a2 : i % 256 < 256 := by omega
    rw [← t2, getElem!_pos (vq t.val 6) _ a1, getElem!_pos ((vq t.val 6)[i / 256]) _ a2]
    conv_lhs => rw [← Nat.div_add_mod i 256, eT, flat_get _ (by omega) a2]
    simp only [vq, Refine.Mldsa.rq, Vector.getElem_ofFn]
    exact (ZMod.val_cast_of_lt (t1.2 _ a1 _ a2)).symm
  set all := inPieces p 1536 l.t.val (image A key) with hall
  have : keygen.public_key_loop ⟨0#usize, l.t.len⟩ l.t r T k 0#usize ⦃ r' => r' = (all.map fun x => small x.1 x.2).foldl give r ∧ After r r' ⦄ := by
    unfold keygen.public_key_loop
    refine index_loop _ (fun j (x : Run × Usize) => x.2.val = cut p 1536 j ∧ x.1 = ((all.take j).map fun x => small x.1 x.2).foldl give r ∧ After r x.1)
      _ _ _ _ (by simp) ⟨by simp [cut], rfl, .refl r⟩ ?_ ?_
    · rintro i it it' ⟨r1, a⟩ hi en' ⟨g1, g3, g4⟩
      have hi' : i.val < l.t.val.length := by simpa using hi
      have sz := size_facts hp (n := 1536) (by decide) (S.2.2.1 ▸ hi')
      dsimp only at g1 g3 g4
      have k1 := h2 _ (mem_sized (·.1) 1536 hi')
      unfold keygen.public_key_loop.body
      simp only [en', bind_tc_ok, Run.impl.plan, lift]
      step as ⟨w1, u1, e1⟩
      rw [← e1] at k1
      step with count_spec r1 w1 (g4.takes k1) as ⟨c, hc⟩
      step as ⟨w2, u2, e2⟩
      cases e2.trans e1.symm
      step with Keys.flattened T.to_slice (by simp; omega) as ⟨f, hf⟩
      rw [to_slice_val] at hf
      have lf : f.val.length = 1536 := by rw [hf, Keys.flat_length (n := 256) fun x _ => x.property]; simp
      step as ⟨f1, f2, f3⟩
      step with places_spec 0#usize (by decide) as ⟨n', hn'⟩
      have en' : n'.val = 1280 := hn'
      step as ⟨b, hb⟩
      step as ⟨k2, k3, k4⟩
      step with added_spec f1 k2 c (fun j => (((matrixVectorNTT A ((polys 5 key).map ntt)).map intt)[(a.val + j) / 256]!)[(a.val + j) % 256]!)
        (fun j => key (1280 + (a.val + j))) (by rw [f2]; simp; omega) (by rw [k3]; simp; omega)
        (fun j hj => by rw [← g2 _ (by omega), f2, ← hf]; simp [List.getElem!_eq_getElem?_getD])
        (fun j hj => by rw [← gk _ (by omega), k3, hb, en']; simp [List.getElem!_eq_getElem?_getD, Nat.add_assoc]) as ⟨v, hv⟩
      have li : (image A key).length = 1536 := by simp only [image, List.length_map, List.length_range]
      rw [slice_eq (v := image A key) (a := a.val) (by omega) fun j hj => by
        rw [getElem!_pos (image A key) (a.val + j) (by omega)]
        simp only [image, List.getElem_map, List.getElem_range]
        rfl] at hv
      step with give_small_spec r1 w1 v (g4.takes k1) hv (by simp; omega) as ⟨r2, hr2⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, by dsimp only; omega, ?_, hr2 ▸ g4.give k1 _⟩
      rw [hall, take_pieces _ _ _ hi', List.map_append, List.foldl_append, ← hall, ← g3, hr2, ← e1, g1, hc]
      rfl
    · rintro it it' ⟨r1, a⟩ en' ⟨-, g3, g4⟩
      unfold keygen.public_key_loop.body
      simp only [en', bind_tc_ok]
      rw [List.take_of_length_le (by simp [hall, inPieces])] at g3
      exact (spec_ok _).2 ⟨_, rfl, g3, g4⟩
  step with this as ⟨r1, e2, A1⟩
  step with wipe_polys _ as ⟨_⟩
  step with wipe_polys T as ⟨_⟩
  exact ⟨rfl, e2, A1, H.keys, H.covers, H.masks, H.bits, H.level⟩

end Refine.Frazil.Keygen.Proof
