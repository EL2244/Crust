import Refine.Ogive.Proof.Making.Lens
/-! # The two verifiers -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
open Refine.Nunatak (GF gfOf gf fieldBytes fieldAt)
open Refine.Nunatak.Check
open _root_.Nunatak.Engine.Check (IsNode count offset given₁ given₂)
variable [X : ogive.Ext] {φ : Fns} (hX : Computes φ) {ρ : Row} {x : wires.Wires} {W : Wires} {s : ℕ}
  (h : IsWires ρ x W s) (hs : W.program.layers ≤ s) (pid : Array U8 64#usize) (P : U16)

theorem secondPair_lengths (pid P shape G v l z levels) : (secondPair φ pid P shape G v l z levels).1.length = 384 ∧
    (secondPair φ pid P shape G v l z levels).2.length = 96 := by
  simp [secondPair, List.range_succ]
theorem firstPair_length (pid P shape G u l chain) : (firstPair φ pid P shape G u l chain).length = 96 := by simp [firstPair]
include hX h hs
theorem first_spec {y : link.Link} {G : Link} (hG : IsLink y G) (chain : Slice U8) (hc : chain.length = 384)
    (hE : PointsEnd φ (bytes pid.val) P.val (bytes chain.val) 5) :
    prove.first x y pid P chain ⦃ r => ∃ a, r = .Ok a ∧
      bytes a.val = firstPair φ (bytes pid.val) P.val W.shape G (W.factors 0 0) (W.rests 0) (bytes chain.val) ⦄ := by
  obtain ⟨c0, c1, c2⟩ := h.capped
  unfold prove.first
  refine spec_bind (shape_spec h) fun sh esh => spec_bind (factors_spec h hs _ _ (by decide) (by decide)) fun u eu =>
    spec_bind (rests_spec h hs _ (by decide)) fun v ev => ?_
  replace eu : bytes u.deref.val = W.factors 0 0 := by rw [deref_val]; exact eu
  replace ev : bytes v.deref.val = W.rests 0 := by rw [deref_val]; exact ev
  replace esh : products sh = W.shape := esh
  set f := G.flow φ "pool/first" [le 2 P.val]
  set C := coinsOf φ (bytes pid.val) P.val (bytes chain.val) (drawn gfReading f 0 (offset W.shape.sum 4)) 0
  refine spec_bind (gf_proves.first_new sh u.deref v.deref C (given₁ W.shape.sum (drawn gfReading f 0)) (esh ▸ ⟨c1, c2⟩)
    (fun _ _ => trivial) fun _ _ => trivial) fun r hr => ?_
  obtain ⟨-, -, lu, lv, -⟩ := wires_lengths W h.count.2.1 0 0 0
  rw [← eu, bytes_length] at lu
  rw [← ev, bytes_length] at lv
  rw [esh] at hr
  cases r with
  | Err e => exact hr.2.elim (absurd lu) (absurd lv)
  | Ok p =>
  simp only [prove.passed, bind_tc_ok, branch_ok]
  refine spec_bind (with_first_spec hX P hG) fun s1 t1 => spec_bind (Pₘ := fun z => z.2 = true ∧
    SideAt z.1.side true W.shape u.deref.val v.deref.val C (given₁ W.shape.sum (drawn gfReading f 0)) 5) ?_ ?_
  · unfold prove.first_loop
    refine range_loop _ 5 (fun n (z : nunatak.proof.First nunatak.field.Gf256 U8 × mldsa.keccak.Stream × Bool) => z.2.2 = true ∧
      SideAt z.1.side true W.shape u.deref.val v.deref.val C (given₁ W.shape.sum (drawn gfReading f 0)) n ∧
      Gives z.2.1 f (place gfReading f 0 (used W.shape.sum n))) _ _ _ levels_eq (by simp) ⟨rfl, hr.2, t1⟩ ?_ ?_
    · rintro i it it' ⟨p, s1, _⟩ hi e ⟨rfl, a1, a2⟩
      unfold prove.first_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair, if_true]
      refine spec_bind (coin_spec hX pid P chain i (by omega) hi rfl (fun k => hE _ k hi.le) _ _ c2) fun c hc =>
        spec_bind (gf_proves.first_level p W.shape _ _ C i.val c s1 f 0 a1 hc.1 (plenty _ _ _) a2 rfl) ?_
      rintro ⟨r, p', s'⟩ hr
      cases r with
      | Err e => rcases hr.2.2 with hr | hr; omega; exact absurd hr.2.1 hc.2
      | Ok m =>
        simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, hr.2.2⟩
    · rintro it ⟨p, s1, _⟩ e ⟨rfl, a1, -⟩
      unfold prove.first_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, a1⟩
  rintro ⟨p, _⟩ ⟨rfl, a⟩
  simp only [uncurry_apply_pair, if_true]
  refine spec_bind (point_spec hX pid P chain _ (by rw [levels_eq]; exact hE 5 (by decide) le_rfl) (by rw [levels_eq]; omega)) fun last el => ?_
  rw [levels_eq] at el
  refine spec_bind (gf_proves.first_finish p W.shape _ _ C f 0 5 last a trivial el rfl) fun r hr => ?_
  cases r with
  | Err e => exact hr.elim (fun k => absurd rfl k.1) fun k => absurd (el ▸ (show IsNode gfOf (gf last) from k.2.2)) (coinOn_free (hE 5 (by decide) le_rfl))
  | Ok q =>
  obtain ⟨a, b⟩ := q
  simp only [prove.passed, bind_tc_ok, branch_ok]
  refine spec_bind (pair_bytes_spec a b last) fun w ew => (spec_ok _).2 ⟨w, rfl, ?_⟩
  rw [ew, show (gf a, gf b) = _ from hr.2.2.2.2, tab_eq, tab_eq, drawn_eq, eu, ev, el]; rfl
theorem second_spec {y : link.Link} {G : Link} (hG : IsLink y G) (levels : Slice U8) (hl : levels.length = levelsTo W.shape.sum 5)
    (hE : PointsEnd φ (bytes pid.val) P.val
      (secondPair φ (bytes pid.val) P.val W.shape G (W.factors 1 1) (W.rests 1) (W.sent 1) (bytes levels.val)).1 5) :
    prove.second x y pid P levels ⦃ r => ∃ a b, r = .Ok (a, b) ∧ (bytes a.val, bytes b.val) =
      secondPair φ (bytes pid.val) P.val W.shape G (W.factors 1 1) (W.rests 1) (W.sent 1) (bytes levels.val) ⦄ := by
  obtain ⟨c0, c1, c2⟩ := h.capped
  unfold prove.second
  refine spec_bind (shape_spec h) fun sh esh => spec_bind (factors_spec h hs _ _ (by decide) (by decide)) fun u eu =>
    spec_bind (rests_spec h hs _ (by decide)) fun v ev => ?_
  replace eu : bytes u.deref.val = W.factors 1 1 := by rw [deref_val]; exact eu
  replace ev : bytes v.deref.val = W.rests 1 := by rw [deref_val]; exact ev
  replace esh : products sh = W.shape := esh
  set f := G.flow φ "pool/second" [le 2 P.val]
  set m : ℕ → Bytes := fun n => part (bytes levels.val) (levelsTo W.shape.sum n) (levelLen W.shape.sum n) with hm
  set ch : ℕ → Bytes := fun k => proofDigest φ (bytes pid.val) P.val G 0 (W.sent 1) ++
    (List.range k).flatMap fun n => proofDigest φ (bytes pid.val) P.val G (n + 1) (m n) with hch
  have lch (k) : (ch k).length = 64 * (k + 1) := by simp [hch, List.length_flatMap]; omega
  have sch (k) : ch (k + 1) = ch k ++ proofDigest φ (bytes pid.val) P.val G (k + 1) (m k) := by simp [hch, List.range_succ]
  have tch (n k) (hk : n ≤ k) : (ch k).take (64 * (n + 1)) = ch n := by
    induction k, hk using Nat.le_induction with
    | base => exact List.take_of_length_le (lch n).le
    | succ k hk ih => rw [sch, List.take_append_of_le_length (by rw [lch]; omega), ih]
  have mono (a b) (k : a ≤ b) : levelsTo W.shape.sum a ≤ levelsTo W.shape.sum b := by
    induction b, k using Nat.le_induction with
    | base => rfl
    | succ b _ ih => rw [levelsTo_succ]; omega
  replace hE : PointsEnd φ (bytes pid.val) P.val (ch 5) 5 := hE
  set msgs : Fin 5 → ℕ → GF := fun n p => fieldAt (m n.val) (32 * p) with hmsgs
  set C := coinsOf φ (bytes pid.val) P.val (ch 5) 0 (drawn gfReading f 0 0)
  refine spec_bind (gf_proves.second_new sh u.deref v.deref C (given₂ W.shape.sum msgs) (esh ▸ ⟨c1, c2⟩)
    (fun _ _ => trivial) fun _ _ => trivial) fun r hr => ?_
  obtain ⟨-, -, lu, lv, -⟩ := wires_lengths W h.count.2.1 0 1 1
  rw [← eu, bytes_length] at lu
  rw [← ev, bytes_length] at lv
  rw [esh] at hr
  cases r with
  | Err e => exact hr.2.elim (absurd lu) (absurd lv)
  | Ok p =>
  simp only [prove.passed, bind_tc_ok, branch_ok, wiped_new]
  refine spec_bind (with_second_spec hX P hG) fun s1 t1 => spec_bind chain_spec fun _ _ => spec_bind (wires_count_spec h) fun j ej =>
    spec_bind (lens_spec h.program h.sound j (by have := h.count; omega)) fun all eall => spec_bind (wires_sent_spec h _ (by decide)) fun z ez =>
    spec_bind (digest_spec hX pid P hG _ _ (n := 0) rfl (by decide)) fun d ed => spec_bind (Pₘ := fun z => z.2.1 = true ∧
      SideAt z.1.side false W.shape u.deref.val v.deref.val C (given₂ W.shape.sum msgs) 5 ∧ bytes z.2.2.val = ch 5) ?_ ?_
  · rw [ej, ← c0] at eall
    have lall : all.val.length = 5 := by simpa using congrArg List.length eall
    unfold prove.second_loop
    refine range_loop _ 5 (fun n (z : nunatak.proof.Second nunatak.field.Gf256 U8 × mldsa.keccak.Stream × Bool × alloc.vec.Vec U8 × Usize) =>
      z.2.2.1 = true ∧ SideAt z.1.side false W.shape u.deref.val v.deref.val C (given₂ W.shape.sum msgs) n ∧
      Gives z.2.1 f (place gfReading f 0 (if n = 5 then 1 else 0)) ∧ bytes z.2.2.2.1.val = ch n ∧ z.2.2.2.2.val = levelsTo W.shape.sum n)
      _ _ _ levels_eq (by simp) ⟨rfl, hr.2, t1, ?_, rfl⟩ ?_ ?_
    · rw [ed, deref_val, show bytes z.val = W.sent 1 from ez]; simp [hch]
    · rintro i it it' ⟨p, s1, _, c, a⟩ hi e ⟨rfl, a1, a2, a3, a4⟩
      dsimp only at a1 a2 a3 a4
      have lc : c.val.length = 64 * (i.val + 1) := by rw [← bytes_length, a3, lch]
      have top := mono (i.val + 1) 5 hi
      rw [levelsTo_succ] at top
      have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) all i ⦃ n => n.val = levelLen W.shape.sum i.val ⦄ := by
        step as ⟨n, en⟩
        have := congrArg (·[i.val]!) eall
        simp only [upTo_get _ hi] at this
        rw [en, ← this]; simp [nats, show i.val < all.val.length by omega]
      unfold prove.second_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair, if_true, bind_assoc_eq]
      refine spec_bind idx fun n en => ?_
      step as ⟨b, eb⟩
      step as ⟨l, el, ll⟩
      replace el : bytes l.val = m i.val := by rw [el, slice_part, bytes_part, eb, a4, en, Nat.add_sub_cancel_left]
      refine spec_bind (coin_spec hX pid P _ i (by rw [Slice.length, deref_val, lc]) hi (full := ch 5) (by
        rw [deref_val, a3, tch _ _ hi.le, tch _ _ le_rfl]) (fun k => hE _ k hi.le) _ _ c2) fun k hk =>
        spec_bind (gf_proves.second_level p W.shape _ _ C msgs i.val k l s1 f 0 a1 hk.1 (plenty _ _ _) a2 rfl) ?_
      rintro ⟨r, p', s'⟩ hr
      have rd : Readable (R := gfReading) W.shape.sum i.val (bytes l.val) :=
        ⟨by rw [bytes_length]; show l.length = levelLen _ _; omega, fun _ _ => Option.some_ne_none _⟩
      cases r with
      | Err e => rcases hr.2.2 with hr | hr | hr; omega; exact absurd rd hr.2.1; exact absurd hr.2.2.1 hk.2
      | Ok _ =>
      obtain ⟨_, -, -, b1, b2⟩ := hr
      have same : readVals (R := gfReading) (bytes l.val) = msgs ⟨i.val, hi⟩ := by
        funext q
        show fieldAt (((bytes l.val).drop (32 * q)).take 32) 0 = fieldAt (m i.val) (32 * q)
        rw [el, fieldAt, fieldAt, List.drop_zero, List.take_take, min_self]
      rw [same] at b1
      replace b1 := (Function.update_eq_self (⟨i.val, hi⟩ : Fin 5) msgs) ▸ b1
      simp only [uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok]
      refine spec_bind (digest_spec hX pid P hG l c (n := i.val + 1) lc hi) fun d ed => spec_bind idx fun n' en' => ?_
      step as ⟨a', ea'⟩
      exact ⟨_, rfl, rfl, b1, b2, by rw [ed, a3, el, sch], by rw [ea', a4, en', levelsTo_succ]⟩
    · rintro it ⟨p, s1, _, c, a⟩ e ⟨rfl, a1, -, a3, -⟩
      unfold prove.second_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, a1, a3⟩
  rintro ⟨p, _, c⟩ ⟨rfl, a, ec⟩
  dsimp only at a ec
  simp only [uncurry_apply_pair, if_true]
  refine spec_bind (point_spec hX pid P _ _ (by rw [levels_eq, deref_val, ec]; exact hE 5 (by decide) le_rfl) (by rw [levels_eq, Slice.length, deref_val, ← bytes_length, ec, lch])) fun last el => ?_
  rw [levels_eq, deref_val, ec] at el
  refine spec_bind (gf_proves.second_finish p W.shape _ _ C msgs 5 last a trivial el) fun r hr => ?_
  cases r with
  | Err e => exact hr.elim (fun k => absurd rfl k.1) fun k => absurd (el ▸ (show IsNode gfOf (gf last) from k.2.2)) (coinOn_free (hE 5 (by decide) le_rfl))
  | Ok q =>
  obtain ⟨a, b⟩ := q
  simp only [prove.passed, bind_tc_ok, branch_ok]
  refine spec_bind (pair_bytes_spec a b last) fun w ew => (spec_ok _).2 ⟨c, w, rfl, ?_⟩
  rw [ew, ec, show (gf a, gf b) = _ from hr.2.2.2.2, tab_eq, tab_eq, eu, ev, el]
  simp only [C, coinsOf, drawn_eq]; rfl
end Refine.Ogive.Pooling
