import Refine.Ogive.Proof.Nonce.Rows
/-! # The draws on a grid -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
open Common hiding fixed
open Fips204 (part)
set_option linter.unusedSectionVars false
open Rime.Tie (coef co1 vz pair Sized In vec_index slice_index array_index)
open Refine.Mldsa (Poly SignedPoly Red)
open AllLive.Tie (word)
open Rime.Lemmas.Sampler (bound)
open Fx
variable [X : ogive.Ext] {φ : Fns}

/-- x holds the nonce n, whose values lie below q on cells and below m on a grid. -/
structure IsNonce (ρ : Row) (x : nonce.Nonce) (n : Nonce) : Prop where
  y : IsVec (2 ^ 21) x.y n.y
  len : x.w.val.length = 6
  w : ∀ p < 1536, word x.w.val p = n.w p
  below : ∀ p < 1536, n.w p < if ρ.L = 0 then q else ρ.m
omit X in
theorem nonce_mapM_some {α β : Type} (d : β) (f : α → Option β) : ∀ l : List α, (∀ i ∈ l, (f i).isSome) →
    l.mapM f = some (l.map fun i => (f i).getD d)
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    rw [List.mapM_cons, nonce_mapM_some d f l fun i hi => h i (by simp [hi]), List.map_cons, e]; rfl
omit X in
theorem nonce_mapM_none {α β : Type} (f : α → Option β) : ∀ l : List α, (¬ ∀ i ∈ l, (f i).isSome) → l.mapM f = none
  | [], h => absurd (by simp) h
  | a :: l, h => by
    rw [List.mapM_cons]
    rcases e : f a with _ | z
    · rfl
    · rw [nonce_mapM_none f l fun k => h (by simpa [e] using k)]; rfl
omit X in
theorem nonce_range_some {β : Type} (d : β) (f : ℕ → Option β) (n : ℕ) (h : ∀ i < n, (f i).isSome) :
    (List.range n).mapM f = some (upTo n fun i => (f i).getD d) := nonce_mapM_some d f _ fun i hi => h i (List.mem_range.1 hi)
omit X in
theorem nonce_range_none {β : Type} (f : ℕ → Option β) (n : ℕ) (h : ¬ ∀ i < n, (f i).isSome) : (List.range n).mapM f = none :=
  nonce_mapM_none f _ fun k => h fun i hi => k i (List.mem_range.2 hi)
section
omit X
variable {ρ : Row} {A : Mat} {G : Link} {toss : Bytes} {j r : ℕ} {Y : ℕ → ℤ} {W : ℕ → ℕ} {F : ℕ → Option ℤ}
theorem onGrid_first (h : planes (32 * ρ.V) 5 (G.H φ "first" [toss, le 2 j, le 2 r] (8 * Gauss.words (32 * ρ.V, 1) 5)) = none) :
    onGrid φ ρ A G toss j r = none := by
  unfold onGrid; rw [h]; rfl
theorem onGrid_eq (h : planes (32 * ρ.V) 5 (G.H φ "first" [toss, le 2 j, le 2 r] (8 * Gauss.words (32 * ρ.V, 1) 5)) = some Y)
    (eW : W = entry (A.app (modq fun p => Y p.val)))
    (ef : F = fun p => ρ.round (W p) (num (G.H φ "round" [toss, le 2 j, le 2 r, le 1 (p / 256)] 3584) (14 * (p % 256)) 14)) :
    onGrid φ ρ A G toss j r = ((List.range 1536).mapM F).map fun k =>
      ⟨(fun p => Y p.val, fun p => ρ.point k[p.val]! - W p.val), fun p => (k[p]! % ρ.m).toNat⟩ := by
  subst eW ef
  unfold onGrid
  generalize List.range 1536 = L
  rw [h, Option.map_eq_bind]; rfl
end
attribute [local irreducible] onGrid
omit X in
theorem nonce_widths : ∀ ρ ∈ rows, Gauss.Fits (32 * ρ.V, 1) (ρ.V, 1) 5 6 ∧ Gauss.FitsPlanes (32 * ρ.V, 1) 5 ∧ bound (32 * ρ.V) 1 ≤ 2 ^ 21 := by
  decide +kernel
theorem nonce_attempt_spec (hX : Computes φ) {x : group.Group} {A : Mat} (ha : IsMat x.a A) {ρ : Row} (hρ : ρ ∈ rows) (hL : ρ.L ≠ 0)
    {s : gauss.Planes} (hp : Gauss.IsPlanes s (32 * ρ.V, 1) 5) {y : round.Grid} (hy : IsGrid y ρ) {l : link.Link} {G : Link}
    (hl : IsLink l G) (toss : Array U8 64#usize) (j r : U16) (v : nonce.Nonce) (hv : Sized v.y ∧ v.w.val.length = 6) :
    nonce.attempt x s y l toss j r v ⦃ kept v' => (Sized v'.y ∧ v'.w.val.length = 6) ∧
      match onGrid φ ρ A G (bytes toss.val) j.val r.val with
      | none => kept = false
      | some a => kept = true ∧ IsNonce ρ v' a ⦄ := by
  have k2 := consts.1
  have := usize_big
  have eC : nonce.COIN.val = 14 := by unfold nonce.COIN; rfl
  have hw : Gauss.words (32 * ρ.V, 1) 5 ≤ 7616 := hp.fits.2.2.2
  have hb := (nonce_widths ρ hρ).2.2
  unfold nonce.attempt nonce.attempt_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_lit hX hl "first") fun f h => spec_bind (part_spec hX h _) fun f h => spec_bind (word_spec hX h _) fun f h =>
    spec_bind (word_spec hX h _) fun f h => spec_bind (Gauss.planes_words_spec hp) fun i ei => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (stream_spec hX h _) fun b eb => ?_
  replace eb : bytes b.val = G.H φ "first" [bytes toss.val, le 2 j.val, le 2 r.val] (8 * Gauss.words (32 * ρ.V, 1) 5) := by
    rw [eb, e1, ei, to_slice_val]; rfl
  have lb : b.val.length = 8 * Gauss.words (32 * ρ.V, 1) 5 := by rw [← bytes_length, eb, link_H_length]
  refine spec_bind (parts_spec v.y) ?_
  rintro ⟨⟨s3, s4⟩, back⟩ ⟨p1, p2, p3⟩
  dsimp only at p1 p2 p3
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (nonce_first_spec hp _ (by simp [lb]) s3 (p1 ▸ hv.1.1)) ?_
  rintro ⟨good, s5⟩ ⟨l5, Y, hY, eY⟩
  rw [deref_val, eb] at eY
  simp only [Std.uncurry_apply_pair]
  obtain ⟨q1, q2⟩ := p3 s5 s4
  generalize back (s5, s4) = v0 at q1 q2
  replace q1 : (rime.arith.Pair.one v0).val = s5.val := by rw [q1]; rfl
  replace q2 : (rime.arith.Pair.two v0).val.length = 6 := by rw [q2, vec_mk_val, p2]; exact hv.1.2
  have small (p : ℕ) (hp : p < 1280) : |Y p| ≤ (2 ^ 21 : ℕ) := (hY p hp).2.trans (by exact_mod_cast hb)
  refine spec_bind (first_image_spec ha v0 (b := 2 ^ 21) (by decide) (q1 ▸ l5) (q1 ▸ Rime.Tie.in_of_abs fun p hp => by
    rw [l5] at hp; rw [(hY p hp).1]; exact small p hp)) fun u ⟨lu, ru, eu⟩ => ?_
  have ev : vz 5 s5.val = fun p => Y p.val := funext fun p => (hY p.val (by have := p.isLt; omega)).1
  rw [q1, ev] at eu
  set W := entry (A.app (modq fun p => Y p.val)) with eW
  set F : ℕ → Option ℤ := fun p => ρ.round (W p)
    (num (G.H φ "round" [bytes toss.val, le 2 j.val, le 2 r.val, le 1 (p / 256)] 3584) (14 * (p % 256)) 14) with ef
  let I (m : ℕ) (z : rime.arith.Pair) (k : List Poly) (kept : Bool) : Prop := z.one.val = s5.val ∧ z.two.val.length = 6 ∧ k.length = 6 ∧
    (kept = true ↔ good = true ∧ ∀ p < 256 * m, (F p).isSome) ∧ (kept = true → ∀ a < m, ∀ i < 256, ∀ c ∈ F (256 * a + i),
      ((k[a]!).val[i]!).val = (c % ρ.m).toNat ∧ ((z.two.val[a]!).val[i]!).val = ρ.point c - W (256 * a + i))
  refine spec_bind (Pₘ := fun z : rime.arith.Pair × alloc.vec.Vec Poly × Bool => I 6 z.1 z.2.1.val z.2.2) ?_ ?_
  · refine index_loop _ (fun m (z : rime.arith.Pair × alloc.vec.Vec Poly × Bool × alloc.vec.Vec Poly) =>
      z.2.2.2 = u ∧ I m z.1 z.2.1.val z.2.2.1) _ _ _ _ (by simp) ⟨rfl, q1, q2, hv.2, by simp, by simp⟩ ?_ ?_
    · rintro t it it' ⟨n, k, kept, u'⟩ hs e ⟨a0, a1, a1', a2, a3, a4⟩
      dsimp only at a0 a1 a1' a2 a3 a4
      obtain rfl : u = u' := a0.symm
      have hs : t.val < 6 := by omega
      simp only [nonce.attempt_loop.body, e, bind_tc_ok, lift]
      cases kept
      · exact (spec_ok _).2 ⟨_, rfl, rfl, a1, a1', a2, ⟨by simp, fun ⟨c, d⟩ => a3.2 ⟨c, fun p hp => d p (by omega)⟩⟩, by simp⟩
      · simp only [if_true]
        refine spec_bind (stream_lit hX hl "round") fun f h => spec_bind (part_spec hX h _) fun f h =>
          spec_bind (word_spec hX h _) fun f h => spec_bind (word_spec hX h _) fun f h => spec_bind (part_spec hX h _) fun f h => ?_
        step as ⟨i1, e1⟩
        refine spec_bind (stream_spec hX h _) fun b eb => ?_
        have es : (UScalar.cast .U8 t).val = t.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
        replace eb : bytes b.val = G.H φ "round" [bytes toss.val, le 2 j.val, le 2 r.val, le 1 t.val] 3584 := by
          rw [eb, e1, eC, to_slice_val, to_slice_val, ← es, le_one]; rfl
        have lb : b.val.length = 3584 := by rw [← bytes_length, eb, link_H_length]
        refine spec_bind (vec_index u t (by omega)) fun a ea => ?_
        rw [← alloc.vec.Vec.index_mut_slice_index]
        refine spec_bind (vec_write k t (by omega)) ?_
        rintro ⟨k0, bk⟩ ⟨-, hb⟩
        simp only [Std.uncurry_apply_pair]
        refine spec_bind (parts_spec n) ?_
        rintro ⟨⟨s6, s7⟩, back'⟩ ⟨p1, p2, p3⟩
        dsimp only at p1 p2 p3
        simp only [Std.uncurry_apply_pair]
        refine spec_bind (slice_write s7 t (by rw [p2]; omega)) ?_
        rintro ⟨n0, bn⟩ ⟨-, hb'⟩
        simp only [Std.uncurry_apply_pair]
        refine spec_bind (round_row_spec hρ hL hy a (ea ▸ ru.2 _ hs) _ (by simpa using lb) k0 n0) ?_
        rintro ⟨kept1, k1, n1⟩ ⟨r1, r2⟩
        have ew (i : ℕ) (hi : i < 256) : (a.val[i]!).val = W (256 * t.val + i) := by
          rw [eW, ← eu, entry_fqs ru (by omega), ea, AllLive.Tie.word_at _ _ _ hi]
        have ef' (i : ℕ) (hi : i < 256) : ρ.round (a.val[i]!).val (num (bytes (alloc.vec.Vec.deref b).val) (14 * i) 14) =
            F (256 * t.val + i) := by
          rw [ef, deref_val, eb, ew i hi]
          simp only [show (256 * t.val + i) / 256 = t.val by omega, show (256 * t.val + i) % 256 = i by omega]
        dsimp only at r1 r2
        obtain ⟨c1, c2⟩ := a3.1 rfl
        obtain ⟨g1, g2⟩ := p3 s6 (bn n1)
        replace g1 : (rime.arith.Pair.one (back' (s6, bn n1))).val = s5.val := by rw [g1, vec_mk_val, p1, a1]
        replace g2 : (rime.arith.Pair.two (back' (s6, bn n1))).val = (rime.arith.Pair.two n).val.set t.val n1 := by
          rw [g2, vec_mk_val, hb', p2]
        refine (spec_ok _).2 ⟨_, rfl, rfl, g1, by rw [g2]; simp [a1'], by simp [hb, a2], ?_, fun _ a ha i hi z hz => ?_⟩
        · refine r1.trans ⟨fun d => ⟨c1, fun p hp => ?_⟩, fun d i hi => ef' i hi ▸ d.2 _ (by omega)⟩
          by_cases c : p < 256 * t.val
          · exact c2 p c
          · have := d (p - 256 * t.val) (by omega)
            rwa [ef' _ (by omega), show 256 * t.val + (p - 256 * t.val) = p by omega] at this
        · dsimp only
          rw [hb, g2, list_set _ _ _ _ (by omega), list_set _ _ _ _ (by omega)]
          split_ifs with c
          · subst c
            rw [← ew i hi]; exact r2 i hi z (ef' i hi ▸ hz)
          · exact a4 rfl a (by omega) i hi z hz
    · rintro it it' ⟨n, k, kept, _⟩ e ⟨-, hI⟩
      simp only [nonce.attempt_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [k2] at hI; exact hI⟩
  · rintro ⟨n, k, kept⟩ ⟨a0, a1, a2, a3, a4⟩
    dsimp only at a0 a1 a2 a3 a4
    have sz : Sized n := ⟨a0 ▸ l5, a1⟩
    refine (spec_ok _).2 ⟨sz, a2, ?_⟩
    cases good
    · rw [onGrid_first eY]; simpa using a3
    · have lt (p : ℕ) : W p < q := entry_lt _ p
      have eo := onGrid_eq eY eW ef
      clear_value F W
      refine (Classical.em (∀ p < 1536, (F p).isSome)).elim (fun c => ?_) fun c => ?_
      · rw [nonce_range_some 0 F 1536 c, Option.map_some] at eo
        rw [eo]
        have hk := a3.2 ⟨rfl, c⟩
        have fz (p : ℕ) (hp : p < 1536) : F p = some ((F p).getD 0) := by
          obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (c p hp); rw [e]; rfl
        have get (p : ℕ) (hp : p < 1536) : (upTo 1536 fun i => (F i).getD 0)[p]! = (F p).getD 0 := upTo_get _ hp
        have at' (p : ℕ) (hp : p < 1536) := a4 hk (p / 256) (by omega) (p % 256) (by omega) ((F p).getD 0)
          (by rw [Nat.div_add_mod]; exact fz p hp)
        have rg (p : ℕ) (hp : p < 1536) := point_range hρ hL (lt p) ((congrFun ef p).symm.trans (fz p hp))
        have m0 : (0 : ℤ) < ρ.m := by exact_mod_cast (grids_ok ρ hρ hL).1.1.1
        refine ⟨hk, isVec_of sz (Prod.ext (by rw [← ev, ← a0]; rfl) (funext fun p => ?_)) (fun p => small p.val p.isLt)
          fun p => ?_, a2, fun p hp => ?_, fun p hp => ?_⟩
        · have := (at' p.val p.isLt).2
          rw [Nat.div_add_mod] at this
          exact this.trans (by dsimp only; rw [get _ p.isLt])
        · dsimp only; rw [get _ p.isLt]; exact_mod_cast (rg p.val p.isLt).2
        · exact (at' p hp).1.trans (by dsimp only; rw [get _ hp])
        · dsimp only
          rw [if_neg hL]
          have := Int.emod_lt_of_pos ((upTo 1536 fun i => (F i).getD 0)[p]!) m0
          omega
      · rw [nonce_range_none F 1536 c, Option.map_none] at eo
        rw [eo]
        exact Bool.eq_false_iff.2 fun d => c (a3.1 d).2
omit X in
theorem nonce_find_first {α : Type} (f : ℕ → Option α) {n r : ℕ} {a : α} (hr : r < n) (h0 : ∀ s < r, f s = none) (h : f r = some a) :
    (List.range n).findSome? f = some a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hr
  rw [Nat.add_assoc, List.range_add, List.findSome?_append, List.findSome?_eq_none_iff.2 fun s hs => h0 s (List.mem_range.1 hs),
    List.range_succ_eq_map]
  simp [h]
theorem on_grid_spec' (hX : Computes φ) {x : group.Group} {A : Mat} (ha : IsMat x.a A) {ρ : Row} (hρ : ρ ∈ rows) (hL : ρ.L ≠ 0)
    {s : gauss.Planes} (hp : Gauss.IsPlanes s (32 * ρ.V, 1) 5) {y : round.Grid} (hy : IsGrid y ρ) {l : link.Link} {G : Link}
    (hl : IsLink l G) (toss : Array U8 64#usize) (j : U16) : nonce.on_grid x s y l toss j ⦃ r _ =>
      Option.Rel (IsNonce ρ) r ((List.range 1024).findSome? (onGrid φ ρ A G (bytes toss.val) j.val)) ⦄ := by
  have k2 := consts.1
  have eD : nonce.DRAWS.val = 1024 := by unfold nonce.DRAWS; rfl
  have step' := nonce_attempt_spec hX ha hρ hL hp hy hl toss j
  generalize onGrid φ ρ A G (bytes toss.val) j.val = D at step' ⊢
  unfold nonce.on_grid nonce.on_grid_loop
  refine spec_bind vector_zero_spec fun v hv => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun w lw => ?_
  rw [wiped_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun z : nonce.Nonce × Bool × U16 => Option.Rel (IsNonce ρ) (if z.2.1 then some z.1 else none)
    ((List.range 1024).findSome? D)) ?_ ?_
  · refine loop.spec_decr_nat (fun z => 1024 - z.2.2.val) (fun z : nonce.Nonce × Bool × U16 => (Sized z.1.y ∧ z.1.w.val.length = 6) ∧
      z.2.2.val ≤ 1024 ∧ if z.2.1 then ∃ a, (List.range 1024).findSome? D = some a ∧ IsNonce ρ z.1 a else ∀ s < z.2.2.val, D s = none)
      _ _ _ ?_ ⟨⟨hv.1, by dsimp only; omega⟩, by simp, by simp⟩
    rintro ⟨v, kept, r⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    simp only [nonce.on_grid_loop.body]
    cases kept
    · simp only [Bool.false_eq_true, if_false] at a3 ⊢
      split_ifs with c
      · have c : r.val < 1024 := eD ▸ c
        refine spec_bind (step' r v a1) ?_
        rintro ⟨kept1, v1⟩ ⟨b1, b2⟩
        simp only [Std.uncurry_apply_pair]
        step as ⟨r1, e1⟩
        refine ⟨b1.1, b1.2, by omega, ?_, by omega⟩
        rcases e : D r.val with _ | a <;> rw [e] at b2 <;> dsimp only at b2
        · rw [b2, if_neg (by simp)]
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.1 (e1 ▸ hs) with d | rfl
          exacts [a3 s d, e]
        · rw [b2.1, if_pos rfl]; exact ⟨a, nonce_find_first D c a3 e, b2.2⟩
      · have c : ¬ r.val < 1024 := eD ▸ c
        rw [List.findSome?_eq_none_iff.2 fun s hs => a3 s (by have := List.mem_range.1 hs; omega)]
        exact (spec_ok _).2 .none
    · obtain ⟨a, e, ha⟩ := a3
      simp only [if_true, spec_ok, e]
      exact .some ha
  · rintro ⟨v, kept, r⟩ hr
    cases kept <;> simpa using hr
end Refine.Ogive
