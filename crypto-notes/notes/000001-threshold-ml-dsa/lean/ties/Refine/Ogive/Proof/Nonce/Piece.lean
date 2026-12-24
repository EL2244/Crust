import Refine.Ogive.Proof.Nonce.Tools
import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Sets.Parts
/-! # Pieces and images -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
open Common hiding fixed
open Fips204 (part)
set_option linter.unusedSectionVars false
open Rime.Tie (pair vz In co1 coef vec_index slice_index array_index)
open Refine.Mldsa (Poly SignedPoly Red AllRed rq si vq norm1)
open AllLive.Tie (word fqs toVec_vq fqs_apply toRq_si)
open Rime.Lemmas.Sampler (bound)
open Fx
variable [X : ogive.Ext] {φ : Fns}

@[step] theorem image_len_spec : piece.IMAGE ⦃ r => r.val = 4416 ⦄ := by
  have := usize_big; have := consts.1
  unfold piece.IMAGE; step as ⟨x, e⟩
  omega
omit X in
theorem nonce_in_get {v : List SignedPoly} {b : ℕ} (hx : In (-b) (b + 1) v) {l : ℕ} (hl : l < v.length) {k : ℕ} (hk : k < 256) :
    ((v[l]!).val[k]!).val.natAbs ≤ b := by
  have := hx v[l]! (by rw [getElem!_pos v l hl]; exact List.getElem_mem hl) k hk
  unfold co1 at this; omega
theorem first_image_spec {a : mldsa.ring.Matrix} {A : Mat} (ha : IsMat a A) (x : rime.arith.Pair) {b : ℕ} (hb : b < q)
    (hl : x.one.val.length = 5) (hx : In (-b) (b + 1) x.one.val) :
    piece.first_image a x ⦃ r => IsImage r.val (A.app (modq (vz 5 x.one.val))) ⦄ := by
  obtain ⟨B, hB, rfl⟩ := ha
  have k2 := consts.1; have l1 := consts.2.1
  unfold piece.first_image
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => ?_
  rw [wiped_new, bind_tc_ok]
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun u lu => ?_
  rw [wiped_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec Poly => o.val.length = 5 ∧
    ∀ l < 5, Red o.val[l]! ∧ rq o.val[l]! = Fips204.toRq (si x.one.val[l]!)) ?_ fun o ⟨lo, ho⟩ => ?_
  · unfold piece.first_image_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec Poly) => o.val.length = 5 ∧
      ∀ l < k, Red o.val[l]! ∧ rq o.val[l]! = Fips204.toRq (si x.one.val[l]!)) _ _ _ _ (by simp) ⟨by omega, by simp⟩ ?_ ?_
    · rintro l it it' o hl' e ⟨a1, a2⟩
      simp only [piece.first_image_loop.body, e, bind_tc_ok, one_eq]
      refine spec_bind (slice_index _ l (by rw [deref_val]; omega)) fun c hc => ?_
      rw [deref_val] at hc
      have : norm1 (si c) < q := ((Mldsa.norm1_le _ b).2 fun j => by
        rw [Fin.getElem_fin, Mldsa.si_getElem c j j.isLt, hc]; exact nonce_in_get hx (by omega) j.isLt).trans_lt hb
      refine spec_bind (Mldsa.lifted_spec c this) fun w ⟨w1, w2⟩ => ?_
      refine spec_bind (vec_write o l (by omega)) ?_
      rintro ⟨a1', back⟩ ⟨-, hb⟩
      refine (spec_ok _).2 ⟨_, rfl, by simp [hb, a1], fun l' hl' => ?_⟩
      rw [hb, list_set _ _ _ _ (by omega)]
      split_ifs with c1
      · rw [c1, ← hc]; exact ⟨w1, w2⟩
      · exact a2 l' (by omega)
    · rintro it it' o e ⟨a1, a2⟩
      simp only [piece.first_image_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, fun l hl => a2 l (by omega)⟩
  · simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have lo' : u.slice.val.length = 6 := by rw [show u.slice.val = u.val from rfl]; omega
    refine spec_bind (Mldsa.times_spec a B _ _ hB ⟨by rw [deref_val]; exact lo.ge, fun l hl => by rw [deref_val]; exact (ho l hl).1⟩
      lo'.ge) fun t ⟨t1, t2, t3, _⟩ => (spec_ok _).2 ⟨t3.trans lo', t1, ?_⟩
    have e5 : Fips204.flat (vq o.val 5) = modq (vz 5 x.one.val) := by
      rw [← Fips204.toVec_eq, toVec_vq]
      exact funext fun j => by have := j.isLt; rw [fqs_apply, (ho _ (by show _ < 5; omega)).2, toRq_si]; rfl
    show fqs 6 t.val = _
    rw [← toVec_vq, t2, deref_val, Fips204.toVec_eq, Fips204.applied, e5]
    exact funext fun c => Finset.sum_congr rfl fun j _ => by rw [← Fips204.intt_get]; rfl
theorem image_spec {a : mldsa.ring.Matrix} {A : Mat} (ha : IsMat a A) {x : rime.arith.Pair} {y : Pair} {b : ℕ} (hb : b < q)
    (hx : IsVec b x y) : piece.image a x ⦃ r => IsImage r.val (image A y) ⦄ := by
  obtain ⟨⟨l1, l2⟩, rfl, b1, b2⟩ := hx
  have k2 := consts.1
  unfold piece.image
  refine spec_bind (first_image_spec ha x hb l1 b1) fun u ⟨u1, u2, u3⟩ => ?_
  unfold piece.image_loop0
  let F (l i : ℕ) : Fq := (((u.val[l]!).val[i]!).val : Fq) + ((((x.two.val[l]!).val[i]!).val : ℤ) : Fq)
  let I (k m : ℕ) (o : List Poly) : Prop := o.length = 6 ∧ ∀ l < 6, ∀ i < 256, ((o[l]!).val[i]!).val < q ∧
    (((o[l]!).val[i]!).val : Fq) = if l < k ∨ (l = k ∧ i < m) then F l i else ((u.val[l]!).val[i]!).val
  refine index_loop _ (fun k (o : alloc.vec.Vec Poly) => I k 0 o.val) _ _ _ _ (by simp)
    ⟨u1, fun l hl i hi => ⟨u2.2 l hl i hi, by simp⟩⟩ ?_ ?_
  · rintro l it it' o hl e hI
    have hl : l.val < 6 := by omega
    simp only [piece.image_loop0.body, e, bind_tc_ok, piece.image_loop0_loop0]
    refine spec_bind (Pₘ := fun o : alloc.vec.Vec Poly => I (l.val + 1) 0 o.val) ?_ fun o h => (spec_ok _).2 ⟨_, rfl, h⟩
    refine index_loop _ (fun m (o : alloc.vec.Vec Poly) => I l.val m o.val) _ _ _ _ (by simp) hI ?_ ?_
    · rintro i it it' o hi e ⟨c1, c2⟩
      have hi : i.val < 256 := hi
      simp only [piece.image_loop0_loop0.body, e, bind_tc_ok, two_eq]
      refine spec_bind (vec_index o l (by omega)) fun p ep => spec_bind (array_index p i hi) fun w ew => ?_
      refine spec_bind (slice_index _ l (by rw [deref_val]; omega)) fun s es => spec_bind (array_index s i hi) fun z ez => ?_
      rw [deref_val] at es
      have zb : z.val.natAbs < q := by rw [ez, es]; exact (nonce_in_get b2 (by omega) hi).trans_lt hb
      refine spec_bind (Mldsa.from_signed_spec z zb) fun d ed => ?_
      obtain ⟨g1, g2⟩ := c2 _ hl _ hi
      rw [if_neg (by omega), ← ep, ← ew] at g2
      rw [← ep, ← ew] at g1
      have q0 : ((q : ℕ) : ℤ) = 8380417 := rfl
      refine spec_bind (Mldsa.add_spec w d g1 (by show _ < 8380417; rw [q0] at ed; omega)) fun r ⟨r1, r2⟩ => ?_
      refine spec_bind (vec_write o l (by omega)) ?_
      rintro ⟨a1, back⟩ ⟨e1, hb⟩
      simp only [Std.uncurry_apply_pair]
      step as ⟨a2, e2⟩
      refine ⟨_, rfl, by simp [hb, c1], fun l' hl' k hk => ?_⟩
      rw [hb, list_set _ _ _ _ (by omega)]
      by_cases c : l' = l.val
      · rw [if_pos c, e2, Mldsa.set_get _ _ _ _ hi]
        by_cases c' : k = i.val
        · rw [if_pos c', if_pos (by omega), c, c']
          refine ⟨r1, r2.trans ?_⟩
          rw [g2, ← Int.cast_natCast d.val, ed, ez, es]
          exact congrArg _ (ZMod.intCast_mod _ _)
        · rw [if_neg c', e1, ← c]
          exact ⟨(c2 l' hl' k hk).1, (c2 l' hl' k hk).2.trans (if_congr (by omega) rfl rfl)⟩
      · rw [if_neg c]
        exact ⟨(c2 l' hl' k hk).1, (c2 l' hl' k hk).2.trans (if_congr (by omega) rfl rfl)⟩
    · rintro it it' o e ⟨c1, c2⟩
      simp only [piece.image_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, c1, fun l' hl' k hk => ⟨(c2 l' hl' k hk).1, (c2 l' hl' k hk).2.trans (if_congr ?_ rfl rfl)⟩⟩
      show _ ∨ _ ∧ k < 256 ↔ _
      omega
  · rintro it it' o e ⟨c1, c2⟩
    simp only [piece.image_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, c1, ⟨c1.ge, fun l hl i hi => (c2 l hl i hi).1⟩, funext fun p => ?_⟩
    have := p.isLt
    have h := (c2 (p.val / 256) (by omega) (p.val % 256) (by omega)).2
    rw [if_pos (by omega)] at h
    exact h.trans (congrArg (· + _) (congrFun u3 p))
omit X in
theorem piece_widths : ∀ ρ ∈ rows, ρ.vp1 ≠ 0 → Gauss.Fits (ρ.vp1, 256) (ρ.vp2, 256) 5 6 ∧ bound ρ.vp1 256 ≤ 90 ∧ bound ρ.vp2 256 ≤ 17 := by
  decide +kernel
theorem nonce_drawn_spec (hX : Computes φ) {t : describe.Terms} {τ : Terms} (ht : IsTerms t τ) (k : Array U8 32#usize) (label : Array U8 64#usize) :
    piece.drawn t k label ⦃ x good =>
      let S : Rime.Strings := fun i => φ.block (bytes k.val) PIECE i (bytes label.val)
      let y := if τ.row.vp1 = 0 then Rime.stockPiece S else Rime.gaussianSample (τ.row.vp1, 256) (τ.row.vp2, 256) S
      good = y.isSome ∧ ∀ v ∈ y, IsVec 90 x v ∧ ∀ p, |v.2 p| ≤ 17 ⦄ := by
  have f := ht.row.fields
  unfold piece.drawn
  rw [pieces_eq, bind_tc_ok]
  by_cases c : τ.row.vp1 = 0
  · rw [if_pos (by simpa using ht.row.2.1.2 c)]
    refine spec_mono (bounded_spec hX k label) ?_
    rintro ⟨x, good⟩ ⟨h1, -, h3⟩
    simp only [if_pos c]
    exact ⟨h1, fun v hv => ⟨(h3 v hv).mono (by decide), fun p => ((h3 v hv).coefs.2 p).2.trans (by decide)⟩⟩
  · rw [if_neg (by simpa using mt ht.row.2.1.1 c)]
    obtain ⟨w1, w2, w3⟩ := piece_widths _ ht.row.1 c
    refine spec_bind (array_index _ 0#usize (by simp)) fun i ei => spec_bind (array_index _ 1#usize (by simp)) fun i1 e1 => ?_
    have ei : i.val = τ.row.vp1 := by rw [ei]; exact f.2.2.1
    have e1 : i1.val = τ.row.vp2 := by rw [e1]; exact f.2.2.2.1
    refine spec_bind (Gauss.new_spec (i, 256#u64) (i1, 256#u64) _ _ (by rw [consts.1, consts.2.1, ei, e1]; exact w1)) fun s hs => ?_
    rw [consts.1, consts.2.1] at hs
    refine spec_mono (gaussian_spec hX hs k frame.PIECE label) ?_
    rintro ⟨x, good⟩ ⟨h1, h2⟩
    simp only [if_neg c]
    rw [purposes.2.2.1] at h1 h2
    dsimp only at h1 h2
    rw [ei, e1] at h1 h2
    refine ⟨h1, fun v hv => ?_⟩
    have hv : _ = some v := hv
    obtain ⟨s1, s2⟩ := sample_bound w1.1 w1.2.1 hv
    have e : pair x = v := h2.2.1.trans (congrArg (·.getD 0) hv)
    exact ⟨isVec_of h2.1 e (fun p => (s1 p).trans w2) fun p => (s2 p).trans (w3.trans (by decide)), fun p => (s2 p).trans w3⟩
theorem piece_spec (hX : Computes φ) {t : describe.Terms} {τ : Terms} (ht : IsTerms t τ) (seed : Slice U8) (sid : Array U8 64#usize)
    (c : U16) : piece.piece t seed sid c ⦃ r => Option.Rel (fun v y => IsVec 90 v y ∧ ∀ p, |y.2 p| ≤ 17) r
      (piece φ τ (bytes seed.val) (bytes sid.val) c.val) ⦄ := by
  unfold piece.piece
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "piece/key") fun f h => spec_bind (part_spec hX h _) fun f h => spec_bind (part_spec hX h _) fun f h =>
    spec_bind (word_spec hX h _) fun f h => spec_bind (secret_spec hX h _) fun k ek => ?_
  refine spec_bind (h_lit hX _ "piece") fun f h => spec_bind (part_spec hX h _) fun f h => spec_bind (word_spec hX h _) fun f h =>
    spec_bind (part_spec hX h _) fun f h => spec_bind (public_spec hX h _) fun lb el => ?_
  refine spec_bind (nonce_drawn_spec hX ht k lb) ?_
  rintro ⟨x, good⟩ ⟨h1, h2⟩
  replace ek : bytes k.val = φ.H τ.form "piece/key" [bytes seed.val, bytes sid.val, le 2 c.val] 32 := by
    rw [ek, ht.form, to_slice_val]; rfl
  replace el : bytes lb.val = φ.H τ.form "piece" [bytes sid.val, le 2 c.val, [0]] := by
    rw [el, ht.form, to_slice_val]; rfl
  rw [ek, el] at h1 h2
  change good = (piece φ τ (bytes seed.val) (bytes sid.val) c.val).isSome at h1
  change ∀ v ∈ piece φ τ (bytes seed.val) (bytes sid.val) c.val, _ at h2
  generalize piece φ τ (bytes seed.val) (bytes sid.val) c.val = y at h1 h2
  simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, h1]
  cases y with
  | none => exact (spec_ok _).2 .none
  | some v => exact (spec_ok _).2 (.some (h2 v rfl))
end Refine.Ogive
