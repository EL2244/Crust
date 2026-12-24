import Refine.RimeEarned.Proof.FixedSet.Piece.Draw
import Refine.RimeEarned.Proof.Signed
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.EncodeBase
import Fips204.Proof.Pack
/-! # Key parts and images -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem vec_set_get {T : Type} [Inhabited T] (v : List T) (i : ℕ) (a : T) (j : ℕ) (h : i < v.length) :
    (v.set i a)[j]! = if j = i then a else v[j]! := by
  split_ifs with c
  · subst c; rw [getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
open Gauss (coeff) in
theorem key_row_spec (v : Slice SignedPoly) (out : alloc.vec.Vec SignedPoly) (l : Usize) (hv : l.val < v.length) (ho : l.val < out.length) :
    piece.key_part_loop0_loop0 ⟨0#usize, 256#usize⟩ v 0#usize out l ⦃ r => r.length = out.length ∧
      (∀ m, m ≠ l.val → r.val[m]! = out.val[m]!) ∧ ∀ j < 256, coeff r.val l.val j = coeff v.val l.val j >>> (10 : ℕ) ⦄ := by
  unfold piece.key_part_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec SignedPoly) => r.length = out.length ∧ (∀ m, m ≠ l.val → r.val[m]! = out.val[m]!) ∧
    ∀ j < k, coeff r.val l.val j = coeff v.val l.val j >>> (10 : ℕ)) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨a1, a2, a3⟩
    have hj : j.val < 256 := hj
    unfold nextOf at e
    simp only [piece.key_part_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨i2, h2⟩
    have e2 : i2.val = l.val := by rw [h2]; rfl
    step as ⟨b, back, hb, hback⟩
    step as ⟨c, hc⟩
    have lr : l.val < r.val.length := (a1 ▸ ho : l.val < r.length)
    have eb : (back c).val = r.val.set l.val c := by rw [hback, alloc.vec.Vec.set_val_eq, e2]
    refine ⟨_, rfl, by simpa [eb] using a1, fun m hm => by rw [eb, vec_set_get _ _ _ _ lr, if_neg hm, a2 m hm], fun k hk => ?_⟩
    rw [coeff, eb, vec_set_get _ _ _ _ lr, if_pos rfl, hc, Mldsa.set_get _ _ _ _ hj]
    split_ifs with ck
    · rw [hw, hu, ha, ck, coeff, getElem!_pos v.val _ hv, getElem!_pos _ j.val (by simpa using hj)]
    · rw [← a3 k (by omega), coeff, hb, getElem!_pos r.val _ lr]; simp only [e2]
  · rintro it it' r e h
    unfold nextOf at e
    simp only [piece.key_part_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem key_part_spec (v : Slice SignedPoly) {n X} (hv : Holds n v.val X) (e : Usize) (he : e.val ≤ n) :
    piece.key_part v 0#usize e ⦃ r => Holds e.val r.val (X · >>> (10 : ℕ)) ⦄ := by
  unfold piece.key_part
  step as ⟨i, hi⟩
  step as ⟨o, _, lo⟩
  · exact clone_poly _ (fun _ => rfl) _
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold piece.key_part_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec SignedPoly) => r.length = e.val ∧
    ∀ l < k, ∀ j < 256, Gauss.coeff r.val l j = Gauss.coeff v.val l j >>> (10 : ℕ)) _ _ _ _ (by simp) ⟨by omega, by simp⟩ ?_ ?_
  · rintro l it it' r hl en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [piece.key_part_loop0.body, en, bind_tc_ok]
    refine spec_bind (key_row_spec v r l (by have := hv.1; show _ < v.val.length; omega) (by omega)) fun r' ⟨b1, b2, b3⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, b1.trans a1, fun m hm j hj => ?_⟩
    by_cases c : m = l.val
    · rw [c]; exact b3 j hj
    · rw [← a2 m (by omega) j hj, Gauss.coeff, Gauss.coeff, b2 m c]
  · rintro it it' r en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [piece.key_part_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun p hp => ?_⟩
    have := a2 (p / 256) (by omega) (p % 256) (by omega)
    rw [Gauss.coeff, Gauss.coeff, hv.2 p (by omega)] at this
    exact this
theorem holds_si {n} {v : List SignedPoly} {X} (hv : Holds n v X) {l} (hl : l < n) : si v[l]! = (polys n X)[l] := by
  refine Mldsa.si_ext fun j hj => ?_
  have := hv.2 (256 * l + j) (by omega)
  rw [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at this
  rw [this]; simp only [polys, Vector.getElem_ofFn]
theorem piece_lift_spec (s : Slice SignedPoly) {n X} (hs : Holds n s.val X) (hX : Within (256 * n) (2 ^ 19) X) :
    piece.lift s ⦃ r => r.length = n ∧ ∀ l (hl : l < n), Red r.val[l]! ∧ rq r.val[l]! = toRq (polys n X)[l] ⦄ := by
  unfold piece.lift
  step as ⟨o, _, lo⟩
  · exact clone_poly _ (fun _ => rfl) _
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold piece.lift_loop
  have ls : s.val.length = n := hs.1
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => r.length = n ∧
    ∀ l (hl : l < n), l < k → Red r.val[l]! ∧ rq r.val[l]! = toRq (polys n X)[l]) _ _ _ _ (by simp) ⟨by simpa [ls] using lo, by simp⟩ ?_ ?_
  · rintro l it it' r hl en ⟨a1, a2⟩
    have hl : l.val < n := by simpa [ls] using hl
    unfold nextOf at en
    simp only [piece.lift_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : si a = (polys n X)[l.val] := by rw [← holds_si hs hl, ha, getElem!_pos]
    refine spec_bind (Mldsa.lifted_spec a ?_) fun w hw => ?_
    · rw [ea, Mldsa.norm1_lt _ (by decide)]
      intro j
      have := hX (256 * l.val + j) (by omega)
      simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn]
      have hq : q = 8380417 := rfl
      rw [Int.abs_eq_natAbs] at this
      omega
    step as ⟨b, back, hb, hback⟩
    have lr : l.val < r.val.length := by have : r.val.length = n := a1; omega
    have eb : (back w).val = r.val.set l.val w := by rw [hback, alloc.vec.Vec.set_val_eq]
    refine ⟨_, rfl, by simpa [eb] using a1, fun m hm hk => ?_⟩
    rw [eb, vec_set_get _ _ _ _ lr]
    split_ifs with c
    · subst c; exact ⟨hw.1, ea ▸ hw.2⟩
    · exact a2 m hm (by omega)
  · rintro it it' r en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [piece.lift_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun l hl => a2 l hl (by simpa [ls] using hl)⟩
theorem unpacked_spec (b : Slice U8) (k : Usize) (hk : k.val ≤ 8) (hb : 736 * k.val ≤ b.length) : transcript.unpacked b k ⦃ r =>
    r.length = k.val ∧ ∀ p < 256 * k.val, (((r.val[p / 256]!).val[p % 256]!).val : ℤ) = unpacked 23 (bytes b.val) p ⦄ := by
  have big := usize_big
  unfold transcript.unpacked transcript.unpacked_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => r.length = k ∧
    ∀ l < k, ∀ i < 256, (((r.val[l]!).val[i]!).val : ℤ) = unpacked 23 (bytes b.val) (256 * l + i)) _ _ _ _ (by simp) ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' r hl en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.unpacked_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (Mldsa.unpack_spec b i 23#u32 (by decide) (by decide) (by show _ + 32 * 23 ≤ b.length; omega)) fun w hw => ?_
    step as ⟨r', hr⟩
    have lr : r.val.length = l.val := a1
    refine ⟨_, rfl, by show r'.val.length = _; simp [hr, lr], fun m hm j hj => ?_⟩
    by_cases c : m = l.val
    · have := unpack_entry (bytes b.val) 23 l.val j (by decide) hj
      rw [c, ← this, hr, getElem!_pos (r.val ++ [w]) _ (by simp [lr]), List.getElem_append_right (by omega), ← Mldsa.ri_getElem _ _ hj]
      simp only [lr, Nat.sub_self, List.getElem_cons_zero, hw.2, hi, co, getElem!_pos, hj]
      rfl
    · rw [← a2 m (by omega) j hj, hr, getElem!_pos (r.val ++ [w]) _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos r.val m (by omega)]
  · rintro it it' r en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.unpacked_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun p hp => ?_⟩
    rw [a2 (p / 256) (by omega) (p % 256) (by omega), Nat.div_add_mod]

/-- packQ joins the rows of t, each packed at 23 bits. -/
theorem packQ_eq {k : ℕ} (t : Vector Rq k) : packQ t = t.toList.flatMap fun w => simpleBitPack (w.map fun e => (e.val : ℤ)) (2 ^ 23 - 1) := by
  have : polys k (entries t ·) = t.map (·.map fun e => (e.val : ℤ)) := by
    refine Vector.ext fun l hl => Vector.ext fun i hi => ?_
    simp only [polys, Vector.getElem_ofFn, Vector.getElem_map, entries, show (256 * l + i) / 256 = l by omega,
      show (256 * l + i) % 256 = i by omega, getElem!_pos, hl, hi]
  rw [packQ, packed, this, Vector.toList_map, List.flatMap_map]
theorem ri_of_red {a : Poly} (h : Red a) : ri a = (rq a).map fun e => (e.val : ℤ) := by
  refine Mldsa.ri_ext fun j hj => ?_
  rw [Vector.getElem_map, rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (h j hj)]
theorem pack_length (w : R) : (simpleBitPack w (2 ^ 23 - 1)).length = 736 := by
  rw [simpleBitPack_length, Mldsa.bitlen_mask]
theorem pack_row (a : Poly) (ha : Red a) (out : Slice U8) (i : Usize) (hi : i.val + 736 ≤ out.length) :
    mldsa.encode.pack a 23#u32 out i ⦃ r => Mldsa.Written r.val out.val i.val
      (simpleBitPack ((rq a).map fun e => (e.val : ℤ)) (2 ^ 23 - 1)) ⦄ := by
  rw [← ri_of_red ha]
  exact Mldsa.pack_spec a 23#u32 out i (by decide) (by decide) (fun j hj => (ha j hj).trans (by decide)) hi
theorem image_spec {P : Params} {m} {A : Matrix P} (hm : IsMatrix m A) (v : Slice SignedPoly) {X} (hv : Holds (P.l + P.k) v.val X)
    (hX : Within (256 * (P.l + P.k)) (2 ^ 19) X) : piece.image m v ⦃ r => Same r (packQ (image A X)) ∧ r.length = 736 * P.k ⦄ := by
  have big := usize_big
  have ⟨ek, el, k8, l7, _⟩ := hm
  unfold piece.image
  simp only [wipe.Wiped.new, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have lv : v.len.val = P.l + P.k := by simpa using hv.1
  refine spec_bind (key_part_spec v hv _ lv.le) fun w hw => ?_
  rw [lv] at hw
  have small : Within (256 * (P.l + P.k)) (2 ^ 19) (X · >>> (10 : ℕ)) := fun p hp => by
    have := hX p hp
    simp only [Int.shiftRight_eq_div_pow, abs_le] at this ⊢
    omega
  refine spec_bind (piece_lift_spec w.deref (by simpa using hw) small) fun s ⟨ls, hs⟩ => ?_
  have ls' : s.val.length = P.l + P.k := ls
  step as ⟨t0, _, l0⟩
  · exact clone_poly _ (fun _ => rfl) _
  step as ⟨n, hn⟩
  step as ⟨o, _, lo⟩
  have lo : o.val.length = 736 * P.k := by rw [← ek, ← hn]; exact lo
  step as ⟨s2, h2, l2⟩
  have l2 : s2.val.length = P.l := el ▸ l2
  have l0 : t0.val.length = P.k := ek ▸ l0
  have g2 (l) (hl : l < P.l) : s2.val[l]! = s.val[l]! := by
    rw [h2, List.slice_zero_j, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (el ▸ hl)]
  refine spec_bind (Mldsa.times_spec m A s2 t0.slice hm ⟨l2.ge, fun l hl => g2 l hl ▸ (hs l (by omega)).1⟩ l0.ge) fun t ⟨rt, ht, st⟩ => ?_
  have et : vq t.val P.k = A.times (X · >>> (10 : ℕ)) := by
    have : vq s2.val P.l = modq (polys P.l (X · >>> (10 : ℕ))) := Mldsa.vq_ext fun l hl => by
      rw [g2 l hl, (hs l (by omega)).2]; simp only [modq, polys, Vector.getElem_map, Vector.getElem_ofFn]
    rw [ht, Matrix.times, this]
  have lt : t.val.length = P.k := st.1.trans l0
  let F : Rq → Bytes := fun w => simpleBitPack (w.map fun e => (e.val : ℤ)) (2 ^ 23 - 1)
  unfold piece.image_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec Poly × alloc.vec.Vec U8) => z.1.val.length = P.k ∧ (∀ l, k ≤ l → z.1.val[l]! = t.val[l]!) ∧
    Mldsa.Written z.2.val o.val 0 (((image A X).toList.take k).flatMap F)) _ _ _ _ (by simp)
    ⟨lt, fun _ _ => rfl, Mldsa.Written.nil _ (Nat.zero_le _)⟩ ?_ ?_
  · rintro l it it' ⟨u, out⟩ hl en ⟨a1, a2, a3⟩
    have hl : l.val < P.k := ek ▸ hl
    have lo' : out.val.length = 736 * P.k := a3.length.trans lo
    unfold nextOf at en
    dsimp only at a1 a2 a3
    simp only [piece.image_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨a, back, ha, hback⟩
    step as ⟨j, hj⟩
    rw [el] at hj
    step as ⟨a', ha'⟩
    have e1 : a = t.val[l.val]! := by rw [← a2 _ le_rfl, ha, getElem!_pos]
    have e2 : a' = s.val[P.l + l.val]! := by rw [ha', getElem!_pos s.val _ (by omega)]; simp only [hj]
    refine spec_bind (Mldsa.add_assign_spec a a' (e1 ▸ rt.2 _ hl) (e2 ▸ (hs _ (by omega)).1)) fun c ⟨rc, hc⟩ => ?_
    have eb : (back c).val = u.val.set l.val c := by rw [hback, alloc.vec.Vec.set_val_eq]
    have lb : l.val < (back c).val.length := by rw [eb, List.length_set]; omega
    step as ⟨c', hc'⟩
    have ec : c' = c := by rw [hc']; simp only [eb, List.getElem_set_self]
    step as ⟨i1, h1⟩
    refine spec_bind (pack_row c' (ec ▸ rc) out.slice i1 (by show _ ≤ out.val.length; omega)) fun s1 w1 => ?_
    have er : rq c' = (image A X)[l.val] := by
      rw [ec, hc, e1, e2, (hs _ (by omega)).2, ← Mldsa.vq_getElem _ P.k _ hl, et]
      simp only [image, add, modq, polys, Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn]
      congr 3; funext j; congr 2; omega
    refine (spec_ok _).2 ⟨_, rfl, by rw [eb, List.length_set]; exact a1, fun m hm => ?_, ?_⟩
    · show (back c).val[m]! = _
      rw [eb, vec_set_get _ _ _ _ (by omega), if_neg (by omega), a2 m (by omega)]
    · rw [Mldsa.take_succ_flatMap _ _ _ hl]
      exact a3.append (er ▸ w1) (by rw [Mldsa.length_take_flatMap _ F (fun _ => pack_length _) _ hl.le]; omega)
  · rintro it it' ⟨u, out⟩ en ⟨-, -, a3⟩
    unfold nextOf at en
    simp only [piece.image_loop.body, en, bind_tc_ok]
    rw [ek] at a3
    have whole := a3.whole (by rw [Mldsa.length_take_flatMap _ F (fun _ => pack_length _) _ le_rfl]; exact lo.symm)
    rw [List.take_of_length_le (by simp)] at whole
    exact (spec_ok _).2 ⟨_, rfl, whole.trans (packQ_eq _).symm, a3.length.trans lo⟩
/-- What a load leaves in memory forms the piece and its key part. -/
theorem form_spec (h : IsRow gx.row ρ) (y : recover.Piece) {X} (hv : Holds (ρ.l + ρ.k) y.x.val X)
    (hX : Within (256 * (ρ.l + ρ.k)) (2 ^ 19) X) : recover.Piece.parts y gx ⦃ (IsFormed ρ · ⟨X, (X · >>> (10 : ℕ))⟩) ⦄ := by
  have big := usize_big
  have hk := h.sizes.k
  have lx : y.x.val.length = ρ.l + ρ.k := hv.1
  unfold recover.Piece.parts
  dsimp only
  step as ⟨o, _, lo⟩
  · exact clone_poly _ (fun _ => rfl) _
  have lo : o.val.length = ρ.l + ρ.k := by simpa [lx] using lo
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = 256 * (ρ.l + ρ.k) := by simpa [lx] using hn
  refine spec_bind (Pₘ := fun r => Holds (ρ.l + ρ.k) r.val X) ?_ fun rest hr => ?_
  · unfold recover.Piece.parts_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec (Array I64 256#usize)) => r.val.length = ρ.l + ρ.k ∧
      ∀ p < k, ((r.val[p / 256]!).val[p % 256]!).val = X p) _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
    · rintro p it it' r hp en ⟨a1, a2⟩
      unfold nextOf at en
      simp only [recover.Piece.parts_loop.body, en, bind_tc_ok, lift]
      step as ⟨i, hi⟩
      refine spec_bind (Basics.vec_index _ i (by omega)) fun a ha => ?_
      step as ⟨j, hj⟩
      refine spec_bind (Basics.array_index a j (by show _ < 256; omega)) fun w hw => ?_
      step as ⟨i', hi'⟩
      step as ⟨b, back, hb, hback'⟩
      have hback (c) : (back c).val = r.val.set i'.val c := by rw [hback', alloc.vec.Vec.set_val_eq]
      have hb : b = r.val[i'.val]! := by rw [hb, getElem!_pos]
      step as ⟨j', hj'⟩
      step as ⟨c, hc⟩
      refine ⟨_, rfl, by rw [hback, List.length_set, a1], fun k hk => ?_⟩
      rw [hback, vec_set_get _ _ _ _ (by omega), hi']
      split_ifs with e
      · rw [hc, Mldsa.set_get _ _ _ _ (show j'.val < 256 by omega), hj']
        split_ifs with e'
        · rw [show k = p.val by omega, ← hv.2 _ (by omega), ← hi, ← hj, ← ha, ← hw]; simp
        · rw [hb, hi', ← e, a2 k (by omega)]
      · exact a2 k (by omega)
    · rintro it it' r en ⟨a1, a2⟩
      unfold nextOf at en
      simp only [recover.Piece.parts_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, hn ▸ a2⟩
  refine spec_bind (l1_spec h) fun l hl => ?_
  refine spec_bind (key_part_spec _ (by simpa using hv) l (by omega)) fun w hw => (spec_ok _).2 ⟨hr, hl ▸ hw, fun p hp => ?_, fun p hp => ?_⟩
  · have := hX p hp
    have := h.sizes.den.1
    dsimp only
    constructor
    · push_cast at *; nlinarith [show (1 : ℤ) ≤ ρ.den by exact_mod_cast this]
    · push_cast at *; omega
  · have := hX p (by omega)
    simp only [Int.shiftRight_eq_div_pow, abs_le] at this ⊢
    omega
end Refine.RimeEarned.FixedSet
