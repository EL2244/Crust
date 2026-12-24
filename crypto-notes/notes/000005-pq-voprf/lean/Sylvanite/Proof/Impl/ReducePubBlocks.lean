import Sylvanite.Proof.Impl.ReducePubRepl
import Sylvanite.Proof.Impl.ReduceSimLoops
import Sylvanite.Proof.Impl.ProtoKeys1
/-! publish.rs: the entries for the streams of `A`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Reduce
open Cost Hash Sampler
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

def blockOf (l : List Word) (j : ℕ) : Block := fun i => l.getD (j * 17 + i) 0

omit [Hashing 𝒪] in
theorem block_at_spec (c : Slice U64) (o : Usize) (j : ℕ) (ho : o.val = 17 * j)
    (hl : o.val + 17 ≤ c.val.length) :
    publish.block_at c o ⦃ b => blockV b = blockOf (wordsV c.val) j ⦄ := by
  have := c.property
  unfold publish.block_at publish.block_at_loop
  refine WP.spec_mono (B.count_loop _ 17 (fun i (b : Array U64 17#usize) =>
    ∀ n < i, b.val[n]! = c.val[o.val + n]!) _ (by simp) ?_ ?_) fun b hb => funext fun i => ?_
  · intro b i hi hI
    unfold publish.block_at_loop.body
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨i1, h1⟩
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨i3, h3⟩
    refine ⟨_, _, rfl, h3, fun n hn => ?_⟩
    have lb : b.val.length = 17 := by simp
    by_cases e : n = i.val
    · subst e; simp [ha, hx, h1, lb, hi, show o.val + i.val < c.val.length by omega]
    · rw [← hI n (by omega), ha]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
  · intro b i hi
    unfold publish.block_at_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]
  · have : o.val + i.val < c.val.length := by omega
    rw [blockV, hb i i.2, blockOf, show j * 17 + i.val = o.val + i.val by omega]
    simp [wordsV, this]

/-- The string of block `j` of stream `e`. -/
def aIn (C : Consts P) (ρ : Digest) (e j : ℕ) : List Byte :=
  streamIn (tg C.id 0x10 0) ρ (BitVec.ofNat 64 e) (BitVec.ofNat 64 j)

theorem cast_bv (e : Usize) : U64.bv (UScalar.cast .U64 e) = BitVec.ofNat 64 e.val := by
  have e1 : (UScalar.cast .U64 e).val = e.val := by simp
  rw [← e1]; exact (BitVec.ofNat_toNat ..).symm.trans rfl ▸ (BitVec.setWidth_eq _).symm

omit [Hashing 𝒪] in
theorem push_blocks_spec (h : Ctx.WF cx C) (rho) (e : Usize) (w : Slice U64)
    (out : alloc.vec.Vec Entry) (hw : w.val.length ≤ 2 ^ 19) (ho : out.val.length ≤ 2 ^ 24) :
    publish.push_blocks cx rho e w out ⦃ r => Pushed out r ((List.range (w.val.length / 17)).map
      fun j => (aIn C (digestV rho) e.val j, blockOf (wordsV w.val) j)) ⦄ := by
  have um := usize_max_ge
  unfold publish.push_blocks publish.push_blocks_loop
  refine B.count_loop _ (w.val.length / 17) (fun i r => Pushed out r ((List.range i).map
      fun j => (aIn C (digestV rho) e.val j, blockOf (wordsV w.val) j))) _ ⟨[], by simp⟩ ?_ ?_
  · intro r j hj hI
    unfold publish.push_blocks_loop.body
    step as ⟨n, hn⟩
    rw [if_pos (by scalar_tac)]
    simp only [lift, bind_tc_ok]
    step with tag_spec h as ⟨tw, ht⟩
    step with string_spec tw rho.to_slice
      (Array.make 2#usize [UScalar.cast .U64 e, UScalar.cast .U64 j]).to_slice (by simp) as ⟨v, hv, lv⟩
    step as ⟨i6, h6⟩
    step with block_at_spec w i6 j.val h6 (by omega) as ⟨a, ha⟩
    have := hI.len
    simp only [List.length_map, List.length_range] at this
    step as ⟨r1, hr1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, ?_⟩
    rw [List.range_succ, List.map_append]
    refine hI.trans (Pushed.one hr1 (Prod.ext (hv.trans ?_) ha) (by rw [lv]; simp))
    rw [ht, key_slice_val, wordsV_digest, key_slice_val, show tags.X_A.val = 0x10 by simp [tags.X_A]]
    simp only [Array.make_val, wordsV, List.map, cast_bv]
    rfl
  · intro r j hj
    unfold publish.push_blocks_loop.body
    obtain ⟨n, e1, hn⟩ := WP.spec_imp_exists (Usize.div_spec w.len (y := 17#usize) (by simp))
    simp only [e1, bind_tc_ok]
    rw [if_neg (by scalar_tac)]

/-- The entries `es` turn stream `e` into `r`. -/
def Turns (O : List Byte → Block) (C : Consts P) (ρ : Digest) (e : ℕ) (r : Strm C.B) (es : List (List Byte × Block)) : Prop :=
  (∀ x ∈ es, ∃ j : Fin C.B, x = (aIn C ρ e j, r j)) ∧
    ∀ j : Fin C.B, (aIn C ρ e j, r j) ∈ es ∨ r j = O (aIn C ρ e j)

theorem push_entry_spec (h : Ctx.WF cx C) (rho) (a : Slice U64) {A : P.MatA} (ha : MatVals h.rg a.val A)
    (e : Usize) (i j : Fin P.n) (he : e.val = i * P.n + j) (out : alloc.vec.Vec Entry)
    (ho : out.val.length ≤ 2 ^ 24) :
    publish.push_entry cx rho a e out ⦃ r => ∃ l, Pushed out r l ∧ l.length ≤ 15421 ∧
      Turns 𝒪 C (digestV rho) e.val (replStrm C (A i j) (C.strm 𝒪 0x10 (digestV rho) e.val)) l ⦄ := by
  have um := usize_max_ge
  obtain ⟨s1, s2, -⟩ := h.num.small
  have dg := h.num.deg
  have lt : e.val < P.n * P.n := by rw [he]; exact (finProdFinEquiv (i, j)).2.trans_eq' (by simp; ring)
  have b1 : e.val * P.N + P.N ≤ P.n * P.n * P.N := blk_le lt
  have b2 : P.n * P.n * P.N ≤ 16 * 16 * 1024 := Nat.mul_le_mul (Nat.mul_le_mul s2 s2) s1
  have la := ha.len
  unfold publish.push_entry
  step with key_umul e cx.s.deg (e.val * P.N) (by rw [dg]) (by omega) as ⟨i0, h0⟩
  have : P.n * P.n ≤ 256 := Nat.mul_le_mul s2 s2
  step as ⟨i1, h1⟩
  step with key_umul i1 cx.s.deg (e.val * P.N + P.N) (by rw [dg, h1]; ring) (by omega) as ⟨i2, h2⟩
  step as ⟨t, ht, lt'⟩
  have lt1 : t.val.length = P.N := by simp only [Slice.length] at lt'; omega
  have gt : ∀ u < P.N, t.val[u]! = a.val[e.val * P.N + u]! := fun u hu => by
    rw [ht, h0, h2]; simp [List.slice, List.getElem!_eq_getElem?_getD, hu]
  have bd : Bd P.q t.val := fun u hu => by rw [gt u (by omega)]; exact ha.red _ (by omega)
  have ev : t.val.map (·.val) = vals C (A i j) := by
    refine List.ext_getElem (by simp [vals, lt1]) fun u h1 h2 => ?_
    have hu : u < P.N := by simpa [lt1] using h1
    have e1 : C.intt.symm (A i j) ⟨u, hu⟩ = vw P.q a.val (e.val * P.N + u) := by
      rw [he]; exact (congrFun (ha.eq i j) ⟨u, hu⟩).symm
    simp only [vals, List.getElem_map, List.getElem_ofFn, e1, vw, ← gt u hu]
    rw [ZMod.val_cast_of_lt (bd u (by omega)), getElem!_pos t.val u (by omega)]
  step with replace_spec h rho e t lt1 bd as ⟨w, w1, w2, w3, w4⟩
  step with push_blocks_spec h rho e w.deref out (by rw [deref_val]; omega) ho as ⟨r, hr⟩
  rw [deref_val] at hr
  refine ⟨_, hr, by simp; omega, ?_⟩
  set s := stream hashFn (tg C.id 0x10 0) (digestV rho) (BitVec.ofNat 64 e.val)
  have sw : ∀ n < C.B * 17, (C.strm 𝒪 0x10 (digestV rho) e.val).word n = s n := fun n hn => by
    have := strm_word C 𝒪 0x10 (digestV rho) (BitVec.ofNat 64 e.val) (n := n) (by omega)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have tk : (C.strm 𝒪 0x10 (digestV rho) e.val).take (C.B * 17) = rest s (C.B * 17) 0 := by
    refine List.ext_getElem (by simp [Strm.take, rest]) fun n h1 h2 => ?_
    simpa [Strm.take, rest] using sw n (by simpa [Strm.take] using h1)
  have lw : (wordsV w.val).length = w.val.length := length_wordsV _
  have ap : ∀ (b : Fin C.B) (u : Fin 17), replStrm C (A i j) (C.strm 𝒪 0x10 (digestV rho) e.val) b u =
      (wordsV w.val ++ rest s (C.B * 17) w.val.length).getD (b * 17 + u) 0 := fun b u => by
    rw [replStrm, tk, ← ev, w4]
  have lo : ∀ b : Fin C.B, b.val < w.val.length / 17 → blockOf (wordsV w.val) b =
      replStrm C (A i j) (C.strm 𝒪 0x10 (digestV rho) e.val) b := fun b hb => funext fun u => by
    rw [ap, List.getD_append _ _ _ _ (by omega)]; rfl
  refine ⟨fun x hx => ?_, fun b => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    have hb := List.mem_range.1 hb
    exact ⟨⟨b, by omega⟩, congrArg _ (lo ⟨b, by omega⟩ hb)⟩
  · by_cases hb : b.val < w.val.length / 17
    · exact .inl (List.mem_map.2 ⟨b, List.mem_range.2 hb, congrArg _ (lo b hb)⟩)
    · refine .inr (funext fun u => ?_)
      have b2 := b.2; have u2 := u.2
      rw [ap, List.getD_append_right _ _ _ _ (by omega), lw, rest, List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range', one_mul]
      rw [show w.val.length + (b.val * 17 + u.val - w.val.length) = b.val * 17 + u.val by omega]
      simp only [s, stream, flat, aIn, show (b.val * 17 + u.val) / 17 = b.val by omega]
      exact congrArg _ (Fin.ext (by simp))

theorem resample_spec (h : Ctx.WF cx C) (rho) (a : Slice U64) {A : P.MatA} (ha : MatVals h.rg a.val A)
    (R : Fin P.n × Fin P.n → Strm C.B) (hR : ∀ ij,
      replStrm C (A ij.1 ij.2) (C.strm 𝒪 0x10 (digestV rho) (ij.1 * P.n + ij.2)) = R ij) :
    publish.resample cx rho a ⦃ r => r.val.length ≤ 2 ^ 22 ∧ (∀ e ∈ r.val, e.1.val.length ≤ 2 ^ 24) ∧
      (∀ x ∈ r.val.map entV, ∃ ij, ∃ j : Fin C.B, x = (aIn C (digestV rho) (ij.1 * P.n + ij.2) j, R ij j)) ∧
      ∀ ij (j : Fin C.B), (aIn C (digestV rho) (ij.1 * P.n + ij.2) j, R ij j) ∈ r.val.map entV ∨
        R ij j = 𝒪 (aIn C (digestV rho) (ij.1 * P.n + ij.2) j) ⦄ := by
  have um := usize_max_ge
  have s2 := h.num.small.2.1
  have : P.n * P.n ≤ 256 := Nat.mul_le_mul s2 s2
  unfold publish.resample publish.resample_loop
  step with a_entries_spec h as ⟨n, hn⟩
  refine WP.spec_mono (B.count_loop _ n.val (fun m (r : alloc.vec.Vec Entry) =>
    r.val.length ≤ m * 15421 ∧ (∀ e ∈ r.val, e.1.val.length ≤ 2 ^ 24) ∧
    (∀ x ∈ r.val.map entV, ∃ ij, ∃ j : Fin C.B, x = (aIn C (digestV rho) (ij.1 * P.n + ij.2) j, R ij j)) ∧
    ∀ ij (j : Fin C.B), ij.1 * P.n + ij.2 < m →
      (aIn C (digestV rho) (ij.1 * P.n + ij.2) j, R ij j) ∈ r.val.map entV ∨
        R ij j = 𝒪 (aIn C (digestV rho) (ij.1 * P.n + ij.2) j)) _ (by simp) ?_ ?_) ?_
  · rintro r e he ⟨h1, h2, h3, h4⟩
    unfold publish.resample_loop.body
    rw [if_pos (by scalar_tac)]
    obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective (⟨e.val, hn ▸ he⟩ : Fin (P.n * P.n))
    have ee : e.val = i * P.n + j := by
      have := congrArg Fin.val hij; simp at this; rw [← this]; ring
    step with push_entry_spec h rho a ha e i j ee r (by omega) as ⟨r1, l, k0, k4, k5⟩
    obtain ⟨es, k1, k2, k3⟩ := k0
    step as ⟨e1, he1⟩
    subst k2
    rw [ee, hR (i, j)] at k5
    rw [List.length_map] at k4
    refine ⟨_, _, rfl, he1, by rw [k1, List.length_append]; omega,
      fun x hx => (List.mem_append.1 (k1 ▸ hx)).elim (h2 x) (k3 x), fun x hx => ?_, fun ij b hb => ?_⟩
    · rw [k1, List.map_append] at hx
      refine (List.mem_append.1 hx).elim (h3 x) fun hx => ?_
      obtain ⟨b, hb⟩ := k5.1 x hx
      exact ⟨(i, j), b, hb⟩
    · rw [k1, List.map_append, List.mem_append]
      by_cases c : ij.1 * P.n + ij.2 < e.val
      · exact (h4 ij b c).imp_left .inl
      · obtain rfl : ij = (i, j) := finProdFinEquiv.injective (Fin.ext (by
          have : ij.1 * P.n + ij.2 = i * P.n + j := by omega
          simp only [finProdFinEquiv_apply_val]; linarith))
        exact (k5.2 b).imp_left .inr
  · intro r e he
    unfold publish.resample_loop.body
    rw [if_neg (by scalar_tac)]
  · rintro r ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, h2, h3, fun ij j => h4 ij j ?_⟩
    have := (finProdFinEquiv ij).2
    rw [finProdFinEquiv_apply_val] at this
    rw [hn]; linarith

end Sylvanite.Impl.Reduce
