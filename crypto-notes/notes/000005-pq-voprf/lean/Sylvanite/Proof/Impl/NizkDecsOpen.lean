import Sylvanite.Proof.Impl.NizkDecsGamma
import Sylvanite.Proof.Impl.Grind
/-! The verifier's reading of the openings and its reconstruction of a leaf. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Impl.Merkle
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

theorem rawQuery_eq (dom : ℕ) (h : Digest) {n : ℕ} (hn : n < 2 ^ 32) (hB : B ≤ 2 ^ 64) :
    (rawQuery dom B h n).stream 0 = Raw.stream (((⟨dom, fun _ => none, fun _ _ => none, fun _ => []⟩ :
      Wire Unit Unit Unit).oracle B hashFn).xof (.query h n)) 0 :=
  (oracle_query_stream ⟨dom, _, _, _⟩ h hn hB).symm

theorem queries_raw (hp : Decs.WF q p B) (t : U64) (ht : t.bv = tag (Decs.dom p + 6) 0) (s : Dg) (nonce : U64) :
    transcript.queries t s nonce p.grind p.logn p.ell ⦃ r => (r.map fun v => idsV v.val) =
      if nonce.val < 2 ^ 32 then (rawQuery (Decs.dom p) B (digestV s) nonce.val).pos p.grind.val p.logn.val p.ell.val
      else none ⦄ := by
  have := hp.logn
  apply WP.spec_mono (Challenge.queries_spec t s nonce p.grind p.logn p.ell hp.grind (by omega))
  intro r hr
  refine hr.trans ?_
  split_ifs with hn
  · rw [Raw.pos, rawQuery_eq _ _ hn hp.blocks.2.2,
      Wire.run_query _ _ (Sampler.reads_queries _ _ _) hp.blocks.2.1 hp.blocks.2.2 hn, ht, Challenge.bv_ofNat]
  · rfl

theorem dtag_query (hp : Decs.WF q p B) :
    nizk_decs.dtag p tags.N_QUERY 0#usize ⦃ r => r.bv = tag (Decs.dom p + 6) 0 ⦄ := by
  have h6 : tags.N_QUERY.val = 6 := by unfold tags.N_QUERY; rfl
  have := dtag_spec hp tags.N_QUERY 0#usize (by omega) (by simp)
  rwa [h6] at this

/-- A section that holds a matrix. -/
theorem unpackM_spec (h : Zq.WF z q) (n : Usize) (pf : Slice U64) (off : Usize) {a b : ℕ} (e : n.val = a * b)
    (hn : a * b ≤ 2 ^ 24) (ho : off.val ≤ pf.length) :
    pack.unpack z.bits n z.q pf off ⦃ r => Option.Rel
      (fun (v : VecU) o => IsVec q (a * b) v.val fun t => ext2 o.1 (t / b) (t % b))
      r (secM q z.bits.val a b ((wordsV pf.val).drop off.val)) ⦄ := by
  apply WP.spec_mono (unpackF_spec h n pf off (e ▸ hn) ho)
  unfold secM
  revert e
  generalize n.val = N
  rintro rfl r hr
  generalize secF q z.bits.val (a * b) _ = u at hr
  cases hr with
  | none => exact .none
  | some hv =>
    refine .some (hv.1.congr fun t ht => ?_)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
    rw [← ext0_prod _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (Nat.mod_lt _ hb), Nat.div_add_mod']

theorem cut_mat (v : VecU) (a b : Usize) {M : ℕ → ℕ → ZMod q}
    (hv : IsVec q (a.val * b.val) v.val fun t => M (t / b.val) (t % b.val)) :
    nizk_vec.cut v.deref 0#usize a b ⦃ o => IsMat q a.val b.val o.val M ⦄ := by
  apply WP.spec_mono (cut_spec v.deref 0#usize a b ((val_deref _).symm ▸ hv) (by simp))
  refine fun o ho => ho.congr fun i _ j hj => ?_
  have : 0 < b.val := by omega
  simp [Nat.add_comm (i * _), Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

variable [Fact q.Prime] {ι : Type} [Fintype ι] {n η d : ℕ}

omit [Fact q.Prime] [Fintype ι] in
theorem read_opened_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (ix : ι ≃ Fin n) (hn : p.nr.val = n)
    (hη : p.eta.val = η) (hd : p.d1.val = d + 1) {l no : ℕ} (hl : p.ell.val = l) (hno : p.nopen.val = no)
    (pf : Slice U64) (on : Usize) (h1 s : Dg) (h6 : num(digestWords) ≤ pf.length) (ho : on.val < pf.length) :
    nizk_decs.read_opened z p pf on h1 s ⦃ r => Option.Rel
      (fun o (x : List ℕ × (Fin l → Fin no → ZMod q) × (Fin η → Fin (d + 1) → ZMod q) × (Fin η → ι → ZMod q)) =>
        OpenedRep p.logn.val ix o x.1 x.2.1 x.2.2.1 x.2.2.2) r
      ((if pf.val[on.val]!.val < 2 ^ 32 then
          (rawQuery (Decs.dom p) B (digestV s) pf.val[on.val]!.val).pos p.grind.val p.logn.val l else none).bind fun S =>
        (secM q z.bits.val l no ((wordsV pf.val).drop (on.val + 1))).bind fun cols =>
        (secM q z.bits.val η (d + 1) ((wordsV pf.val).drop num(digestWords))).bind fun C =>
        ((rawChal (Decs.dom p) B 0 (digestV h1)).mat q z.bits.val η ix).map fun Γ => (S, cols.1, C.1, Γ)) ⦄ := by
  subst hη hno
  unfold nizk_decs.read_opened params.HW
  have hb := usize_big
  have hpf : pf.length ≤ Usize.max := by scalar_tac
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have hd1 : p.d1.val ≤ 2 ^ 14 := hp.d1.2.trans (Nat.pow_le_pow_right (by omega) (by have := hp.lc; have := hp.logn; omega))
  have m1 : p.ell.val * p.nopen.val ≤ 2 ^ 8 * 2 ^ 12 := Nat.mul_le_mul hp.ell.2 (r1.trans r2)
  have m2 : p.eta.val * p.d1.val ≤ 2 ^ 8 * 2 ^ 14 := Nat.mul_le_mul r3 hd1
  step with dtag_query hp as ⟨t, ht⟩
  step with sidx as ⟨x, hx⟩
  step with queries_raw hp t ht as ⟨o, ho⟩
  rw [← hx, ← hl, ← ho]
  cases o with
  | none => simp
  | some pos =>
    have hS : pos.val.length = l ∧ ∀ x ∈ pos.val, x.val < 2 ^ p.logn.val := by
      split_ifs at ho
      · obtain ⟨-, a, b⟩ := Raw.pos_some ho.symm
        exact ⟨by simpa [idsV, hl] using a, fun y hy => b _ (List.mem_map_of_mem hy)⟩
      · simp at ho
    subst hl
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with unpackM_spec (a := p.ell.val) (b := p.nopen.val) h i2 pf i3 e2 (by omega) (by omega) as ⟨o1, ho1⟩
    rw [e3] at ho1
    simp only [Option.map_some, Option.bind_some]
    generalize secM q z.bits.val p.ell.val p.nopen.val _ = u at ho1
    cases ho1 with
    | none => simp
    | some hc =>
      step as ⟨i4, e4⟩
      step with unpackM_spec (a := p.eta.val) (b := d + 1) h i4 pf num(digestWords)#usize (by rw [← hd]; exact e4) (by rw [← hd]; omega) h6
        as ⟨o2, ho2⟩
      simp only [Option.bind_some]
      change Option.Rel _ _ (secM q z.bits.val p.eta.val (d + 1) (List.drop num(digestWords) _)) at ho2
      generalize secM q z.bits.val p.eta.val (d + 1) _ = u at ho2
      cases ho2 with
      | none => simp
      | some hC =>
        step with gamma_rows_spec h hp ix hn rfl as ⟨o3, ho3⟩
        simp only [Option.bind_some]
        generalize Raw.mat q z.bits.val p.eta.val ix _ = u at ho3
        cases ho3 with
        | none => simp
        | some hG =>
          step with cut_mat _ p.ell p.nopen hc as ⟨v, hv⟩
          step with cut_mat _ p.eta p.d1 (by rw [hd]; exact hC) as ⟨v1, hv1⟩
          exact .some ⟨rfl, hS.1, hS.2, hv, hv1.cast rfl hd, hG⟩

theorem ofFn_eq_range {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) : List.ofFn f = (List.range n).map (ext0 f) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [ext0_fin f (by simpa using h1)]

theorem derive_leaf_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (ix : ι ≃ Fin n) (hn : p.nr.val = n)
    (hη : p.eta.val = η) (hd : p.d1.val = d + 1) (o : nizk_decs.Opened) {l no S} {cols : Fin l → Fin no → ZMod q}
    {C : Polys (ZMod q) η d} {Γ} (ho : OpenedRep p.logn.val ix o S cols C Γ) (x : Usize) (hx : x.val < 2 ^ p.logn.val)
    (pw col : Slice U64) {y : ZMod q} (hw : IsVec q (d + 1) pw.val fun j => y ^ j) {f : ι → ZMod q}
    (hc : IsVec q n col.val (ext0 fun i => f (ix.symm i))) :
    nizk_decs.derive_leaf z p o x pw col ⦃ r => digestV r =
      hLeaf (Decs.dom p) (2 ^ p.logn.val + x.val) (encLeaf z.bits.val ix (fillLeaf Γ C y f)) ⦄ := by
  unfold nizk_decs.derive_leaf
  have hb := usize_big
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have hN := hp.logn
  have hd1 : p.d1.val ≤ 2 ^ 14 := hp.d1.2.trans (Nat.pow_le_pow_right (by omega) (by have := hp.lc; omega))
  have h16 : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hN
  have h2 : tags.N_LEAF.val = 2 := by unfold tags.N_LEAF; rfl
  step with dots_spec h _ p.eta pw ((val_deref _).symm ▸ ho.cm) hw (by omega) le_rfl (by omega) as ⟨v, hv⟩
  step with dots_spec h _ p.eta col ((val_deref _).symm ▸ ho.gm) hc (by omega) le_rfl (by omega) as ⟨v1, hv1⟩
  step with nvsub_spec h _ _ ((val_deref _).symm ▸ hv) ((val_deref _).symm ▸ hv1) as ⟨m, hm⟩
  step with to_vec_u64 as ⟨a, ha⟩
  have := hc.len; have := hm.len
  step with extend_u64 as ⟨a1, ha1⟩
  · simp only [ha, val_deref]; omega
  step with Merkle.shl_spec p.logn (by omega) as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with dtag_spec hp as ⟨t, ht⟩
  have hA := hc.append hm
  rw [← ha, ← val_deref m, ← ha1, ← val_deref a1, hη] at hA
  step with packedF_spec h _ hA as ⟨w, hw1, hw2⟩
  step as ⟨r, hr⟩
  rw [hr, ht, h2, hi1, hi, val_deref, hw1, hLeaf, encLeaf, ofFn_eq_range, ofFn_eq_range, List.range_add,
    List.map_append, List.map_map]
  congr 3
  · exact List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi)
  · refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp, add_lt_iff_neg_left, Nat.not_lt_zero, if_false, Nat.add_sub_cancel_left]
    rw [ext0_fin _ hj, fillLeaf]
    dsimp only
    congr 1
    · rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Finset.sum_range]
      exact Finset.sum_congr rfl fun c _ => by rw [ext2_fin _ hj c.2, Polynomial.eval_monomial]
    · rw [Finset.sum_range, ← ix.symm.sum_comp]
      exact Finset.sum_congr rfl fun c _ => by rw [ext2_fin _ hj c.2, ext0_fin _ c.2]

end Sylvanite.Impl
