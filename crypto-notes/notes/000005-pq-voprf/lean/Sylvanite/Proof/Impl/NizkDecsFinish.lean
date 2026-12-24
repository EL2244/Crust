import Sylvanite.Proof.Impl.NizkDecsOpen
/-! The prover's last step: nonce, opened columns, siblings. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Impl.Merkle
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

theorem open_columns_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (rows : Slice VecU) (pos : Slice Usize) {r M}
    (hM : IsMat q r p.d1.val rows.val M) (hr : p.nopen.val ≤ r) (hl : pos.val.length ≤ 2 ^ 8) :
    nizk_decs.open_columns z p rows pos ⦃ o => IsVec q (pos.val.length * p.nopen.val) o.val fun t =>
      ∑ c ∈ range p.d1.val, M (t % p.nopen.val) c *
        nttPoint p.logn.val (p.psi.val : ZMod q) (pos.val[t / p.nopen.val]!).val ^ c ⦄ := by
  unfold nizk_decs.open_columns
  have hb := usize_big
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have hd1 : p.d1.val ≤ 2 ^ 14 := hp.d1.2.trans (Nat.pow_le_pow_right (by omega) (by have := hp.lc; have := hp.logn; omega))
  have m1 : pos.val.length * p.nopen.val ≤ 2 ^ 8 * 2 ^ 12 := Nat.mul_le_mul hl (r1.trans r2)
  step as ⟨i1, e1⟩
  unfold nizk_decs.open_columns_loop
  apply loop.spec_decr_nat (fun (x : VecU × Usize) => pos.val.length - x.2.val)
    (fun x => x.2.val ≤ pos.val.length ∧ IsVec q (x.2.val * p.nopen.val) x.1.val fun t =>
      ∑ c ∈ range p.d1.val, M (t % p.nopen.val) c *
        nttPoint p.logn.val (p.psi.val : ZMod q) (pos.val[t / p.nopen.val]!).val ^ c)
  · rintro ⟨out, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_decs.open_columns_loop.body
    dsimp only
    split
    · have hi : i.val < pos.val.length := by scalar_tac
      step with sidx as ⟨x, hx⟩
      step with point_powers_spec h hp as ⟨pw, hpw⟩
      step with dots_spec h rows p.nopen _ hM ((val_deref _).symm ▸ hpw) hr le_rfl (by omega) as ⟨v, hv⟩
      have := h2.len; have := hv.len
      have m2 : (i.val + 1) * p.nopen.val ≤ pos.val.length * p.nopen.val := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at m2
      step with extend_u64 as ⟨o, ho⟩
      · simp only [val_deref]; omega
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, val_deref, hj, Nat.add_mul, Nat.one_mul]
      refine h2.extend hv fun t ht => ?_
      have : 0 < p.nopen.val := by omega
      simp [hx, Nat.add_comm (i.val * _), Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
    · have : i.val = pos.val.length := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

section
variable {St Wit Coins Msg Part Leaf X D : Type} (I : Iop St Wit Coins Msg Part Leaf X)
  (O : Oracle Id St Msg Leaf D X) (h : D)

theorem findNonce_some {r s n : ℕ} (h1 : s ≤ n) (h2 : n < s + r) (hn : I.grind (O.xof (.query h n)) = true)
    (hk : ∀ k < n, I.grind (O.xof (.query h k)) = false) :
    I.findNonce O h r s = some (n, O.xof (.query h n)) := by
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    change (if I.grind (O.xof (.query h s)) then some (s, O.xof (.query h s)) else I.findNonce O h r (s + 1)) = _
    rcases h1.eq_or_lt with rfl | hlt
    · rw [if_pos hn]
    · rw [hk s hlt, if_neg (by simp)]; exact ih hlt (by omega)

theorem findNonce_none {r s : ℕ} (hk : ∀ k < s + r, I.grind (O.xof (.query h k)) = false) :
    I.findNonce O h r s = none := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    change (if I.grind (O.xof (.query h s)) then some (s, O.xof (.query h s)) else I.findNonce O h r (s + 1)) = _
    rw [hk s (by omega), if_neg (by simp)]; exact ih fun k h => hk k (by omega)
end

theorem openFrom_lt {N : ℕ} (k : ℕ) (cur : List ℕ) (h : ∀ i ∈ cur, 2 ^ k ≤ i ∧ i < 2 * N) :
    ∀ j ∈ Sylvanite.Merkle.openFrom k cur, 1 ≤ j ∧ j < 2 * N := by
  induction k generalizing cur with
  | zero => simp [Sylvanite.Merkle.openFrom]
  | succ k ih =>
    intro j hj
    have : 0 < 2 ^ k := by positivity
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := Sylvanite.Merkle.mem_openLevel_fst hj
      have := h i hi
      unfold Sylvanite.Merkle.sibling
      split_ifs <;> omega
    · refine ih _ (fun i hi => ?_) j hj
      obtain ⟨a, ha, rfl⟩ := Sylvanite.Merkle.mem_openLevel_snd.1 hi
      have := h a ha
      omega

theorem flatMap_range_decs {α β : Type} [Inhabited β] (S : List β) (b : ℕ) (F : β → ℕ → α) :
    (S.flatMap fun x => (List.range b).map (F x)) =
      (List.range (S.length * b)).map fun t => F S[t / b]! (t % b) := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton S x ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul,
      List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun t ht => ?_
      rw [get_append, if_pos (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.1 ht))]
    · simp only [List.flatMap_singleton]
      refine List.map_congr_left fun t ht => ?_
      have ht := List.mem_range.1 ht
      have : 0 < b := by omega
      simp [Nat.add_comm (S.length * _), Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

variable [Fact q.Prime] {ι : Type} [Fintype ι] {n η d : ℕ} {St Msg : Type}

omit [Fintype ι] in
/-- `finish` appends `closeOf` to `head`. The opened rows are `emb a`, numbered by `ixo`. -/
theorem finish_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (ix : ι ≃ Fin n) (hn : p.nr.val = n)
    (hη : p.eta.val = η) (hd : p.d1.val = d + 1) {κ Wit Coins : Type} {no : ℕ} (hno : p.nopen.val = no)
    (ixo : κ ≃ Fin no) (emb : κ → ι) (hemb : ∀ a, (ix (emb a)).val = (ixo a).val)
    (c : Codec St Msg (Leaf (ZMod q) ι η) (κ → ZMod q)) (I : Iop St Wit Coins Msg (κ → ZMod q) (Leaf (ZMod q) ι η) (Raw B))
    (hc : c.dom = Decs.dom p) (hcp : c.encParts = encParts z.bits.val ixo) (hN : I.logN = p.logn.val)
    (hm : I.maxNonce = 2 ^ 32) (hg : I.grind = Raw.grind p.grind.val)
    (hpos : I.pos = Raw.pos p.grind.val p.logn.val p.ell.val) (hpart : ∀ v a, I.part v a = v.1 (emb a))
    (s : Dg) (rows : Slice VecU) {P M} (hR : RowsRep ix rows.val P (M : Polys (ZMod q) η d)) (tree : Slice Dg) {t}
    (ht : TreeRep p.logn.val tree.val t) (head : VecU) (hh : head.val.length ≤ 2 ^ 30) :
    nizk_decs.finish z p s rows tree head ⦃ r => r.map (fun v => wordsV v.val) =
      (closeOf c I (digestV s) (fun x => leafAt P M (nttPoint p.logn.val (p.psi.val : ZMod q) x)) t).map
        (wordsV head.val ++ ·) ⦄ := by
  unfold nizk_decs.finish closeOf
  have hb := usize_big
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have hL := hp.logn
  have hB := hp.blocks.2.2
  have hg' : ∀ (t : U64), t.bv = tag (Decs.dom p + 6) 0 → ∀ k < 2 ^ 32,
      (I.grind ((c.oracle B hashFn).xof (.query (digestV s) k)) = true ↔
        grindOk hashFn t.bv (digestV s) p.grind.val k) := fun t ht k hk => by
    have := hp.blocks.2.1
    rw [hg, Raw.grind, decide_eq_true_iff, Wire.stream_query _ _ (by omega) hB hk, grindOk, ht, hc]
  step with dtag_query hp as ⟨t0, ht0⟩
  step with Challenge.grind_spec t0 s p.grind hp.grind as ⟨o, ho⟩
  cases o with
  | none =>
    rw [findNonce_none I _ _ fun k hk => by
      have hk : k < 2 ^ 32 := by omega
      simpa using fun e => ho k hk ((hg' t0 ht0 k hk).1 e)]
    simp
  | some nonce =>
    obtain ⟨n1, n2, n3⟩ := ho
    rw [findNonce_some I _ _ (Nat.zero_le nonce.val) (by omega) ((hg' t0 ht0 _ n1).2 n2) fun k hk => by
      simpa using fun e => n3 k hk ((hg' t0 ht0 k (by omega)).1 e)]
    step with dtag_query hp as ⟨t1, ht1⟩
    step with queries_raw hp t1 ht1 as ⟨o1, ho1⟩
    rw [if_pos n1] at ho1
    rw [Option.bind_some, hpos, oracle_query_pos _ _ n1 hB, hc, ← ho1]
    cases o1 with
    | none => simp
    | some pos =>
      obtain ⟨-, a, b⟩ := Raw.pos_some ho1.symm
      have a : pos.val.length = p.ell.val := by simpa [idsV] using a
      have b' : ∀ x ∈ pos.val, x.val < 2 ^ p.logn.val := fun y hy => b _ (List.mem_map_of_mem hy)
      have hl := hp.ell.2
      step as ⟨h1, e1⟩
      step with open_columns_spec h hp rows pos.deref (hR.mat.cast rfl hd.symm) (by omega) (by simp; omega) as ⟨v, hv⟩
      have m1 : pos.val.length * p.nopen.val ≤ 2 ^ 8 * 2 ^ 12 := Nat.mul_le_mul (by omega) (r1.trans r2)
      have hbits : 1 ≤ z.bits.val ∧ z.bits.val ≤ 48 := by
        have := h.bits_lo; have := h.bits_hi; have := h.lt48; have := h.pos
        constructor
        · by_contra hc; have : z.bits.val = 0 := by omega
          have := (Fact.out : q.Prime).two_le
          simp_all
        · by_contra hc
          have : 2 ^ 48 ≤ 2 ^ (z.bits.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      simp only [val_deref] at hv
      have hvl := hv.len
      have m2 : packedWords z.bits.val v.val.length ≤ 2 ^ 20 := by
        have : v.val.length * z.bits.val ≤ 2 ^ 20 * 48 := Nat.mul_le_mul (by omega) hbits.2
        unfold packedWords; omega
      have l1 : h1.val.length = head.val.length + 1 := by simp [e1]
      step with Pack.pack_spec z.bits v.deref h1 hbits.1 (by omega) (by rw [val_deref]; exact hv.bd.mono h.bits_hi.le)
        (by simp only [Slice.length, alloc.vec.Vec.length, val_deref]; omega) as ⟨e, h2, e2, e3⟩
      rw [val_deref] at e3
      have l2 : e.length = packedWords z.bits.val v.val.length := by
        simpa [pack, digitsN] using congrArg List.length e3
      have m3 : pos.val.length * p.logn.val ≤ 2 ^ 8 * 16 := Nat.mul_le_mul (by omega) hL
      step with open_spec tree p.logn pos.deref h2 (by omega) ht.1 (by rw [val_deref]; exact b')
        (by simp only [val_deref, e2, List.length_append]; omega) as ⟨h3, e4⟩
      simp only [Option.map_some, e4, val_deref, e2, e1, Option.some.injEq]
      have ew := wordsV_packed h hv e3
      have es : Sylvanite.Merkle.siblings p.logn.val (treeV tree.val) (idsV pos.val) =
          Sylvanite.Merkle.siblings p.logn.val t (idsV pos.val) := by
        refine List.map_congr_left fun j hj => ?_
        have := openFrom_lt (N := 2 ^ p.logn.val) _ _ (fun i hi => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
          have := b x hx
          omega) j hj
        exact ht.2 j this.1 this.2
      rw [es, hN, hcp]
      have ec : encParts z.bits.val ixo ((idsV pos.val).map fun i =>
          I.part (leafAt P M (nttPoint p.logn.val (p.psi.val : ZMod q) i))) = wordsV e := by
        rw [ew, encParts, idsV, List.map_map, List.flatMap_map]
        congr 1
        rw [← flatMap_range_decs pos.val p.nopen.val fun x i => ∑ c ∈ range p.d1.val,
          (if h : i < n then (P (ix.symm ⟨i, h⟩)).coeff c else ext0 (ext0 M (i - n)) c) *
            nttPoint p.logn.val (p.psi.val : ZMod q) x.val ^ c]
        refine List.flatMap_congr fun x _ => ?_
        rw [ofFn_eq_range, hno]
        refine List.map_congr_left fun i hi => ?_
        have hi := List.mem_range.1 hi
        have hi' : i < n := by omega
        have : ix.symm ⟨i, hi'⟩ = emb (ixo.symm ⟨i, hi⟩) := by
          rw [Equiv.symm_apply_eq]; ext; simp [hemb]
        simp only [ext0_fin _ hi, Function.comp, hpart, leafAt, dif_pos hi', this, hd]
        exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hR.deg _)) _
      rw [ec]
      simp [wordsV]

end Sylvanite.Impl
