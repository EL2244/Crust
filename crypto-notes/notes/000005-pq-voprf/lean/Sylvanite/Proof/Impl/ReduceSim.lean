import Sylvanite.Proof.Impl.ReduceSimLoops
import Sylvanite.Proof.Impl.ReduceSimMath
/-! `simulate` computes the simulator of the key proof. -/
open Aeneas Aeneas.Std Result sylvanite_core sylvanite_reduce Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk B Impl.Merkle

section
variable {St Msg Leaf : Type} (w : Wire St Msg Leaf) {B : ℕ}
theorem enc_absorb {i m ws} (h) (hi : i < 2 ^ 32) (hm : w.msg i m = some ws) :
    w.enc (B := B) ⟨.inl (.absorb i h m), ()⟩ = hashIn (tag (w.dom + 4) i) (List.ofFn h ++ ws) := by
  simp only [Wire.enc, Wire.str, Wire.hashStr, if_pos hi, hm]; rfl
theorem enc_node {i} (a b) (hi : i < 2 ^ 32) : w.enc (B := B) ⟨.inl (.node i a b), ()⟩ =
    hashIn (tag (w.dom + 3) i) (List.ofFn a ++ List.ofFn b) := by
  simp only [Wire.enc, Wire.str, Wire.hashStr, if_pos hi]; rfl
theorem enc_leaf {i} (v) (hi : i < 2 ^ 32) : w.enc (B := B) ⟨.inl (.leaf i v), ()⟩ =
    hashIn (tag (w.dom + 2) i) (w.leaf v) := by
  simp only [Wire.enc, Wire.str, Wire.hashStr, if_pos hi]; rfl

theorem mem_setCalls {Wit Coins Part X} (I : Iop St Wit Coins Msg Part Leaf X) (hN : I.logN ≤ 16) {td hs h₀ m₀ m₁ m₂ lv S w₀ w₁ w₂}
    (hS : ∀ i ∈ S, i < 2 ^ I.logN) (e₀ : w.msg 0 m₀ = some w₀) (e₁ : w.msg 1 m₁ = some w₁)
    (e₂ : w.msg 2 m₂ = some w₂) (x) :
    x ∈ [setTo (hashIn (tag (w.dom + 1) 0) (List.ofFn h₀ ++ List.ofFn (td 1))) (hs 0)] ++
      [setTo (hashIn (tag (w.dom + 4) 0) (List.ofFn (hs 0) ++ w₀)) (hs 1)] ++
      [setTo (hashIn (tag (w.dom + 4) 1) (List.ofFn (hs 1) ++ w₁)) (hs 2)] ++
      [setTo (hashIn (tag (w.dom + 4) 2) (List.ofFn (hs 2) ++ w₂)) (hs 3)] ++
      ((List.range (2 ^ I.logN - 1)).map fun j => setTo (hashIn (tag (w.dom + 3) (j + 1))
        (List.ofFn (td (2 * (j + 1))) ++ List.ofFn (td (2 * (j + 1) + 1)))) (td (j + 1))) ++
      (S.map fun x => setTo (hashIn (tag (w.dom + 2) (2 ^ I.logN + x)) (w.leaf (lv x))) (td (2 ^ I.logN + x))) ↔
    ∃ q d, I.SetCalls td hs h₀ m₀ m₁ m₂ lv S q d ∧ x = setTo (w.enc (B := B) ⟨.inl q, ()⟩) d := by
  have pn : 2 ^ I.logN ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hN
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, or_assoc]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨_, _, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), by rw [enc_absorb w _ (by omega) e₀]⟩
    · exact ⟨_, _, .inr (.inr (.inl ⟨rfl, rfl⟩)), by rw [enc_absorb w _ (by omega) e₁]⟩
    · exact ⟨_, _, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), by rw [enc_absorb w _ (by omega) e₂]⟩
    · exact ⟨_, _, .inr (.inr (.inr (.inr (.inl ⟨j + 1, by omega, by omega, rfl, rfl⟩)))),
        by rw [enc_node w _ _ (by omega)]⟩
    · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr ⟨i, hi, rfl, rfl⟩)))),
        by rw [enc_leaf w _ (by have := hS i hi; omega)]⟩
  · rintro ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, h1, h2, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl (by rw [enc_absorb w _ (by omega) e₀]))
    · exact .inr (.inr (.inl (by rw [enc_absorb w _ (by omega) e₁])))
    · exact .inr (.inr (.inr (.inl (by rw [enc_absorb w _ (by omega) e₂]))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i - 1, by omega, by
        rw [enc_node w _ _ (by omega), show i - 1 + 1 = i by omega]⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨i, hi, by rw [enc_leaf w _ (by have := hS i hi; omega)]⟩))))
end

variable {q : ℕ} [Fact q.Prime] {cx : params_ctx.Ctx} {p : nizk_pk.ParamsPk} {st : nizk_pk.PkStmt}
  {St Grp : Type} [Fintype Grp] {B logk logq m k l η J c ρ nb dq nc logN g bits zb₁ : ℕ} {ψ ψk ψq : ZMod q}
  {p₀ : Nizk.Proj q St m k J c} {p₁ : Nizk.Proj q St m k 0 0} {quad : Quad (ZMod q) St (Fin nc) Grp m k}

set_option maxHeartbeats 600000 in
theorem simulate_b [Inhabited Digest] [Inhabited (TailB.Msg (ZMod q) (k + l) η (J + 0) ρ dq)]
    [Inhabited (Leaf (ZMod q) (TailB.Row m ρ nb) η)]
    (hp : PkCfgOk cx.rg.zq p B logk logq ψ ψk ψq m k l η J c ρ nb dq logN g bits p₀) (s : St) {T cd}
    (hT : pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad = T) (hF : PkFormsOk cx.rg.zq cx.rg.ntt p st T s)
    (enc : St → Option (List Byte)) (hcd : pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁ = cd)
    (h0 : Dg) (u coins : Slice U64) (tree hs : Slice Dg) (out : alloc.vec.Vec Entry)
    {zf : Fin (J + 0) → ZMod q} {f : ℕ → ZMod q} {N : ℕ} {cs : TailB.Coins (ZMod q) m k l η ρ nb} {td hv}
    (hu : IsVec q J u.val fun i => ext0 zf i + 2 ^ (p₀.zb - 1))
    (hf : IsVec q N coins.val f) (hN : m * (l + 1) + (4 * ρ + η) * (k + l + 1) ≤ N) (hc : CoinsB cs f)
    (htree : Digests (2 * 2 ^ logN) tree.val td) (hhs : Digests 4 hs.val hv) (hout : out.val.length ≤ 2 ^ 24)
    {t r} (ht : t = T.iop.tapeOf (cd.oracle B hashFn) td hv)
    (hr : r = T.iop.assemble s (digestV h0) t (T.viewδ s (T.iop.tapeXs t) (T.iop.tapePos t) zf
      (fun j => T.formT s ((T.iop.tapeXs t).getD 1 default) (T.chalβ (T.iop.tapeXs t) j) zf) 0 cs)) :
    publish.simulate cx p st h0 u coins tree hs out ⦃ o out' =>
      o.map (fun pf => wordsV pf.val) = r.1.map cd.encProof ∧
      (∀ π ∈ r.1, cd.Wf l π ∧ π.sibs.length ≤ l * logN) ∧
      (o.isSome → ∃ es, out'.val = out.val ++ es ∧ es.length ≤ 2 ^ 17 ∧ (∀ e ∈ es, e.1.val.length ≤ 2 ^ 24) ∧
        SimEntries cd.toWire B hashFn r.2 (es.map entV)) ⦄ := by
  obtain ⟨h, hb, hg, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdq⟩, rfl, rfl, ⟨t1, t2⟩, rfl, rfl, rfl, rfl⟩ := hp
  unfold publish.simulate
  generalize cx.rg.zq = z at *
  have fT : Fits' T logk ψk := hT ▸ ⟨rfl, fun _ => rfl, hdq⟩
  have hfr : T.front = Front.ofProj p₀ p₁ := hT ▸ rfl
  have hB := hb.decs.blocks.2.2
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hb
  have hd := hb.d1; have := hb.rho; have := hb.dq1; have := hg.rows; have hzb := hg.zb
  have hL := hb.decs.logn
  have pn : 2 ^ p.b.decs.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hL
  have pp : 0 < 2 ^ p.b.decs.logn.val := by positivity
  have hbits := bits_le h
  have hzb' : p.guard.zb.val ≤ 64 := by
    have := h.lt48
    have : p.guard.zb.val < 48 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
    omega
  have hdom : cd.dom = Decs.dom p.b.decs := hcd ▸ rfl
  have hlN : T.iop.logN = p.b.decs.logn.val := hT ▸ rfl
  have hpos : T.iop.pos = Raw.pos p.b.decs.grind.val p.b.decs.logn.val p.b.decs.ell.val := hT ▸ rfl
  have hpt : T.pt = nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) := hT ▸ rfl
  have hmax : T.iop.maxNonce = 2 ^ 32 := hT ▸ rfl
  have ex : ∀ i < 3, (cd.oracle B hashFn).xof (.chal i (hv i)) = rawChal (Decs.dom p.b.decs) B i (hv i) :=
    fun i hi => hdom ▸ oracle_chal cd.toWire _ (by omega) hB
  subst ht
  rw [Iop.tapeXs_tapeOf _ _ _ _ rfl, ex 0 (by omega), ex 1 (by omega), ex 2 (by omega)] at hr
  obtain ⟨k1, k2⟩ := T.iop.assemble_three _ td hv rfl (fun x S e => hlN ▸ (Raw.pos_some (hpos ▸ e)).2.2) s _ _ _ _ _
    (ex 0 (by omega)).symm (ex 1 (by omega)).symm (ex 2 (by omega)).symm hr
  clear hr
  generalize hx₀ : rawChal (Decs.dom p.b.decs) B 0 (hv 0) = x₀ at *
  generalize hx₁ : rawChal (Decs.dom p.b.decs) B 1 (hv 1) = x₁ at *
  generalize hx₂ : rawChal (Decs.dom p.b.decs) B 2 (hv 2) = x₂ at *
  change _ = if (T.decΓ x₀).isSome ∧ T.front.zok s zf ∧ (T.decβ x₂).isSome then _ else _ at k1
  rw [show T.front.zok s zf = p₀.zok zf by rw [hfr]; exact zok_left ..] at k1
  simp only [TailB.chalΓ, TailB.chalβ, List.getD_cons_zero, List.getD_cons_succ] at k1 k2
  have lh := hhs.1
  have lt := htree.1
  step with sidx as ⟨a0, ha0⟩
  have d0 : digestV a0 = hv 0 := ha0 ▸ hhs.2 0 (by omega)
  step with gamma_rows_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl a0 as ⟨o, ho⟩
  rw [d0, hx₀, ← show T.decΓ = Raw.mat q z.bits.val _ (TailB.rowIx _ _ 3) from hT ▸ rfl] at ho
  generalize T.decΓ x₀ = oΓ at *
  cases ho with
  | none => simp [k1]
  | @some gm Γ hG =>
  dsimp only
  step with z_ok_spec h p.guard.zb p.guard.zsq u hzb.1 hzb.2 (by omega) hu as ⟨b, hb1, hb2⟩
  simp only [t2, add_sub_cancel_right] at hb1 hb2 hu
  have zk := zok_iff p₀ (ext0 zf)
  have ez : (fun i : Fin p.guard.rows.val => ext0 zf i) = zf := funext fun i => dif_pos i.2
  rw [t1, t2, ez, ← hb1] at zk
  split
  swap; · rename_i hb; simp [k1, zk, hb]
  rename_i hbt
  step with sidx as ⟨a1, ha1⟩
  have d1 : digestV a1 = hv 1 := ha1 ▸ hhs.2 1 (by omega)
  step with expand_r_spec hb.decs a1 0#u64 p.guard hg 0 rfl as ⟨r1, hr'⟩
  rw [d1, hx₁] at hr'
  step with sidx as ⟨a2, ha2⟩
  have d2 : digestV a2 = hv 2 := ha2 ▸ hhs.2 2 (by omega)
  step with z_unshift_spec h p.guard.zb u hzb.1 hzb.2 hu as ⟨v, hv'⟩
  step with hF a2 r1.deref v.deref x₁ zf (by rwa [val_deref]) ((dv hv').congr fun i _ => by simp) as ⟨oc, hoc⟩
  rw [chalX_eq _ (by simp) hB, d2, hx₂] at hoc
  generalize T.decβ x₂ = oβ at *
  cases oβ with
  | none => subst hoc; simp [k1]
  | some β =>
  obtain ⟨co, ts, cf, rfl, c1, c2, c3⟩ := hoc
  simp only [Option.isSome_some, zk.2 hbt, and_self, if_true, Option.getD_some] at k1 k2
  generalize (fun j => T.formT s x₁ (β j) zf) = δ at *
  dsimp only
  step with fake_rows_raw h hb ts.deref coins (dv c2) hf (hd ▸ hN) as ⟨rows, hR'⟩
  have hR := bumped_rep h hb fT hc δ hR'
  have hR2 : RowsRep (TailB.rowIx _ _ 3) rows.deref.val (T.rowsδ δ 0 cs) cs.M := by rwa [val_deref]
  step with degree_test_spec h hb.decs gm.deref rows.deref (dm (hG.cast rfl hb.nr.symm))
    (hR2.mat.cast (by rw [hb.nr]) hd.symm) as ⟨cv, hcv⟩
  step with packedF_spec h cv.deref (dv hcv) as ⟨cw, hcw, lc⟩
  replace hcw : wordsV cw.val = packF z.bits.val (rowMajor (degMsg Γ (T.rowsδ δ 0 cs) cs.M)) :=
    hcw.trans (congrArg _ (degree_words hb.nr _ hd))
  have lc' : cw.val.length ≤ 256 * 1024 := lc ▸ (pw_le hbits).trans (Nat.mul_le_mul s5 (by omega))
  have u2 := hb2 hbt
  step with packed_spec p.guard.zb u hzb.1 hzb' u2.bd as ⟨zw, hzw⟩
  have lz : zw.val.length ≤ 2 ^ 10 := by
    have := congrArg List.length hzw
    simp only [nats, List.length_map, pack, digitsN, List.length_range, u2.len] at this
    have := pw_le (n := p.guard.rows.val) hzb'
    omega
  have ezw : wordsV zw.val = packZ p₀.zb zf := by
    rw [wordsV_of_nats hzw, t2]; exact u2.packZ.trans (congrArg _ ez)
  step with q_polys_bumped h hb fT hc δ rows.deref co.deref (dm hR') (dm c1) c3 as ⟨qv, hq⟩
  step with packedF_spec h qv.deref (dv hq) as ⟨qw, hqw, lq⟩
  rw [← rowMajor_eq] at hqw
  have lq' : qw.val.length ≤ 8 * 4096 := lq ▸ (pw_le hbits).trans (Nat.mul_le_mul (by omega) (by omega))
  step with sidx as ⟨a3, ha3⟩
  have d3 : digestV a3 = td 1 := ha3 ▸ htree.2 1 (by omega)
  step as ⟨s9, hs9⟩
  step with to_vec_u64 as ⟨hd0, hh0⟩
  have e0 : hd0.val = a3.val := by rw [hh0, hs9]; simp
  have l0 : hd0.val.length = num(digestWords) := by rw [e0]; exact a3.property
  step with extend_u64 hd0 cw.deref (by rw [val_deref]; omega) as ⟨hd1, hh1⟩
  have l1 : hd1.val.length = num(digestWords) + cw.val.length := by simp [hh1, l0]
  step with extend_u64 hd1 zw.deref (by rw [val_deref]; omega) as ⟨hd2, hh2⟩
  have l2 : hd2.val.length = num(digestWords) + cw.val.length + zw.val.length := by simp [hh2, l1]
  step with extend_u64 hd2 qw.deref (by rw [val_deref]; omega) as ⟨hd3, hh3⟩
  have l3 : hd3.val.length = num(digestWords) + cw.val.length + zw.val.length + qw.val.length := by simp [hh3, l2]
  step with sidx as ⟨a4, ha4⟩
  have d4 : digestV a4 = hv 3 := ha4 ▸ hhs.2 3 (by omega)
  step with finish_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd hb.nopen (Impl.ixo _ _ 3) .inl
    (fun _ => rfl) cd T.iop hdom (hcd ▸ rfl) hlN hmax (hT ▸ rfl) hpos (fun _ _ => rfl) a4
    rows.deref hR2 tree (t := td) ⟨lt, fun i _ hi => htree.2 i hi⟩ hd3 (by omega) as ⟨o2, ho2⟩
  rw [closeOf, d4, ← hpt] at ho2
  generalize hC : degMsg Γ (T.rowsδ δ 0 cs) cs.M = Cm at *
  generalize hQ : (fun j => Polynomial.toFn (dq + 1) (T.rowsδ δ 0 cs (.inr j) + T.shifted (TailB.rowB cs j) +
    T.body s x₁ (β j) (T.rowW 0 cs.r))) = Qm at *
  have m0 : cd.msg 0 (.c Cm) = some (wordsV cw.val) := by rw [hcw, ← hcd]; rfl
  have m1 : cd.msg 1 (.z zf) = some (wordsV zw.val) := by
    rw [ezw, ← hcd]; exact encZ_left (fits_of_zok (zk.2 hbt))
  have m2 : cd.msg 2 (.q Qm) = some (wordsV qw.val) := by rw [hqw, ← hcd]; rfl
  have ew : o2.map (fun pf => wordsV pf.val) = r.1.map cd.encProof := by
    rw [ho2, k1]
    rcases T.iop.findNonce (m := Id) (cd.oracle B hashFn) (hv 3) T.iop.maxNonce 0 with _ | nx
    · rfl
    simp only [Option.bind_some, Option.map_map]
    congr 1; funext S
    simp [Codec.encProof, Codec.encMsgs, m0, m1, m2, hh3, hh2, hh1, e0, wordsV_append, ← d3, ofFn_digestV, -List.ofFn_succ]
  cases o2 with
  | none =>
    have : r.1 = none := by simpa using ew.symm
    simp [this]
  | some pf =>
  obtain ⟨nx, S, f1, f2, f3, f4⟩ := k2 (by
    cases e : r.1 with
    | none => simp [e] at ew
    | some => rfl)
  simp only [f1, f2, Option.bind_some, Option.map_some, Option.some.injEq] at k1 ho2
  obtain ⟨n1, -, n2⟩ := T.iop.findNonce_some _ f1
  replace n2 : nx.1 < 2 ^ 32 := by omega
  replace n1 : nx.2 = (cd.oracle B hashFn).xof (.query (hv 3) nx.1) := n1
  rw [hpos] at f2
  obtain ⟨-, p1, p2⟩ := Raw.pos_some f2
  dsimp only
  step with dtag_query hb.decs as ⟨tq, htq⟩
  have lp : hd3.val.length < pf.val.length := by
    have := congrArg List.length ho2
    simp [wordsV] at this; omega
  step with vidx_spec as ⟨nn, hnn⟩
  have en : nn.val = nx.1 := by
    have := congrArg (·[hd3.val.length]?) ho2
    simp only [wordsV, List.getElem?_map, List.getElem?_eq_getElem lp, Option.map_some] at this
    rw [List.getElem?_append_right (by simp)] at this
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at this
    rw [hnn, alloc.vec.Vec.len_val, getElem!_pos pf.val _ lp, UScalar.val]
    refine (congrArg BitVec.toNat this).trans ?_
    simp; omega
  step with queries_raw hb.decs tq htq a4 nn as ⟨o3, ho3⟩
  rw [en, if_pos n2, d4, ← hdom, ← oracle_query_pos cd.toWire _ n2 hB, ← n1, f2] at ho3
  obtain ⟨pos, rfl, hS⟩ := Option.map_eq_some_iff.1 ho3
  have e1 : tags.N_ROOT.val = 1 := by simp [tags.N_ROOT]
  have e4 : tags.N_ABSORB.val = 4 := by simp [tags.N_ABSORB]
  dsimp only
  step with dtag_spec hb.decs tags.N_ROOT 0#usize (by omega) (by simp) as ⟨g0, hg0⟩
  step as ⟨s14, hs14⟩
  step as ⟨s15, hs15⟩
  step with entry_spec g0 s14 s15 a0 (by simp [hs14, hs15]) as ⟨y0, y01, y02⟩
  step as ⟨out1, ho1⟩
  have q1 := Pushed.one ho1 y01 y02
  have := q1.len
  step with dtag_spec hb.decs tags.N_ABSORB 0#usize (by omega) (by simp) as ⟨g1, hg1⟩
  step as ⟨s16, hs16⟩
  step with entry_spec g1 s16 cw.deref a1 (by simp [hs16]; omega) as ⟨y1, y11, y12⟩
  step as ⟨out2, ho2'⟩
  have q2 := q1.trans (.one ho2' y11 y12)
  have := q2.len
  step with dtag_spec hb.decs tags.N_ABSORB 1#usize (by omega) (by simp) as ⟨g2, hg2⟩
  step as ⟨s18, hs18⟩
  step with entry_spec g2 s18 zw.deref a2 (by simp [hs18]; omega) as ⟨y2, y21, y22⟩
  step as ⟨out3, ho3'⟩
  have q3 := q2.trans (.one ho3' y21 y22)
  have := q3.len
  step with dtag_spec hb.decs tags.N_ABSORB 2#usize (by omega) (by simp) as ⟨g3, hg3⟩
  step as ⟨s20, hs20⟩
  step with entry_spec g3 s20 qw.deref a4 (by simp [hs20]; omega) as ⟨y3, y31, y32⟩
  step as ⟨out4, ho4⟩
  have q4 := q3.trans (.one ho4 y31 y32)
  have l4 := q4.len
  step with push_nodes_spec hb.decs tree htree out4 (by simp at l4; omega) as ⟨out5, q5⟩
  have l5 := q5.len
  have lpos : pos.val.length = p.b.decs.ell.val := by simpa [← hS, idsV] using p1
  step with push_leaves_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd rows.deref hR2 pos.deref
    (by rw [val_deref]; omega) (by rw [val_deref]; exact fun x hx => p2 _ (hS ▸ List.mem_map_of_mem hx)) tree htree
    out5 (by simp at l4 l5; omega) as ⟨out6, q6⟩
  obtain ⟨es, z1, z2, z3⟩ := (q4.trans q5).trans q6
  refine ⟨ew, fun π hπ => ?_, fun _ => ⟨es, z1, ?_, z3, fun x => ?_, fun q d d' a b => ((f3 ..).1 a).fn _ _ _ ((f3 ..).1 b), f4⟩⟩
  · obtain rfl := Option.some.inj (k1.symm.trans hπ)
    refine ⟨⟨hcd ▸ rfl, fun i m hi => ?_, n2, by simpa using p1⟩, 
      (Sylvanite.Merkle.length_siblings ..).trans_eq (congrArg₂ (· * ·) p1 hlN)⟩
    match i, hi with
    | 0, hi => cases hi; simp [m0]
    | 1, hi => cases hi; simp [m1]
    | 2, hi => cases hi; simp [m2]
    | i + 3, hi => simp at hi
  · have := congrArg List.length z2
    simp [idsV] at this; omega
  · simp only [f3]
    refine Iff.trans ?_ (mem_setCalls cd.toWire T.iop (hlN ▸ hL) (hlN ▸ p2) m0 m1 m2 x)
    rw [z2, hg0, hg1, hg2, hg3, e1, e4, hs14, hs15, hs16, hs18, hs20, hlN, hdom, val_deref, val_deref, val_deref,
      val_deref, hS, ← d0, ← d1, ← d2, ← d3, ← d4, hpt, 
      show cd.leaf = encLeaf z.bits.val (TailB.rowIx _ _ 3) by rw [← hcd]; rfl]
    simp only [ofFn_digestV, Array.val_to_slice]

end Sylvanite.Impl
