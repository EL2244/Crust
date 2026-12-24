import Sylvanite.Proof.Impl.NizkBSpec
import Sylvanite.Proof.Impl.NizkBUnroll
import Sylvanite.Proof.Impl.NizkDecsStart
import Sylvanite.Proof.Impl.NizkDecsFinish
/-! `prove_b` computes the prover of tail B on words. -/
open Aeneas Aeneas.Std Result sylvanite_core Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk B
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {st : nizk_pk.PkStmt}
  {St Grp : Type} [Fintype Grp] {B logk logq m k l η J c ρ nb dq nc logN g bits zb₁ : ℕ} {ψ ψk ψq : ZMod q}
  {p₀ : Nizk.Proj q St m k J c} {p₁ : Nizk.Proj q St m k 0 0} {quad : Quad (ZMod q) St (Fin nc) Grp m k}

theorem wordsV_append (a b : List U64) : wordsV (a ++ b) = wordsV a ++ wordsV b := List.map_append

theorem wordsV_of_nats {o : List U64} {v : List ℕ} (h : nats o = v) : wordsV o = words v := by
  subst h; simp [wordsV, words, nats]

omit [Fact q.Prime] in
theorem bits_le (h : Zq.WF z q) : z.bits.val ≤ 64 := by
  have := h.bits_lo; have := h.lt48
  have : z.bits.val - 1 < 48 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
  omega

theorem pw_le {b n : ℕ} (hb : b ≤ 64) : packedWords b n ≤ n := by
  have := Nat.mul_le_mul_left n hb
  unfold packedWords; omega

/-- `prove_b` is the prover of tail B on the table `wf` and the coins `cs`. -/
theorem prove_b_spec (hp : PkCfgOk z p B logk logq ψ ψk ψq m k l η J c ρ nb dq logN g bits p₀) (s : St)
    (hF : PkFormsOk z t p st (pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad) s)
    (enc : St → Option (List Byte)) (roots : Slice U64) (h0 : Array U64 num(digestWords)#usize) (w sv y coins : Slice U64)
    (hr : IsVec q (2 ^ logN) roots.val fun i => ψ ^ brv logN i)
    (hh : digestV h0 = ((pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁).oracle B hashFn).hash (.init s))
    {wf f : ℕ → ZMod q} {N : ℕ} {cs : TailB.Coins (ZMod q) m k l η ρ nb} (hw : IsVec q (m * k) w.val wf)
    (hs : IsVec q c sv.val (ext0 (p₀.s s (tableOf m k wf))))
    (hy : IsVec q J y.val (ext0 fun r => tableOf m k wf (p₀.mask r).1 (p₀.mask r).2))
    (hf : IsVec q N coins.val f) (hN : m * (l + 1) + (4 * ρ + η) * (k + l + 1) ≤ N) (hc : CoinsB cs f) :
    nizk_pk.prove_b z t roots p st h0 w sv y coins ⦃ r => r.map (fun v => wordsV v.val) =
      (pkCodec p enc m k l η J ρ nb dq bits p₀.zb zb₁).prove
        (pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad).iop hashFn s (tableOf m k wf) cs ⦄ := by
  obtain ⟨h, hb, hg, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdq⟩, rfl, rfl, ⟨t1, t2⟩, rfl, rfl, rfl, rfl⟩ := hp
  generalize hT : pkTail B z.bits.val p.b.decs.logn.val logk p.b.decs.ell.val p.b.decs.eta.val p.b.rho.val 3 dq
    p.b.decs.grind.val (p.b.decs.psi.val : ZMod q) ψk p₀ p₁ quad = T at *
  have fT : Fits' T logk ψk := hT ▸ ⟨rfl, fun _ => rfl, hdq⟩
  have hfr : T.front = Front.ofProj p₀ p₁ := hT ▸ rfl
  have hB := hb.decs.blocks.2.2
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hb
  have hd := hb.d1; have := hb.rho; have := hb.dq1; have := hg.rows; have hzb := hg.zb
  have hbits := bits_le h
  have hzb' : p.guard.zb.val ≤ 64 := by
    have := h.lt48
    have : p.guard.zb.val < 48 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
    omega
  rw [prove_eq, ← hh]
  generalize hcd : pkCodec (q := q) p enc p.b.m.val p.b.k.val p.b.decs.ell.val p.b.decs.eta.val p.guard.rows.val
    p.b.rho.val 3 dq z.bits.val p₀.zb zb₁ = cd
  have hdom : cd.dom = Decs.dom p.b.decs := hcd ▸ rfl
  generalize hW : tableOf p.b.m.val p.b.k.val wf = W at *
  have hlf : T.iop.leaf s W cs = fun x => leafAt (T.rows W cs) cs.M
    (nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) x) := hT ▸ rfl
  have hlN : T.iop.logN = p.b.decs.logn.val := hT ▸ rfl
  rw [hlf, hlN, hdom]
  generalize ht : treeOf cd.toWire B p.b.decs.logn.val _ = tr
  generalize hh1 : hRoot (Decs.dom p.b.decs) (digestV h0) (tr 1) = h1
  have key := rounds_b (p := p) (bits := z.bits.val) (zb₁ := zb₁) T enc hfr hB s W cs h1
  rw [hcd] at key
  dsimp only at key
  generalize hcl : (fun h => closeOf cd T.iop h (fun x => leafAt (T.rows W cs) cs.M
    (nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) x)) tr) = cl
  have goal : ∀ R : Option (Digest × List _ × List (Raw B)), (R.bind fun r => (closeOf cd T.iop r.1 (fun x => leafAt (T.rows W cs) cs.M
      (nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) x)) tr).map fun tl =>
        List.ofFn (tr 1) ++ (cd.encMsgs 0 r.2.1 ++ tl)) = (R.map fun r => (r.1, cd.encMsgs 0 r.2.1)).bind
      fun r => (cl r.1).map fun tl => List.ofFn (tr 1) ++ (r.2 ++ tl) := fun R => by subst hcl; cases R <;> rfl
  rw [goal, show T.iop.n = 3 from rfl, key]
  clear goal key
  unfold nizk_pk.prove_b
  step with rows_b_spec h hb fT hc w coins hw hf (hd ▸ hN) as ⟨rows, hR, hR'⟩
  rw [hW] at hR
  have hR2 : RowsRep (TailB.rowIx _ _ 3) rows.deref.val (T.rows W cs) cs.M := by rwa [val_deref]
  step with start_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd cd.toWire hdom (hcd ▸ rfl) roots hr h0 _ hR2
    ht.symm hh1.symm as ⟨o, ho⟩
  rw [show T.decΓ = Raw.mat q z.bits.val _ (TailB.rowIx _ _ 3) from hT ▸ rfl]
  generalize Raw.mat q z.bits.val _ _ (rawChal (Decs.dom p.b.decs) B 0 h1) = oΓ at *
  cases ho with
  | none => simp
  | @some o Γ ho =>
    obtain ⟨tree, out, h2⟩ := o
    obtain ⟨o1, o2, o3, o4⟩ := ho
    dsimp only [Option.bind_some] at *
    rw [← o4]
    generalize packF z.bits.val (rowMajor (degMsg Γ _ _)) = wc at *
    step with expand_r_spec hb.decs h2 0#u64 p.guard hg 0 rfl as ⟨r, hr'⟩
    generalize rawChal (Decs.dom p.b.decs) B 1 (digestV h2) = x₁ at *
    have hrw : RWords p.guard r.deref.val x₁ 0 := by rwa [val_deref]
    step with masked_spec h p.guard r.deref sv y hg hrw hs hy as ⟨ou, hou⟩
    generalize hzf : T.front.proj s x₁ W = zf
    have ez : zf = fun i : Fin p.guard.rows.val => ∑ j ∈ range p.guard.cols.val,
        x₁.bin q p.guard.cols.val 0 i j * ext0 (p₀.s s W) j + ext0 (fun r => W (p₀.mask r).1 (p₀.mask r).2) i := by
      funext i
      rw [← hzf, hfr]
      refine (congrFun (Front.ofProj_proj p₀ p₁ s x₁ W) (Fin.castAdd 0 i)).trans ?_
      simp only [Fin.addCases_left]
      rw [Finset.sum_range]
      simp [ext0]
    generalize hZ : (fun i : ℕ => ∑ j ∈ range p.guard.cols.val,
        x₁.bin q p.guard.cols.val 0 i j * ext0 (p₀.s s W) j + ext0 (fun r => W (p₀.mask r).1 (p₀.mask r).2) i) = Z at hou
    replace ez : zf = fun i : Fin p.guard.rows.val => Z i := by rw [ez, ← hZ]
    have zk := zok_iff p₀ Z
    rw [t1, t2, ← ez] at zk
    cases ou with
    | none => rw [if_neg (fun e => hou (zk.1 e))]; simp
    | some u =>
      obtain ⟨u1, u2, u3⟩ := hou
      rw [if_pos (zk.2 u1)]
      dsimp only
      step with packed_spec p.guard.zb u.deref hzb.1 hzb' (by rw [val_deref]; exact u2.bd) as ⟨zw, hzw⟩
      have lz : zw.val.length ≤ 2 ^ 10 := by
        have := congrArg List.length hzw
        simp only [nats, List.length_map, pack, digitsN, List.length_range, val_deref, u2.len] at this
        have := pw_le (n := p.guard.rows.val) hzb'
        omega
      have ezw : wordsV zw.val = packZ p₀.zb zf := by
        rw [wordsV_of_nats hzw, val_deref, ez, t2]; exact u2.packZ
      have l0 : out.val.length ≤ num(digestWords) + 256 * 1024 :=
        o3 ▸ Nat.add_le_add_left ((pw_le hbits).trans (Nat.mul_le_mul s5 (by omega))) _
      step with extend_u64 out zw.deref (by rw [val_deref]; omega) as ⟨out1, ho1⟩
      step with absorb_spec hb.decs 1#usize h2 zw.deref (by simp) as ⟨h3, hh3⟩
      rw [val_deref, ezw] at hh3
      step with z_unshift_spec h p.guard.zb u.deref hzb.1 hzb.2 (dv u3) as ⟨v, hv⟩
      step with hF h3 r.deref v.deref x₁ zf hrw ((dv hv).congr fun i hi => by
          rw [show ext0 zf i = zf ⟨i, hi⟩ from dif_pos hi, ez, ← hZ]; simp)
        as ⟨oc, hoc⟩
      rw [chalX_eq _ (by simp) hB, hh3] at hoc
      generalize T.decβ _ = oβ at *
      cases oβ with
      | none => subst hoc; simp
      | some β =>
        obtain ⟨co, ts, cf, rfl, c1, -, c3⟩ := hoc
        dsimp only
        step with q_polys_spec h hb fT hc rows.deref co.deref (dm hR') (dm c1) c3 as ⟨qv, hq⟩
        step with packedF_spec h qv.deref (dv hq) as ⟨qw, hqw, lq⟩
        rw [← rowMajor_eq, hW] at hqw
        have : qw.val.length ≤ 8 * 4096 := lq ▸ (pw_le hbits).trans (Nat.mul_le_mul (by omega) (by omega))
        have l1 : out1.val.length = out.val.length + zw.val.length := by simp [ho1]
        step with extend_u64 out1 qw.deref (by rw [val_deref]; omega) as ⟨out2, ho2⟩
        step with absorb_spec hb.decs 2#usize h3 qw.deref (by simp) as ⟨h4, hh4⟩
        rw [val_deref, hqw, hh3] at hh4
        apply WP.spec_mono (finish_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd hb.nopen (Impl.ixo _ _ 3) .inl
          (fun _ => rfl) cd T.iop hdom (hcd ▸ rfl) hlN (hT ▸ rfl) (hT ▸ rfl) (hT ▸ rfl) (fun _ _ => rfl) h4
          rows.deref hR2 tree.deref (t := tr) (by rwa [val_deref]) out2 (by simp [ho2]; omega))
        intro res hres
        rw [hres, hh4, ho2, ho1, val_deref, val_deref, wordsV_append, wordsV_append, o2, ezw, hqw, ← hcl]
        simp only [Option.map_some, Option.bind_some, List.append_assoc]

end Sylvanite.Impl
