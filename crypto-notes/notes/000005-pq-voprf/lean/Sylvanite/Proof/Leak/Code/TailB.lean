import Sylvanite.Proof.Leak.Code.Decs
import Sylvanite.Proof.Leak.Code.Masked
import Sylvanite.Proof.Impl.NizkPkLink
/-! What the prover of the key proof declassifies. -/
open Aeneas Aeneas.Std Result sylvanite_core Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Leak hiding Word
open Impl Nizk B Leak.Of.sylvanite_core

section
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {st : nizk_pk.PkStmt}
  {St Grp : Type} [Fintype Grp] {B logk logq m k l η J c ρ nb dq nc logN g bits zb₁ : ℕ} {ψ ψk ψq : ZMod q}
  {p₀ : Nizk.Proj q St m k J c} {p₁ : Nizk.Proj q St m k 0 0} {quad : Quad (ZMod q) St (Fin nc) Grp m k}

/-- What `shown` gives in the three rounds. -/
structure ShownB (bits nb nc : ℕ) (p₀ : Nizk.Proj q St m k J c) (s : St)
    (shown : St → List (TailB.Msg (ZMod q) (k + l) η (J + 0) ρ dq) → List (Raw B) → Words) : Prop where
  r0 : ∀ ms x, shown s ms [x] = Sampler.rejects q bits (η * (m + ρ * nb + ρ)) (x.stream 0)
  r1 : ∀ a zf x y, shown s [a, .z zf] [x, y] = y.binWords J c 0 ++ Words.bit (p₀.zok zf)
  r2 : ∀ ms x y w, shown s ms [x, y, w] = Sampler.rejects q bits (ρ * (J + 0 + nc)) (w.stream 0)

theorem roundsW_b (T : TailB (ZMod q) St (Raw B) (Fin nc) Grp m k l η (J + 0) ρ nb dq)
    (enc : St → Option (List Byte)) (hT : T.front = Front.ofProj p₀ p₁) (hB : B ≤ 2 ^ 64) (s W cs h1) {shown}
    (hs : ShownB bits nb nc p₀ s shown) :
    let cd := pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁
    let dom := Decs.dom p.b.decs
    roundsW cd T.iop shown s W cs 3 h1 [] [] =
      Sampler.rejects q bits (η * (m + ρ * nb + ρ)) ((rawChal dom B 0 h1).stream 0) ++
      (T.decΓ (rawChal dom B 0 h1)).elim [] fun Γ =>
        let wc := packF bits (rowMajor (degMsg Γ (T.rows W cs) cs.M))
        let x₁ := rawChal dom B 1 (hAbs dom 0 h1 wc)
        let zf := T.front.proj s x₁ W
        let h3 := hAbs dom 1 (hAbs dom 0 h1 wc) (packZ p₀.zb zf)
        x₁.binWords J c 0 ++ Words.bit (p₀.zok zf) ++ if p₀.zok zf then
          Sampler.rejects q bits (ρ * (J + 0 + nc)) ((rawChal dom B 2 h3).stream 0) else [] := by
  intro cd dom
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = rawChal dom B 0 h1 := ⟨_, rfl⟩
  rw [← hx₀]
  cases hΓ : T.decΓ x₀ with
  | none =>
    rw [show roundsW cd T.iop shown s W cs 3 h1 [] [] = shown s _ [x₀] ++ if (T.decΓ x₀).isSome then _ else []
      from roundsW_succ cd T.iop shown s W cs 2 h1 [] [] (x := x₀) (by simp) hB hx₀ rfl, hΓ, hs.r0]
    rfl
  | some Γ =>
    simp only [Option.elim_some]
    generalize hC : degMsg Γ (T.rows W cs) cs.M = Cm
    have m0 : TailB.Msg.c Cm = T.iop.msg s W cs [x₀] := by
      change _ = TailB.Msg.c (degMsg ((T.decΓ x₀).getD 0) _ _)
      rw [hΓ, ← hC]; rfl
    rw [show roundsW cd T.iop shown s W cs 3 h1 [] [] = shown s _ [x₀] ++ if (T.decΓ x₀).isSome then
        roundsW cd T.iop shown s W cs 2 ((cd.oracle B hashFn).hash (.absorb 0 h1 (.c Cm))) [.c Cm] [x₀] else []
      from roundsW_succ cd T.iop shown s W cs 2 h1 [] [] (x := x₀) (by simp) hB hx₀ m0, hΓ, if_pos (by rfl), hs.r0,
      oracle_absorb cd.toWire _ (by simp) (show cd.msg 0 (.c Cm) = some (packF bits (rowMajor Cm)) from rfl)]
    congr 1
    generalize hh2 : hAbs dom 0 h1 _ = h2
    rw [show hAbs cd.dom 0 h1 (packF bits (rowMajor Cm)) = h2 from hh2]
    obtain ⟨x₁, hx₁⟩ : ∃ x, x = rawChal dom B 1 h2 := ⟨_, rfl⟩
    rw [← hx₁]
    generalize hzf : T.front.proj s x₁ W = zf
    rw [show roundsW cd T.iop shown s W cs 2 h2 [.c Cm] [x₀] = shown s [.c Cm, .z zf] [x₀, x₁] ++ if T.front.zok s zf then
        roundsW cd T.iop shown s W cs 1 ((cd.oracle B hashFn).hash (.absorb 1 h2 (.z zf)))
          [.c Cm, .z zf] [x₀, x₁] else []
      from roundsW_succ cd T.iop shown s W cs 1 h2 [.c Cm] [x₀] (x := x₁) (mi := .z zf) (by simp) hB hx₁ (hzf ▸ rfl),
      show T.front.zok s zf = p₀.zok zf by rw [hT]; exact zok_left .., hs.r1]
    congr 1
    split_ifs with hz
    swap; · rfl
    have ez : cd.msg 1 (.z zf) = some (packZ p₀.zb zf) := encZ_left (fits_of_zok hz)
    rw [oracle_absorb cd.toWire _ (by simp) ez]
    generalize hh3 : hAbs dom 1 h2 _ = h3
    rw [show hAbs cd.dom 1 h2 (packZ p₀.zb zf) = h3 from hh3]
    obtain ⟨x₂, hx₂⟩ : ∃ x, x = rawChal dom B 2 h3 := ⟨_, rfl⟩
    rw [← hx₂, show roundsW cd T.iop shown s W cs 1 h3 [.c Cm, .z zf] [x₀, x₁] = shown s _ [x₀, x₁, x₂] ++
        if (T.decβ x₂).isSome then [] else []
      from roundsW_succ cd T.iop shown s W cs 0 h3 [.c Cm, .z zf] [x₀, x₁] (x := x₂) (by simp) hB hx₂ rfl,
      ite_self, List.append_nil, hs.r2]

theorem prove_b_dec (hp : PkCfgOk z p B logk logq ψ ψk ψq m k l η J c ρ nb dq logN g bits p₀) (s : St)
    (hF : PkFormsOk z t p st (pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad) s)
    (hD : ∀ h r zv, nizk_pk.pk_forms.dec z t p st h r zv ⦃ d => d = Sampler.rejects q bits (ρ * (J + 0 + nc))
      ((rawChal (Decs.dom p.b.decs) B 2 (digestV h)).stream 0) ⦄)
    {shown} (hS : ShownB bits nb nc p₀ s shown)
    (enc : St → Option (List Byte)) (roots : Slice U64) (h0 : Array U64 num(digestWords)#usize) (w sv y coins : Slice U64)
    (hr : IsVec q (2 ^ logN) roots.val fun i => ψ ^ brv logN i)
    (hh : digestV h0 = ((pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁).oracle B hashFn).hash (.init s))
    {wf f : ℕ → ZMod q} {N : ℕ} {cs : TailB.Coins (ZMod q) m k l η ρ nb} (hw : IsVec q (m * k) w.val wf)
    (hs : IsVec q c sv.val (ext0 (p₀.s s (tableOf m k wf))))
    (hy : IsVec q J y.val (ext0 fun r => tableOf m k wf (p₀.mask r).1 (p₀.mask r).2))
    (hf : IsVec q N coins.val f) (hN : m * (l + 1) + (4 * ρ + η) * (k + l + 1) ≤ N) (hc : CoinsB cs f) :
    nizk_pk.prove_b.dec z t roots p st h0 w sv y coins ⦃ d => d =
      ((pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad).iop.proveL (m := Id) shown (Raw.tried logN l)
        ((pkCodec p enc m k l η J ρ nb dq bits p₀.zb zb₁).oracle B hashFn) s (tableOf m k wf) cs).run.1 ⦄ := by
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
  rw [proveL_eq, ← hh]
  dsimp only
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
  have keyW := roundsW_b (p := p) (zb₁ := zb₁) T enc hfr hB s W cs h1 hS
  rw [hcd] at key keyW
  dsimp only at key keyW
  generalize hcl : closeL cd T.iop (Raw.tried p.b.decs.logn.val p.b.decs.ell.val) = cl
  have goal : ∀ R : Option (Digest × List _ × List (Raw B)), (R.elim [] fun r => cl r.1) =
    (R.map fun r => (r.1, cd.encMsgs 0 r.2.1)).elim [] fun r => cl r.1 := fun R => by cases R <;> rfl
  rw [goal, show T.iop.n = 3 from rfl, key, keyW]
  clear goal key keyW
  unfold nizk_pk.prove_b.dec
  step with rows_b_spec h hb fT hc w coins hw hf (hd ▸ hN) as ⟨rows, hR, hR'⟩
  rw [hW] at hR
  have hR2 : RowsRep (TailB.rowIx _ _ 3) rows.deref.val (T.rows W cs) cs.M := by rwa [val_deref]
  step with start_dec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd cd.toWire hdom (hcd ▸ rfl) roots hr h0 _ hR2
    ht.symm hh1.symm as ⟨d0, hd0⟩
  step with start_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd cd.toWire hdom (hcd ▸ rfl) roots hr h0 _ hR2
    ht.symm hh1.symm as ⟨o, ho⟩
  rw [← hd0, show T.decΓ = Raw.mat q z.bits.val _ (TailB.rowIx _ _ 3) from hT ▸ rfl]
  generalize Raw.mat q z.bits.val _ _ (rawChal (Decs.dom p.b.decs) B 0 h1) = oΓ at *
  cases ho with
  | none => simp
  | @some o Γ ho =>
    obtain ⟨tree, out, h2⟩ := o
    obtain ⟨o1, o2, o3, o4⟩ := ho
    dsimp only [Option.bind_some, Option.elim_some] at *
    rw [← o4]
    generalize packF z.bits.val (rowMajor (degMsg Γ _ _)) = wc at *
    step with expand_r_dec hb.decs h2 0#u64 p.guard hg 0 rfl as ⟨d1, hd1⟩
    step with expand_r_spec hb.decs h2 0#u64 p.guard hg 0 rfl as ⟨r, hr'⟩
    generalize rawChal (Decs.dom p.b.decs) B 1 (digestV h2) = x₁ at *
    have hrw : RWords p.guard r.deref.val x₁ 0 := by rwa [val_deref]
    step with masked_dec h p.guard r.deref sv y hg hrw hs hy as ⟨d2, hd2⟩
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
        x₁.bin q p.guard.cols.val 0 i j * ext0 (p₀.s s W) j + ext0 (fun r => W (p₀.mask r).1 (p₀.mask r).2) i) = Z at hou hd2
    replace ez : zf = fun i : Fin p.guard.rows.val => Z i := by rw [ez, ← hZ]
    have zk := zok_iff p₀ Z
    rw [t1, t2, ← ez] at zk
    rw [← hd1, show Words.bit (p₀.zok zf) = d2 by rw [hd2, propext zk]]
    cases ou with
    | none => rw [if_neg (fun e => hou (zk.1 e)), if_neg (fun e => hou (zk.1 e))]; simp
    | some u =>
      obtain ⟨u1, u2, u3⟩ := hou
      rw [if_pos (zk.2 u1), if_pos (zk.2 u1)]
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
      step with hD as ⟨d3, hd3⟩
      step with hF h3 r.deref v.deref x₁ zf hrw ((dv hv).congr fun i hi => by
          rw [show ext0 zf i = zf ⟨i, hi⟩ from dif_pos hi, ez, ← hZ]; simp)
        as ⟨oc, hoc⟩
      rw [chalX_eq _ (by simp) hB, hh3] at hoc
      rw [hh3] at hd3
      erw [← hd3]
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
        step with finish_dec hb.decs cd T.iop hdom (hT ▸ rfl) (hT ▸ rfl) h4 as ⟨d4, hd4⟩
        rw [hd4, hh4, hcl]
        simp only [Option.map_some, Option.elim_some, List.append_assoc]
end

theorem pk_witness_same (z t p xs y) : Same (fun o => [[o.isSome.toNat]]) (nizk_pk.pk_witness z t p xs y)
    (nizk_pk.pk_witness.dec z t p xs y) := by
  unfold nizk_pk.pk_witness nizk_pk.pk_witness.dec
  refine .bind fun _ => .bind fun _ => .bind fun ⟨_, _, bad⟩ => .bind fun _ => .bind fun _ => .bind fun _ =>
    .bind fun _ => .bind fun _ => ?_
  intro o e
  simp only [sylvanite_ct.public_bool, bind_tc_ok] at e
  split at e <;> rename_i hb <;> cases Result.ok_injective e
  · rw [hb]; rfl
  · rw [Bool.eq_false_iff.2 hb]; rfl

section
open Math.PkCert KeyLayout
variable {P : Params} {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {c : KeyCfg P}
  {H : Hashes P} {key : PubKey H → P.FullKey} {s : PubKey H} {st : nizk_pk.PkStmt}

theorem pk_forms_dec (h : Zq.WF z P.q) (hp : ParamsPk.Rep z p c) (hh r zv) :
    nizk_pk.pk_forms.dec z t p st hh r zv ⦃ d => d = Sampler.rejects P.q c.bits (c.ρ * (c.J + 0 + c.nc))
      ((rawChal (Decs.dom p.b.decs) c.B 2 (digestV hh)).stream 0) ⦄ := by
  obtain ⟨logq, ψq, hb⟩ := hp.b
  have hρ := hp.tail.1
  have hnc := hp.lay.nc
  have hB := hp.blocks
  have um := usize_max_ge
  unfold nizk_pk.pk_forms.dec
  step with dtag_spec hb.decs as ⟨tg, htg⟩
  · simp [tags.N_CHAL]
  have hm : p.b.rho.val * p.nc.val ≤ Usize.max := by rw [hρ, hnc]; omega
  step as ⟨n, hn⟩
  rw [hρ, hnc] at hn
  have e5 : tags.N_CHAL.val = 5 := by simp [tags.N_CHAL]
  rw [e5] at htg
  refine WP.spec_mono (uniform_chal_dec h tg hh n (B := c.B) htg (by norm_num) (by rw [hn]; exact hB.1)
    hb.decs.blocks.2.2) fun d hd => ?_
  rw [hd, hp.bits, hn]; rfl

theorem shownB : ShownB c.bits c.nb c.nc (c.guard (St := PubKey H)) s c.shown :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

open Classical in
theorem prove_pk_dec (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    (hC : c.C.Fits P) (hs : KeyRepPk c.toKeyLayout st (key s)) (enc : PubKey H → Option (List Byte))
    (roots : Slice U64) (h0 : Array U64 num(digestWords)#usize) (xs : Slice VecU) (y coins : Slice U64)
    (hr : IsVec P.q (2 ^ c.logD) roots.val fun i => c.ψD ^ brv c.logD i)
    (hh : digestV h0 = ((keyCodec p c enc).oracle c.B hashFn).hash (.init s))
    {w : P.PkWit} (hw : NoWrap c.toKeyLayout w) {yf : Fin c.J → ℤ} (hx : WitRepPk c.toKeyLayout xs.val (WitQ.ofWit w))
    (hy : IsVec P.q c.J y.val fun i => ((ext0 yf i : ℤ) : ZMod P.q)) {v : Fin c.nCoins → ZMod P.q}
    (hv : IsVec P.q c.nCoins coins.val (ext0 v)) :
    nizk_pk.prove_pk.dec z t roots p st h0 xs y coins ⦃ d => d = Words.bit (c.C.Test w) ++
      if c.C.Test w then ((keyTail c key).iop.proveL (m := Id) c.shown (Raw.tried c.logD c.l)
        ((keyCodec p c enc).oracle c.B hashFn) s (c.table w yf) (c.coinsOf v)).run.1 else [] ⦄ := by
  obtain ⟨logq, ψq, hc⟩ := hp.cfg (St := PubKey H) h
  have hl := hp.lay
  have hroot : c.ψ ^ P.N = -1 := by simpa using slot_pow c.hψ 0
  have hn : NttOk z t P.q P.N c.C.logN c.ψ := ⟨Fact.out, h, hl.ok.pow, hroot, ht⟩
  unfold nizk_pk.prove_pk.dec
  obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (pk_witness_spec h ht hl hC hw xs y hx hy)
  rw [pk_witness_same _ _ _ _ _ o e, e]
  simp only [bind_tc_ok]
  cases o with
  | none => simp [Words.bit, show ¬ _ from ho]
  | some wv =>
    obtain ⟨hT, hwv⟩ := ho
    let E : ℕ → P.Rq := ext0 fun i => elt (WitQ.ofWit w) ((eIx P).symm i)
    have hm : IsMat P.q (ne P) P.N xs.val fun u j => c.hat j (E u) := ⟨hx.1, fun u hu => by
      have := hx.2 ((eIx P).symm ⟨u, hu⟩)
      rw [Equiv.apply_symm_apply] at this
      simpa only [E, ext0, dif_pos hu, HatAt] using this⟩
    have hb : ne P * P.N ≤ Usize.max := by
      have := hp.guard.cols.2.1; have := usize_max_ge; rw [← hl.guard.2.1]; omega
    dsimp only
    step with concat_spec xs hm hb as ⟨fl, hfl⟩
    step with intt_many_spec hn fl.deref p.deg p.nel false (a := E) hl.dims.1
      (by rw [hl.dims.2.2.2.2.2, val_deref]; exact hfl) as ⟨sv, hsv⟩
    rw [hl.dims.2.2.2.2.2] at hsv
    rw [if_pos hT, Words.bit, if_pos hT]
    refine WP.spec_bind (prove_b_dec (zb₁ := 0) hc s (keyForms h ht hp hs) (pk_forms_dec h hp) shownB enc roots h0 _ _
      y coins hr hh
      (wf := c.vec w yf) (by rw [val_deref]; exact hwv) ((val_deref sv).symm ▸ hsv.congr fun i hi => ?_)
      (hy.congr fun i hi => ?_) hv (by rw [KeyCfg.nCoins, hp.tail.2.1]; exact le_of_eq (by ring))
      (coinsB_coinsOf v)) fun d hd => (WP.spec_ok _).2 (congrArg _ hd)
    · have hN := NeZero.pos P.N
      have h1 : i / P.N < ne P := (Nat.div_lt_iff_lt_mul hN).2 hi
      have h2 := guard_s (st := s) (c.table w yf) ((eIx P).symm ⟨_, h1⟩) ⟨i % P.N, Nat.mod_lt _ hN⟩
      rw [eltOf_table _ _ hl.ok, ext0_at (c.guard.s s (c.table w yf)) _ (i := i) (by simp [Nat.mod_add_div])] at h2
      refine Eq.trans ?_ h2.symm
      simp only [coefF, cj, E, ext0, dif_pos h1, dif_pos (Nat.mod_lt i hN), Bool.false_eq_true, if_false]
    · rw [ext0, dif_pos hi, ext0, dif_pos hi]
      exact (table_mask (St := PubKey H) w yf ⟨i, hi⟩).symm

open Classical in
theorem pk_prove_dec (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    (hC : c.C.Fits P) (hs : KeyRepPk c.toKeyLayout st (key s)) (enc : PubKey H → Option (List Byte))
    (h0 σ : Array U64 num(digestWords)#usize) (xs : Slice VecU) (y : Slice U64)
    (hh : digestV h0 = ((keyCodec p c enc).oracle c.B hashFn).hash (.init s))
    {w : P.PkWit} (hw : NoWrap c.toKeyLayout w) {yf : Fin c.J → ℤ} (hx : WitRepPk c.toKeyLayout xs.val (WitQ.ofWit w))
    (hy : IsVec P.q c.J y.val fun i => ((ext0 yf i : ℤ) : ZMod P.q)) :
    nizk.pk_prove.dec z t p st h0 xs y σ ⦃ d =>
      let S := stream hashFn (tag (Decs.dom p.b.decs + 7) 0) (digestV σ) 0
      d = Sampler.rejects P.q c.bits c.nCoins S ++ ((Sampler.vec P.q c.bits c.nCoins).run S).1.elim [] fun v =>
        Words.bit (c.C.Test w) ++ if c.C.Test w then ((keyTail c key).iop.proveL (m := Id) c.shown
          (Raw.tried c.logD c.l) ((keyCodec p c enc).oracle c.B hashFn) s (c.table w yf) (c.coinsOf v)).run.1
        else [] ⦄ := by
  obtain ⟨logq, ψq, hb⟩ := hp.b
  obtain ⟨d1, d2, d3, d4, d5⟩ := hp.decs
  unfold nizk.pk_prove.dec
  have e7 : tags.N_COINS.val = 7 := by simp [tags.N_COINS]
  step with dtag_spec hb.decs tags.N_COINS 0#usize (by omega) (by simp) as ⟨tg, htg⟩
  have hcb : nizk_b.coins_b p.b ⦃ n => n.val = c.nCoins ⦄ := by
    have um := usize_max_ge
    have r1 := hb.decs.rows; have r2 := hb.decs.ell; have r3 := hb.nr; have r4 := hb.rho; have r5 := hb.d1
    have r6 : p.b.k.val ≤ 512 := hp.lay.k ▸ hp.lay.small.2.2.2.2.2
    have m1 : p.b.m.val * (p.b.decs.ell.val + 1) ≤ 2 ^ 12 * 2 ^ 9 := Nat.mul_le_mul (by omega) (by omega)
    have m2 : (4 * p.b.rho.val + p.b.decs.eta.val) * p.b.decs.d1.val ≤ 2 ^ 9 * 2 ^ 10 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold nizk_b.coins_b
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a5, e5⟩
    step as ⟨a6, e6⟩
    rw [e6, e5, e4, e3, e2, e1, r5, hp.lay.rows, hp.lay.k, d3, d4, hp.tail.1, KeyCfg.nCoins, hp.tail.2.1]; ring
  step with hcb as ⟨n, hn⟩
  step with uniform_vec_dec h tg σ n as ⟨d0, hd0⟩
  step with uniform_vec_spec h tg σ n as ⟨o, ho⟩
  rw [htg, e7, hp.bits] at ho hd0
  rw [hn] at hd0
  have ho' : Option.Rel (fun (v : VecU) f => IsVec P.q c.nCoins v.val (ext0 f)) o
      ((Sampler.vec P.q c.bits c.nCoins).run (stream hashFn (tag (Decs.dom p.b.decs + 7) 0) (digestV σ) 0)).1 := by
    rw [← hn]; exact ho
  clear ho
  erw [← hd0]
  generalize ((Sampler.vec P.q c.bits c.nCoins).run _).1 = U at ho'
  cases ho' with
  | none => simp
  | @some cv v hv =>
    dsimp only
    step as ⟨lg, hlg⟩
    have hlg' : lg.val = c.logD := by rw [hlg, ← d1]; simp
    step with roots_spec h lg p.b.decs.psi (by have := hb.decs.logn; omega) hb.decs.psi_lt as ⟨rt, t1, t2, t3⟩
    rw [hlg'] at t1 t3
    exact WP.spec_bind (prove_pk_dec h ht hp hC hs enc _ h0 xs y _
      (by rw [val_deref]; exact ⟨t1, t2, fun i hi => d2 ▸ t3 i hi⟩) hh hw hx hy (by rw [val_deref]; exact hv))
      fun d hd => (WP.spec_ok _).2 (congrArg _ hd)
end

section
open Params Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

open Classical in
/-- The field `NizkShows.pk_prove`. -/
theorem keyProveShows (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) (ha : PkAgrees cx.s suites.COS_T k)
    (ok : PkLinkOk C k) (st) (pk : PubKey C.hashes) (A) (w : P.PkWit) (xs : Slice _) (y : Slice U64) (h0 σ)
    (z : List ℤ) (hs : PkStmt.Rep h st ⟨pk.mat, A⟩) (hh : digestV h0 = C.h0Pk hashFn pk) (hw : SmallWit w)
    (hx : Rows h xs.val (witList w).get) (hy : ModList P.q y.val z) (hz : z.length = C.Jg) :
    (do let p ← nizk.params_pk cx.s cx.rg.zq suites.COS_T
        nizk.pk_prove.dec cx.rg.zq cx.rg.ntt p st h0 xs y σ) ⦃ d =>
      let s := (C.strm hashFn 0x87 (digestV σ) 0).word
      d = (shows C.hashes c k).coinsPk s ++ ((proofs C.hashes c k).coinsPk.run s).1.elim [] fun r =>
        Words.bit ((proofs C.hashes c k).cert w) ++ if (proofs C.hashes c k).cert w then
          wordsOf ((proofBytes hF f).pk.typedFn hashFn)
            ((shows C.hashes c k).provePk pk A w ((proofs C.hashes c k).pkMask z) r) else [] ⦄ := by
  step with params_pk_spec h.rg.zq ha as ⟨p, hp, hd⟩
  obtain ⟨ed, ec⟩ := keyCodec_eq (k := k) h hd
  have ht : Ntt.Does cx.rg.ntt cx.rg.zq P.q k.C.logN k.ψ := ok.ψ ▸ ok.logN ▸ h.rg.ntt
  obtain ⟨_, _, kok⟩ := ha.ok
  have hJ : z.length = k.J := hz.trans ok.J.symm
  refine WP.spec_mono (pk_prove_dec (key := fun pk : PubKey C.hashes => ⟨pk.mat, A⟩) (s := pk) h.rg.zq ht hp
    kok.fits (hs.key ok) C.stPk h0 σ xs y (by rw [ec, hh, init_pk]) (ok.wrap w hw) (yf := fun i => z.getD i 0)
    (hx.wit ok) ((hy.isVecPk.cast hJ).congr fun i hi => by rw [ext0, dif_pos hi])) fun r hr => ?_
  dsimp only at hr ⊢
  rw [ec, keyTail_iop, ed, C.tag_dom] at hr
  have e : ((proofs C.hashes c k).coinsPk.run (C.strm hashFn 0x87 (digestV σ) 0).word).1 =
      ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1.map k.coinsOf := by
    rw [← show _ = ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1 from
      C.run_strm (Sampler.reads_vec _ _ _) ok.coins hashFn 0x87 (digestV σ) 0]
    exact congrArg Prod.fst (Challenge.run_bind' _ _ _)
  have e' : (shows C.hashes c k).coinsPk (C.strm hashFn 0x87 (digestV σ) 0).word =
      Sampler.rejects P.q k.bits k.nCoins (stream hashFn (tg C.id 0x87 0) (digestV σ) 0) :=
    congrArg Prod.fst (C.run_strm (Sampler.reads_manyL (p := Sampler.uniformL P.q k.bits) (c := 256)
      (Sampler.reads_triesL _ _) _) ok.coins hashFn 0x87 (digestV σ) 0)
  rw [hr, e, e']
  congr 1
  change Option.elim ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1 _ _ = _
  generalize ((Sampler.vec P.q k.bits k.nCoins).run (stream hashFn (tg C.id 0x87 0) (digestV σ) 0)).1 = U
  cases U with
  | none => rfl
  | some v =>
    simp only [Option.elim_some, Option.map_some, pk_wordsOf]
    rfl
end

end Sylvanite.LeakCode
