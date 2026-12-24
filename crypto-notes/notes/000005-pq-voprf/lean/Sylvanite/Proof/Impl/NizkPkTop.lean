import Sylvanite.Proof.Impl.NizkPkForms
import Sylvanite.Proof.Impl.NizkPkWit
import Sylvanite.Proof.Impl.NizkBVerify
import Sylvanite.Proof.Impl.NizkStmtNtt
import Sylvanite.Gen.Nizk
import Sylvanite.Spec.Instance
import Sylvanite.Proof.Math.Ring.Params
/-! `verify_pk` and `pk_prove` are the verifier and the prover of the key proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {c : KeyCfg P}
  {St : Type} {key : St → P.FullKey} {s : St} {st : nizk_pk.PkStmt}

/-- The key proof for statements that name a key through `key`. -/
noncomputable abbrev keyTail (c : KeyCfg P) (key : St → P.FullKey) :=
  pkTail c.B c.bits c.logD c.logk c.l c.η c.ρ c.nb c.dq c.g c.ψD c.ψk c.guard c.noProj (c.quad key)

noncomputable abbrev keyCodec (p : nizk_pk.ParamsPk) (c : KeyCfg P) (enc : St → Option (List Byte)) :=
  pkCodec (q := P.q) p enc c.nr c.k c.l c.η c.J c.ρ c.nb c.dq c.bits c.zb 0

theorem ParamsPk.Rep.cfg (h : Zq.WF z P.q) (hp : ParamsPk.Rep z p c) : ∃ logq ψq, PkCfgOk z p c.B c.logk logq
    c.ψD c.ψk ψq c.nr c.k c.l c.η c.J (ne P * P.N) c.ρ c.nb c.dq c.logD c.g c.bits (c.guard (St := St)) := by
  obtain ⟨logq, ψq, hb⟩ := hp.b
  obtain ⟨d1, d2, d3, d4, d5⟩ := hp.decs
  obtain ⟨g1, g2, g3, g4⟩ := hp.lay.guard
  exact ⟨logq, ψq, h, hb, hp.guard, ⟨hp.lay.rows, hp.lay.k, d3, d4, hp.tail.1, hp.tail.2.1.symm, hp.tail.2.2⟩,
    g1, g2, ⟨g4.symm, g3.symm⟩, d1, d5, hp.bits, d2⟩

theorem keyForms (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    (hs : KeyRepPk c.toKeyLayout st (key s)) : PkFormsOk z t p st (keyTail c key) s :=
  pkFormsOk (key := key) (T := keyTail c key) h ht hp hs (by simp only [TailB.ofStreams])
    (by simp only [TailB.ofStreams]) (by simp only [TailB.ofStreams])

/-- Given the digest `h0` of the statement, `verify_pk` returns the verdict of the specification on every word
string. -/
theorem verify_pk_key (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    (hs : KeyRepPk c.toKeyLayout st (key s)) (enc : St → Option (List Byte)) (h0 : Array U64 num(digestWords)#usize)
    (pf : Slice U64) (hh : digestV h0 = ((keyCodec p c enc).oracle c.B hashFn).hash (.init s)) :
    nizk_pk.verify_pk z t p st h0 pf ⦃ b =>
      b = (keyCodec p c enc).verify (keyTail c key).iop hashFn s (wordsV pf.val) ⦄ := by
  obtain ⟨logq, ψq, hc⟩ := hp.cfg (St := St) h
  exact verify_pk_spec (zb₁ := 0) hc s (keyForms h ht hp hs) enc h0 pf hh

theorem ext0_at {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (j : Fin n) {i : ℕ} (h : j.val = i) : f j = ext0 f i := by
  subst h; rw [ext0, dif_pos j.2]

theorem coinsB_coinsOf (v : Fin c.nCoins → ZMod P.q) : CoinsB (c.coinsOf v) (ext0 v) where
  r i j := ext0_at v _ (by simp [Fin.appendEquiv]; ring)
  B j s i := ext0_at v _ (by simp [Fin.appendEquiv]; ring)
  A j i := ext0_at v _ (by simp [Fin.appendEquiv]; ring)
  M j i := ext0_at v _ (by simp [Fin.appendEquiv]; ring)

open Classical in
theorem prove_pk_key (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    (hC : c.C.Fits P) (hs : KeyRepPk c.toKeyLayout st (key s)) (enc : St → Option (List Byte))
    (roots : Slice U64) (h0 : Array U64 num(digestWords)#usize) (xs : Slice VecU) (y coins : Slice U64)
    (hr : IsVec P.q (2 ^ c.logD) roots.val fun i => c.ψD ^ brv c.logD i)
    (hh : digestV h0 = ((keyCodec p c enc).oracle c.B hashFn).hash (.init s))
    {w : P.PkWit} (hw : NoWrap c.toKeyLayout w) {yf : Fin c.J → ℤ} (hx : WitRepPk c.toKeyLayout xs.val (WitQ.ofWit w))
    (hy : IsVec P.q c.J y.val fun i => ((ext0 yf i : ℤ) : ZMod P.q)) {v : Fin c.nCoins → ZMod P.q}
    (hv : IsVec P.q c.nCoins coins.val (ext0 v)) :
    nizk_pk.prove_pk z t roots p st h0 xs y coins ⦃ r => r.map (fun v => wordsV v.val) =
      if c.C.Test w then (keyCodec p c enc).prove (keyTail c key).iop hashFn s (c.table w yf) (c.coinsOf v)
      else none ⦄ := by
  obtain ⟨logq, ψq, hc⟩ := hp.cfg (St := St) h
  have hl := hp.lay
  have hroot : c.ψ ^ P.N = -1 := by simpa using slot_pow c.hψ 0
  have hn : NttOk z t P.q P.N c.C.logN c.ψ := ⟨Fact.out, h, hl.ok.pow, hroot, ht⟩
  unfold nizk_pk.prove_pk
  step with pk_witness_spec h ht hl hC hw xs y hx hy as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; rw [if_neg ho]; rfl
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
    rw [if_pos hT]
    refine prove_b_spec (zb₁ := 0) hc s (keyForms h ht hp hs) enc roots h0 _ _ y coins hr hh
      (wf := c.vec w yf) (by rw [val_deref]; exact hwv) ((val_deref sv).symm ▸ hsv.congr fun i hi => ?_)
      (hy.congr fun i hi => ?_) hv (by rw [KeyCfg.nCoins, hp.tail.2.1]; exact le_of_eq (by ring))
      (coinsB_coinsOf v)
    · have hN := NeZero.pos P.N
      have h1 : i / P.N < ne P := (Nat.div_lt_iff_lt_mul hN).2 hi
      have h2 := guard_s (st := s) (c.table w yf) ((eIx P).symm ⟨_, h1⟩) ⟨i % P.N, Nat.mod_lt _ hN⟩
      rw [eltOf_table _ _ hl.ok, ext0_at (c.guard.s s (c.table w yf)) _ (i := i) (by simp [Nat.mod_add_div])] at h2
      refine Eq.trans ?_ h2.symm
      simp only [coefF, cj, E, ext0, dif_pos h1, dif_pos (Nat.mod_lt i hN), Bool.false_eq_true, if_false]
    · rw [ext0, dif_pos hi, ext0, dif_pos hi]
      exact (table_mask (St := St) w yf ⟨i, hi⟩).symm

open Classical in
/-- On a witness whose tests do not wrap modulo `q` (`NoWrap`), `pk_prove` refuses if the certificate fails, and
otherwise returns what the prover of the specification returns on the coins of the seed. -/
theorem pk_prove_key (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q c.C.logN c.ψ) (hp : ParamsPk.Rep z p c)
    (hC : c.C.Fits P) (hs : KeyRepPk c.toKeyLayout st (key s)) (enc : St → Option (List Byte))
    (h0 σ : Array U64 num(digestWords)#usize) (xs : Slice VecU) (y : Slice U64)
    (hh : digestV h0 = ((keyCodec p c enc).oracle c.B hashFn).hash (.init s))
    {w : P.PkWit} (hw : NoWrap c.toKeyLayout w) {yf : Fin c.J → ℤ} (hx : WitRepPk c.toKeyLayout xs.val (WitQ.ofWit w))
    (hy : IsVec P.q c.J y.val fun i => ((ext0 yf i : ℤ) : ZMod P.q)) :
    nizk.pk_prove z t p st h0 xs y σ ⦃ r => r.map (fun v => wordsV v.val) =
      if c.C.Test w then
        ((Sampler.vec P.q c.bits c.nCoins).run (stream hashFn (tag (Decs.dom p.b.decs + 7) 0) (digestV σ) 0)).1.bind
          fun v => (keyCodec p c enc).prove (keyTail c key).iop hashFn s (c.table w yf) (c.coinsOf v)
      else none ⦄ := by
  obtain ⟨logq, ψq, hb⟩ := hp.b
  obtain ⟨d1, d2, d3, d4, d5⟩ := hp.decs
  unfold nizk.pk_prove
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
  step with uniform_vec_spec h tg σ n as ⟨o, ho⟩
  rw [htg, e7, hp.bits] at ho
  have ho' : Option.Rel (fun (v : VecU) f => IsVec P.q c.nCoins v.val (ext0 f)) o
      ((Sampler.vec P.q c.bits c.nCoins).run (stream hashFn (tag (Decs.dom p.b.decs + 7) 0) (digestV σ) 0)).1 := by
    rw [← hn]; exact ho
  clear ho
  generalize ((Sampler.vec P.q c.bits c.nCoins).run _).1 = U at ho'
  cases ho' with
  | none => simp
  | @some cv v hv =>
    dsimp only
    step as ⟨lg, hlg⟩
    have hlg' : lg.val = c.logD := by rw [hlg, ← d1]; simp
    step with roots_spec h lg p.b.decs.psi (by have := hb.decs.logn; omega) hb.decs.psi_lt as ⟨rt, t1, t2, t3⟩
    rw [hlg'] at t1 t3
    exact prove_pk_key h ht hp hC hs enc _ h0 xs y _
      (by rw [val_deref]; exact ⟨t1, t2, fun i hi => d2 ▸ t3 i hi⟩) hh hw hx hy (by rw [val_deref]; exact hv)

end Sylvanite.Impl
