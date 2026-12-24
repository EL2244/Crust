import Sylvanite.Proof.Impl.ReduceSim
import Sylvanite.Proof.Impl.NizkPkLinkSuites
import Sylvanite.Proof.Impl.NizkPkSuites
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
/-! `simulate` for a suite. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash Nizk Consts
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
  [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

theorem val_bind_of {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {c : Comp Q R α} {f : α → Comp Q R β} {a b}
    (h : c.val H = some a) (h' : (f a).val H = b) : (c >>= f).val H = b := by
  rw [Comp.val_bind, h]; exact h'

omit [Fintype K] in
theorem view_keyTail (pk : PubKey C.hashes) (A xs S z cs) :
    (k.tail C.hashes).viewδ (pk, A) xs S z (fun j => (k.tail C.hashes).formT (pk, A) (xs.getD 1 default)
      ((k.tail C.hashes).chalβ xs j) z) 0 cs =
    (keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).viewδ pk xs S z
      (fun j => (keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).formT pk (xs.getD 1 default)
        ((keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).chalβ xs j) z) 0 cs := rfl

theorem assemble_congr {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
    [Inhabited Leaf] {I I' : Iop St Wit Coins Msg Part Leaf X} (e : I = I') (O td hs st) (h₀ : D)
    (V : List X → List ℕ → List Msg × List Leaf) :
    I.assemble st h₀ (I.tapeOf O td hs) (V (I.tapeXs (I.tapeOf O td hs)) (I.tapePos (I.tapeOf O td hs))) =
    I'.assemble st h₀ (I'.tapeOf O td hs) (V (I'.tapeXs (I'.tapeOf O td hs)) (I'.tapePos (I'.tapeOf O td hs))) := by
  subst e; rfl

theorem wf_length (hb : k.bits ≤ 64) (h₀ : k.zb ≤ 64) {π} (w : (C.pkCodec k).Wf k.l π)
    (hs : π.sibs.length ≤ k.l * k.logD) : ((C.pkCodec k).encProof π).length ≤ pkWords k := by
  have a := Codec.length_encMsgs (c := C.pkCodec k) (Lm := k.η * (k.k + k.l + 1) + k.J + k.ρ * (k.dq + 1))
    (fun i m s e => by
      change TailB.encMsg _ _ _ _ _ = _ at e
      cases m <;> simp only [TailB.encMsg] at e <;> split_ifs at e
      · cases e; refine (length_packF hb _).trans ?_; simp [rowMajor]; omega
      · have := length_encZ h₀ (Nat.zero_le _) e; omega
      · cases e; refine (length_packF hb _).trans ?_; simp [rowMajor]) 0 π.msgs
  have b : ((C.pkCodec k).encParts π.parts).length ≤ k.l * (k.nr + k.ρ * k.nb) :=
    (length_encParts hb _ _).trans_eq (congrArg (· * _) w.parts)
  rw [show π.msgs.length = 3 from w.len] at a
  simp only [Codec.encProof, List.length_append, List.length_cons, List.length_ofFn,
    Fips202.length_flatMap_const _ num(digestWords) (fun _ => List.length_ofFn), pkWords]
  omega

open Classical in
theorem simulateOk (h : Ctx.WF cx C) (hF : C.Fits) (f : ProofFits c k) (ha : PkAgrees cx.s suites.COS_T k)
    (ok : PkLinkOk C k) : SimulateOk h hF f := by
  intro p st pk A h0 u coins tree hs out z v td hv hp hst hh hu hc ht hhs ho
  obtain ⟨p', e, hp', hd⟩ := WP.spec_imp_exists (params_pk_spec h.rg.zq ha)
  obtain rfl : p' = p := by simpa [hp] using e.symm
  obtain ⟨-, ec⟩ := keyCodec_eq (k := k) h hd
  have hn : Ntt.Does cx.rg.ntt cx.rg.zq P.q k.C.logN k.ψ := ok.ψ ▸ ok.logN ▸ h.rg.ntt
  obtain ⟨logq, ψq, cfg⟩ := hp'.cfg (St := PubKey C.hashes) h.rg.zq
  have hb : k.bits ≤ 64 := cfg.bits_eq ▸ bits_le h.rg.zq
  have hzb : k.zb ≤ 64 := by
    have := f.zk.2; have := h.rg.zq.lt48
    by_contra hc
    have : 2 ^ 48 ≤ 2 ^ k.zb := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key := simulate_b (zb₁ := 0) cfg pk rfl (keyForms (key := fun pk : PubKey C.hashes => ⟨pk.mat, A⟩) h.rg.zq hn hp'
    (hst.key ok)) C.stPk ec h0 u coins tree hs out hu hc
    (by rw [KeyCfg.nCoins, hp'.tail.2.1]; exact le_of_eq (by ring)) (coinsB_coinsOf v) ht hhs ho rfl rfl
  refine ⟨_, ?_, WP.spec_mono key fun ⟨o, out'⟩ ⟨k1, k2, k3⟩ => ⟨k1.trans ?_, fun pf hpf => ?_, k3⟩⟩
  · rw [hh, init_pk, simProg]
    refine val_bind_of (a := ((C.pkCodec k).oracle k.B hashFn).hash (.init pk)) rfl
      (val_bind_of (a := fun i : Fin 3 => ((C.pkCodec k).oracle k.B hashFn).xof (.chal i (hv i)))
        (Suite.val_forFin fun _ => rfl) (val_bind_of
          (a := fun s => ((C.pkCodec k).oracle k.B hashFn).xof (.query (hv 3) s.val))
          (Suite.val_forFin fun _ => rfl) ?_))
    refine congrArg some ?_
    rw [view_keyTail]
    exact assemble_congr (keyTail_iop A).symm ((C.pkCodec k).oracle k.B hashFn) td hv pk _ fun xs S =>
      (keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).viewδ pk xs S z
        (fun j => (keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).formT pk (xs.getD 1 default)
          ((keyTail k fun pk : PubKey C.hashes => ⟨pk.mat, A⟩).chalβ xs j) z) 0 (k.coinsOf v)
  · generalize Prod.fst _ = r at k2 ⊢
    cases r with
    | none => rfl
    | some π => exact congrArg some ((pkCodec_ok hF f).words_eq (k2 π rfl).1).symm
  · rw [show o = some pf from hpf, Option.map_some] at k1
    obtain ⟨π, e1, e2⟩ := Option.map_eq_some_iff.1 k1.symm
    have := (wf_length hb hzb (k2 π e1).1 (k2 π e1).2).trans ok.words
    rw [e2] at this
    simpa [wordsV] using this

end Sylvanite.Impl
