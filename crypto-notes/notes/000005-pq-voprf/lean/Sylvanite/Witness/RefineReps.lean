import Sylvanite.Proof.Impl.ProtoAll
/-!
The preconditions of the refinement statements are met: every key, evaluation key and server key of
the specification, and every client state with a ciphertext below 2^32 bytes, is represented by some
Rust value. All but the client's key use the refinement `E.Refines`.
-/
open Aeneas Aeneas.Std sylvanite_core Matrix

namespace Sylvanite.Witness
open Impl Params

theorem exists_vec {α : Type} (l : List α) (h : l.length < 2 ^ 32) :
    ∃ v : alloc.vec.Vec α, v.val = l :=
  ⟨⟨.from l (by scalar_tac)⟩, Slice.from_val ..⟩

theorem exists_bytes (l : List Byte) (h : l.length < 2 ^ 32) :
    ∃ v : alloc.vec.Vec U8, bytesV v.val = l := by
  obtain ⟨v, hv⟩ := exists_vec (l.map fun b => (⟨b⟩ : U8)) (by rwa [List.length_map])
  exact ⟨v, by rw [hv, bytesV, List.map_map]; exact List.map_id _⟩

theorem exists_digest (d : Digest) : ∃ a : Array U64 num(digestWords)#usize, digestV a = d :=
  ⟨.make _ (List.ofFn fun i => ⟨d i⟩), by funext i; fin_cases i <;> rfl⟩

theorem exists_matVals {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} (h : Ring.WF r q N logn ψ) {m n : ℕ}
    (hl : m * n * N < 2 ^ 32) (M : Matrix (Fin m) (Fin n) (Neg (ZMod q) N)) :
    ∃ v : alloc.vec.Vec U64, MatVals h v.val M := by
  have : NeZero q := ⟨h.prime.ne_zero⟩
  have hq : q < 2 ^ 64 := by rcases h.zq.ok with ⟨-, -, a⟩ | ⟨-, -, a⟩ <;> omega
  let e : Fin (m * n * N) ≃ (Fin m × Fin n) × Fin N :=
    finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr (Equiv.refl _))
  let f : Fin (m * n * N) → ZMod q := fun u => Neg.ntt logn ψ h.root (M (e u).1.1 (e u).1.2) (e u).2
  obtain ⟨v, hv⟩ := exists_vec (List.ofFn fun u => (⟨BitVec.ofNat _ (f u).val⟩ : U64)) (by simpa)
  have val (u : Fin (m * n * N)) : (v.val[u.val]!).val = (f u).val := by
    rw [hv, getElem!_pos _ _ (by simp), List.getElem_ofFn]
    exact Nat.mod_eq_of_lt ((ZMod.val_lt _).trans hq)
  have len : v.val.length = m * n * N := by simp [hv]
  refine ⟨v, len, fun i hi => (val ⟨i, len ▸ hi⟩).trans_lt (ZMod.val_lt _), fun i j => funext fun c => ?_⟩
  have : (i * n + j) * N + c = (e.symm ((i, j), c)).val := by
    simp [e, finProdFinEquiv]; ring
  rw [blk, vw, this, val, ZMod.natCast_zmod_val]
  simp only [f, Equiv.apply_symm_apply]

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {E : Env}

theorem exists_ek (R : E.Refines) (kid k) : ∃ ek, E.EkRep ek kid k := by
  have he := E.wf.num.small.2.2.2.2.1
  obtain ⟨b, hb⟩ := exists_bytes (E.C.encEk kid k) (by
    simp only [Consts.encEk, List.length_append, length_header, Impl.length_encD, Impl.length_encFs]
    omega)
  obtain ⟨r, -, -, hr⟩ := WP.spec_imp_exists (R.loadEk b.deref)
  obtain ⟨ek, -, h⟩ := hr kid k (by rwa [deref_val])
  exact ⟨ek, h⟩

theorem exists_key (ck : E.S.ClientKey) : ∃ key, E.KeyRep key ck := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := E.wf.num.small
  have b {x y : ℕ} (hx : x ≤ 16) (hy : y ≤ 32) : x * y * E.P.N < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hx hy) h1) (by norm_num)
  have tm : (E.P.e + 1) * E.P.m ≤ 32 := (Nat.mul_le_mul (Nat.succ_le_succ h5) h3).trans (by norm_num)
  obtain ⟨kid, hk⟩ := exists_digest ck.kid
  obtain ⟨a, ha⟩ := exists_matVals E.wf.rg (b h2 (h2.trans (by norm_num))) ck.K.A
  obtain ⟨x, hx⟩ := exists_matVals E.wf.rg (b h2 (h3.trans (by norm_num))) ck.K.B
  obtain ⟨u, hu⟩ := exists_matVals E.wf.rg (b h2 tm) (cols ck.K.U)
  obtain ⟨w, hw⟩ := exists_matVals E.wf.rg (b h3 tm) (cols ck.K.V)
  obtain ⟨key, -, h⟩ := WP.spec_imp_exists (expand_key_spec E kid a ⟨kid, x, u, w⟩
    (pk := ⟨digestV kid, ck.K.toPubMat⟩) ha ⟨rfl, hx, hu, hw⟩)
  exact ⟨key, by rwa [hk] at h⟩

theorem exists_server (R : E.Refines) (sk : E.S.ServerKey) : ∃ srv, E.ServerRep srv sk := by
  obtain ⟨h1, h2, h3, -⟩ := E.wf.num.small
  obtain ⟨key, hk⟩ := exists_key (E := E) ⟨sk.kid, sk.full⟩
  obtain ⟨ek, he⟩ := exists_ek R sk.kid sk.coins.k
  obtain ⟨st, hs⟩ := exists_matVals E.wf.rg
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h1) (by norm_num))
    (sk.coins.S.map E.P.red)ᵀ
  exact ⟨⟨key, st, ek⟩, hk, hs, he⟩

theorem exists_state (R : E.Refines) (cs : E.S.ClientState) (hc : cs.ct.enc.length < 2 ^ 32) :
    ∃ st, E.StateRep st cs := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := E.wf.num.small
  have fp (x : E.P.F) : ∃ a : fp.Fp num(limbs)#usize, Fp.Rep E.P.p a x := by
    obtain ⟨ek, h⟩ := exists_ek R cs.kid fun _ => x
    exact ⟨_, h.k.rep 0 (by rw [h.k.len]; exact Nat.succ_pos _)⟩
  choose g hg using fp
  have bs (x : Short) : ∃ v : alloc.vec.Vec U8, bytesV v.val = x.1 :=
    exists_bytes x.1 (x.2.trans (by norm_num))
  choose b hb using bs
  obtain ⟨kid, hk⟩ := exists_digest cs.kid
  obtain ⟨ct, hct⟩ := exists_bytes _ hc
  obtain ⟨xs, hx⟩ := exists_vec (List.ofFn fun i : Fin E.P.nMain => b (cs.inputs i))
    (by rw [List.length_ofFn]; omega)
  obtain ⟨bl, hl⟩ := exists_vec (List.ofFn fun j : E.P.Slot => g (cs.blind j))
    (by rw [List.length_ofFn]; omega)
  let l := List.range E.P.nMain ++
    List.ofFn fun j : Fin E.P.nChk => ((cs.sel j).map Fin.val).getD E.P.nMain
  have lt : ∀ n ∈ l, n < 2 ^ 32 := by
    intro n hn
    rcases List.mem_append.1 hn with h | h
    · have := List.mem_range.1 h; omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
      rcases cs.sel j with _ | i
      · show E.P.nMain < _; omega
      · have : i.val < E.P.nMain := i.2
        show i.val < _; omega
  obtain ⟨src, hs⟩ := exists_vec (l.map fun n => (⟨BitVec.ofNat _ n⟩ : U32))
    (by simp only [l, List.length_map, List.length_append, List.length_range, List.length_ofFn]; omega)
  refine ⟨⟨kid, b cs.tag.1, xs, src, bl, ct⟩, hk, hb _, ?_, ?_, ⟨by rw [hl]; exact List.length_ofFn, fun i h => ?_⟩, hct⟩
  · rw [Env.InputsRep, hx, List.map_ofFn]
    exact congrArg _ (funext fun i => hb _)
  · show src.val.map _ = l
    rw [hs, List.map_map]
    exact (List.map_congr_left fun n hn => Nat.mod_eq_of_lt (lt n hn)).trans (List.map_id _)
  · simp only [hl, List.getElem_ofFn]
    exact hg _

end Sylvanite.Witness
