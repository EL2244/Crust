import Sylvanite.Proof.Impl.NizkVerifyAIff
import Sylvanite.Proof.Impl.NizkForm
/-! The client-proof verifier computes the specification's verdict on every input. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))]
  {St : Type} {s : St} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}
  {t : ntt.Ntt} {key : Slice (alloc.vec.Vec VecU)} {st : nizk_a.Stmt} {M : ℕ → ℕ → ZMod q} {ct : ℕ → ZMod q}

theorem rel_none {α β : Type} {R : α → β → Prop} {b : Option β} (h : Option.Rel R none b) : b = none := by
  cases h; rfl
theorem rel_some {α β : Type} {R : α → β → Prop} {a} {b : Option β} (h : Option.Rel R (some a) b) :
    ∃ y, b = some y ∧ R a y := by cases h; exact ⟨_, rfl, ‹_›⟩

theorem getS_msgA {K : Type} [Field K] [Algebra (ZMod q) K] {e d η nz μ j : ℕ} (b : Module.Basis (Fin e) (ZMod q) K)
    (hj : j < μ) (C : Polys (ZMod q) η d) (zf : Fin nz → ZMod q) (S V) :
    TailA.getS ((List.range (μ + 3)).map (msgA b μ C zf S V)) j =
      (b.equivFun.symm fun t => S j (Fin.castAdd _ t), b.equivFun.symm fun t => S j (Fin.natAdd _ t)) := by
  have : 2 + j < μ + 3 := by omega
  simp only [TailA.getS, List.getElem?_map, List.getElem?_range this, Option.map_some]
  rw [msgA, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

set_option maxHeartbeats 800000 in
theorem verify_a_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (hs : StmtRep z t p key st s p₀ p₁ M ct)
    (enc : St → Option (List Byte)) (h0 : Merkle.Dg)
    (hh : digestV h0 = ((codecA (q := q) p enc z.bits.val).oracle B hashFn).hash (.init s)) (pf : Slice U64) :
    nizk_a.verify_a z t p key st h0 pf ⦃ b => b =
      (codecA p enc z.bits.val).verify (ParamsA.tail p z.bits.val B p₀ p₁).iop hashFn s (wordsV pf.val) ⦄ := by
  have hq := h.bits_hi.le
  have h2 : q % 2 = 1 := by rcases h.ok with a | a <;> omega
  have he := hp.ext.le
  have hmu := hp.mu
  have hd := hp.d1
  have hsz := hp.sizes
  have hell := hp.decs.ell
  have big := Merkle.usize_big
  have wl : (wordsV pf.val).length = pf.length := by simp [wordsV]
  obtain ⟨H, hH⟩ : ∃ H, H = chainH (Decs.dom p.decs) (wordsV pf.val) (offA p z.bits.val) (hRoot (Decs.dom p.decs)
    (((codecA (q := q) p enc z.bits.val).oracle B hashFn).hash (.init s)) (rootOf (wordsV pf.val))) := ⟨_, rfl⟩
  have HS : ∀ i, H (i + 1) = hAbs (Decs.dom p.decs) i (H i) (((wordsV pf.val).drop (offA p z.bits.val i)).take
      (offA p z.bits.val (i + 1) - offA p z.bits.val i)) := fun i => by subst hH; rfl
  unfold nizk_a.verify_a params.HW
  step with layout_spec h hp as ⟨l, l1, l2, l3, l4, l5, l6, l7⟩
  rw [hd] at l1 l5
  rw [hp.nopen] at l6
  have o1 : offA p z.bits.val 1 = l.z1.val := by rw [l1]; rfl
  have o2 : offA p z.bits.val 2 = l.s.val := by rw [l3, l2, add_assoc, ← o1]; rfl
  have o3 : offA p z.bits.val (2 + p.mu.val) = l.v.val := by rw [offA_round _ _ _ le_rfl, o2, l4]
  have o4 : l.nonce.val = offA p z.bits.val (p.mu.val + 3) := by
    rw [show p.mu.val + 3 = 2 + p.mu.val + 1 by omega, offA, o3, l5, lenA, if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
  have needs := verifyA_needs (p₀ := p₀) (p₁ := p₁) hp hq h2 hH o4
  have iff := fun hl C zf S r V pos cols Γ => verifyA_iff (p₀ := p₀) (p₁ := p₁) (C := C) (zf := zf) (S := S) (r := r)
    (V := V) (pos := pos) (cols := cols) (Γ := Γ) hp hq h2 hH o4 hl
  rw [o1, o2, o3, ← l6, wl] at needs iff
  generalize (codecA p enc z.bits.val).verify (ParamsA.tail p z.bits.val B p₀ p₁).iop hashFn s (wordsV pf.val) = v at needs iff
  have no : (v = true → False) → (Result.ok false : Result Bool) ⦃ b => b = v ⦄ := fun f => by
    cases v
    · simp
    · exact (f rfl).elim
  split
  · exact no fun hv => by have := (needs hv).1; scalar_tac
  have hlen : l.sibs.val ≤ pf.length := by scalar_tac
  have hlen' : l.sibs.val ≤ pf.val.length := hlen
  step with read_zs_spec h hp hs pf l l2 l3 (by omega) as ⟨oz, hoz⟩
  cases oz with
  | none => exact no fun hv => by have := (needs hv).2.1; rw [rel_none hoz] at this; cases this
  | some zv =>
  obtain ⟨zo, ez, hzv, -⟩ := rel_some hoz
  obtain ⟨ez, zok⟩ := Option.filter_eq_some_iff.1 ez
  step with absorb_root_spec hp.decs h0 pf (by omega) as ⟨d1, hd1⟩
  have e1 : digestV d1 = H 0 := by rw [hd1, hh, hH]; rfl
  step with range_spec pf num(digestWords)#usize l.z1 (by simp; omega) (by omega) as ⟨s0, hs0⟩
  step with absorb_spec hp.decs 0#usize d1 s0 (by simp) as ⟨d2, hd2⟩
  have e2 : digestV d2 = H 1 := by rw [hd2, HS 0, e1, hs0, wordsV_slice, o1]; rfl
  step with range_spec pf l.z1 l.s (by omega) (by omega) as ⟨s1, hs1⟩
  step with absorb_spec hp.decs 1#usize d2 s1 (by simp) as ⟨d3, hd3⟩
  have e3 : digestV d3 = H 2 := by rw [hd3, HS 1, e2, hs1, wordsV_slice, o1, o2]
  step with read_rounds_spec h hp pf l.s d3 H (by omega) e3 (fun j hj => by
    rw [show 3 + j = 2 + j + 1 by omega, HS, add_assoc, offA_round _ _ _ hj.le, offA_round _ _ _ hj, o2]
    congr 2; rw [Nat.succ_mul]; omega) as ⟨oR, hR⟩
  cases oR with
  | none => exact no fun hv => by
              obtain ⟨j, hj, f⟩ := hR
              obtain ⟨S, r, g⟩ := (needs hv).2.2.1 j hj
              exact f S r g
  | some x =>
  obtain ⟨ms, rs, d4⟩ := x
  obtain ⟨S, r, hS, hms, hrs, e4⟩ := hR
  dsimp only at hms hrs e4
  step as ⟨i1, hi1⟩
  have ei1 : i1.val = p.mu.val := by rw [hi1]; simp
  step as ⟨i2, hi2⟩
  step with range_spec pf l.v l.nonce (by omega) (by omega) as ⟨s2, hs2⟩
  step with absorb_spec hp.decs i2 d4 s2 (by omega) as ⟨d5, hd5⟩
  have e5 : digestV d5 = H (p.mu.val + 3) := by
    rw [hd5, hi2, ei1, e4, hs2, wordsV_slice, o4, ← o3, show p.mu.val + 3 = 2 + p.mu.val + 1 by omega, HS]
  step with read_opened_spec h hp.decs (TailA.rowIx p.m.val p.e.val) hp.nr rfl hd rfl hp.nopen pf l.nonce d1 d5
    (by omega) (by omega) as ⟨oO, hO⟩
  have en : ((wordsV pf.val).getD l.nonce.val 0).toNat = pf.val[l.nonce.val]!.val := by
    rw [Merkle.getD_wordsV]; rfl
  rw [e1, e5, ← en] at hO
  cases oO with
  | none => exact no fun hv => by
              obtain ⟨-, -, -, -, a, b, c, d, e, -⟩ := needs hv
              have := rel_none hO
              rw [if_pos a] at this
              obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
              obtain ⟨_, c⟩ := Option.isSome_iff_exists.1 c
              obtain ⟨_, d⟩ := Option.isSome_iff_exists.1 d
              obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e
              rw [b, c, d, e] at this
              cases this
  | some o =>
  obtain ⟨y, ey, hy⟩ := rel_some hO
  obtain ⟨pos, epos, ey⟩ := Option.bind_eq_some_iff.1 ey
  obtain ⟨cols, ecols, ey⟩ := Option.bind_eq_some_iff.1 ey
  obtain ⟨C, eC, ey⟩ := Option.bind_eq_some_iff.1 ey
  obtain ⟨Γ, eΓ, rfl⟩ := Option.map_eq_some_iff.1 ey
  dsimp only at hy
  have hn : ((wordsV pf.val).getD l.nonce.val 0).toNat < 2 ^ 32 := by
    by_contra c; rw [if_neg c] at epos; cases epos
  rw [if_pos hn] at epos
  have : p.e.val * p.decs.d1.val ≤ 8 * 2 ^ 11 := Nat.mul_le_mul he (by omega)
  step as ⟨i3, hi3⟩
  step with unpackF_spec' h i3 pf l.v (N := p.e.val * (p.k.val + p.decs.ell.val + 1)) (by rw [hi3, hd])
    (by rw [← hd]; omega) (by omega) as ⟨oV, hV⟩
  cases oV with
  | none => exact no fun hv => by have := (needs hv).2.2.2.1; rw [rel_none hV] at this; cases this
  | some vf =>
  obtain ⟨V, eV, hV⟩ := rel_some hV
  replace iff := iff hlen C.1 zo.1 S r (fun i j => V.1 (finProdFinEquiv (i, j))) pos
    cols.1 Γ (by rw [eC]; rfl) (by rw [ez]; rfl) zok hS (by rw [secM, eV]; rfl) hn epos (by rw [ecols]; rfl) eΓ
  step with cut_spec _ 0#usize p.e p.decs.d1 hV.drf (by simp [hd]) as ⟨vm, hvm⟩
  have hvm' : IsMat q p.e.val (p.k.val + p.decs.ell.val + 1) vm.val fun c j => kco (ext0 (fun j =>
      (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm fun i => V.1 (finProdFinEquiv (i, j))) j) c :=
    (hvm.cast rfl hd).congr fun c hc j hj => by
      have : c * (p.k.val + p.decs.ell.val + 1) + j < p.e.val * (p.k.val + p.decs.ell.val + 1) := by nlinarith
      rw [ext0, ext0, dif_pos hj, kco_symm, ext0, dif_pos hc, hd, zero_add, dif_pos this]
      refine congrArg V.1 (Fin.ext ?_)
      simp [finProdFinEquiv]; ring
  step with slots_spec p.mu p.m hmu.1 hmu.2 hp.cube.1 as ⟨sl, sl1, sl2⟩
  have hrl : ((List.range p.mu.val).map r).length = p.mu.val := by simp
  have hKL : IsKList rs.deref.val ((List.range p.mu.val).map r) := by
    rw [val_deref]
    refine ⟨hrs.len.trans hrl.symm, fun i hi => ?_⟩
    rw [hrl] at hi
    simpa [hi, IsK] using hrs.row i hi
  step with eq_table_spec h hp _ hKL hrl as ⟨eq, heq⟩
  rw [← val_deref sl] at sl1 sl2
  step with openings_ok_spec h hp o _ _ _ pf l.sibs hy heq.drf sl1 sl2 hvm'.drf (by omega) hlen as ⟨b, hb⟩
  rw [← hb] at iff
  split
  swap
  · exact no fun hv => ‹¬ _› (iff.1 hv).1
  rename_i hbt
  step with claim_spec h hp hs d2 d3 _ hzv.drf as ⟨oc, hc⟩
  rw [e2, e3] at hc
  cases oc with
  | none => exact no fun hv => by
              obtain ⟨-, γ, hγ, -⟩ := iff.1 hv
              rw [rel_none hc] at hγ; cases hγ
  | some x =>
  obtain ⟨a, tv⟩ := x
  obtain ⟨γ, eγ, ha, htv⟩ := rel_some hc
  step with final_value_spec h hp _ _ _ _ hrl heq.drf sl1 sl2 (IsMat.drf ha) hvm'.drf as ⟨v1, hv1⟩
  step with chain_spec h hp tv ms.deref rs.deref (msgs := (List.range (p.mu.val + 3)).map (msgA (Kx.basis _ _)
    p.mu.val C.1 zo.1 S fun i j => V.1 (finProdFinEquiv (i, j)))) htv (by simpa using hms.len) (fun j hj => by
      rw [val_deref]
      refine (hms.row j hj).congr fun i hi => ?_
      rw [getS_msgA _ hj]
      simp only [kco_symm, ext0, dif_pos hi]
      split_ifs with c1 c2
      · rfl
      · exact congrArg (S j) (Fin.ext (by simp; omega))
      · omega) hKL hrl as ⟨v2, hv2⟩
  refine WP.spec_mono (same_spec _ _ (IsVec.drf hv1) (IsVec.drf hv2)) fun b' hb' => ?_
  have ef : (fun (i : Fin p.m.val) (c : Fin p.k.val) => ext2 ((ParamsA.tail p z.bits.val B p₀ p₁).formA s
      (rawChal (Decs.dom p.decs) B 1 (H 1)) γ) ((i * p.k.val + c) / p.k.val) ((i * p.k.val + c) % p.k.val)) =
      (ParamsA.tail p z.bits.val B p₀ p₁).formA s (rawChal (Decs.dom p.decs) B 1 (H 1)) γ := by
    funext i c
    have hc := c.2
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
    simp [ext2, ext0]
  rw [ef] at hb'
  rw [Bool.eq_iff_iff, hb', iff]
  constructor
  · exact fun e => ⟨hbt, γ, eγ, kco_ext e⟩
  · rintro ⟨-, γ', eγ', e⟩ i _
    obtain rfl := Option.some.inj (eγ.symm.trans eγ')
    exact congrArg (kco · i) e

end Sylvanite.Impl
