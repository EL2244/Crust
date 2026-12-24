import Meta.Num
import Sylvanite.Spec.Code.ProtoDraw
import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Proof.Impl.ProtoK2
import Sylvanite.Proof.Impl.Challenge
import Sylvanite.Proof.Impl.SampleSmall
/-! keygen.rs: the secrets and matrices of one attempt. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem abs_cbd2_le (n : ℕ) (c : List Word) (i : ℕ) : |(cbd2 n c).getD i 0| ≤ 2 := by
  have hb : ∀ j, bit c j ≤ 1 := fun j => Bool.toNat_le _
  by_cases h : i < n
  · have := hb (4 * i); have := hb (4 * i + 1); have := hb (4 * i + 2); have := hb (4 * i + 3)
    simp [cbd2, h, abs_le]; omega
  · simp [cbd2, h]

theorem smallKey_keyCoins (t : Consts.KeyId P → Strm C.B) : SmallKey (C.keyCoins t) := by
  have m : ∀ (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) s i j u,
      |Neg.coeff (C.cbdMat r ix s i j) u| ≤ 2 := fun r _ _ ix s i j u => by
    simp only [Consts.cbdMat, Consts.elt, Matrix.of_apply, Neg.coeff_ofCoeff]
    exact abs_cbd2_le ..
  refine ⟨m _ _ _, m _ _ _, m _ _ _, m _ _ _, m _ _ _, fun b u => ?_⟩
  have := P.abs_lift_le ((C.keyCoins t).k b) 0 (K := 0) (by simp) u
  simp only [mul_zero, zero_add, mul_one] at this
  exact this

theorem attempt_seed_spec (h : Ctx.WF cx C) (seed) (a : U32) :
    keygen.attempt_seed cx seed a ⦃ r => digestV r =
      hash hashFn (tg C.id 5 a.val) (List.ofFn (digestV seed) ++ List.ofFn C.pd) ⦄ := by
  unfold keygen.attempt_seed
  step with tag_spec h as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (Xof.hash2_spec _ _ _)
  intro r hr
  rw [hr, ht, ← h.num.pd, ← wordsV_digest, ← wordsV_digest]
  simp [tags.KEYGEN_SEED]

theorem tries_some {α : Type} {f : Word → Option α} {t : ℕ} {s a}
    (h : ((Sampler.tries f t).run s).1 = some a) : ∃ w, f w = some a := by
  induction t generalizing s with
  | zero => cases h
  | succ t ih =>
    simp only [Sampler.tries, Sampler.run] at h
    split at h
    · exact ⟨_, by cases h; assumption⟩
    · exact ih h

theorem many_lt {q bits n : ℕ} {s l}
    (h : ((Sampler.many (Sampler.uniform q bits) n).run s).1 = some l) : ∀ y ∈ l, y < q := by
  induction n generalizing s l with
  | zero => cases h; simp
  | succ n ih =>
    rw [Sampler.many, Sampler.run_bind] at h
    cases e : ((Sampler.uniform q bits).run s).1 with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e, Sampler.run_bind] at h
      obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨w, hw⟩ := tries_some e
      split_ifs at hw with c
      cases hw
      simpa using ⟨c, ih h1⟩

theorem a_entry_spec (h : Ctx.WF cx C) (rho) (i : Usize) :
    keygen.a_entry cx rho i ⦃ r => match C.unifN (C.strm hashFn 0x10 (digestV rho) i.val) with
      | some v => ∃ a, r = some a ∧ a.val.length = P.N ∧ Bd P.q a.val ∧
          ∀ c : Fin P.N, vw P.q a.val c = v c
      | none => r = none ⦄ := by
  unfold keygen.a_entry
  step with tag_spec h as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx, hv⟩
  step with zeros_spec as ⟨o, ho, _⟩
  simp only [alloc.vec.Vec.deref_mut]
  have hb : cx.rg.zq.bits.val < 64 := by
    have h1 := h.rg.zq.bits_lo
    have h2 : P.q < 2 ^ 48 := by rcases h.rg.zq.ok with c | c <;> omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (h1.trans_lt h2)
    omega
  have := Challenge.uniform_fill_spec Xof.streamSpec x cx.s.q cx.rg.zq.bits o.slice hb hx
  step with this as ⟨b, x', s, _, hl, hr⟩
  have ol : o.slice.length = P.N := ho.trans h.num.deg
  have e : C.unifN (C.strm hashFn 0x10 (digestV rho) i.val) =
      (if b then some (s.val.map (·.val)) else none).map (Sampler.toVec P.q P.N) := by
    have r1 := (Sampler.reads_vec P.q C.qb P.N).run_flat (B := C.B)
      (le_trans (Nat.mul_le_mul_right _ h.num.small.1) h.num.blocks.1)
      fun j => hashFn (streamIn (tg C.id 0x10 0) (digestV rho) (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 j))
    refine r1.symm.trans ?_
    rw [hv, ht, ol, h.num.q, h.bits] at hr
    have e2 : U64.bv (UScalar.cast .U64 i) = BitVec.ofNat 64 i.val := by
      have e1 : (UScalar.cast .U64 i).val = i.val := by simp
      rw [← e1]; exact (BitVec.ofNat_toNat ..).symm.trans rfl ▸ (BitVec.setWidth_eq _).symm
    rw [e2] at hr
    rw [Sampler.run_vec]
    rw [show tags.X_A.val = 0x10 by simp [tags.X_A]] at hr
    exact congrArg (Option.map _) (congrArg Prod.fst hr)
  rw [e]
  cases b
  · simp
  · have lt := many_lt (congrArg Prod.fst hr)
    rw [h.num.q] at lt
    refine (WP.spec_ok _).2 ⟨⟨s⟩, rfl, hl.trans ol, Bd_iff.2 lt, fun c => ?_⟩
    have : c.val < s.val.length := by have := c.2; have : s.val.length = P.N := hl.trans ol; omega
    show vw P.q s.val c = _
    simp [vw, Sampler.toVec, this]

theorem expand_a_spec (h : Ctx.WF cx C) (rho) :
    keygen.expand_a cx rho ⦃ r => match expandA C (digestV rho) with
      | some A => ∃ a, r = some a ∧ MatVals h.rg a.val A
      | none => r = none ⦄ := by
  unfold keygen.expand_a
  step with a_entries_spec h as ⟨n, hn⟩
  obtain ⟨s1, s2, -⟩ := h.num.small
  have n1 : P.n * P.n ≤ 16 * 16 := Nat.mul_le_mul s2 s2
  let u := fun i : ℕ => C.unifN (C.strm hashFn 0x10 (digestV rho) i)
  let g := fun i c : ℕ => if hc : c < P.N then (u i).getD 0 ⟨c, hc⟩ else 0
  have L : keygen.expand_a_loop cx rho n (alloc.vec.Vec.new U64) true 0#usize ⦃ o b =>
      if b then (∀ i < n.val, (u i).isSome) ∧ Blocks P.q P.N n.val o.val g
      else ∃ i < n.val, u i = none ⦄ := by
    unfold keygen.expand_a_loop
    apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Bool × Usize => n.val - p.2.2.val)
      (fun p => p.2.2.val ≤ n.val ∧ if p.2.1 then
        (∀ i < p.2.2.val, (u i).isSome) ∧ Blocks P.q P.N p.2.2.val p.1.val g
        else p.2.2 = n ∧ ∃ i < n.val, u i = none)
    · rintro ⟨x, b, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold keygen.expand_a_loop.body
      split
      · have hi : i.val < n.val := by scalar_tac
        obtain rfl : b = true := by
          cases b; · simp at h2; rw [h2.1] at hi; omega
          rfl
        simp only [if_true] at h2
        step with a_entry_spec h as ⟨o, ho⟩
        change match u i.val with | some v => _ | none => _ at ho
        cases e : u i.val with
        | none =>
          rw [e] at ho; subst ho
          simp only [WP.spec_ok]
          exact ⟨le_rfl, by simpa using ⟨i.val, hi, e⟩, by omega⟩
        | some v =>
          rw [e] at ho
          obtain ⟨a, rfl, a1, a2, a3⟩ := ho
          have b1 : i.val * P.N + P.N ≤ n.val * P.N := blk_le hi
          have b2 : n.val * P.N ≤ 256 * 1024 := Nat.mul_le_mul (by omega) s1
          have := extend_spec x a (by rw [h2.2.len, a1]; scalar_tac)
          step with this as ⟨y, hy⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hy, hi1]
          refine ⟨fun j hj => ?_, h2.2.append a1 a2 fun c hc => by simp [g, hc, e, ← a3]⟩
          by_cases c : j < i.val
          · exact h2.1 j c
          · obtain rfl : j = i.val := by omega
            simp [e]
      · have : i.val = n.val := by scalar_tac
        simp only [WP.spec_ok]
        cases b
        · simpa using h2.2
        · simpa [this] using h2
    · exact ⟨by simp, by simp, Blocks.nil _ _ _⟩
  step with L as ⟨o, b, hb⟩
  cases b
  · obtain ⟨i, hi, e⟩ : ∃ i < n.val, u i = none := by simpa using hb
    suffices expandA C (digestV rho) = none by simp [this]
    refine if_neg fun c => ?_
    have := c (finProdFinEquiv.symm ⟨i, hn ▸ hi⟩)
    simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod'] at this
    change (u i).isSome at this
    simp [e] at this
  · simp only [if_true] at hb
    have lt : ∀ i j : Fin P.n, i.val * P.n + j.val < n.val := fun i j => hn ▸ idx_lt i j
    have : expandA C (digestV rho) = some (Matrix.of fun i j : Fin P.n =>
        C.intt ((u (i * P.n + j)).getD 0)) := if_pos fun ij : _ × _ => hb.1 _ (lt ij.1 ij.2)
    rw [this]
    refine (WP.spec_ok _).2 ⟨o, rfl, by rw [hb.2.len, hn], hb.2.red, fun i j => ?_⟩
    funext c
    rw [blk, hb.2.eq _ (lt i j) c c.2]
    have := (Neg.nttEquiv C.h2 C.hN C.ψ C.hψ).apply_symm_apply ((u (i * P.n + j)).getD 0)
    simp only [c.2, dif_pos]
    exact (congrFun this c).symm

theorem small_spec (h : Ctx.WF cx C) (σ) (sid : U64) (count : Usize) {r c : ℕ} {κ : Type}
    (ix : κ ≃ Fin c) (hc : count.val = r * c) (hb : r * c ≤ 512) :
    keygen.small cx σ sid count ⦃ o => MatVals h.rg o.val fun i j =>
      P.red (C.cbdMat r ix (C.strm hashFn 0x11 (digestV σ) sid.val) i (ix.symm j)) ⦄ := by
  unfold keygen.small
  have hd := h.num.deg
  have : count.val * cx.s.deg.val ≤ 512 * 1024 := Nat.mul_le_mul (by omega) (hd ▸ h.num.small.1)
  step as ⟨n, hn⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have := coins_spec h tags.X_KEY σ sid i1 (by omega)
  step with this as ⟨w, hw⟩
  step as ⟨a, ha, ha'⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have al : a.slice.length = n.val := ha'
  have wl : w.val.length = i1.val := by simpa [wordsV, Strm.take] using congrArg List.length hw
  have := Sample.cbd2_spec w.deref a.slice (by simp only [Slice.length, deref_val] at *; omega)
  step with this as ⟨s, hs1, hs2⟩
  rw [hc, hd] at hn
  rw [deref_val, al, show w.val.map (·.bv) = _ from hw, hi1, hi, hn] at hs2
  have sl : s.val.length = r * c * P.N := hs1.trans (al.trans hn)
  have I : ICoefs2 P.N (alloc.vec.Vec.deref ⟨s⟩).val fun (i : Fin r) (j : Fin c) =>
      C.cbdMat r ix (C.strm hashFn 0x11 (digestV σ) sid.val) i (ix.symm j) := by
    rw [deref_val]
    refine ⟨sl, fun i j => ?_⟩
    simp only [Consts.cbdMat, Consts.elt, Matrix.of_apply, Equiv.apply_symm_apply]
    congr 1; funext u
    have e : tags.X_KEY.val = 0x11 := by simp [tags.X_KEY]
    rw [← e, ← hs2]
    have : (i * c + j) * P.N + u < s.val.length := by
      rw [sl]; exact idx_lt (⟨_, idx_lt i j⟩ : Fin (r * c)) u
    show gi s.val _ = _
    simp [gi, this]
  apply WP.spec_mono (to_ntt_spec h.rg _ (icoefs2_iff.1 I))
  intro o ho
  exact matVals_iff.2 ho

theorem wide_words (l : List U64) : wide (wordsV l) = wordsVal l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [wordsV, wordsVal, wide, List.map_cons, List.foldr_cons, Nat.ofDigits_cons] at *
    rw [ih]; rfl

theorem prf_keys_spec (h : Ctx.WF cx C) (σ) :
    keygen.prf_keys cx σ ⦃ o => Fps P.p o.val (C.keyCoins (C.keyTape hashFn (digestV σ))).k ⦄ := by
  unfold keygen.prf_keys keygen.prf_keys_loop
  have ht := h.num.tau
  have he := h.num.small.2.2.2.2.1
  let f := fun b : ℕ => Consts.wideP P fun i => (C.strm hashFn 0x12 (digestV σ) b).word i
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec (fp.Fp num(limbs)#usize) × Usize => P.e + 1 - p.2.val)
    (fun p => p.2.val ≤ P.e + 1 ∧ p.1.val.length = p.2.val ∧ Fp.RepL P.p p.1.val f)
  · rintro ⟨x, b⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold keygen.prf_keys_loop.body
    split
    · have hi : b.val < P.e + 1 := by scalar_tac
      simp only [lift, bind_tc_ok]
      have e12 : params.FP_WORDS.val = 12 := by simp [params.FP_WORDS]
      have := coins_spec h tags.X_PRF_KEY σ (UScalar.cast .U64 b) params.FP_WORDS (by omega)
      step with this as ⟨w, hw⟩
      step with from_wide_spec h.fc as ⟨a, ha⟩
      step as ⟨y, hy⟩
      step as ⟨b1, hb1⟩
      have e1 : (UScalar.cast .U64 b).val = b.val := by simp
      have e2 : tags.X_PRF_KEY.val = 0x12 := by simp [tags.X_PRF_KEY]
      rw [deref_val, ← wide_words, hw, e12, e1, e2] at ha
      refine ⟨by omega, by simp [hy, hb1, h2], fun j hj => ?_, by omega⟩
      simp only [hy] at hj ⊢
      by_cases c : j < x.val.length
      · rw [List.getElem_append_left c]; exact h3 j c
      · obtain rfl : j = b.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega)]
        simp only [h2, Nat.sub_self, List.getElem_cons_zero]
        exact ha
    · have : b.val = P.e + 1 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2.trans this, fun i hi => h3 i hi⟩
  · exact ⟨by simp, by simp, fun i hi => by simp at hi⟩

theorem Vals.blocks {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} {h : Ring.WF r q N logn ψ} {k : ℕ}
    {l : List U64} {v : ℕ → Neg (ZMod q) N}
    (hb : Blocks q N k l fun i c => if hc : c < N then Neg.ntt logn ψ h.root (v i) ⟨c, hc⟩ else 0) :
    Vals h l fun i : Fin k => v i :=
  ⟨hb.len, hb.red, fun i => funext fun c => by rw [blk, hb.eq i i.2 c c.2, dif_pos c.2]⟩

theorem Blocks.push {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} {h : Ring.WF r q N logn ψ} {k : ℕ}
    {l a : List U64} {v : ℕ → Neg (ZMod q) N}
    (hb : Blocks q N k l fun i c => if hc : c < N then Neg.ntt logn ψ h.root (v i) ⟨c, hc⟩ else 0)
    (ha : Vals h a fun _ : Fin 1 => v k) : Blocks q N (k + 1) (l ++ a)
      fun i c => if hc : c < N then Neg.ntt logn ψ h.root (v i) ⟨c, hc⟩ else 0 :=
  hb.append (by simpa using ha.len) ha.red fun c hc => by
    have := congrFun (ha.eq 0) ⟨c, hc⟩
    simpa [blk, hc] using this

theorem lifts_spec (h : Ctx.WF cx C) (k : Slice _) {f : P.Blk → P.F} (hk : Fps P.p k.val f) :
    keygen.lifts cx k ⦃ o => Vals h.rg o.val fun b : P.Blk => P.red (P.incl (P.short (f b))) ⦄ := by
  unfold keygen.lifts keygen.lifts_loop
  have he := h.num.small.2.2.2.2.1
  have hN := h.num.small.1
  have kl := hk.len
  let v := fun b : ℕ => if hb : b < P.e + 1 then P.red (P.incl (P.short (f ⟨b, hb⟩))) else 0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => P.e + 1 - p.2.val)
    (fun p => p.2.val ≤ P.e + 1 ∧ Blocks P.q P.N p.2.val p.1.val
      fun i c => if hc : c < P.N then Neg.ntt C.logN C.ψ h.rg.root (v i) ⟨c, hc⟩ else 0)
  · rintro ⟨x, b⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keygen.lifts_loop.body
    dsimp only
    split
    · have hi : b.val < P.e + 1 := by scalar_tac
      step as ⟨a, ha⟩
      have ra : Fp.Rep P.p a (f ⟨b, hi⟩) := ha ▸ hk.rep ⟨b, hi⟩ (by simpa [kl] using hi)
      step with round_lift_spec h.fc h.sl ra as ⟨z, z1, z2, _⟩
      have := embed_spec h.rg cx.s.s z.deref h.num.s' (by simpa [deref_val] using z1)
      step with this as ⟨y, hy⟩
      rw [deref_val, z2] at hy
      have b1 : b.val * P.N ≤ 1 * 1024 := Nat.mul_le_mul (by omega) hN
      have := extend_spec x y (by rw [h2.len, hy.len]; scalar_tac)
      step with this as ⟨o, ho⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, hb1]
      exact h2.push (by simp only [v, dif_pos hi]; exact hy)
    · have : b.val = P.e + 1 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h2
      have := Vals.blocks (h := h.rg) h2
      simp only [v, Fin.is_lt, dif_pos] at this
      exact this
  · exact ⟨by simp, Blocks.nil _ _ _⟩

theorem diagonal_spec (h : Ctx.WF cx C) (x : Slice U64) {f : P.Blk → P.Rq} (hx : Vals h.rg x.val f) :
    keygen.diagonal cx x ⦃ o => MatVals h.rg o.val
      (cols fun (i : Fin P.m) (c : P.Col) => if i = c.2 then f c.1 else 0) ⦄ := by
  unfold keygen.diagonal
  obtain ⟨s1, -, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hd := h.num.deg
  have m0 := h.num.pos.2.1
  have n2 : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have : cx.s.tau.val * cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  step with zeros_spec as ⟨z, z1, z2⟩
  have hz : Vals h.rg z.val fun _ : Fin 1 => 0 :=
    ⟨by simpa [hd] using z1, fun i _ => by rw [z2]; exact h.rg.prime.pos, fun i => by
      funext c; simp [blk, vw, z2]⟩
  have t0 : 0 < tm.val := by rw [etm]; positivity
  have n3 : P.m * tm.val ≤ 16 * 32 := Nat.mul_le_mul s3 (by omega)
  let v := fun e : ℕ => if e % tm.val % P.m = e / tm.val then
    (if hb : e % tm.val / P.m < P.e + 1 then f ⟨_, hb⟩ else 0) else 0
  unfold keygen.diagonal_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => P.m * tm.val - p.2.val)
    (fun p => p.2.val ≤ P.m * tm.val ∧ Blocks P.q P.N p.2.val p.1.val
      fun i c => if hc : c < P.N then Neg.ntt C.logN C.ψ h.rg.root (v i) ⟨c, hc⟩ else 0)
  · rintro ⟨y, e⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold keygen.diagonal_loop.body
    have : cx.s.m.val * tm.val ≤ 512 := by rw [hm]; exact n3
    step as ⟨i, hi⟩
    rw [hm] at hi
    split
    · have he : e.val < P.m * tm.val := by scalar_tac
      have b1 : e.val * P.N ≤ 512 * 1024 := Nat.mul_le_mul (by omega) s1
      step as ⟨j, hj⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [hm] at hi1
      have jl : j.val / P.m < P.e + 1 := by
        rw [Nat.div_lt_iff_lt_mul m0, ← etm, hj]; exact Nat.mod_lt _ t0
      have S : (if i1 = i2 then do
            let i3 ← j / cx.s.m
            let o ← i3 * cx.s.deg
            let i4 ← o + cx.s.deg
            let s ← core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice U64) x { start := o, «end» := i4 }
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 y s
          else alloc.vec.Vec.extend_from_slice core.clone.CloneU64 y z.deref) ⦃ o =>
            ∃ a, o.val = y.val ++ a ∧ Vals h.rg a fun _ : Fin 1 => v e.val ⦄ := by
        split
        · rename_i c
          step as ⟨i3, hi3⟩
          rw [hm] at hi3
          have : i3.val * cx.s.deg.val ≤ 1 * 1024 := Nat.mul_le_mul (by omega) (by omega)
          step as ⟨o, ho⟩
          step as ⟨i4, hi4⟩
          have b2 : i3.val * P.N + P.N ≤ (P.e + 1) * P.N := blk_le (by omega)
          have xl := hx.len
          rw [hd] at ho hi4
          step as ⟨s, hs1, hs2⟩
          have hs := hx.slice (s := i3.val) (m := 1) (by omega)
          rw [← show s.val = x.val.slice (i3.val * P.N) ((i3.val + 1) * P.N) by
            rw [hs1, hi4, ho, add_mul, one_mul]] at hs
          apply WP.spec_mono (extend_slice_spec y s (by rw [h2.len, hs.len]; scalar_tac))
          intro o ho
          have c' : j.val % P.m = e.val / tm.val := by rw [← hi1, ← hi2, c]
          refine ⟨_, ho, ?_⟩
          simp only [v, ← hj, if_pos c', dif_pos jl]
          convert hs using 3 with t
          simp [hi3, Fin.fin_one_eq_zero t]
        · rename_i c
          apply WP.spec_mono (extend_spec y z (by rw [h2.len, hz.len]; scalar_tac))
          intro o ho
          have : ¬ e.val % tm.val % P.m = e.val / tm.val := fun c' =>
            c (UScalar.eq_of_val_eq (by rw [hi1, hi2, hj, c']))
          exact ⟨_, ho, by simpa [v, this] using hz⟩
      apply WP.spec_bind S
      rintro o ⟨a, ho, ha⟩
      step as ⟨e1, he1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, he1]
      exact h2.push ha
    · have : e.val = P.m * tm.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, etm] at h2
      refine matVals_iff.2 ?_
      convert Vals.blocks (h := h.rg) h2 using 2 with u
      simp only [cols, v, etm, finProdFinEquiv_symm_apply, Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat]
      have : u.val % ((P.e + 1) * P.m) / P.m < P.e + 1 := by
        rw [Nat.div_lt_iff_lt_mul m0]; exact Nat.mod_lt _ (etm ▸ t0)
      rw [dif_pos this]
      simp only [eq_comm]; rfl
  · exact ⟨by simp, Blocks.nil _ _ _⟩

section
variable {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} {h : Ring.WF r q N logn ψ}

theorem Vals.congr_len {k k' : ℕ} {l : List U64} {v : Fin k → Neg (ZMod q) N}
    {v' : Fin k' → Neg (ZMod q) N} (hv : Vals h l v) (e : List.ofFn v = List.ofFn v') :
    Vals h l v' := by
  obtain rfl : k = k' := by simpa using congrArg List.length e
  exact List.ofFn_injective e ▸ hv

theorem Vals.app {a b : List U64} {u v : List (Neg (ZMod q) N)} (ha : Vals h a u.get)
    (hb : Vals h b v.get) : Vals h (a ++ b) (u ++ v).get :=
  (ha.append hb).congr_len (by rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get, List.ofFn_get])

theorem Vals.list {k : ℕ} {l : List U64} {v : Fin k → Neg (ZMod q) N} (hv : Vals h l v) :
    Vals h l (List.ofFn v).get := hv.congr_len (by simp)
end

theorem MatVals.list {h : Ctx.WF cx C} {a : ℕ} {l : List U64} {M : Matrix (Fin a) P.Col P.Rz}
    (hm : MatVals h.rg l (cols (M.map P.red))) :
    Vals h.rg l (((List.finRange a).flatMap fun i => List.ofFn (cols M i)).map P.red).get :=
  (matVals_iff.1 hm).congr_len (by
    rw [List.ofFn_get, List.ofFn_mul, List.map_flatMap, List.flatMap_def, ← List.ofFn_eq_map]
    congr 2; funext i
    rw [List.map_ofFn]
    congr 1; funext j
    have : ∀ p, (finProdFinEquiv.symm (⟨i * ((P.e + 1) * P.m) + j, p⟩ : Fin (a * _))) = (i, j) :=
      fun p => by rw [Equiv.symm_apply_eq]; ext; simp [mul_comm, add_comm]
    rw [this]; rfl)

theorem draw_spec (E : Env) (σ) :
    keygen.draw E.cx σ ⦃ r => match expandA E.C (rhoOf E.C (digestV σ)) with
      | some A => ∃ d, r = some d ∧ E.DrawRep d (rhoOf E.C (digestV σ)) A
          (E.C.keyCoins (E.C.keyTape hashFn (digestV σ)))
      | none => r = none ⦄ := by
  have h := E.wf
  obtain ⟨s1, s2, s3, -, s5, -⟩ := h.num.small
  have ht := h.num.tau
  have hm := h.num.m
  have hn := h.num.n
  have hd := h.num.deg
  have n2 : (E.P.e + 1) * E.P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
  have n3 : E.P.n * E.P.m ≤ 16 * 16 := Nat.mul_le_mul s2 s3
  have n4 : E.P.n * ((E.P.e + 1) * E.P.m) ≤ 16 * 32 := Nat.mul_le_mul s2 n2
  have n5 : E.P.m * ((E.P.e + 1) * E.P.m) ≤ 16 * 32 := Nat.mul_le_mul s3 n2
  unfold keygen.draw
  have : E.cx.s.tau.val * E.cx.s.m.val ≤ 32 := by rw [ht, hm]; exact n2
  step as ⟨tm, etm⟩
  rw [ht, hm] at etm
  step with tag_spec h as ⟨t, et⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨rho, hρ⟩
  replace hρ : digestV rho = rhoOf E.C (digestV σ) := by
    rw [hρ, et, rhoOf, ← wordsV_digest]; simp [tags.RHO]
  step
  step with expand_a_spec E.wf as ⟨o, ho⟩
  rw [hρ] at ho
  cases eA : expandA E.C (rhoOf E.C (digestV σ)) with
  | none => rw [eA] at ho; simp [ho]
  | some A =>
  rw [eA] at ho
  obtain ⟨a, rfl, ha⟩ := ho
  set c := E.C.keyCoins (E.C.keyTape hashFn (digestV σ)) with hc
  have : E.cx.s.n.val * E.cx.s.m.val ≤ 256 := by rw [hn, hm]; exact n3
  step as ⟨i1, e1⟩
  rw [hn, hm] at e1
  step with small_spec E.wf σ 0#u64 i1 (Equiv.refl _) e1 (by omega) as ⟨s, hs⟩
  step with small_spec E.wf σ 1#u64 i1 (Equiv.refl _) e1 (by omega) as ⟨e, he⟩
  replace hs : MatVals E.wf.rg s.val (c.S.map E.P.red) := hs
  replace he : MatVals E.wf.rg e.val (c.E.map E.P.red) := he
  have : E.cx.s.n.val * tm.val ≤ 512 := by rw [hn, etm]; exact n4
  step as ⟨i2, e2⟩
  rw [hn, etm] at e2
  step with small_spec E.wf σ 2#u64 i2 finProdFinEquiv e2 n4 as ⟨pr, hpr⟩
  step with small_spec E.wf σ 3#u64 i2 finProdFinEquiv e2 n4 as ⟨pu, hpu⟩
  have : E.cx.s.m.val * tm.val ≤ 512 := by rw [hm, etm]; exact n5
  step as ⟨i3, e3⟩
  rw [hm, etm] at e3
  step with small_spec E.wf σ 4#u64 i3 finProdFinEquiv e3 n5 as ⟨pv, hpv⟩
  replace hpr : MatVals E.wf.rg pr.val (cols (c.Pr.map E.P.red)) := hpr
  replace hpu : MatVals E.wf.rg pu.val (cols (c.Pu.map E.P.red)) := hpu
  replace hpv : MatVals E.wf.rg pv.val (cols (c.Pv.map E.P.red)) := hpv
  step with prf_keys_spec E.wf as ⟨k, hk⟩
  step with lifts_spec E.wf k.deref (deref_val _ ▸ hk) as ⟨kt, hkt⟩
  step with matmul_spec E.wf.rg a.deref s.deref _ _ _ hn hn hm (deref_val _ ▸ ha) (deref_val _ ▸ hs)
    (by omega) (by omega) (by omega) (by omega) as ⟨b0, hb0⟩
  step with mat_vadd_spec E.wf b0.slice e.deref hb0 (deref_val _ ▸ he) as ⟨b, hb⟩
  step with transpose_spec E.wf.rg _ a.deref _ _ hd hn hn (deref_val _ ▸ ha) as ⟨at', hat⟩
  step with matmul_spec E.wf.rg at'.deref pr.deref _ _ _ hn hn etm (deref_val _ ▸ hat)
    (deref_val _ ▸ hpr) (by omega) (by omega) (by omega) (by omega) as ⟨u0, hu0⟩
  step with mat_vadd_spec E.wf u0.slice pu.deref hu0 (deref_val _ ▸ hpu) as ⟨u, hu⟩
  step with transpose_spec E.wf.rg _ (alloc.vec.Vec.deref ⟨b⟩) _ _ hd hn hm
    (by rw [deref_val]; exact hb) as ⟨bt, hbt⟩
  step with matmul_spec E.wf.rg bt.deref pr.deref _ _ _ hm hn etm (deref_val _ ▸ hbt)
    (deref_val _ ▸ hpr) (by omega) (by omega) (by omega) (by omega) as ⟨v0, hv0⟩
  step with mat_vadd_spec E.wf v0.slice pv.deref hv0 (deref_val _ ▸ hpv) as ⟨v1, hv1⟩
  step with scale_spec E.wf.rg E.cx.tinv.deref kt.deref (deref_val _ ▸ E.wf.tinv)
    (deref_val _ ▸ hkt) as ⟨x, hx⟩
  step with diagonal_spec E.wf x.deref (deref_val _ ▸ hx) as ⟨dg, hdg⟩
  step with mat_vadd_spec E.wf v1 dg.deref hv1 (deref_val _ ▸ hdg) as ⟨v, hv⟩
  step; step; step
  have m1 : E.P.n * ((E.P.e + 1) * E.P.m) * E.P.N ≤ 512 * 1024 := Nat.mul_le_mul n4 s1
  have m2 : E.P.m * ((E.P.e + 1) * E.P.m) * E.P.N ≤ 512 * 1024 := Nat.mul_le_mul n5 s1
  have m3 : (E.P.e + 1) * E.P.N ≤ 2 * 1024 := Nat.mul_le_mul (by omega) s1
  have l1 := hpr.len; have l2 := hpu.len; have l3 := hpv.len; have l4 := hkt.len
  step with extend_spec pr pu (by scalar_tac) as ⟨w1, hw1⟩
  step with extend_spec w1 pv (by rw [hw1, List.length_append]; scalar_tac) as ⟨w2, hw2⟩
  step with extend_spec w2 kt (by simp only [hw2, hw1, List.length_append]; scalar_tac) as ⟨w3, hw3⟩
  step with transpose_spec E.wf.rg _ s.deref _ _ hd hn hm (deref_val _ ▸ hs) as ⟨st, hst⟩
  step with transpose_spec E.wf.rg _ e.deref _ _ hd hn hm (deref_val _ ▸ he) as ⟨et', het⟩
  refine ⟨_, rfl, ha, ⟨hρ, hb, hu, ?_⟩, hst, het, ?_, hk⟩
  · refine (?_ : _ = cols (c.pub A).V) ▸ hv
    funext i j
    refine congrArg₂ (fun a b : E.P.Rq => a + b) rfl ?_
    show (if i = (finProdFinEquiv.symm j).2 then _ else 0) =
      E.P.tinv * E.P.red (if i = (finProdFinEquiv.symm j).2 then _ else 0)
    split_ifs
    · rfl
    · simp
  · show Vals _ w3.val _
    rw [hw3, hw2, hw1]
    exact (((hpr.list (h := h)).app (hpu.list (h := h))).app (hpv.list (h := h))).app hkt.list

end Sylvanite.Impl
