import Meta.Num
import Sylvanite.Proof.Impl.ProtoLinalg
import Sylvanite.Proof.Impl.WireBytes
import Sylvanite.Proof.Impl.Compress
/-! Bodies and ciphertexts in wire.rs. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem flatMap_range {α : Type} (a n : ℕ) (g : ℕ → α) :
    ((List.finRange a).flatMap fun i : Fin a => (List.range n).map fun t => g (i.val * n + t)) =
      (List.range (a * n)).map g := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, add_mul, one_mul,
      List.range_add, List.map_append, ← ih]
    simp [Function.comp_def]

theorem flat3_range {α : Type} (a b c : ℕ) (g : ℕ → α) :
    (flat3 fun (i : Fin a) (j : Fin b) (k : Fin c) => g ((i * b + j) * c + k)) =
      (List.range (a * b * c)).map g := by
  rw [mul_assoc, ← flatMap_range, flat3]
  congr 1; funext i
  rw [← flatMap_range]
  congr 1; funext j
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  congr 1; ring

theorem nats_flat3 {a b c : ℕ} {l : List U64} (hl : l.length = a * b * c) :
    nats l = flat3 fun (i : Fin a) (j : Fin b) (k : Fin c) => l[(i * b + j) * c + k]!.val := by
  rw [flat3_range a b c fun t => l[t]!.val, ← hl]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have : k < l.length := by simpa using h1
  simp [List.getElem?_eq_getElem this]

theorem len_of_flat3 {a b c : ℕ} {l : List U64} {f : Fin a → Fin b → Fin c → ℕ}
    (h : nats l = flat3 f) : l.length = a * b * c := by
  have := congrArg List.length h
  rwa [List.length_map, length_flat3, ← mul_assoc] at this

theorem get_of_flat3 {a b c : ℕ} {l : List U64} {f : Fin a → Fin b → Fin c → ℕ}
    (h : nats l = flat3 f) (i j k) : l[(i.val * b + j.val) * c + k.val]!.val = f i j k :=
  congrFun (congrFun (congrFun (flat3_inj ((nats_flat3 (len_of_flat3 h)).symm.trans h)) i) j) k

theorem bd_of_flat3 {a b c B : ℕ} {l : List U64} {f : Fin a → Fin b → Fin c → ℕ}
    (h : nats l = flat3 f) (hf : ∀ i j k, f i j k < B) : Bd B l := by
  rw [Bd_iff, h]
  intro y hy; obtain ⟨i, j, k, rfl⟩ := mem_flat3 hy; exact hf ..

theorem matVals_nats (h : Ctx.WF cx C) {a b : ℕ} {l : List U64} {M : Matrix (Fin a) (Fin b) P.Rq} :
    MatVals h.rg l M ↔ nats l = flat3 fun i j u => (Neg.ntt C.logN C.ψ C.hψ (M i j) u).val := by
  constructor
  · intro hm
    rw [nats_flat3 hm.len]
    congr 1; funext i j u
    rw [← congrFun (hm.eq i j) u, blk, vw, ZMod.val_natCast_of_lt (hm.red _ _)]
    have h1 : i.val * b + j + 1 ≤ a * b := by have := i.2; have := j.2; nlinarith
    have := u.2
    rw [hm.len]; nlinarith
  · intro e
    refine ⟨len_of_flat3 e, bd_of_flat3 e fun _ _ _ => ZMod.val_lt _, fun i j => funext fun u => ?_⟩
    rw [blk, vw, get_of_flat3 e, ZMod.natCast_zmod_val]

theorem pack_spec' (bits : U32) (v : Slice U64) (out : alloc.vec.Vec U64)
    (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (hv : Bd (2 ^ bits.val) v.val)
    (hl : out.length + packedWords bits.val v.length ≤ Usize.max) :
    pack.pack bits v out ⦃ o => wordsV o.val = wordsV out.val ++ packW bits.val (nats v.val) ⦄ := by
  apply WP.spec_mono (Pack.pack_spec bits v out h1 h2 hv hl)
  rintro o ⟨e, e1, e2⟩
  rw [e1, wordsV_append, wordsV_nats e, e2, packW]

theorem unpack_spec' (bits : U32) (n : Usize) (bound : U64) (w : Slice U64) (pos : Usize)
    (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (hn : n.val * bits.val + 63 ≤ Usize.max) :
    pack.unpack bits n bound w pos ⦃ r =>
      (∀ v ∈ r, v.length = n.val ∧ Bd bound.val v.val ∧ pos.val ≤ w.length ∧
        ((wordsV w.val).drop pos.val).take (packedWords bits.val n.val) = packW bits.val (nats v.val)) ∧
      ∀ l : List ℕ, l.length = n.val → (∀ y ∈ l, y < 2 ^ bits.val ∧ y < bound.val) → pos.val ≤ w.length →
        ((wordsV w.val).drop pos.val).take (packedWords bits.val n.val) = packW bits.val l →
        ∃ v, r = some v ∧ nats v.val = l ⦄ := by
  apply WP.spec_mono (Pack.unpack_spec bits n bound w pos h1 h2 hn)
  intro r hr
  have e : ((wordsV w.val).drop pos.val).take (packedWords bits.val n.val) =
      (nats ((w.val.drop pos.val).take (packedWords bits.val n.val))).map (BitVec.ofNat 64) := by
    rw [← wordsV_nats, wordsV, wordsV, List.map_take, List.map_drop]
  rw [e]
  constructor
  · intro v hv
    obtain rfl : r = some v := hv
    split_ifs at hr with c
    · obtain ⟨a1, a2, a3⟩ := pack_of_unpack (nats_lt _) hr.symm
      exact ⟨by simpa using a2, Bd_iff.2 fun y hy => (a3 y hy).1, c, by rw [← a1, packW]⟩
    · cases hr
  · intro l hl hb hp hw
    rw [if_pos hp, map_ofNat_inj (nats_lt _) (fun _ => pack_lt) hw, ← hl,
      unpack_pack (fun y hy => (hb y hy).1) fun y hy => (hb y hy).2] at hr
    cases r with
    | none => cases hr
    | some v => exact ⟨v, rfl, Option.some.inj hr⟩

/-- Words in a body and in a ciphertext. -/
def bodyLen (C : Consts P) : ℕ := num(digestWords) + packedWords C.qb (P.n * P.m * P.N) +
  packedWords C.qb (P.n * ((P.e + 1) * P.m) * P.N) + packedWords C.qb (P.m * ((P.e + 1) * P.m) * P.N)
def ctLen (P : Params) : ℕ := packedWords P.du (P.G * P.n * P.N) + packedWords P.dv (P.G * P.m * P.N)

theorem length_bodyWords (pk : PubKey C.hashes) : (C.bodyWords pk).length = bodyLen C := by
  simp only [Consts.bodyWords, List.length_append, Consts.length_matWords, bodyLen, mul_assoc]
  rfl
theorem length_ctWords (c : P.Ct) : c.words.length = ctLen P := by
  simp only [Ct.length_words, ctWords, ctLen, mul_assoc]

theorem Ctx.WF.qb (h : Ctx.WF cx C) : 1 ≤ C.qb ∧ C.qb ≤ 48 ∧ P.q ≤ 2 ^ C.qb := by
  have h1 := h.rg.zq.bits_lo
  have h2 := h.rg.zq.bits_hi
  have h3 : 2 ^ 27 < P.q ∧ P.q < 2 ^ 48 := by rcases h.rg.zq.ok with h | h <;> omega
  rw [h.bits] at h1 h2
  refine ⟨?_, ?_, h2.le⟩
  · by_contra c
    rw [show C.qb = 0 by omega] at h2; omega
  · have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (h1.trans_lt h3.2)
    omega

theorem Ctx.WF.prods (h : Ctx.WF cx C) : (P.e + 1) * P.m ≤ 32 ∧ P.n * P.m ≤ 256 ∧
    P.n * ((P.e + 1) * P.m) ≤ 512 ∧ P.m * ((P.e + 1) * P.m) ≤ 512 ∧ P.G * P.n ≤ 256 ∧ P.G * P.m ≤ 256 := by
  obtain ⟨-, a, b, c, d, -⟩ := h.num.small
  have e : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) b
  exact ⟨e, Nat.mul_le_mul a b, Nat.mul_le_mul a e, Nat.mul_le_mul b e, Nat.mul_le_mul c a,
    Nat.mul_le_mul c b⟩

theorem packed_le {k N bits K B : ℕ} (hk : k ≤ K) (hN : N ≤ 1024) (hb : bits ≤ B) :
    k * N ≤ K * 1024 ∧ k * N * bits ≤ K * 1024 * B ∧ packedWords bits (k * N) ≤ K * 16 * B := by
  have a : k * N ≤ K * 1024 := Nat.mul_le_mul hk hN
  have b : k * N * bits ≤ K * 1024 * B := Nat.mul_le_mul a hb
  refine ⟨a, b, ?_⟩
  have : K * 1024 * B = 64 * (K * 16 * B) := by ring
  unfold packedWords; omega

theorem bodyLen_le (h : Ctx.WF cx C) : bodyLen C ≤ 2 ^ 21 := by
  obtain ⟨-, a, b, c, -⟩ := h.prods
  have hN := h.num.small.1
  have := packed_le a hN h.qb.2.1
  have := packed_le b hN h.qb.2.1
  have := packed_le c hN h.qb.2.1
  unfold bodyLen; omega

theorem ctLen_le (h : Ctx.WF cx C) : ctLen P ≤ 2 ^ 19 := by
  obtain ⟨-, -, -, -, a, b⟩ := h.prods
  have hN := h.num.small.1
  have := packed_le a hN h.num.comp.2.1
  have := packed_le b hN h.num.comp.2.2.2.2.1
  unfold ctLen; omega

theorem mul_ok (x y : Usize) {a b : ℕ} (hx : x.val = a) (hy : y.val = b) (h : a * b ≤ 2 ^ 30) :
    x * y ⦃ r => r.val = a * b ⦄ := by
  subst hx hy
  step as ⟨r, hr⟩
  exact hr

theorem packed_ok (bits : U32) (n : Usize) {b k : ℕ} (hb : bits.val = b) (hn : n.val = k)
    (h : k * b ≤ 2 ^ 30) : pack.packed_words bits n ⦃ r => r.val = packedWords b k ⦄ := by
  subst hb hn
  exact Pack.packed_words_spec bits n (by scalar_tac)

theorem body_words_spec (h : Ctx.WF cx C) : wire.body_words cx ⦃ r => r.val = bodyLen C ⦄ := by
  obtain ⟨p0, a, b, c, -⟩ := h.prods
  have hN := h.num.small.1
  have := packed_le a hN h.qb.2.1
  have := packed_le b hN h.qb.2.1
  have := packed_le c hN h.qb.2.1
  unfold wire.body_words params.HW
  step with mul_ok _ _ h.num.tau h.num.m as ⟨tm, e0⟩
  step with mul_ok _ _ h.num.n h.num.m as ⟨i, e1⟩
  step with mul_ok _ _ e1 h.num.deg as ⟨i1, e2⟩
  step with packed_ok _ _ h.bits e2 as ⟨i2, e3⟩
  step as ⟨i3, e4⟩
  step with mul_ok _ _ h.num.n e0 as ⟨i4, e5⟩
  step with mul_ok _ _ e5 h.num.deg as ⟨i5, e6⟩
  step with packed_ok _ _ h.bits e6 as ⟨i6, e7⟩
  step as ⟨i7, e8⟩
  step with mul_ok _ _ h.num.m e0 as ⟨i8, e9⟩
  step with mul_ok _ _ e9 h.num.deg as ⟨i9, e10⟩
  step with packed_ok _ _ h.bits e10 as ⟨i10, e11⟩
  step as ⟨r, e12⟩
  unfold bodyLen; omega

theorem pcast32 (x : Usize) {a : ℕ} (hx : x.val = a) (h : a ≤ 32) : (UScalar.cast .U32 x).val = a := by
  rw [UScalar.cast_val_eq, hx]; exact Nat.mod_eq_of_lt (by simp; omega)

theorem cu_words_spec (h : Ctx.WF cx C) :
    wire.cu_words cx ⦃ r => r.val = packedWords P.du (P.G * P.n * P.N) ⦄ := by
  obtain ⟨-, -, -, -, a, b⟩ := h.prods
  have := packed_le a h.num.small.1 h.num.comp.2.1
  unfold wire.cu_words
  simp only [lift, bind_tc_ok]
  step with mul_ok _ _ h.num.cts h.num.n as ⟨i, e1⟩
  step with mul_ok _ _ e1 h.num.deg as ⟨i1, e2⟩
  exact packed_ok _ _ (pcast32 _ h.num.du h.num.comp.2.1) e2 (by omega)

theorem ct_words_spec (h : Ctx.WF cx C) : wire.ct_words cx ⦃ r => r.val = ctLen P ⦄ := by
  obtain ⟨-, -, -, -, a, b⟩ := h.prods
  have := packed_le a h.num.small.1 h.num.comp.2.1
  have := packed_le b h.num.small.1 h.num.comp.2.2.2.2.1
  unfold wire.ct_words
  step with cu_words_spec h as ⟨i0, e0⟩
  simp only [lift, bind_tc_ok]
  step with mul_ok _ _ h.num.cts h.num.m as ⟨i, e1⟩
  step with mul_ok _ _ e1 h.num.deg as ⟨i1, e2⟩
  step with packed_ok _ _ (pcast32 _ h.num.dv h.num.comp.2.2.2.2.1) e2 as ⟨i2, e3⟩
  step as ⟨r, e⟩
  unfold ctLen; omega

theorem response_len_spec (h : Ctx.WF cx C) :
    wire.response_len cx ⦃ r => r.val = num(fpBytes) * P.nMain + if P.nChk = 0 then 0 else num(digestBytes) ⦄ := by
  have := h.num.small
  have := h.num.nMain
  have := h.num.slots
  unfold wire.response_len params.FP_BYTES params.DIGEST_BYTES
  step as ⟨i, e⟩
  split
  · step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac)]; scalar_tac
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)]; scalar_tac

theorem ctWords_inj (_h : Ctx.WF cx C) {c c' : P.Ct} (e : c.words = c'.words) : c = c' :=
  Ct.words_injective e
theorem bodyWords_inj (h : Ctx.WF cx C) {a b : PubKey C.hashes}
    (e : C.bodyWords a = C.bodyWords b) : a = b := C.bodyWords_injective h.qb.2.2 e

theorem put_body_spec (E : Env) (x : wire.Body) {pk} (hx : E.BodyRep x pk) :
    wire.put_body E.cx x ⦃ o => wordsV o.val = E.C.bodyWords pk ⦄ := by
  have h := E.wf
  obtain ⟨p0, a, b, c, -⟩ := h.prods
  have hN := h.num.small.1
  obtain ⟨q1, q2, q3⟩ := h.qb
  have := packed_le a hN q2
  have := packed_le b hN q2
  have := packed_le c hN q2
  have hb := h.bits
  have lb := hx.b.len
  have lu := hx.u.len
  have lv := hx.v.len
  unfold wire.put_body
  step as ⟨s, hs⟩
  step as ⟨o0, h0⟩
  have w0 : wordsV o0.val = List.ofFn (show Digest from pk.seed) := by
    rw [← hx.rho, ← wordsV_digest, show o0.val = s.val by rw [h0]; rfl, hs]; simp
  have l0 : o0.val.length = num(digestWords) := (length_wordsV _).symm.trans ((congrArg List.length w0).trans List.length_ofFn)
  step with pack_spec' E.cx.rg.zq.bits x.b.deref o0 (by omega) (by omega)
    (by rw [deref_val, hb]; exact hx.b.red.mono q3)
    (by simp only [Slice.length, deref_val, hb, lb]; scalar_tac) as ⟨o1, h1⟩
  have l1 := congrArg List.length h1
  simp only [List.length_append, length_wordsV, length_packW, List.length_map, deref_val, hb, lb, l0] at l1
  step with pack_spec' E.cx.rg.zq.bits x.u.deref o1 (by omega) (by omega)
    (by rw [deref_val, hb]; exact hx.u.red.mono q3)
    (by simp only [Slice.length, deref_val, hb, lu]; scalar_tac) as ⟨o2, h2⟩
  have l2 := congrArg List.length h2
  simp only [List.length_append, length_wordsV, length_packW, List.length_map, deref_val, hb, lu, l1] at l2
  apply WP.spec_mono (pack_spec' E.cx.rg.zq.bits x.v.deref o2 (by omega) (by omega)
    (by rw [deref_val, hb]; exact hx.v.red.mono q3)
    (by simp only [Slice.length, deref_val, hb, lv]; scalar_tac))
  intro o ho
  rw [ho, h2, h1, w0, deref_val, deref_val, deref_val, hb, (matVals_nats h).1 hx.b,
    (matVals_nats h).1 hx.u, (matVals_nats h).1 hx.v]
  rfl

theorem take_four {α : Type} (l : List α) (a b c d : ℕ) : l.take (a + b + c + d) =
    l.take a ++ (l.drop a).take b ++ (l.drop (a + b)).take c ++ (l.drop (a + b + c)).take d := by
  rw [List.take_add, List.take_add, List.take_add]

theorem get_body_spec (E : Env) (w : Slice U64) :
    wire.get_body E.cx w ⦃ r =>
      (∀ x ∈ r, ∃ pk, E.BodyRep x pk ∧ (wordsV w.val).take (bodyLen E.C) = E.C.bodyWords pk) ∧
      ∀ pk, (wordsV w.val).take (bodyLen E.C) = E.C.bodyWords pk → ∃ x, r = some x ∧ E.BodyRep x pk ⦄ := by
  have h := E.wf
  obtain ⟨p0, a, b, c, -⟩ := h.prods
  have hN := h.num.small.1
  obtain ⟨q1, q2, q3⟩ := h.qb
  have := packed_le a hN q2
  have := packed_le b hN q2
  have := packed_le c hN q2
  have hb := h.bits
  have hq := h.num.q
  -- what an encoding says about each section
  have S : ∀ pk, (wordsV w.val).take (bodyLen E.C) = E.C.bodyWords pk → bodyLen E.C ≤ w.length ∧
      ((wordsV w.val).drop num(digestWords)).take (packedWords E.C.qb (E.P.n * E.P.m * E.P.N)) =
        E.C.matWords (Equiv.refl _) pk.mat.B ∧
      ((wordsV w.val).drop (num(digestWords) + packedWords E.C.qb (E.P.n * E.P.m * E.P.N))).take
        (packedWords E.C.qb (E.P.n * ((E.P.e + 1) * E.P.m) * E.P.N)) =
        E.C.matWords finProdFinEquiv pk.mat.U ∧
      ((wordsV w.val).drop (num(digestWords) + packedWords E.C.qb (E.P.n * E.P.m * E.P.N) +
        packedWords E.C.qb (E.P.n * ((E.P.e + 1) * E.P.m) * E.P.N))).take
        (packedWords E.C.qb (E.P.m * ((E.P.e + 1) * E.P.m) * E.P.N)) =
        E.C.matWords finProdFinEquiv pk.mat.V := by
    intro pk e
    have hl := congrArg List.length e
    rw [length_bodyWords, List.length_take, length_wordsV] at hl
    have hl' : bodyLen E.C ≤ w.val.length := by omega
    refine ⟨hl', ?_⟩
    unfold bodyLen at e hl'
    rw [take_four, Consts.bodyWords] at e
    obtain ⟨e, e3⟩ := List.append_inj' e (by
      simp only [Consts.length_matWords, List.length_take, List.length_drop, length_wordsV, ← mul_assoc]
      simp only [mul_assoc] at *; omega)
    obtain ⟨e, e2⟩ := List.append_inj' e (by
      simp only [Consts.length_matWords, List.length_take, List.length_drop, length_wordsV, ← mul_assoc]
      simp only [mul_assoc] at *; omega)
    obtain ⟨e, e1⟩ := List.append_inj' e (by
      simp only [Consts.length_matWords, List.length_take, List.length_drop, length_wordsV, ← mul_assoc]
      simp only [mul_assoc] at *; omega)
    exact ⟨e1, e2, e3⟩
  have V : ∀ {a b : ℕ} (M : Fin a → Fin b → E.P.Rq), ∀ y ∈ flat3 fun i j u =>
      (Neg.ntt E.C.logN E.C.ψ E.C.hψ (M i j) u).val, y < 2 ^ E.C.qb ∧ y < E.P.q := by
    intro a b M y hy
    obtain ⟨i, j, k, rfl⟩ := mem_flat3 hy
    exact ⟨(ZMod.val_lt _).trans_le q3, ZMod.val_lt _⟩
  unfold wire.get_body params.HW
  step with mul_ok _ _ h.num.tau h.num.m as ⟨tm, e0⟩
  step with mul_ok _ _ h.num.n h.num.m as ⟨i, e1⟩
  step with mul_ok _ _ e1 h.num.deg as ⟨nb, e2⟩
  step with mul_ok _ _ h.num.n e0 as ⟨i1, e5⟩
  step with mul_ok _ _ e5 h.num.deg as ⟨nu, e6⟩
  step with packed_ok _ _ h.bits e2 as ⟨i2, e3⟩
  step as ⟨ou, e4⟩
  step with packed_ok _ _ h.bits e6 as ⟨i3, e7⟩
  step as ⟨ov, e8⟩
  step with unpack_spec' E.cx.rg.zq.bits nb E.cx.s.q w num(digestWords)#usize (by omega) (by omega) (by rw [e2, hb]; scalar_tac) as ⟨o, A1, B1⟩
  simp only [hb, hq, e2, show (num(digestWords)#usize).val = num(digestWords) from rfl] at A1 B1
  cases o with
  | none =>
    refine (WP.spec_ok _).2 ⟨by simp, fun pk e => ?_⟩
    obtain ⟨l, s1, -⟩ := S pk e
    obtain ⟨v, hv, -⟩ := B1 _ (by rw [length_flat3, mul_assoc]) (V _) (by unfold bodyLen at l; omega) s1
    cases hv
  | some vb =>
  step with unpack_spec' E.cx.rg.zq.bits nu E.cx.s.q w ou (by omega) (by omega) (by rw [e6, hb]; scalar_tac) as ⟨o, A2, B2⟩
  simp only [hb, hq, e6, e4, e3] at A2 B2
  cases o with
  | none =>
    refine (WP.spec_ok _).2 ⟨by simp, fun pk e => ?_⟩
    obtain ⟨l, -, s1, -⟩ := S pk e
    obtain ⟨v, hv, -⟩ := B2 _ (by rw [length_flat3, mul_assoc E.P.n]) (V _) (by unfold bodyLen at l; omega) s1
    cases hv
  | some vu =>
  step with mul_ok _ _ h.num.m e0 as ⟨i8, e9⟩
  step with mul_ok _ _ e9 h.num.deg as ⟨nv, e10⟩
  step with unpack_spec' E.cx.rg.zq.bits nv E.cx.s.q w ov (by omega) (by omega) (by rw [e10, hb]; scalar_tac) as ⟨o, A3, B3⟩
  simp only [hb, hq, e10, e8, e7, e4, e3] at A3 B3
  cases o with
  | none =>
    refine (WP.spec_ok _).2 ⟨by simp, fun pk e => ?_⟩
    obtain ⟨l, -, -, s1⟩ := S pk e
    obtain ⟨v, hv, -⟩ := B3 _ (by rw [length_flat3, mul_assoc E.P.m]) (V _) (by unfold bodyLen at l; omega) s1
    cases hv
  | some vv =>
  obtain ⟨b1, b2, b3, b4⟩ := A1 vb rfl
  obtain ⟨u1, u2, -, u4⟩ := A2 vu rfl
  obtain ⟨v1, v2, -, v4⟩ := A3 vv rfl
  step with digest_at_spec w b3 as ⟨d, hd⟩
  obtain ⟨B, hB⟩ := h.rg.exists_matVals b1 b2
  obtain ⟨U, hU⟩ := h.rg.exists_matVals u1 u2
  obtain ⟨V', hV⟩ := h.rg.exists_matVals v1 v2
  have cc : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin ((E.P.e + 1) * E.P.m)) E.P.Rq),
      cols (P := E.P) (fun i c => M i (finProdFinEquiv c)) = M := fun M => by
    funext i j; exact congrArg (M i) (finProdFinEquiv.apply_symm_apply j)
  let pk : PubKey E.C.hashes :=
    ⟨digestV d, B, fun i c => U i (finProdFinEquiv c), fun i c => V' i (finProdFinEquiv c)⟩
  have R : E.BodyRep ⟨d, vb, vu, vv⟩ pk := ⟨rfl, hB, (cc U).symm ▸ hU, (cc V').symm ▸ hV⟩
  have T : (wordsV w.val).take (bodyLen E.C) = E.C.bodyWords pk := by
    rw [bodyLen, take_four, ← hd, b4, u4, v4, (matVals_nats h).1 R.b, (matVals_nats h).1 R.u,
      (matVals_nats h).1 R.v]
    rfl
  exact ⟨fun x hx => by cases hx; exact ⟨pk, R, T⟩,
    fun pk' e => ⟨_, rfl, bodyWords_inj h (T.symm.trans e) ▸ R⟩⟩

theorem put_ct_spec (h : Ctx.WF cx C) (cu cv : Slice U64) (c : P.Ct)
    (hu : nats cu.val = flat3 fun γ a i => (c.cu γ a i).val)
    (hv : nats cv.val = flat3 fun γ a i => (c.cv γ a i).val) :
    wire.put_ct cx cu cv ⦃ o => bytesV o.val = c.enc ⦄ := by
  obtain ⟨c1, c2, -, c3, c4, -⟩ := h.num.comp
  have d1 := pcast32 _ h.num.du c2
  have d2 := pcast32 _ h.num.dv c4
  have hl := ctLen_le h
  unfold ctLen at hl
  have hm : 2 ^ 32 - 1 ≤ Usize.max := by clear * -; scalar_tac
  have z1 : (alloc.vec.Vec.new U64).val.length = 0 := rfl
  have z2 : (alloc.vec.Vec.new U8).val.length = 0 := rfl
  have lu := len_of_flat3 hu
  have lv := len_of_flat3 hv
  unfold wire.put_ct
  simp only [lift, bind_tc_ok]
  step with pack_spec' (UScalar.cast .U32 cx.s.du) cu (alloc.vec.Vec.new U64) (by omega) (by omega)
    (by rw [d1]; exact bd_of_flat3 hu fun _ _ _ => Fin.is_lt _)
    (by simp only [Slice.length, alloc.vec.Vec.length, d1, lu]; omega) as ⟨o1, h1⟩
  have l1 := congrArg List.length h1
  simp only [List.length_append, length_wordsV, length_packW, List.length_map, d1, lu] at l1
  step with pack_spec' (UScalar.cast .U32 cx.s.dv) cv o1 (by omega) (by omega)
    (by rw [d2]; exact bd_of_flat3 hv fun _ _ _ => Fin.is_lt _)
    (by simp only [Slice.length, alloc.vec.Vec.length, d2, lv]; omega) as ⟨o2, h2⟩
  have l2 := congrArg List.length h2
  simp only [List.length_append, length_wordsV, length_packW, List.length_map, d2, lv] at l2
  apply WP.spec_mono (words_to_bytes_spec' o2.deref (alloc.vec.Vec.new U8) 
    (by simp only [Slice.length, alloc.vec.Vec.length, deref_val]; omega))
  intro o ho
  rw [ho, deref_val, h2, h1, d1, d2, hu, hv]
  rfl

theorem decompress_spec' (h : Ctx.WF cx C) (x : Slice U64) (d : U32) {D a b : ℕ} (hd : d.val = D)
    (h1 : 1 ≤ D) (h2 : D ≤ 32) (h3 : 2 ^ D ≤ P.q) (f : Fin a → Fin b → Fin P.N → Fin (2 ^ D))
    (hx : nats x.val = flat3 fun γ a i => (f γ a i).val) :
    pack.decompress_vec cx.rg.zq x d ⦃ o => Coefs2 P.q P.N o.val fun γ i => P.decompressR D (f γ i) ⦄ := by
  subst hd
  apply WP.spec_mono (Pack.decompress_vec_spec h.rg.zq x d h1 h2
    (bd_of_flat3 hx fun _ _ _ => Fin.is_lt _))
  intro o ho
  have e : nats o.val = flat3 fun γ a i => decompress P.q d.val (f γ a i).val := by
    rw [ho, hx]; simp [flat3, List.map_flatMap, List.map_ofFn, Function.comp_def]
  have : 0 < 2 ^ d.val := by positivity
  refine ⟨len_of_flat3 e, bd_of_flat3 e fun _ _ _ => decompress_lt (by omega) (Fin.is_lt _),
    fun i j => ?_⟩
  unfold cf decompressR
  congr 1; funext u
  rw [blk, vw, get_of_flat3 e]; rfl

theorem decompress_u_spec (h : Ctx.WF cx C) (cu : Slice U64) (d : U32) (c : P.Ct) (hd : d.val = P.du)
    (hu : nats cu.val = flat3 fun γ a i => (c.cu γ a i).val) :
    pack.decompress_vec cx.rg.zq cu d ⦃ o => Coefs2 P.q P.N o.val c.u ⦄ :=
  decompress_spec' h cu d hd h.num.comp.1 h.num.comp.2.1 h.num.comp.2.2.1 c.cu hu

theorem decompress_v_spec (h : Ctx.WF cx C) (cv : Slice U64) (d : U32) (c : P.Ct) (hd : d.val = P.dv)
    (hv : nats cv.val = flat3 fun γ a i => (c.cv γ a i).val) :
    pack.decompress_vec cx.rg.zq cv d ⦃ o => Coefs2 P.q P.N o.val c.v ⦄ :=
  decompress_spec' h cv d hd h.num.comp.2.2.2.1 h.num.comp.2.2.2.2.1 h.num.comp.2.2.2.2.2 c.cv hv

theorem exists_flat3 {a b c B : ℕ} {l : List U64} (hl : l.length = a * b * c) (hb : Bd B l) :
    ∃ f : Fin a → Fin b → Fin c → Fin B, nats l = flat3 fun i j k => (f i j k).val := by
  refine ⟨fun i j k => ⟨l[(i * b + j) * c + k]!.val, hb _ ?_⟩, nats_flat3 hl⟩
  have h1 : i.val * b + j + 1 ≤ a * b := by have := i.2; have := j.2; nlinarith
  have := k.2
  rw [hl]; nlinarith

theorem one_shl (d : U32) {D : ℕ} (hd : d.val = D) (h : D ≤ 32) :
    1#u64 <<< d ⦃ r => r.val = 2 ^ D ⦄ := by
  step as ⟨r, hr⟩
  have : 2 ^ D ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h
  rw [hr, hd, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega

theorem get_ct_spec (h : Ctx.WF cx C) (w : Slice U64) :
    wire.get_ct cx w ⦃ r =>
      (r.isSome → ∃ c : P.Ct, (wordsV w.val).take (ctLen P) = c.words) ∧
      ∀ c : P.Ct, (wordsV w.val).take (ctLen P) = c.words → ∃ u v, r = some (u, v) ∧
        Coefs2 P.q P.N u.val c.u ∧ Coefs2 P.q P.N v.val c.v ⦄ := by
  obtain ⟨c1, c2, -, c3, c4, -⟩ := h.num.comp
  have d1 := pcast32 _ h.num.du c2
  have d2 := pcast32 _ h.num.dv c4
  obtain ⟨-, -, -, -, a, b⟩ := h.prods
  have := packed_le a h.num.small.1 c2
  have := packed_le b h.num.small.1 c4
  have S : ∀ c : P.Ct, (wordsV w.val).take (ctLen P) = c.words → ctLen P ≤ w.length ∧
      ((wordsV w.val).drop 0).take (packedWords P.du (P.G * P.n * P.N)) =
        packW P.du (flat3 fun γ a i => (c.cu γ a i).val) ∧
      ((wordsV w.val).drop (packedWords P.du (P.G * P.n * P.N))).take
        (packedWords P.dv (P.G * P.m * P.N)) = packW P.dv (flat3 fun γ a i => (c.cv γ a i).val) := by
    intro c e
    have hl := congrArg List.length e
    rw [length_ctWords, List.length_take, length_wordsV] at hl
    have hl' : ctLen P ≤ w.val.length := by omega
    refine ⟨hl', ?_⟩
    unfold ctLen at e hl'
    rw [List.take_add, Ct.words] at e
    exact List.append_inj e (by
      simp only [length_packW, length_flat3, List.length_take, List.length_drop, length_wordsV, ← mul_assoc]
      omega)
  have V : ∀ {a b D : ℕ} (f : Fin a → Fin b → Fin P.N → Fin (2 ^ D)),
      ∀ y ∈ flat3 fun i j u => (f i j u).val, y < 2 ^ D ∧ y < 2 ^ D := by
    intro a b D f y hy
    obtain ⟨i, j, k, rfl⟩ := mem_flat3 hy
    exact ⟨Fin.is_lt _, Fin.is_lt _⟩
  unfold wire.get_ct
  simp only [lift, bind_tc_ok]
  step with mul_ok _ _ h.num.cts h.num.n as ⟨i, e1⟩
  step with mul_ok _ _ e1 h.num.deg as ⟨i1, e2⟩
  step with one_shl _ d1 c2 as ⟨i2, e3⟩
  step with unpack_spec' (UScalar.cast .U32 cx.s.du) i1 i2 w 0#usize (by omega) (by omega) (by rw [e2, d1]; scalar_tac) as ⟨o, A1, B1⟩
  simp only [d1, e2, e3, show (0#usize).val = 0 from rfl] at A1 B1
  cases o with
  | none =>
    refine (WP.spec_ok _).2 ⟨by simp, fun c e => ?_⟩
    obtain ⟨l, s1, -⟩ := S c e
    obtain ⟨v, hv, -⟩ := B1 _ (by rw [length_flat3, mul_assoc]) (V _) (by omega) s1
    cases hv
  | some cu =>
  step with mul_ok _ _ h.num.cts h.num.m as ⟨i3, e4⟩
  step with mul_ok _ _ e4 h.num.deg as ⟨i4, e5⟩
  step with one_shl _ d2 c4 as ⟨i5, e6⟩
  step with cu_words_spec h as ⟨i6, e7⟩
  step with unpack_spec' (UScalar.cast .U32 cx.s.dv) i4 i5 w i6 (by omega) (by omega) (by rw [e5, d2]; scalar_tac) as ⟨o, A2, B2⟩
  simp only [d2, e5, e6, e7] at A2 B2
  cases o with
  | none =>
    refine (WP.spec_ok _).2 ⟨by simp, fun c e => ?_⟩
    obtain ⟨l, -, s1⟩ := S c e
    obtain ⟨v, hv, -⟩ := B2 _ (by rw [length_flat3, mul_assoc]) (V _) (by unfold ctLen at l; omega) s1
    cases hv
  | some cv =>
  obtain ⟨u1, u2, -, u4⟩ := A1 cu rfl
  obtain ⟨v1, v2, -, v4⟩ := A2 cv rfl
  obtain ⟨f, hf⟩ := exists_flat3 u1 u2
  obtain ⟨g, hg⟩ := exists_flat3 v1 v2
  have T : (wordsV w.val).take (ctLen P) = (⟨f, g⟩ : P.Ct).words := by
    rw [ctLen, List.take_add, v4, ← List.drop_zero (l := wordsV w.val), u4, hf, hg]; rfl
  step with decompress_u_spec h cu.deref _ ⟨f, g⟩ d1 (by rw [deref_val]; exact hf) as ⟨u, hu⟩
  step with decompress_v_spec h cv.deref _ ⟨f, g⟩ d2 (by rw [deref_val]; exact hg) as ⟨v, hv⟩
  refine ⟨fun _ => ⟨_, T⟩, fun c e => ?_⟩
  obtain rfl := ctWords_inj h (T.symm.trans e)
  exact ⟨u, v, rfl, hu, hv⟩

end Sylvanite.Impl
