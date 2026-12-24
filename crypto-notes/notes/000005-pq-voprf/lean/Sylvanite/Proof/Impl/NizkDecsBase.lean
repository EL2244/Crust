import Sylvanite.Proof.Impl.NizkDecsDefs
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Proof.Impl.NizkProjM
import Sylvanite.Proof.Impl.NizkProjT
import Sylvanite.Proof.Impl.Grind
import Sylvanite.Proof.Impl.Transcript
import Sylvanite.Proof.Impl.ZqMul
import Sylvanite.Proof.Math.Nizk.Wire
import Sylvanite.Gen.NizkDecs
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Impl.Merkle
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

theorem or_eq_add {a b n : ℕ} (ha : 2 ^ n ∣ a) (hb : b < 2 ^ n) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := ha
  rw [Nat.two_pow_add_eq_or_of_lt hb]

theorem Zq.WF.bits (h : Zq.WF z q) : 1 ≤ z.bits.val ∧ z.bits.val ≤ 48 := by
  have h1 := h.bits_lo; have h2 := h.bits_hi; have h3 := h.lt48; have h4 := h.ok
  constructor
  · rcases Nat.eq_zero_or_pos z.bits.val with e | e
    · rw [e] at h2; unfold QOk at h4; omega
    · exact e
  · by_contra hc
    have : 2 ^ 48 ≤ 2 ^ (z.bits.val - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem dtag_spec (hp : Decs.WF q p B) (kind : U8) (index : Usize) (hk : kind.val < 8) (hi : index.val < 2 ^ 32) :
    nizk_decs.dtag p kind index ⦃ r => r.bv = tag (Decs.dom p + kind.val) index.val ⦄ := by
  unfold nizk_decs.dtag tags.tag
  have hs := hp.sys
  have b1 : p.sys.val < 256 := by scalar_tac
  have b2 : p.suite.val < 256 := by scalar_tac
  step as ⟨k, hk'⟩
  step as ⟨j, hj⟩
  step as ⟨a, ha⟩
  step as ⟨s, hs'⟩
  step as ⟨s2, hs2⟩
  step as ⟨t, ht⟩
  step as ⟨k1, hk1⟩
  step as ⟨k2, hk2⟩
  step as ⟨u, hu⟩
  step as ⟨j1, hj1⟩
  have e1 : k.val = p.sys.val + kind.val := by
    rw [hk', UScalar.val_or]; exact or_eq_add (n := 3) (by omega) hk
  have e2 : j1.val = index.val := by rw [hj1, hj]; simp; omega
  have e3 : a.val = 21249 * 2 ^ 48 := by rw [ha]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  have e4 : s2.val = p.suite.val * 2 ^ 40 := by
    rw [hs2, hs']; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]; omega
  have e5 : k2.val = (p.sys.val + kind.val) * 2 ^ 32 := by
    rw [hk2, hk1]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq, e1]; omega
  have e6 : t.val = a.val + s2.val := by
    rw [ht, UScalar.val_or]; exact or_eq_add (n := 48) (by omega) (by omega)
  have e7 : u.val = t.val + k2.val := by
    rw [hu, UScalar.val_or]; exact or_eq_add (n := 40) (by omega) (by omega)
  rw [← Challenge.bv_ofNat, UScalar.val_or, or_eq_add (n := 32) (by omega) (by omega)]
  unfold tag Decs.dom
  congr 1; omega

theorem uniform_vec_spec (h : Zq.WF z q) (t : U64) (s : Dg) (n : Usize) :
    nizk_decs.uniform_vec z t s n ⦃ r => Option.Rel (fun (v : VecU) f => IsVec q n.val v.val (ext0 f)) r
      ((Sampler.vec q z.bits.val n.val).run (stream hashFn t.bv (digestV s) 0)).1 ⦄ := by
  unfold nizk_decs.uniform_vec
  have hb := h.bits
  step as ⟨x, hx, hv⟩
  step with zeros_spec as ⟨o, ho, ho0⟩
  step with deref_mut_spec as ⟨sl, back, h1, h2⟩
  step with Challenge.uniform_fill_spec Xof.streamSpec as ⟨b, x', s1, hx', l1, e⟩
  have hl : sl.length = n.val := by simp only [Slice.length, h1]; exact ho
  rw [hl, hv, h.q_eq] at e
  rw [Sampler.run_vec]
  have e0 : U64.bv 0#u64 = 0 := rfl
  rw [e0] at e
  have hlt : ∀ n s l, ((Sampler.many (Sampler.uniform q z.bits.val) n).run s).1 = some l → ∀ y ∈ l, y < q := by
    have tr : ∀ {α : Type} (f : Word → Option α) t s a, ((Sampler.tries f t).run s).1 = some a → ∃ w, f w = some a := by
      intro α f t
      induction t with
      | zero => intro s a h; simp [Sampler.tries, Sampler.run] at h
      | succ t ih =>
        intro s a h
        simp only [Sampler.tries, Sampler.run] at h
        split at h
        · rename_i b hb; simp only [Sampler.run, Option.some.injEq] at h; exact ⟨_, h ▸ hb⟩
        · exact ih _ _ h
    intro n
    induction n with
    | zero => intro s l h; simp [Sampler.many, Sampler.run] at h; simp [h]
    | succ n ih =>
      intro s l h
      rw [Challenge.many_succ] at h
      split at h
      · cases h
      · rename_i a ea
        obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨w, hw⟩ := tr _ _ _ _ ea
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · split at hw
          · cases hw; assumption
          · cases hw
        · exact ih _ _ h1 y hy
  have hlt' := hlt n.val (stream hashFn t.bv (digestV s) 0)
  rw [e] at hlt' ⊢
  split
  · rename_i hb'
    simp only [WP.spec_ok, hb', if_true, Option.map_some] at hlt' ⊢
    have hl1 : s1.val.length = n.val := l1.trans hl
    refine .some ⟨by rw [h2, hl1], by rw [h2]; exact Bd_iff.2 (hlt' _ rfl), fun i hi => ?_⟩
    rw [h2]
    simp [ext0, hi, Sampler.toVec, vw, List.getElem!_eq_getElem?_getD, hl1]
  · rename_i hb'
    simp only [WP.spec_ok, hb', Bool.false_eq_true, if_false, Option.map_none]
    exact .none

/-- `uniform_vec` on the challenge stream of round `i`. -/
theorem uniform_chal_spec (h : Zq.WF z q) (t : U64) (s : Dg) (n : Usize) {dom i : ℕ} (ht : t.bv = tag (dom + 5) i)
    (hi : i < 2 ^ 32) (hB : n.val * 256 ≤ 17 * B) (hB' : B ≤ 2 ^ 64) :
    nizk_decs.uniform_vec z t s n ⦃ r => Option.Rel (fun (v : VecU) f => IsVec q n.val v.val (ext0 f)) r
      ((rawChal dom B i (digestV s)).unif q z.bits.val n.val) ⦄ := by
  apply WP.spec_mono (uniform_vec_spec h t s n)
  intro r hr
  have := (⟨dom, fun _ => none, fun _ _ => none, fun _ => []⟩ : Wire Unit Unit Unit).run_chal hashFn
    (Sampler.reads_vec q z.bits.val n.val) hB hB' hi (digestV s) 0
  rw [oracle_chal _ _ hi hB'] at this
  unfold Raw.unif
  rw [this, ← ht]; exact hr

theorem expand_r_spec (hp : Decs.WF q p B) (s : Dg) (sid : U64) (pr : nizk_proj.Proj) (hr : Proj.WF q pr B)
    (a : Fin 2) (ha : sid.val = a.val) :
    nizk_decs.expand_r p s sid pr ⦃ r => RWords pr r.val (rawChal (Decs.dom p) B 1 (digestV s)) a ⦄ := by
  unfold nizk_decs.expand_r
  simp only [sylvanite_ct.public_slice, bind_tc_ok]
  step with dtag_spec hp as ⟨t, ht⟩
  · simp [tags.N_CHAL]
  step as ⟨x, hx, hv⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have := usize_max_ge
  have : i1.val * i2.val ≤ 2 ^ 8 * 2 ^ 17 := Nat.mul_le_mul (by have := hr.rows.2; omega) (by have := hr.cols.2.1; omega)
  step as ⟨i3, h3⟩
  step with zeros_spec as ⟨o, ho, ho0⟩
  step with deref_mut_spec as ⟨sl, back, e1, e2⟩
  step with Xof.fill_spec x sl hx as ⟨x', s1, hx', e, e'⟩
  have hl : sl.length = pr.rows.val / 4 * (pr.cols.val / 8) := by
    simp only [Slice.length, e1]; rw [← h1, ← h2, ← h3]; exact ho
  unfold RWords
  rw [e2, e, hl]
  apply List.map_congr_left
  intro n hn
  have := (⟨Decs.dom p, fun _ => none, fun _ _ => none, fun _ => []⟩ : Wire Unit Unit Unit).stream_chal hashFn
    (i := 1) (n := n) (by have := hr.blocks; have := List.mem_range.1 hn; omega) hp.blocks.2.2 (by norm_num)
    (digestV s) a
  rw [oracle_chal _ _ (by norm_num) hp.blocks.2.2] at this
  rw [this]
  have hv' : Xof.view x = _ := hv
  rw [hv', ht, ← Challenge.bv_ofNat sid, ha]
  simp [tags.N_CHAL]

theorem absorb_spec (hp : Decs.WF q p B) (round : Usize) (s : Dg) (msg : Slice U64) (hi : round.val < 2 ^ 32) :
    nizk_decs.absorb p round s msg
      ⦃ r => digestV r = hAbs (Decs.dom p) round.val (digestV s) (wordsV msg.val) ⦄ := by
  unfold nizk_decs.absorb
  step with dtag_spec hp as ⟨t, ht⟩
  · simp [tags.N_ABSORB]
  step as ⟨d, hd⟩
  rw [hd, ht]; simp [tags.N_ABSORB, hAbs]

theorem absorb_root_spec (hp : Decs.WF q p B) (s : Dg) (pf : Slice U64) (hl : num(digestWords) ≤ pf.length) :
    nizk_decs.absorb_root p s pf ⦃ r => digestV r = hRoot (Decs.dom p) (digestV s) (rootOf (wordsV pf.val)) ⦄ := by
  unfold nizk_decs.absorb_root params.HW
  step with dtag_spec hp as ⟨t, ht⟩
  · simp [tags.N_ROOT]
  step with range_spec as ⟨v, hv⟩
  step as ⟨d, hd⟩
  rw [hd, ht, hv]
  simp only [tags.N_ROOT, hRoot]
  congr 1
  apply List.ext_getElem
  · simp [wordsV, List.slice]; omega
  · intro i h1 h2
    have : i < num(digestWords) := by simpa using h2
    rw [List.getElem_ofFn]
    simp [wordsV, List.slice, rootOf, show i < pf.val.length by scalar_tac]

theorem brv_spec (i : Usize) (n : U32) (hn : n.val ≤ 16) :
    nizk_decs.brv i n ⦃ r => r.val = brv n.val i.val ∧ r.val < 2 ^ 16 ⦄ := by
  unfold nizk_decs.brv
  step as ⟨x, hx⟩
  have hx' : x.val = i.val := by rw [hx]; simp
  unfold nizk_decs.brv_loop
  apply loop.spec_decr_nat (fun (s : U64 × U64 × U32) => n.val - s.2.2.val)
    (fun s => s.2.2.val ≤ n.val ∧ s.1.val < 2 ^ s.2.2.val ∧
      s.1.val * 2 ^ (n.val - s.2.2.val) + brv (n.val - s.2.2.val) s.2.1.val = brv n.val i.val)
  · rintro ⟨r, y, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_decs.brv_loop.body
    have : 2 ^ j.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
    split
    · have hj : j.val < n.val := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have hb' : b.val = y.val % 2 := by rw [hb]; simp
      step as ⟨r1, hr1⟩
      step as ⟨y1, hy1⟩
      step as ⟨j1, hj1⟩
      obtain ⟨k, hk⟩ : ∃ k, n.val - j.val = k + 1 := ⟨n.val - j.val - 1, by omega⟩
      refine ⟨by omega, by rw [hj1, pow_succ]; omega, ?_, by omega⟩
      rw [hk, brv] at h3
      rw [show n.val - j1.val = k by omega, ← h3, hr1, ha, hb', hy1, Nat.shiftRight_one]; ring
    · have hj : j.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hj, Nat.sub_self] at h3
      exact ⟨by simpa [brv] using h3, by omega⟩
  · simp [hx']

theorem point_powers_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (i n : Usize) :
    nizk_decs.point_powers z p i n
      ⦃ r => IsVec q n.val r.val fun j => nttPoint p.logn.val (p.psi.val : ZMod q) i.val ^ j ⦄ := by
  unfold nizk_decs.point_powers
  step with brv_spec _ _ hp.logn as ⟨a, ha, ha'⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with pow_spec h _ _ hp.psi_lt as ⟨x, hx, hx'⟩
  have := h.lt48
  step with powers_spec h as ⟨r, r1, r2, r3⟩
  refine ⟨r1, r2, fun j hj => ?_⟩
  rw [r3 j hj, hx', hc, hb, ha, nttPoint]

theorem words_nats (o : List U64) : words (nats o) = wordsV o := by
  simp [words, wordsV, Challenge.bv_ofNat]

theorem toNat_wordsV (o : List U64) : (wordsV o).map BitVec.toNat = nats o := by
  simp only [wordsV, List.map_map]; rfl

/-- The words of a packed vector. -/
theorem wordsV_packed (h : Zq.WF z q) {n : ℕ} {v o : List U64} {f : ℕ → ZMod q} (hv : IsVec q n v f)
    (ho : nats o = pack z.bits.val (nats v)) : wordsV o = packF z.bits.val ((List.range n).map f) := by
  have : NeZero q := ⟨h.pos.ne'⟩
  rw [← words_nats, ho, packF, List.map_map]
  exact congrArg (fun x => words (pack _ x)) hv.map_val

theorem packedF_spec (h : Zq.WF z q) (v : Slice U64) {n f} (hv : IsVec q n v.val f) :
    nizk_vec.packed z.bits v ⦃ o => wordsV o.val = packF z.bits.val ((List.range n).map f) ∧
      o.val.length = packedWords z.bits.val n ⦄ := by
  have hb := h.bits
  apply WP.spec_mono (packed_spec z.bits v hb.1 (by omega) (hv.bd.mono h.bits_hi.le))
  intro o ho
  refine ⟨wordsV_packed h hv ho, ?_⟩
  have := congrArg List.length ho
  simpa [pack, digitsN, hv.len] using this

theorem rowMajor_eq {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) :
    rowMajor M = (List.range (a * b)).map fun t => ext2 M (t / b) (t % b) := by
  apply List.ext_getElem (by simp [rowMajor])
  intro t h1 h2
  have ht : t < a * b := by simpa using h2
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  simp [rowMajor, ext2, ext0, Nat.mod_lt _ hb, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ht : t < b * a),
    Fin.divNat, Fin.modNat]

theorem unpack_section (bits : U32) (n : Usize) (bound : U64) (pf : Slice U64) (off : Usize) (h1 : 1 ≤ bits.val)
    (h2 : bits.val ≤ 64) (hn : n.val ≤ 2 ^ 24) (ho : off.val ≤ pf.length) :
    pack.unpack bits n bound pf off ⦃ r => Option.Rel (fun (v : VecU) o => nats v.val = o.1 ∧
        v.val.length = n.val ∧ Bd bound.val v.val ∧
        o.2 = (wordsV pf.val).drop (off.val + packedWords bits.val n.val) ∧
        words (pack bits.val o.1) = ((wordsV pf.val).drop off.val).take (packedWords bits.val n.val))
      r (section_ bits.val n.val bound.val ((wordsV pf.val).drop off.val)) ⦄ := by
  have := usize_max_ge
  have : n.val * bits.val ≤ 2 ^ 24 * 64 := Nat.mul_le_mul hn h2
  apply WP.spec_mono (Pack.unpack_spec bits n bound pf off h1 h2 (by omega))
  intro r hr
  have e : (((wordsV pf.val).drop off.val).take (packedWords bits.val n.val)) =
      wordsV ((pf.val.drop off.val).take (packedWords bits.val n.val)) := by simp [wordsV]
  rw [if_pos ho] at hr
  unfold section_
  rw [e, toNat_wordsV, ← hr]
  cases r with
  | none => exact .none
  | some v =>
    obtain ⟨a, b, c⟩ := pack_of_unpack (nats_lt _) hr.symm
    exact .some ⟨rfl, by simpa using b, Bd_iff.2 fun y hy => (c y hy).1, by simp, by
      show words (pack _ (nats v.val)) = _
      rw [a, words_nats]⟩

/-- A section of field elements at word `off`. -/
theorem unpackF_spec (h : Zq.WF z q) (n : Usize) (pf : Slice U64) (off : Usize) (hn : n.val ≤ 2 ^ 24)
    (ho : off.val ≤ pf.length) :
    pack.unpack z.bits n z.q pf off ⦃ r => Option.Rel (fun (v : VecU) o => IsVec q n.val v.val (ext0 o.1) ∧
        o.2 = (wordsV pf.val).drop (off.val + packedWords z.bits.val n.val) ∧
        packF z.bits.val (List.ofFn o.1) = ((wordsV pf.val).drop off.val).take (packedWords z.bits.val n.val))
      r (secF q z.bits.val n.val ((wordsV pf.val).drop off.val)) ⦄ := by
  have : NeZero q := ⟨h.pos.ne'⟩
  have hb := h.bits
  apply WP.spec_mono (unpack_section z.bits n z.q pf off hb.1 (by omega) hn ho)
  intro r hr
  rw [h.q_eq] at hr
  unfold secF
  generalize section_ _ _ _ _ = o at hr
  cases hr with
  | none => exact .none
  | @some v o hr =>
    obtain ⟨a, b, c, d, e⟩ := hr
    have hv : IsVec q n.val v.val (ext0 (Sampler.toVec q n.val o.1)) := ⟨b, c, fun i hi => by
      simp [ext0, hi, Sampler.toVec, vw, List.getElem!_eq_getElem?_getD, b, ← a]⟩
    refine .some ⟨hv, d, ?_⟩
    rw [← e, packF, ← a]
    congr 2
    rw [show nats v.val = _ from hv.map_val]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have : i < n.val := by simpa using h1
    simp [ext0, this]

/-- `pr` is any projection with the test of `p`. -/
theorem read_z_spec (h : Zq.WF z q) (p : nizk_proj.Proj) (hp : Proj.WF q p B) (pf : Slice U64) (off : Usize)
    (ho : off.val ≤ pf.length) {St : Type} {m k c : ℕ} (pr : Nizk.Proj q St m k p.rows.val c)
    (ht : pr.T2 = p.zsq.val ∧ pr.zb = p.zb.val) :
    nizk_decs.read_z z p pf off ⦃ r => Option.Rel (fun (v : VecU) o => IsVec q p.rows.val v.val (ext0 o.1) ∧
        o.2 = (wordsV pf.val).drop (off.val + packedWords p.zb.val p.rows.val) ∧ Fits p.zb.val o.1 ∧
        packZ p.zb.val o.1 = ((wordsV pf.val).drop off.val).take (packedWords p.zb.val p.rows.val))
      r ((secZ q p.zb.val p.rows.val ((wordsV pf.val).drop off.val)).filter fun o => pr.zok o.1) ⦄ := by
  unfold nizk_decs.read_z
  have hz := hp.zb
  have h48 := h.lt48
  have hzb : p.zb.val < 48 := by
    by_contra hc
    have : 2 ^ 48 ≤ 2 ^ p.zb.val := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  step as ⟨m, hm⟩
  have hm' : m.val = 2 ^ p.zb.val := by
    rw [hm, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; rw [Pack.size64]; omega
  step with unpack_section as ⟨r, hr⟩
  · have := hp.rows.2; omega
  rw [hm'] at hr
  unfold secZ
  generalize section_ _ _ _ _ = o at hr
  cases hr with
  | none => simp only [WP.spec_ok]; exact .none
  | @some v o hr =>
    obtain ⟨a, b, c, d, e⟩ := hr
    have hv : IsVec q p.rows.val v.deref.val (vw q v.val) := by
      rw [val_deref]; exact ⟨b, c.mono hz.2, fun _ _ => rfl⟩
    have ef : (fun i : Fin p.rows.val => ((((o.1.getD i 0 : ℕ) : ℤ) - 2 ^ (p.zb.val - 1) : ℤ) : ZMod q)) =
        fun i : Fin p.rows.val => vw q v.val i - 2 ^ (p.zb.val - 1) := by
      funext i
      simp [vw, List.getElem!_eq_getElem?_getD, b, ← a]
    simp only [Option.map_some, ef]
    step with z_ok_spec h _ _ _ hz.1 hz.2 hp.rows.2 hv as ⟨k, k1, k2⟩
    have kz := zok_iff pr fun i => vw q v.val i - 2 ^ (p.zb.val - 1)
    rw [ht.1, ht.2, ← k1] at kz
    split
    · rename_i hk
      step with z_unshift_spec h _ _ hz.1 hz.2 hv as ⟨u, hu⟩
      rw [Option.filter_some, if_pos (kz.2 hk)]
      refine .some ⟨hu.congr fun i hi => by simp [ext0, hi], d, (k1.1 hk).fits, ?_⟩
      rw [← e, ← a, ← (k2 hk).packZ, val_deref]
    · rename_i hk
      rw [Option.filter_some, if_neg fun x => hk (kz.1 x)]
      simp only [WP.spec_ok]; exact .none

theorem root_ok_spec (hp : Decs.WF q p B) (pos : Slice Usize) (leaves : Slice Dg) (pf : Slice U64) (osib : Usize)
    (hb : ∀ x ∈ pos.val, x.val < 2 ^ p.logn.val) (hl : leaves.val.length = pos.val.length)
    (h6 : num(digestWords) ≤ pf.length) (ho : osib.val ≤ pf.length) :
    nizk_decs.root_ok p pos leaves pf osib ⦃ b => b = true ↔ num(digestWords) ∣ ((wordsV pf.val).drop osib.val).length ∧
      Merkle.root (m := Id) (hNode (Decs.dom p)) p.logn.val ((idsV pos.val).zip (leaves.val.map digestV))
        (digests ((wordsV pf.val).drop osib.val)) = some (rootOf (wordsV pf.val)) ⦄ := by
  unfold nizk_decs.root_ok
  step with dtag_spec hp as ⟨t, ht⟩
  · simp [tags.N_NODE]
  step with range_spec as ⟨v, hv⟩
  have hN := hp.logn
  step with root_spec as ⟨o, ho'⟩
  have e1 : wordsV v.val = (wordsV pf.val).drop osib.val := by
    rw [hv]; simp [wordsV, List.slice]
  have e2 : v.val.length = ((wordsV pf.val).drop osib.val).length := by rw [← e1]; simp [wordsV]
  have e3 : nodesV (pos.val.zip leaves.val) = (idsV pos.val).zip (leaves.val.map digestV) := by
    simp only [nodesV, idsV, List.zip_map]; rfl
  have e4 : nodeF t = hNode (Decs.dom p) := by
    simp only [nodeF, ht, hNode, tags.N_NODE]; rfl
  rw [e1, e2, e3, e4] at ho'
  have key : (num(digestWords) ∣ ((wordsV pf.val).drop osib.val).length ∧
      Merkle.root (m := Id) (hNode (Decs.dom p)) p.logn.val ((idsV pos.val).zip (leaves.val.map digestV))
        (digests ((wordsV pf.val).drop osib.val)) = some (rootOf (wordsV pf.val))) ↔
      o.map digestV = some (rootOf (wordsV pf.val)) := by
    rw [ho']; split
    · rename_i a; exact and_iff_right a
    · rename_i a; exact ⟨fun x => absurd x.1 a, fun x => by cases x⟩
  rw [key]
  cases o with
  | none => simp
  | some r =>
    dsimp only
    step with digest_at_get pf h6 as ⟨a, ha⟩
    step with differ_spec as ⟨x, _, hx⟩
    have : digestV a = rootOf (wordsV pf.val) := funext fun k => by
      rw [digestV, rootOf, getD_wordsV, ha]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt k.2]
    rw [decide_eq_true_eq, hx, this, Option.map_some, Option.some.injEq]

end Sylvanite.Impl
