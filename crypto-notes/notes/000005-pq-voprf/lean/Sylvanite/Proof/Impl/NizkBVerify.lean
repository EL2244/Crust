import Sylvanite.Proof.Impl.NizkBProve
/-! `verify_pk` computes the verifier of tail B on words. -/
open Aeneas Aeneas.Std Result sylvanite_core Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk B
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {st : nizk_pk.PkStmt}
  {St Grp : Type} [Fintype Grp] {B logk logq m k l η J c ρ nb dq nc logN g bits zb₁ : ℕ} {ψ ψk ψq : ZMod q}
  {p₀ : Nizk.Proj q St m k J c} {p₁ : Nizk.Proj q St m k 0 0} {quad : Quad (ZMod q) St (Fin nc) Grp m k}

theorem words_range (pf : Slice U64) (a b : Usize) {n} (hn : b.val = a.val + n) (hb : b.val ≤ pf.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } pf
      ⦃ r => wordsV r.val = ((wordsV pf.val).drop a.val).take n ⦄ := by
  step as ⟨r, hr, _⟩
  rw [hr, List.slice, wordsV, wordsV, List.map_take, List.map_drop, hn, Nat.add_sub_cancel_left]

theorem ext2_flat {a b : ℕ} (f : Fin (a * b) → ZMod q) {i j} (hi : i < a) (hj : j < b) :
    ext0 f (0 + i * b + j) = ext2 (fun i j => f (finProdFinEquiv (i, j))) i j := by
  have : 0 + i * b + j < a * b := by nlinarith
  rw [ext2, ext0, dif_pos this, ext0, dif_pos hj, ext0, dif_pos hi]
  congr 1; ext; simp; ring

/-- On every word string, `verify_pk` returns the verdict of the verifier of tail B. -/
theorem verify_pk_spec (hp : PkCfgOk z p B logk logq ψ ψk ψq m k l η J c ρ nb dq logN g bits p₀) (s : St)
    (hF : PkFormsOk z t p st (pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad) s)
    (enc : St → Option (List Byte)) (h0 : Array U64 num(digestWords)#usize) (pf : Slice U64)
    (hh : digestV h0 = ((pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁).oracle B hashFn).hash (.init s)) :
    nizk_pk.verify_pk z t p st h0 pf ⦃ b => b =
      (pkCodec p enc m k l η J ρ nb dq bits p₀.zb zb₁).verify
        (pkTail B bits logN logk l η ρ nb dq g ψ ψk p₀ p₁ quad).iop hashFn s (wordsV pf.val) ⦄ := by
  obtain ⟨h, hb, hg, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdq⟩, rfl, rfl, ⟨t1, t2⟩, rfl, rfl, rfl, rfl⟩ := hp
  generalize hT : pkTail B z.bits.val p.b.decs.logn.val logk p.b.decs.ell.val p.b.decs.eta.val p.b.rho.val 3 dq
    p.b.decs.grind.val (p.b.decs.psi.val : ZMod q) ψk p₀ p₁ quad = T at *
  have fT : Fits' T logk ψk := hT ▸ ⟨rfl, fun _ => rfl, hdq⟩
  have hfr : T.front = Front.ofProj p₀ p₁ := hT ▸ rfl
  have hB := hb.decs.blocks.2.2
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hb
  have hd := hb.d1; have := hb.rho; have := hb.dq1; have := hg.rows; have hzb := hg.zb; have hno := hb.nopen
  have := hb.decs.rows
  have hbits := bits_le h
  have hzb' : p.guard.zb.val ≤ 64 := by
    have := h.lt48
    have : p.guard.zb.val < 48 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
    omega
  have hzq : 1 ≤ p₀.zb ∧ 2 ^ p₀.zb < q := by
    rw [t2]
    refine ⟨hzb.1, lt_of_le_of_ne hzb.2 fun e => ?_⟩
    have : 2 ∣ q := e ▸ dvd_pow_self 2 (by omega)
    rcases h.ok with h | h <;> omega
  have hlN : T.logN = p.b.decs.logn.val := hT ▸ rfl
  have hpt : T.pt = nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) := hT ▸ rfl
  have hΓ : T.decΓ = Raw.mat q z.bits.val _ (TailB.rowIx _ _ 3) := hT ▸ rfl
  generalize hvd : Codec.verify _ _ _ _ _ = verdict
  have lw : (wordsV pf.val).length = pf.val.length := List.length_map _
  have b1 : p.b.decs.eta.val * p.b.decs.d1.val ≤ 256 * 1024 := Nat.mul_le_mul s5 (by omega)
  have b2 : p.b.rho.val * p.b.dq1.val ≤ 8 * 4096 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : p.b.decs.ell.val * p.b.decs.nopen.val ≤ 256 * 4096 := Nat.mul_le_mul s4 (by omega)
  have pw : ∀ (b : U32) (n : Usize), b.val ≤ 64 → n.val ≤ 2 ^ 20 →
      pack.packed_words b n ⦃ r => r.val = packedWords b.val n.val ∧ r.val ≤ 2 ^ 20 ⦄ := fun b n h1 h2 => by
    have := Nat.mul_le_mul h2 h1
    exact WP.spec_mono (Pack.packed_words_spec b n (by omega)) fun r hr => ⟨hr, hr ▸ (pw_le h1).trans h2⟩
  unfold nizk_pk.verify_pk params.HW
  step as ⟨i, hi⟩
  step with pw z.bits i hbits (by omega) as ⟨i1, hi1, _⟩
  step as ⟨oz, hoz⟩
  step with pw p.guard.zb p.guard.rows hzb' (by omega) as ⟨i2, hi2, _⟩
  step as ⟨oq, hoq⟩
  step as ⟨i3, hi3⟩
  step with pw z.bits i3 hbits (by omega) as ⟨i4, hi4, _⟩
  step as ⟨on, hon⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with pw z.bits i6 hbits (by omega) as ⟨i7, hi7, _⟩
  step as ⟨osib, hos⟩
  rw [hi, hd] at hi1
  rw [hi3, hdq] at hi4
  rw [hi6, hno] at hi7
  have hlt : pf.len < osib ↔ pf.val.length < osib.val := by scalar_tac
  have L : pf.length = pf.val.length := rfl
  have V := verify_b_iff (p := p) (zb₁ := zb₁) (g := p.b.decs.grind.val) T enc hfr (hlN ▸ hb.decs.logn) hB (hT ▸ rfl)
    (hT ▸ rfl) h.bits_hi.le hzq s (wordsV pf.val) hh rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hvd, hlN, hpt, hΓ, t2] at V
  clear hvd
  rw [← hi1, ← hi2, ← hi4, List.drop_drop, List.drop_drop, List.drop_drop, ← hoz, ← hoq,
    ← hon] at V
  have no : (verdict = true → False) → (ok false : Result Bool) ⦃ b => b = verdict ⦄ :=
    fun hv => by simpa using hv
  split
  · refine no fun hv => ?_
    obtain ⟨-, _, _, _, _, rest, _, _, _, _, _, -, -, -, c4, -, c6, -⟩ := V.1 hv
    have e1 := congrArg List.length c4
    have e2 := (secM_some c6).2
    simp only [List.length_drop, List.length_cons] at e1
    have := hlt.1 ‹_›
    omega
  have hl : osib.val ≤ pf.val.length := Nat.le_of_not_lt fun e => ‹¬ _› (hlt.2 e)
  step with read_z_spec h p.guard hg pf oz (by omega) p₀ ⟨t1, t2⟩ as ⟨oz', hz⟩
  generalize hsz : Option.filter _ _ = oZ at hz
  cases hz with
  | none =>
    refine no fun hv => ?_
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, -, c2, -, -, -, -, c7, -⟩ := V.1 hv
    simp [c2, c7] at hsz
  | @some zv oZ hz =>
  obtain ⟨zf, r2⟩ := oZ
  obtain ⟨hzv, -⟩ := hz
  obtain ⟨z1, z2⟩ := Option.filter_eq_some_iff.1 hsz
  dsimp only at *
  step with absorb_root_spec hb.decs h0 pf (by omega) as ⟨h1, e1⟩
  step with words_range pf num(digestWords)#usize oz (n := i1.val) hoz (by omega) as ⟨w0, a0⟩
  step with absorb_spec hb.decs 0#usize h1 w0 (by decide) as ⟨h2, e2⟩
  step with words_range pf oz oq (n := i2.val) hoq (by omega) as ⟨w1, a1⟩
  step with absorb_spec hb.decs 1#usize h2 w1 (by decide) as ⟨h3, e3⟩
  step with words_range pf oq on (n := i4.val) hon (by omega) as ⟨w2, a2⟩
  step with absorb_spec hb.decs 2#usize h3 w2 (by decide) as ⟨h4, e4⟩
  rw [a0] at e2; rw [a1] at e3; rw [a2] at e4
  rw [← e1, show hAbs _ 0 _ _ = digestV h2 from e2.symm, show hAbs _ 1 _ _ = digestV h3 from e3.symm,
    show hAbs _ 2 _ _ = digestV h4 from e4.symm] at V
  have hw3 : (wordsV pf.val).drop on.val = pf.val[on.val]!.bv :: (wordsV pf.val).drop (on.val + 1) :=
    Merkle.drop_map_cons _ _ _ (by omega)
  step with read_opened_spec h hb.decs (TailB.rowIx _ _ 3) hb.nr rfl hd rfl hno pf on h1 h4 (by omega)
    (by omega) as ⟨oo, ho⟩
  generalize hso : Option.bind _ _ = oO at ho
  cases ho with
  | none =>
    refine no fun hv => ?_
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, c1, -, -, c4, c5, c6, -, c8, c9, -⟩ := V.1 hv
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hw3.symm.trans c4)
    change pf.val[on.val]!.val < _ at c5
    change Raw.pos _ _ _ (rawQuery _ _ _ pf.val[on.val]!.val) = _ at c8
    rw [if_pos c5, c8, c1, c6, c9] at hso
    cases hso
  | @some o oO ho =>
  obtain ⟨S', cols', Cm', Γ'⟩ := oO
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists,
    Option.ite_none_right_eq_some] at hso
  obtain ⟨S, ⟨n1, n2⟩, cols, sw, n3, Cm, r1, n4, Γ, n5, rfl, rfl, rfl, rfl⟩ := hso
  dsimp only at *
  step with unpackF_spec h i3 pf oq (by omega) (by omega) as ⟨oq', hq⟩
  rw [hi3, hdq] at hq
  generalize hsq : secF q z.bits.val _ _ = oQ at hq
  cases hq with
  | none =>
    refine no fun hv => ?_
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, -, -, c3, -⟩ := V.1 hv
    simp [secM, hsq] at c3
  | @some qf oQ hq =>
  obtain ⟨Qf, r3⟩ := oQ
  obtain ⟨hq, -⟩ := hq
  have n6 : secM q z.bits.val p.b.rho.val (dq + 1) ((wordsV pf.val).drop oq.val) =
    some (fun i j => Qf (finProdFinEquiv (i, j)), r3) := by rw [secM, hsq]; rfl
  dsimp only at *
  step with expand_r_spec hb.decs h2 0#u64 p.guard hg 0 rfl as ⟨r, hr⟩
  generalize rawChal (Decs.dom p.b.decs) B 1 (digestV h2) = x₁ at *
  step with hF h3 r.deref zv.deref x₁ zf (by rwa [val_deref]) (dv hzv) as ⟨oc, hoc⟩
  rw [chalX_eq _ (by simp) hB] at hoc
  generalize T.decβ _ = oβ at *
  cases oβ with
  | none =>
    subst hoc
    refine no fun hv => ?_
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, c, -⟩ := V.1 hv
    cases c
  | some β =>
  obtain ⟨co, ts, cf, rfl, c1, c2, c3⟩ := hoc
  dsimp only
  step with cut_spec qf.deref 0#usize p.b.rho p.b.dq1 (dv hq) (by simp [hdq]) as ⟨qs, hqs⟩
  generalize hQ : (fun i j => Qf (finProdFinEquiv (i, j))) = Q at n6
  replace hqs : IsMat q p.b.rho.val (dq + 1) qs.val (ext2 Q) := by
    rw [hdq] at hqs
    exact hqs.congr fun i hi j hj => hQ ▸ ext2_flat Qf hi hj
  have r1e := (secM_some n4).1; have r2e := (secZ_some z1).1; have r3e := (secM_some n6).1
  have swe := (secM_some n3).1
  rw [List.drop_drop, ← hi1, ← hoz] at r1e
  rw [List.drop_drop, ← hi2, ← hoq] at r2e
  rw [List.drop_drop, ← hi4, ← hon] at r3e
  rw [List.drop_drop, ← hi7, ← hi5, ← hos] at swe
  subst r1e r2e r3e swe
  have hω : ∀ P, sumR p.b.k.val logk ψk P = T.sumΩ P := fun P => by rw [TailB.sumΩ, fT.ω]; rfl
  have epf : ∀ j : Fin p.b.rho.val, Impl.B.pf p.b.dq1.val (ext2 Q j) = Polynomial.ofFn _ (Q j) := fun j => by
    rw [hdq]; refine congrArg (Polynomial.ofFn _) (funext fun a => ?_)
    rw [ext2, ext0, dif_pos a.2, ext0, dif_pos j.2]
  step with sums_ok_spec h hb qs.deref ts.deref (Q := ext2 Q) (by rw [hdq]; exact dm hqs) (dv c2) as ⟨b, hbb⟩
  replace hbb : b = true ↔ ∀ j, T.sumΩ (Polynomial.ofFn _ (Q j)) = T.formT s x₁ (β j) zf :=
    hbb.trans ⟨fun e j => by simpa only [hω, epf, ext0, dif_pos j.2] using e j j.2,
      fun e j hj => by rw [hω, epf ⟨j, hj⟩, ext0, dif_pos hj]; exact e _⟩
  have uniq : verdict = true ↔ b = true ∧ num(digestWords) ∣ ((wordsV pf.val).drop osib.val).length ∧
      Merkle.root (m := Id) (hNode (Decs.dom p.b.decs)) p.b.decs.logn.val
        ((S.zip (List.ofFn cols)).map fun ip => (ip.1, hLeaf (Decs.dom p.b.decs) (2 ^ p.b.decs.logn.val + ip.1)
          (encLeaf z.bits.val (TailB.rowIx _ _ 3) (leafB T s x₁ β Γ Cm Q
            (nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) ip.1) ip.2))))
        (digests ((wordsV pf.val).drop osib.val)) = some (rootOf (wordsV pf.val)) := by
    rw [V, hbb]
    constructor
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, _, d1, d2, d3, d4, -, d6, -, d8, d9, d10, d11, d12⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj (hw3.symm.trans d4)
      cases n4.symm.trans d1; cases z1.symm.trans d2; cases n6.symm.trans d3; cases n3.symm.trans d6
      cases n2.symm.trans d8; cases n5.symm.trans d9; cases d10
      exact ⟨d11, d12⟩
    · exact fun ⟨d11, d12⟩ => ⟨by omega, _, _, _, _, _, _, _, _, _, _, n4, z1, n6, hw3, n1, n3, z2, n2, n5, rfl, d11, d12⟩
  split
  swap; · exact no fun hv => ‹¬ _› (uniq.1 hv).1
  step with leaves_b_spec h hb fT o qs.deref co.deref ho (dm hqs) (dm c1) c3 as ⟨lv, l1, l2⟩
  apply WP.spec_mono (root_ok_spec hb.decs o.pos.deref lv.deref pf osib (by rw [val_deref]; exact ho.lt)
    (by rw [val_deref, val_deref, l1, ho.len]) (by omega) (by omega))
  intro res hres
  have lS : S.length = p.b.decs.ell.val := (Raw.pos_some n2).2.1
  rw [Bool.eq_iff_iff, hres, uniq, val_deref, val_deref, ho.pos, and_iff_right ‹b = true›]
  have : S.zip (lv.val.map digestV) = (S.zip (List.ofFn cols)).map fun ip => (ip.1, hLeaf (Decs.dom p.b.decs)
      (2 ^ p.b.decs.logn.val + ip.1) (encLeaf z.bits.val (TailB.rowIx _ _ 3) (leafB T s x₁ β Γ Cm Q
        (nttPoint p.b.decs.logn.val (p.b.decs.psi.val : ZMod q) ip.1) ip.2))) := by
    refine List.ext_getElem (by simp [l1, lS]) fun i i1 i2 => ?_
    have hi : i < p.b.decs.ell.val := by simpa [l1, lS] using i1
    have := l2 ⟨i, hi⟩
    rw [getElem!_pos lv.val i (by omega), getElem!_pos S i (by omega)] at this
    simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn, this]
    rfl
  rw [this]

end Sylvanite.Impl
