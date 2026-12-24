import Refine.RangeKeys.Proof.Sort
/-! # lot.rs: the forming of a lot -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}
open Refine.Nilas (int IsMat)

theorem form_lengths (_hg : g.Ok) (sh : Shape) (sid : Bytes) (i a : ℕ) (σ : Vals) :
    let t := form O g sh sid i a σ
    t.σ = σ ∧ t.op.length = 17 ∧ t.cm.length = 64 ∧ t.body.length = if a < sh.keyLots then 4416 else 192 * g.b := by
  simp only [form]
  split
  · exact ⟨rfl, by simp [draw, vals], List.length_ofFn, by rw [bodyBytes, bitPack, List.length_ofFn]⟩
  · exact ⟨rfl, by simp [draw, vals], List.length_ofFn, by rw [padBytes, bitPack, List.length_ofFn]; omega⟩

theorem stem_cast (sid : Bytes) (i : ℕ) (a : Usize) (op : Bytes) : stem sid i (UScalar.cast .U16 a).val op = stem sid i a.val op := by
  have := le_add_mul 2 (a.val % 2 ^ 16) (a.val / 2 ^ 16)
  rw [show a.val % 2 ^ 16 + 256 ^ 2 * (a.val / 2 ^ 16) = a.val by omega] at this
  rw [stem, stem, this, UScalar.cast_val_eq]; rfl
theorem turn_q (s v : WordsK) (t : U16) (hs : Within q 6 s.val) (hv : Within q 6 v.val) (ht : t.val < 512) :
    nilas.vector.add_rotated s v t ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = modQ 6 s.val + rot (t.val : ZMod 512) (modQ 6 v.val) ⦄ :=
  nilas_vectors.2.2.2.2.1 s v t hs hv ht
theorem turn_bits (s v : WordsK) (t : U16) (b : U32) (h1 : 1 ≤ b.val) (hb : b.val ≤ 23) (hv : Within (2 ^ b.val) 6 v.val)
    (ht : t.val < 512) : nilas.vector.add_rotated_bits s v t b ⦃ r => Within (2 ^ b.val) 6 r.val ∧
      modB b.val 6 r.val = modB b.val 6 s.val + rot (t.val : ZMod 512) (modB b.val 6 v.val) ⦄ :=
  nilas_vectors.2.2.2.2.2.2.1 s v t b h1 hb hv ht
theorem round_bits (w : WordsK) (b : U32) (h1 : 1 ≤ b.val) (hb : b.val ≤ 23) (hw : Within q 6 w.val) :
    nilas.vector.enc_vector w b ⦃ r => Within (2 ^ b.val) 6 r.val ∧ modB b.val 6 r.val = ShortLived.enc b.val (modQ 6 w.val) ⦄ :=
  nilas_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w b h1 hb hw
theorem image_of (m : mldsa.ring.Matrix) (A : Mat) (x₁ : IntsL) (x₂ : IntsK) (hm : IsMat m A) (h1 : Small q 5 x₁.val)
    (h2 : Small q 6 x₂.val) :
    nilas.vector.image m x₁ x₂ ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = image A (intVec 5 x₁.val, intVec 6 x₂.val) ⦄ :=
  nilas_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m A x₁ x₂ hm h1 h2
theorem minus_val : lot.MINUS.val = 256 := by simp [lot.MINUS]

@[step] theorem close_key_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (a : Usize) (op : Std.Array U8 51#usize) (t : WordsK)
    (out : alloc.vec.Vec U8) (ht : Within q 6 t.val) (ho : out.val.length + 4416 ≤ Usize.max) :
    lot.close_key sid i a op t out ⦃ d o => let y := commitKey O (bytes sid.val) i.val a.val (bytes op.val)
      bytes d.val = y.1 ∧ bytes o.val = bytes out.val ++ bodyBytes (y.2 + modQ 6 t.val) ⦄ := by
  unfold lot.close_key
  simp only [lift, bind_tc_ok]
  step as ⟨d, p, e, hp⟩
  apply spec_bind (turn_q p t 0#u16 hp ht (by simp))
  rintro b ⟨b1, b2⟩
  apply spec_bind (put_body_spec out b.to_slice _ _ (by simp [nilas.suite.K]) (by simp [nilas.vector.Q_BITS]) (by simp)
    (by rwa [to_slice_val]) ho)
  intro o h
  simp only [commitKey, stem_cast] at e
  refine (WP.spec_ok _).2 ⟨congrArg Prod.fst e, ?_⟩
  rw [h, to_slice_val, b2, show modQ 6 p.val = _ from congrArg Prod.snd e]
  simp [rot_zero, commitKey]

@[step] theorem close_nonce_spec [X : Ext] (hX : Runs X O) (sid : A64) (i : U8) (a : Usize) (op : Std.Array U8 51#usize)
    (w : WordsK) (b : U32) (out : alloc.vec.Vec U8) (h1 : 1 ≤ b.val) (hb : b.val ≤ 23) (hw : Within q 6 w.val)
    (ho : out.val.length + 4416 ≤ Usize.max) :
    lot.close_nonce sid i a op w b out ⦃ d o => let y := commitNonce O b.val (bytes sid.val) i.val a.val (bytes op.val)
      bytes d.val = y.1 ∧ bytes o.val = bytes out.val ++ padBytes (y.2 + ShortLived.enc b.val (modQ 6 w.val)) ⦄ := by
  unfold lot.close_nonce
  simp only [lift, bind_tc_ok]
  step as ⟨d, p, e, hp⟩
  apply spec_bind (round_bits w b h1 hb hw)
  rintro r ⟨r1, r2⟩
  apply spec_bind (turn_bits p r 0#u16 b h1 hb r1 (by simp))
  rintro y ⟨b1, b2⟩
  step
  apply spec_bind (put_pad_spec out y.to_slice _ _ (by simp [nilas.suite.K]) h1 hb (by simp) (by rwa [to_slice_val])
    (by omega))
  intro o h
  simp only [commitNonce, stem_cast] at e
  refine (WP.spec_ok _).2 ⟨congrArg Prod.fst e, ?_⟩
  rw [h, to_slice_val, b2, r2, show modB b.val 6 p.val = _ from congrArg Prod.snd e]
  simp [rot_zero, commitNonce]

/-- The first k coefficients of x stand from place a on, and the other places are as in s. -/
def Written (s : List U32) (a : ℕ) (x : IntsL) (k : ℕ) (r : Slice U32) : Prop := r.val.length = s.length ∧ Red r.val ∧
  ∀ p : ℕ, (fq r.val)[p]! = if a ≤ p ∧ p < a + k then ((int x.val (p - a) : ℤ) : Fq) else (fq s)[p]!

theorem form_inner (s : List U32) (v : Slice U32) (a : Usize) (x : IntsL) (i : Usize) (hx : Small q 5 x.val) (hi : i.val < 5)
    (hl : a.val + 1314 ≤ s.length) (h : Written s (a.val + 34) x (256 * i.val) v) :
    lot.form_loop0_loop0 ⟨0#usize, 256#usize⟩ v a x i ⦃ r => Written s (a.val + 34) x (256 * (i.val + 1)) r ⦄ := by
  unfold lot.form_loop0_loop0
  have hS : shape.SEED.val = 17 := by simp [shape.SEED]
  refine index_loop _ (fun k r => Written s (a.val + 34) x (256 * i.val + k) r) _ 0#usize 256#usize v (by simp) h ?_ ?_
  · rintro j it it' r hj hn ⟨l1, l2, l3⟩
    have hj' : j.val < 256 := hj
    have hr : r.val.length ≤ Usize.max := r.property
    unfold lot.form_loop0_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨u, hu⟩
    have eu : u.val = int x.val (256 * i.val + j.val) := by
      rw [int, show (256 * i.val + j.val) / 256 = i.val by omega, show (256 * i.val + j.val) % 256 = j.val by omega,
        getElem!_pos x.val _ (by simpa using hi), ← hc, getElem!_pos c.val _ (by simpa using hj'), hu]
    apply spec_bind (Refine.Mldsa.from_signed_spec u (eu ▸ hx _ (by omega)))
    intro y hy
    have hy' : (y.val : ℤ) = u.val % (q : ℕ) := hy
    have y1 : y.val < q := by rw [q_val] at hy' ⊢; omega
    have y2 : (y.val : Fq) = (u.val : Fq) := by rw [← Int.cast_natCast, hy', ZMod.intCast_mod]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨r', hr'⟩
    have e7 : i7.val = a.val + 34 + (256 * i.val + j.val) := by omega
    have er : r'.val = r.val.set i7.val y := by simp [hr']
    refine ⟨_, rfl, by simp [er, l1], er ▸ l2.set _ y1, fun p => ?_⟩
    rw [er, fq_get, get_set! _ _ _ _ (by omega)]
    split
    · rw [if_pos (by omega), y2, eu]; congr 2; omega
    · rw [← fq_get, l3]; exact if_congr (by omega) rfl rfl
  · intro it it' r hn hs
    unfold lot.form_loop0_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

theorem form_outer (v : Slice U32) (a : Usize) (x : IntsL) (hx : Small q 5 x.val) (hv : Red v.val)
    (hl : a.val + 1314 ≤ v.val.length) :
    lot.form_loop0 ⟨0#usize, nilas.suite.L⟩ v a x ⦃ r => Written v.val (a.val + 34) x 1280 r ⦄ := by
  unfold lot.form_loop0
  have hL : nilas.suite.L.val = 5 := by simp [nilas.suite.L]
  refine index_loop _ (fun k r => Written v.val (a.val + 34) x (256 * k) r) _ 0#usize _ v (by simp)
    ⟨rfl, hv, fun p => (if_neg (by simp)).symm⟩ ?_ ?_
  · intro i it it' r hi hn h
    unfold lot.form_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    apply spec_bind (form_inner v.val r a x i hx (hL ▸ hi) hl h)
    intro r' h'
    exact (WP.spec_ok _).2 ⟨_, rfl, h'⟩
  · intro it it' r hn hs
    unfold lot.form_loop0.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by rwa [hL] at hs⟩

theorem append_get! {α : Type} [Inhabited α] (a b : List α) (p : ℕ) :
    (a ++ b)[p]! = if p < a.length then a[p]! else b[p - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem take_get! {α : Type} [Inhabited α] (l : List α) (n p : ℕ) (h : p < n) : (l.take n)[p]! = l[p]! := by
  simp [List.getElem!_eq_getElem?_getD, h]
theorem drop_get! {α : Type} [Inhabited α] (l : List α) (n p : ℕ) : (l.drop n)[p]! = l[n + p]! := by
  simp [List.getElem!_eq_getElem?_getD]

theorem setSlice_eq {α : Type} (s t : List α) (i : ℕ) (h : i + t.length ≤ s.length) :
    s.setSlice! i t = s.take i ++ t ++ s.drop (i + t.length) := by
  simp only [List.setSlice!]
  rw [min_eq_left (by omega), List.take_length]
/-- The values of a lot, written over their places. -/
theorem written_eq {v op : List U32} {p : ℕ} {x : IntsL} {r : Slice U32} (ho : op.length = 17) (hl : p + 1314 ≤ v.length)
    (h : Written (v.take (p + 17) ++ op ++ v.drop (p + 34)) (p + 34) x 1280 r) :
    fq r.val = (fq v).take p ++ (cut (fq v) p 17 ++ fq op ++ List.ofFn (modq (intVec 5 x.val))) ++ (fq v).drop (p + 1314) := by
  have m1 : (List.ofFn (modq (intVec 5 x.val))).length = 1280 := List.length_ofFn
  have m2 : ∀ k < 1280, (List.ofFn (modq (intVec 5 x.val)))[k]! = ((int x.val k : ℤ) : Fq) := fun k hk => by
    rw [getElem!_pos (List.ofFn _) _ (m1 ▸ hk), List.getElem_ofFn]; rfl
  generalize List.ofFn (modq (intVec 5 x.val)) = m at m1 m2
  refine list_ext! (by rw [fq_length, h.1]; simp; omega) fun k hk => ?_
  rw [h.2.2]
  simp only [fq_append, fq_take, fq_drop, append_get!, List.length_append, List.length_take, fq_length, cut_length,
    m1, ho, min_eq_left (show p + 17 ≤ v.length by omega), min_eq_left (show p ≤ v.length by omega),
    min_eq_left (show 17 ≤ v.length - p by omega), drop_get!]
  split_ifs <;> try omega
  · rw [m2 _ (by omega)]; congr 2
  · rw [take_get! _ _ _ (by omega), take_get! _ _ _ (by omega)]
  · rw [take_get! _ _ _ (by omega), cut_get _ _ _ _ (by omega)]; congr 1; omega
  · congr 1
  · exact congrArg (fun n : ℕ => (fq v)[n]!) (by omega)

@[step] theorem form_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (sid : A64) (i : U8) (a : Usize)
    (v : Slice U32) (slot : Usize) (out : alloc.vec.Vec U8) (hv : Red v.val) (_ha : a.val < 2 ^ 16)
    (hl : 1314 * (slot.val + 1) ≤ v.val.length) (ho : out.val.length ≤ 2 ^ 60) :
    lot.form grp sh sid i a v slot out ⦃ d v' out' =>
      let t := form O g (shapeOf sh) (bytes sid.val) i.val a.val (cut (fq v.val) (1314 * slot.val) 17)
      bytes d.val = t.cm ∧ Red v'.val ∧ v'.val.length = v.val.length ∧
        fq v'.val = (fq v.val).take (1314 * slot.val) ++ t.values ++ (fq v.val).drop (1314 * (slot.val + 1)) ∧
        bytes out'.val = bytes out.val ++ t.body ⦄ := by
  unfold lot.form
  have hX := U.runs
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  have hv' : v.val.length ≤ Usize.max := v.property
  have s2 : sh.spare_keys.val < 1024 := hs.2.2.2
  have hS : shape.SEED.val = 17 := by simp [shape.SEED]
  obtain ⟨b1, b2, -, -, -, -, -, hw⟩ := hG.ok.2.2.2.2.2.2.1
  rw [← hG.row] at b1 b2 hw
  step as ⟨c, hc⟩
  step as ⟨p, hp⟩
  step as ⟨ks, hks⟩
  have pick : (if a < ks then ok (true, grp.row.s1, grp.row.s2) else ok (false, grp.row.y1, grp.row.y2) : Result _) ⦃ k w₁ w₂ =>
      (k = true ↔ a.val < ks.val) ∧ w₁ = (if a.val < ks.val then grp.row.s1 else grp.row.y1) ∧
        w₂ = (if a.val < ks.val then grp.row.s2 else grp.row.y2) ⦄ := by
    by_cases c : a.val < ks.val
    · rw [if_pos (by scalar_tac)]; simp [c]
    · rw [if_neg (by scalar_tac)]; simp [c]
  step with pick as ⟨key, w₁, w₂, k1, k2, k3⟩
  have hw1 : ∀ m, (weights w₁ m).natAbs ≤ 2 ^ 13 := fun m => by
    have := hw m; rw [k2]; split <;> tauto
  have hw2 : ∀ m, (weights w₂ m).natAbs ≤ 2 ^ 13 := fun m => by
    have := hw m; rw [k3]; split <;> tauto
  step as ⟨seed, hseed⟩
  simp only [lift, bind_tc_ok]
  step as ⟨op, x1, x2, e, o1, o2, m1, m2⟩
  have o1' : Red op.deref.val := by rwa [deref_val]
  have o2' : op.deref.val.length = 17 := by rwa [deref_val]
  step as ⟨ob, hob⟩
  apply spec_bind (image_of _ _ x1 x2 hG.a m1 m2)
  rintro w ⟨w1, w2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨s1, back, t1, t2, t3⟩
  have l1 : s1.length = op.deref.length := by simp only [Slice.length, o2'] at t2 ⊢; omega
  step as ⟨s3, hs3⟩
  have ep : p.val = 1314 * slot.val := by rw [hp, hc]
  have eb : (back s3).val = v.val.take (p.val + 17) ++ op.val ++ v.val.drop (p.val + 34) := by
    rw [t3, Slice.setSlice!_val, hs3, deref_val, setSlice_eq _ _ _ (by omega), h3, hS, o2]
  have lb : (back s3).val.length = v.val.length := by rw [eb]; simp; omega
  apply spec_bind (form_outer (back s3) p x1 m1 (eb ▸ ((hv.take _).append o1).append (hv.drop _)) (by omega))
  intro r hr
  have er := written_eq o2 (by omega) (eb ▸ hr)
  have eo : bytes ob.val = seedBytes (fq op.val) := by rw [hob, deref_val, cut, List.drop_zero, List.take_of_length_le (by simp [o2])]
  have ed : draw O (bytes sid.val) i.val a.val (seedBytes (cut (fq v.val) (1314 * slot.val) 17)) (weights w₁) (weights w₂) =
      (fq op.val, intVec 5 x1.val, intVec 6 x2.val) := by rw [e, hseed, ep]; simp only [draw, stem_cast]
  let t := form O g (shapeOf sh) (bytes sid.val) i.val a.val (cut (fq v.val) (1314 * slot.val) 17)
  have fin : (if key = true then do
        let (digest1, bodies2) ← lot.close_key sid i a ob w out
        ok (bodies2, digest1)
      else do
        let (digest1, bodies2) ← lot.close_nonce sid i a ob w grp.row.w_bits out
        ok (bodies2, digest1)) ⦃ o d => bytes d.val = t.cm ∧ bytes o.val = bytes out.val ++ t.body ∧
          t.values = cut (fq v.val) (1314 * slot.val) 17 ++ fq op.val ++ List.ofFn (modq (intVec 5 x1.val)) ⦄ := by
    by_cases c : a.val < ks.val
    · rw [if_pos (k1.2 c)]
      rw [if_pos c, hG.row] at k2 k3
      step as ⟨d, o, d1, d2⟩
      simp only [t, form, ← hks, if_pos c, ← k2, ← k3, ed, ← eo, ← w2, Lot.values]
      exact ⟨d1, d2, trivial⟩
    · rw [if_neg (c ∘ k1.1)]
      rw [if_neg c, hG.row] at k2 k3
      step as ⟨d, o, d1, d2⟩
      simp only [t, form, ← hks, if_neg c, ← k2, ← k3, ed, ← eo, ← w2, Lot.values]
      rw [hG.row] at d1 d2
      exact ⟨d1, d2, trivial⟩
  step with fin as ⟨o, d, f1, f2, f3⟩
  step*
  exact ⟨f1, hr.2.1, hr.1.trans lb, by rw [er, ep, show 1314 * (slot.val + 1) = 1314 * slot.val + 1314 by omega, ← f3], f2⟩

end Refine.RangeKeys
