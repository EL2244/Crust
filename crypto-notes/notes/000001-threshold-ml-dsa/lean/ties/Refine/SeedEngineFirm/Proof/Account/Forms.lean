import Refine.SeedEngineFirm.Proof.Account.Lists
import Refine.SeedEngine.Proof.Check.Base
/-! # Vectors in the rings of accounts -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (overTwo)
open Refine.SeedEngine.Batch.Check.Proof
variable {R T : Type} [CommRing R]

/-- The calls on vectors in one ring of accounts, and how such vectors read. -/
structure Carries (C : Field R T) : Prop where
  ring : CheckRing C.whole ∧ Served C.whole ∧ C.whole ≠ .Six
  put : ∀ (out : alloc.vec.Vec U8) d y, Prove.Given C d y → out.val.length < 2 ^ 59 → y.length < 2 ^ 40 →
    firm.account.forms.put out C.whole d ⦃ r => bytes r.val = bytes out.val ++ encode 2 C.whole (C.wrap y) ⦄
  minus : ∀ a b x y, C.Holds a x → Prove.Given C b y → x.length ≤ y.length →
    firm.account.forms.minus C.whole a b ⦃ r => C.Holds r (List.zipWith (· - ·) x y) ⦄
  cut : ∀ d y (a n : Usize), C.Holds d y → a.val + n.val ≤ y.length → firm.account.forms.cut d a n ⦃ r => C.Holds r ((y.drop a.val).take n.val) ⦄
  shift : ∀ a b x y, C.Holds a x → C.Holds b y → y.length = x.length → terms.shift a b C.whole ⦃ r => C.Holds r (List.zipWith (· + ·) x y) ⦄
  read : ∀ {m p c d v ring}, ring = C.whole ∨ ring = widened C.whole → IsVec m p ring c d v → v.There → C.Holds d (C.values v) ∧
    (C.values v).length = c ∧ C.values v.neg = (C.values v).map (- ·) ∧ ∀ y, (C.wrap y).add v = C.wrap (List.zipWith (· + ·) y (C.values v))
  back : ∀ y, C.values (C.wrap y) = y
  code : ∀ v, encode 2 C.whole (C.wrap (C.values v)) = encode 2 C.whole v
  lanes : ∀ a n v, C.values (lanesOf a n v) = ((C.values v).drop a).take n
  has : ∀ y, (C.wrap y).Has C.whole y.length
  zero : C.values .none = [] ∧ ∀ c, C.values (.zero C.whole c) = List.replicate c 0

theorem Carries.given {C : Field R T} (h : Carries C) {m p c d v ring} (hr : ring = C.whole ∨ ring = widened C.whole) (hv : IsVec m p ring c d v) :
    Prove.Given C d (C.values v) := by
  by_cases t : v.There
  · exact .inl (h.read hr hv t).1
  · obtain ⟨rfl, rfl⟩ := Terms.none_of hv t
    exact .inr ⟨rfl, h.zero.1⟩
theorem Carries.length {C : Field R T} (h : Carries C) (y : List R) : (encode 2 C.whole (C.wrap y)).length = ringBytes C.whole y.length :=
  (h.has y).encode_length h.ring.1.ok

theorem put_none (W : Words64) (out : alloc.vec.Vec U8) (ring) (ho : out.val.length < 2 ^ 59) :
    firm.account.forms.put out ring .None ⦃ r => bytes r.val = bytes out.val ⦄ := by
  unfold firm.account.forms.put
  refine spec_bind (residues_spec _) fun s hs => spec_mono (put_values_spec W out s _ (by omega) (by simp [hs, residuesIn]) (by simp)
    (by simp [hs, residuesIn])) fun r hr => ?_
  simpa [hs, residuesIn, nats, pack_nil] using hr
theorem put_short (W : Words64) (out : alloc.vec.Vec U8) (ring) (x : alloc.vec.Vec U32) (ho : out.val.length < 2 ^ 59) (hx : RedS x.val)
    (hl : x.val.length < 2 ^ 50) :
    firm.account.forms.put out ring (.Residues x) ⦃ r => bytes r.val = bytes out.val ++ encode 2 .Short (.ten (x.val.map resS)) ⦄ := by
  unfold firm.account.forms.put
  refine spec_bind (residues_spec _) fun s hs => ?_
  have hs : s.val = x.val := hs
  refine spec_mono (put_values_spec W out s _ (by omega) (by rw [hs]; omega) (by simp) fun z hz => (hx z (hs ▸ hz)).trans (by simp)) fun r hr => ?_
  rw [hr, map_resS, Codes.encode_ten (nats_lt' hx), hs]; rfl
theorem cut_vec {G : T → Prop} {φ : T → R} (inst : core.clone.Clone T) (hc : ∀ a, inst.clone a = ok a) (data : alloc.vec.Vec T → store.Data)
    (x : alloc.vec.Vec T) {y} (h : Are G φ x.val y) (a n : Usize) (hl : a.val + n.val ≤ y.length) : (do
      let i ← a + n
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) x ⟨a, i⟩
      let v ← alloc.slice.Slice.to_vec inst s
      ok (data v)) ⦃ r => ∃ l, r = data l ∧ Are G φ l.val ((y.drop a.val).take n.val) ⦄ := by
  have := Are.length h
  have := x.property
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  refine spec_bind (toVec_spec inst hc s) fun v hv => (spec_ok _).2 ⟨v, rfl, ?_⟩
  rw [hv, hs, List.slice, hi, Nat.add_sub_cancel_left]
  exact (Are.drop h _).take _
theorem cloneL (x : lam.Lam) : lam.Lam.Insts.CoreCloneClone.clone x = ok x := rfl
theorem cloneP (x : fp.P) : fp.P.Insts.CoreCloneClone.clone x = ok x := rfl
theorem cloneG (x : large.Six) : large.Six.Insts.CoreCloneClone.clone x = ok x := rfl
theorem subK : Terms.Does (fun _ => True) elK k.K.plus (· - ·) := fun a b _ _ => spec_mono (plusK_spec a b) fun _ h =>
  ⟨trivial, by rw [h]; exact (CharTwo.sub_eq_add _ _).symm⟩

variable (W : Words64)
include W
theorem carriesK : Carries fieldK where
  ring := ⟨.inl rfl, ⟨nofun, nofun⟩, nofun⟩
  put := by
    rintro out d y (⟨l, rfl, -, rfl⟩ | ⟨rfl, rfl⟩) ho hy
    · exact spec_mono (put_k W out ho l.deref (by simpa using hy)) fun r h => by rw [h, deref_val]; rfl
    · exact spec_mono (put_none W out _ ho) fun r h => by rw [h]; simp [fieldK, checkK, encode, Vec.ks]
  minus := by
    rintro _ b x y ⟨l, rfl, -, rfl⟩ hb hl
    simp only [firm.account.forms.minus, fieldK, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (dataK_spec b) fun s hs => ?_
    have e : s.val.map elK = y := by rcases hb with ⟨u, rfl, -, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hs] <;> rfl
    refine spec_bind (zip_less subK l.slice s (by simp) (by simp) (by rw [← e] at hl; simp only [List.length_map] at hl; exact hl)) fun r h => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, h.1, e ▸ h.2⟩
  cut := by
    rintro _ y a n ⟨l, rfl, h⟩ hl
    exact cut_vec _ cloneK .K l h a n hl
  shift := by
    rintro _ _ x y ⟨u, rfl, -, rfl⟩ ⟨v, rfl, -, rfl⟩ hl
    simp only [terms.shift, fieldK, checkK, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.k]
    refine spec_bind (Terms.zip_slice Terms.addK u.slice v.deref (by simp) (by simp) (by simp only [List.length_map] at hl; rw [deref_val]; exact hl)) fun r ⟨_, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, g, by rwa [deref_val] at e⟩
  read := by
    rintro m p c d v _ (rfl | rfl) h t <;> obtain ⟨l, rfl, rfl, rfl⟩ := IsVec.k h t <;>
      exact ⟨⟨l, rfl, fun _ _ => trivial, rfl⟩, by simp [fieldK, checkK, Vec.ks, elsK], rfl, fun _ => rfl⟩
  back _ := rfl
  code _ := rfl
  lanes a n v := by cases v <;> simp [fieldK, checkK, lanesOf, Vec.ks]
  has _ := ⟨rfl, rfl⟩
  zero := ⟨rfl, fun _ => rfl⟩
theorem carriesF : Carries fieldF where
  ring := ⟨.inr (.inl rfl), ⟨nofun, nofun⟩, nofun⟩
  put := by
    rintro out d y (⟨l, rfl, g, rfl⟩ | ⟨rfl, rfl⟩) ho hy
    · exact spec_mono (put_f W out ho l.deref (by simpa using hy) (by rwa [deref_val])) fun r h => by rw [h, deref_val]; rfl
    · exact spec_mono (put_none W out _ ho) fun r h => by rw [h]; simp [fieldF, checkF, encode, Vec.fs]
  minus := by
    rintro _ b x y ⟨l, rfl, g, rfl⟩ hb hl
    simp only [firm.account.forms.minus, fieldF, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (dataF_spec b) fun s hs => ?_
    have e : RedF s.val ∧ s.val.map elF = y := by rcases hb with ⟨u, rfl, e⟩ | ⟨rfl, rfl⟩ <;> rw [hs]; exacts [e, ⟨nofun, rfl⟩]
    refine spec_bind (zip_less (f := (· - ·)) minusF_spec l.slice s g e.1 (by rw [← e.2] at hl; simp only [List.length_map] at hl; exact hl)) fun r h => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, h.1, e.2 ▸ h.2⟩
  cut := by
    rintro _ y a n ⟨l, rfl, h⟩ hl
    exact cut_vec _ cloneF .F l h a n hl
  shift := by
    rintro _ _ x y ⟨u, rfl, gu, rfl⟩ ⟨v, rfl, gv, rfl⟩ hl
    simp only [terms.shift, fieldF, checkF, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.f]
    refine spec_bind (Terms.zip_slice Terms.addF u.slice v.deref gu (by rwa [deref_val]) (by simp only [List.length_map] at hl; rw [deref_val]; exact hl)) fun r ⟨_, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, g, by rwa [deref_val] at e⟩
  read := by
    rintro m p c d v _ (rfl | rfl) h t <;> obtain ⟨l, rfl, rfl, rfl, g⟩ := IsVec.f h t <;>
      exact ⟨⟨l, rfl, g, rfl⟩, by simp [fieldF, checkF, Vec.fs, elsF], rfl, fun _ => rfl⟩
  back _ := rfl
  code _ := rfl
  lanes a n v := by cases v <;> simp [fieldF, checkF, lanesOf, Vec.fs]
  has _ := ⟨rfl, rfl⟩
  zero := ⟨rfl, fun _ => rfl⟩
theorem carriesP : Carries fieldP where
  ring := ⟨by simp [CheckRing, fieldP, checkP], ⟨nofun, nofun⟩, nofun⟩
  put := by
    rintro out d y (⟨l, rfl, g, rfl⟩ | ⟨rfl, rfl⟩) ho hy
    · exact spec_mono (put_p W out ho l.deref (by simpa using hy) (by rwa [deref_val])) fun r h => by rw [h, deref_val]; rfl
    · exact spec_mono (put_none W out _ ho) fun r h => by rw [h]; simp [fieldP, checkP, encode, Vec.ts, pack_nil]
  minus := by
    rintro _ b x y ⟨l, rfl, g, rfl⟩ hb hl
    simp only [firm.account.forms.minus, fieldP, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (dataP_spec b) fun s hs => ?_
    have e : RedPs s.val ∧ s.val.map elP = y := by rcases hb with ⟨u, rfl, e⟩ | ⟨rfl, rfl⟩ <;> rw [hs]; exacts [e, ⟨nofun, rfl⟩]
    refine spec_bind (zip_less (f := (· - ·)) fp.P.minus_spec l.slice s g e.1 (by rw [← e.2] at hl; simp only [List.length_map] at hl; exact hl)) fun r h => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, h.1, e.2 ▸ h.2⟩
  cut := by
    rintro _ y a n ⟨l, rfl, h⟩ hl
    exact cut_vec _ cloneP .P l h a n hl
  shift := by
    rintro _ _ x y ⟨u, rfl, gu, rfl⟩ ⟨v, rfl, gv, rfl⟩ hl
    simp only [terms.shift, fieldP, checkP, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.p]
    refine spec_bind (Terms.zip_slice (f := (· + ·)) fp.P.plus_spec u.slice v.deref gu (by rwa [deref_val]) (by simp only [List.length_map] at hl; rw [deref_val]; exact hl)) fun r ⟨_, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, g, by rwa [deref_val] at e⟩
  read := by
    rintro m p c d v _ (rfl | rfl) h t <;> obtain ⟨l, rfl, rfl, rfl, g⟩ := IsVec.p26 h t <;>
      exact ⟨⟨l, rfl, g, rfl⟩, by simp [fieldP, checkP, Vec.ts, elsP], rfl, fun _ => rfl⟩
  back _ := rfl
  code _ := rfl
  lanes a n v := by cases v <;> simp [fieldP, checkP, lanesOf, Vec.ts]
  has _ := ⟨rfl, rfl⟩
  zero := ⟨rfl, fun _ => rfl⟩
theorem carriesG : Carries fieldG where
  ring := ⟨by simp [CheckRing, fieldG, checkLarge], ⟨nofun, nofun⟩, nofun⟩
  put := by
    rintro out d y (⟨l, rfl, g, rfl⟩ | ⟨rfl, rfl⟩) ho hy
    · exact spec_mono (put_large W out ho l.deref (by simpa using hy) (by rwa [deref_val])) fun r h => by rw [h, deref_val]; rfl
    · exact spec_mono (put_none W out _ ho) fun r h => by rw [h]; simp [fieldG, checkLarge, encode, Vec.large6s, pack_nil]
  minus := by
    rintro _ b x y ⟨l, rfl, g, rfl⟩ hb hl
    simp only [firm.account.forms.minus, fieldG, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (large_spec b) fun s hs => ?_
    have e : Large.RedSix s.val ∧ s.val.map Large.elSix = y := by rcases hb with ⟨u, rfl, e⟩ | ⟨rfl, rfl⟩ <;> rw [hs]; exacts [e, ⟨nofun, rfl⟩]
    refine spec_bind (zip_less (f := (· - ·)) Large.minusSix_spec l.slice s g e.1 (by rw [← e.2] at hl; simp only [List.length_map] at hl; exact hl)) fun r h => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, h.1, e.2 ▸ h.2⟩
  cut := by
    rintro _ y a n ⟨l, rfl, h⟩ hl
    exact cut_vec _ cloneG .Large l h a n hl
  shift := by
    rintro _ _ x y ⟨u, rfl, gu, rfl⟩ ⟨v, rfl, gv, rfl⟩ hl
    simp only [terms.shift, fieldG, checkLarge, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.large]
    refine spec_bind (Terms.zip_slice (f := (· + ·)) Large.plusSix_spec u.slice v.deref gu (by rwa [deref_val]) (by simp only [List.length_map] at hl; rw [deref_val]; exact hl)) fun r ⟨_, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, g, by rwa [deref_val] at e⟩
  read := by
    rintro m p c d v _ (rfl | rfl) h t <;> obtain ⟨l, rfl, rfl, rfl, g⟩ := IsVec.large6 h t <;>
      exact ⟨⟨l, rfl, g, rfl⟩, by simp [fieldG, checkLarge, Vec.large6s, Large.elsSix], rfl, fun _ => rfl⟩
  back _ := rfl
  code _ := rfl
  lanes a n v := by cases v <;> simp [fieldG, checkLarge, lanesOf, Vec.large6s]
  has _ := ⟨rfl, rfl⟩
  zero := ⟨rfl, fun _ => rfl⟩
omit W in
theorem wholeL (m : ℕ) (n : Usize) : (fieldL m n.val).whole = .L n := congrArg program.Ring.L (UScalar.eq_of_val_eq (usize_mk_val _ (by scalar_tac)))
omit W in
theorem read_two {n h : ℕ} (le : n ≤ h) (l : List lam.Lam) : (Vec.two h (l.map (elL h))).ls n = l.map (elL n) ∧
    (Vec.two h (l.map (elL h))).neg.ls n = (l.map (elL n)).map (- ·) := by
  simp only [Vec.ls, Vec.neg, List.map_map]
  exact ⟨List.map_congr_left fun a _ => read_el le a, List.map_congr_left fun a _ => by
    simp only [Function.comp, ← down_eq le, map_neg]; rw [down_eq, read_el le]⟩
theorem carriesL (m : ℕ) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ 32) : Carries (fieldL m n.val) where
  ring := by rw [wholeL]; exact ⟨.inr (.inr (.inl ⟨n, rfl, h1, by omega⟩)), ⟨nofun, nofun⟩, nofun⟩
  put := by
    rw [wholeL]
    rintro out d y (⟨l, rfl, g, rfl⟩ | ⟨rfl, rfl⟩) ho hy
    · simp only [fieldL, firm.account.forms.put, firm.account.forms.width, bind_tc_ok, encode, Vec.ls_two]
      exact spec_mono (put_l W out ho l.deref n (by simpa using hy) h1 (by omega)) fun r h => by rw [h, deref_val]
    · exact spec_mono (put_none W out _ ho) fun r h => by rw [h]; simp [fieldL, encode, pack_nil]
  minus := by
    rw [wholeL]
    rintro _ b x y ⟨l, rfl, g, rfl⟩ hb hl
    simp only [firm.account.forms.minus, fieldL, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair,
      firm.account.forms.width]
    refine spec_bind (dataL_spec b) fun s hs => ?_
    have e : s.val.map (elL n.val) = y := by rcases hb with ⟨u, rfl, -, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hs] <;> rfl
    refine spec_bind (zip_less (G := fun _ => True) (φ := elL n.val) (op := (lam.Lam.minus · · n)) (f := (· - ·)) (fun a b _ _ => spec_mono
      (Polys.lam_minus a b n (by omega)) fun _ h => ⟨trivial, h.2⟩) l.slice s (by simp) (by simp) (by rw [← e] at hl; simp only [List.length_map] at hl; exact hl)) fun r h => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, h.1, e ▸ h.2⟩
  cut := by
    rintro _ y a k ⟨l, rfl, h⟩ hl
    exact cut_vec _ cloneL .L l h a k hl
  shift := by
    rw [wholeL]
    rintro _ _ x y ⟨u, rfl, -, rfl⟩ ⟨v, rfl, -, rfl⟩ hl
    simp only [terms.shift, fieldL, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.l]
    refine spec_bind (Terms.zip_slice (G := fun _ => True) (φ := elL n.val) (op := (lam.Lam.plus · · n)) (f := (· + ·)) (fun a b _ _ => spec_mono
      (Polys.lam_plus a b n (by omega)) fun _ h => ⟨trivial, h.2⟩) u.slice v.deref (by simp) (by simp) (by simp only [List.length_map] at hl; rw [deref_val]; exact hl)) fun r ⟨_, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨⟨r⟩, rfl, g, by rwa [deref_val] at e⟩
  read := by
    rw [wholeL]
    rintro p c d v _ ring hr h t
    obtain ⟨k, rfl, le⟩ : ∃ k : Usize, ring = .L k ∧ n.val ≤ k.val := hr.elim (⟨n, ·, le_rfl⟩) (⟨32#usize, ·, hn⟩)
    obtain ⟨l, rfl, rfl, -, rfl, -⟩ := IsVec.lam h t
    have e := read_two le l.val
    exact ⟨⟨l, rfl, fun _ _ => trivial, e.1.symm⟩, (congrArg _ e.1).trans (by simp), e.2.trans (congrArg _ e.1.symm), fun _ => rfl⟩
  back y := Vec.ls_two y
  code v := by rw [wholeL]; simp only [fieldL, encode, Vec.ls_two]
  lanes a k v := by cases v <;> simp [fieldL, lanesOf, Vec.ls, List.map_drop, List.map_take]
  has y := by rw [wholeL]; exact two_has y rfl
  zero := ⟨rfl, fun c => by rw [wholeL]; exact Vec.ls_two _⟩

end Refine.SeedEngineFirm.Proof.Account
