import Refine.OutsideTables.Proof.Shares.Base
/-! # A signer's shares -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)

theorem key_at (layer : Layer) {a : ℕ} (ha : a < layer.val.length) : (keysOf layer)[a]! = bytes layer.val[a].val := by
  simp [keysOf, ha]
theorem nats_at {ty} (l : List (UScalar ty)) {i : ℕ} (hi : i < l.length) : (nats l)[i]'(by simpa using hi) = l[i].val := by simp [nats]
theorem mem_nats {ty} (l : List (UScalar ty)) {i : ℕ} (hi : i < l.length) : l[i].val ∈ nats l := List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
theorem scalar_weight (p : Profile) (O a s) : scalar ((weightAt p O a s).1 0) ((weightAt p O a s).2 0) = weightAt p O a s := rfl
theorem wires_val : nats streams.WIRES.val = [0, 1] := by simp [streams.WIRES, nats]
theorem products_val : nats streams.PRODUCTS.val = [2, 3] := by simp [streams.PRODUCTS, nats]
theorem long_val : streams.LONG.val = 4 := by simp [streams.LONG]
theorem key_wires : forms.KEY_WIRES ⦃ r => IsLens r (132, 1) ⦄ := by
  unfold forms.KEY_WIRES
  have := usize_big
  step as ⟨i, ei⟩
  · simp; omega
  simp [IsLens, nats, ei]
theorem key_products : forms.KEY_PRODUCTS ⦃ r => IsLens r (512, 0) ⦄ := by
  unfold forms.KEY_PRODUCTS
  have := usize_big
  step as ⟨i, ei⟩
  · simp; omega
  simp [IsLens, nats, ei]
theorem long_place : Array.index_usize frazil.profile.PLACES 0#usize ⦃ r => r.val = 1280 ⦄ :=
  Frazil.Proof.places_spec 0#usize (by simp)
theorem zeros_holds {ty : UScalarTy} {m : ℕ} [NeZero m] (z : UScalar ty) (hz : z.val = 0) (n : ℕ) : Holds (m := m) n (List.replicate n z) 0 :=
  holds_each.2 (.replicate n fun _ => ⟨hz ▸ NeZero.pos m, by simp [hz]⟩)

variable (W : Words64) {p : Profile} (h : Row p) (layer : Layer) (j : Usize) (hl : layer.val.length = parties p)
include W h hl
theorem shares_at (O : Slice Usize) (z) (v : Array U8 2#usize) (s : Usize) (a) {w l y} (hO : ∀ a ∈ nats O.val, a < p.m.val)
    (hv : nats v.val = [w.1, w.2]) (hs : s.val < slots p) (ha : IsLens a l)
    (e : share p (keysOf layer) j.val (home z) w (nats O.val) s.val l.1 = some y) : hand.shares p (layer, j) (z, v) O s a ⦃ r => Has l r y ⦄ := by
  obtain ⟨g, hg, rfl⟩ := total_terms e
  have sz := sizes h
  unfold hand.shares hand.shares_loop
  refine spec_bind (zeros_has a ha) fun o ho => ?_
  refine index_loop _ (fun i (o : Both) => Has l o (((nats O.val).take i).map g).sum) _ _ _ _ (by simp) ho ?_ ?_
  · intro i it it' o hi e hI
    have hi : i.val < O.val.length := by simpa using hi
    have lt := hO _ (mem_nats _ hi)
    obtain ⟨r, er, eg⟩ := Option.map_eq_some_iff.1 (hg _ (mem_nats _ hi))
    simp only [hand.shares_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (zeros_has a ha) fun x hx => ?_
    step as ⟨b, eb⟩
    step as ⟨k, ek⟩
    step as ⟨b', eb'⟩
    subst eb eb'
    refine spec_bind (mix_spec k z v _ j true hv hx (y := r) (by rwa [ek, ← key_at])) fun x' hx' => ?_
    refine spec_bind (set_spec W h O fun l hl => by have := hO l hl; omega) fun U hU => ?_
    step as ⟨c, ec⟩
    refine spec_bind (weight_at W h U c s (ec ▸ lt) hs hU hO) fun q hq => spec_bind (add_same hI hx' hq) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [sum_take_succ _ _ (by simpa using hi), nats_at _ hi, ← eg, ← ec, ← scalar_weight, ← zero_add r]
  · intro it it' o e hI
    simp only [hand.shares_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hI⟩
theorem round_at (O : Slice Usize) (x) (w : Usize) {y} (hO : ∀ a ∈ nats O.val, a < p.m.val) (hw : w.val = 1 ∨ w.val = 4)
    (e : roundShare p (keysOf layer) j.val (item x) (nats O.val) w.val = some y) :
    hand.round p (layer, j) x O w ⦃ r => Holds (256 * w.val) r.val.val y ⦄ := by
  obtain ⟨g, hg, rfl⟩ := total_terms e
  have sz := sizes h; have M := umax W
  have few : rows p ≤ 256 := by
    rw [rows, Frazil.ceilDiv]; exact Nat.div_le_of_le_mul (by nlinarith [sz.2.2.2.2.2.2.2.1, Nat.sub_le (256 + slots p) 1, (by omega : 256 + slots p - 1 + 1 = 256 + slots p)])
  unfold hand.round hand.round_loop
  refine spec_bind (Pₘ := fun v : Array U8 2#usize => ∃ u, nats v.val = [if w.val = 1 then 0 else 2, u]) ?_ ?_
  · split
    · exact (spec_ok _).2 ⟨1, by rw [if_pos (by scalar_tac), wires_val]⟩
    · exact (spec_ok _).2 ⟨3, by rw [if_neg (by scalar_tac), products_val]⟩
  rintro v ⟨u, hv⟩
  step as ⟨n, en⟩
  · simp; omega
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n rfl as ⟨z, ez⟩
  step as ⟨o, eo⟩
  refine index_loop _ (fun i (o : zeroize.Zeroizing (alloc.vec.Vec U64)) => Holds (256 * w.val) o.val.val (((nats O.val).take i).map g).sum)
    _ _ _ _ (by simp) (by rw [eo, ez, en]; exact zeros_holds _ rfl _) ?_ ?_
  · intro i it it' o hi e hI
    have hi : i.val < O.val.length := by simpa using hi
    have lt := hO _ (mem_nats _ hi)
    obtain ⟨r, er, eg⟩ := Option.map_eq_some_iff.1 (hg _ (mem_nats _ hi))
    simp only [hand.round_loop.body, e, bind_tc_ok, uncurry_apply_pair, unwipe]
    refine spec_bind (rows_spec W h) fun t et => ?_
    step as ⟨m, hm⟩
    · rw [et]; rcases hw with c | c <;> rw [c] <;> omega
    rw [et] at hm
    refine spec_bind (zeros_has _ (isLens_make m 0#usize)) fun x' hx => ?_
    step as ⟨b, eb⟩
    step as ⟨k, ek⟩
    step as ⟨b', eb'⟩
    subst eb eb'
    refine spec_bind (mix_spec k (.Hand x) v _ j true (w := (_, u)) hv hx (y := (r.1, _))
      (by rw [pairOf, ek, ← key_at, hm]; exact congrArg (Option.map _) er)) fun x'' hx' => ?_
    step as ⟨c, ec⟩
    refine spec_bind (lend _) ?_
    rintro ⟨t', back⟩ ⟨et', eb⟩
    refine spec_bind (spread_spec W h O c _ w t' (x := r.1) hO (ec ▸ lt) hw (by rw [deref_val, ← hm]; simpa [signed] using hx'.1) (et' ▸ hI))
      fun q hq => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [eb, sum_take_succ _ _ (by simpa using hi), nats_at _ hi, ← eg, ← ec]
  · intro it it' o e hI
    simp only [hand.round_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hI⟩
theorem keyed_loop_at (kid : Digest) (S : U64) (F : Slice Usize) (x : zeroize.Zeroizing (alloc.vec.Vec U32)) (o : alloc.vec.Vec U32) {g : ℕ → ℕ → Fq}
    (some : ∀ a ∈ nats F.val, a < p.m.val) (hg : ∀ a ∈ nats F.val, (longOf (keysOf layer)[a]! (.enrol (bytes kid.val) S.val) a j.val).map
      (· * fun _ => weight pointQ (-1) (setOf (nats F.val)) a) = .some (g a)) (lx : x.val.val.length = 1280) (ho : Holds (m := q) 1280 o.val 0) :
    hand.keyed_loop kid ⟨0#usize, F.len⟩ j S layer F x o ⦃ r => Holds 1280 r.val ((nats F.val).map g).sum ⦄ := by
  have sz := sizes h
  unfold hand.keyed_loop
  refine index_loop _ (fun i (s : zeroize.Zeroizing (alloc.vec.Vec U32) × alloc.vec.Vec U32) => s.1.val.val.length = 1280 ∧
    Holds 1280 s.2.val (((nats F.val).take i).map g).sum) _ _ _ _ (by simp) ⟨lx, ho⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e ⟨lx, hI⟩
    have hi : i.val < F.val.length := by simpa using hi
    have lt := some _ (mem_nats _ hi)
    obtain ⟨r, er, eg⟩ := Option.map_eq_some_iff.1 (hg _ (mem_nats _ hi))
    obtain ⟨d, ed, rfl⟩ := Option.map_eq_some_iff.1 er
    simp only [hand.keyed_loop.body, e, bind_tc_ok, uncurry_apply_pair, unwipe]
    step as ⟨b, eb⟩
    step as ⟨k, ek⟩
    step as ⟨b', eb'⟩
    subst eb eb'
    refine spec_bind (stream_at k (.Enrol kid S) _ _ j) fun s gs => spec_bind (lend _) ?_
    rintro ⟨t, back⟩ ⟨et, eb⟩
    rw [long_val, ek, ← key_at] at gs
    refine spec_bind (residues_at gs t (y := d) (by rw [et, show x.val.val.length = 1280 from lx]; exact ed)) ?_
    rintro ⟨_, t'⟩ ⟨ht, -⟩
    rw [et, show x.val.val.length = 1280 from lx, ← eb] at ht
    simp only [uncurry_apply_pair]
    step as ⟨c, ec⟩
    refine spec_bind (set_spec W h F fun l hl => by have := some l hl; omega) fun U hU => ?_
    step as ⟨b, eb'⟩
    refine spec_bind (lagrange_atQ_spec U b 1#usize (by rw [eb']; omega) (by simp)) fun q hq => spec_bind (lend _) ?_
    rintro ⟨t'', back'⟩ ⟨et', eb''⟩
    refine spec_bind (scaled_spec _ q t'' (by rw [deref_val, ec]; exact ht) hq (et' ▸ hI)) fun f hf => (spec_ok _).2 ⟨_, rfl, Holds.length ht, ?_⟩
    rw [eb'', sum_take_succ _ _ (by simpa using hi), nats_at _ hi, ← eg, ← hU, ← eb']
    exact Holds.congr hf fun i _ => by simp
  · rintro it it' ⟨x, o⟩ e ⟨-, hI⟩
    simp only [hand.keyed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hI⟩
theorem keyed_at (kid : Digest) (S : U64) {y} (e : keyShare p (keysOf layer) j.val (bytes kid.val) S.val = some y) :
    hand.keyed p (layer, j) kid S ⦃ r => HasKey r y ⦄ := by
  simp only [keyShare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨y1, e1, y2, e2, y3, e3, rfl⟩ := e
  obtain ⟨g, hg, rfl⟩ := total_terms e3
  have sz := sizes h
  have all : ∀ a ∈ enrollers p S.val, a < p.m.val := fun a ha => arc_lt (by omega) ha
  unfold hand.keyed
  refine spec_bind (enrollers_spec W h S) fun A hA => spec_bind (keepers_spec W h) fun n en => ?_
  have lA : A.val.length = 2 * p.h.val + 1 := by simpa [enrollers] using congrArg List.length hA
  step as ⟨F, eF, lF⟩
  have hF : nats F.val = (enrollers p S.val).take (keepers p) := by rw [eF, ← hA, ← en]; simp [List.slice, nats]
  have some : ∀ a ∈ nats F.val, a < p.m.val := fun a ha => all a (List.mem_of_mem_take (hF ▸ ha))
  rw [← hF] at e1 hg ⊢
  refine spec_bind long_place fun i ei => ?_
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 i rfl as ⟨z, ez⟩
  step as ⟨x, ex⟩
  refine spec_bind key_wires fun a ha => spec_bind (shares_at W h layer j hl F (.Enrol kid S) _ 0#usize a (w := (0, 1)) some wires_val
    (by simp; omega) ha e1) fun u hu => ?_
  refine spec_bind key_products fun b hb => spec_bind (shares_at W h layer j hl A.deref (.Enrol kid S) _ 0#usize b (w := (2, 3)) (y := y2)
    (by rw [deref_val, hA]; exact all) products_val (by simp; omega) hb (by rw [deref_val, hA]; exact e2)) fun v hv => ?_
  refine spec_bind long_place fun i' ei' => ?_
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 i' rfl as ⟨o, eo⟩
  exact spec_bind (keyed_loop_at W h layer j hl kid S F x o some hg (by rw [ex, ez, List.length_replicate, ei]) (by rw [eo, ei']; exact zeros_holds _ rfl _))
    fun r hr => (spec_ok _).2 ⟨hr, hu, hv⟩
omit W h hl in
theorem expands_all : Expands := fun W _ layer j h hl => ⟨fun O _ hO => ⟨fun z v _ s a _ _ hv hs ha _ _ => shares_at W h layer j hl O z v s a hO hv hs ha,
  fun x w _ => round_at W h layer j hl O x w hO⟩, fun kid S _ => keyed_at W h layer j hl kid S⟩

end Refine.OutsideTables.Proof
