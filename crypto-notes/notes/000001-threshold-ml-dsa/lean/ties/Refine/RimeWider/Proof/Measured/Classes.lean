import Refine.RimeWider.Proof.Measured.Base
/-! # A signer for one set, whose pieces stream past -/
noncomputable section
namespace Refine.RimeWider.Measured
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index slice_range get_set)
open Finset (range Icc)
open Share (wd meet classSum Classes)
open Load

theorem add_to_class_spec (v : Slice I64) (a : Usize) (x : Slice SignedPoly) (hx : x.val.length = 11) (h : a.val + 2816 ≤ v.val.length) :
    party.add_to_class v a x ⦃ r => r.val.length = v.val.length ∧ ∀ c < v.val.length,
      wd r.val c ≡ wd v.val c + (if a.val ≤ c ∧ c < a.val + 2816 then co x.val (c - a.val) else 0) [ZMOD 2 ^ 64] ⦄ := by
  have hv := v.property
  unfold party.add_to_class party.add_to_class_loop
  refine spec_bind SIZE_spec fun n en => ?_
  refine index_loop _ (fun k (r : Slice I64) => r.val.length = v.val.length ∧ ∀ c < v.val.length,
    wd r.val c ≡ wd v.val c + (if a.val ≤ c ∧ c < a.val + k then co x.val (c - a.val) else 0) [ZMOD 2 ^ 64]) _ _ _ _ (by simp)
    ⟨rfl, fun c _ => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨l1, l2⟩
    simp only [party.add_to_class_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    refine spec_bind (slice_index r i (by omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (slice_index x i2 (by omega)) fun y ey => ?_
    refine spec_bind (Refine.Mldsa.read_spec y i3 (by simp; omega)) fun i4 e4 => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨i7, e7⟩
    step as ⟨s, es⟩
    refine ⟨_, rfl, by rw [es]; simp [l1], fun c hc => ?_⟩
    have g : wd s.val c = if c = i7.val then (core.num.I64.wrapping_add i1 (core.convert.num.FromI64I32.from i4)).val else wd r.val c := by
      rw [wd, es, Slice.set_val_eq, get_set _ _ _ _ (by omega)]; split_ifs <;> rfl
    rw [g]
    split_ifs with c1 c2 c2
    · have k1 := l2 c hc
      rw [if_neg (by omega), add_zero] at k1
      refine (AllLive.Tie.add64 _ _).trans ?_
      rw [core.convert.num.FromI64I32.from_val_eq, e4, ey, e1, show i.val = c by omega, co,
        show c - a.val = k.val by omega, e2, e3]
      exact k1.add_right _
    · omega
    · have k1 := l2 c hc; rwa [if_pos (by omega)] at k1
    · have k1 := l2 c hc; rwa [if_neg (by omega)] at k1
  · rintro it it' r e ⟨l1, l2⟩
    simp only [party.add_to_class_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, en ▸ l2⟩

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup φ x g)
include hX hg
theorem classes_of_spec {i : ℕ} (seeds : Slice U8) (hl : seeds.val.length = 32 * (g.ρ.held φ i).length) (mine : Slice Usize)
    (hm : nats mine.val = g.ρ.held φ i) (held : List U64) (hh : IsSets held ((g.ρ.held φ i).map ((g.ρ.holders φ)[·]!))) (s : U64)
    (hq : g.ρ.Quorum (setOf s.val)) :
    let F (m : ℕ) := piece φ g.ρ (seedAt φ g.ρ i (bytes seeds.val) m) g.salt m
    party.classes_of x mine seeds s ⦃ v drawn => (drawn = true ↔ ∀ m ∈ g.ρ.held φ i, (F m).isSome) ∧ (drawn = true →
      ∀ pieces : List I32, Stacked pieces ((g.ρ.held φ i).map fun m => (F m).getD 0) → Classes (min g.ρ.g g.ρ.T) held pieces s v.val) ⦄ := by
  intro F
  have big := usize_big
  have hρ := hg.row.listed
  have hF := hg.fills
  have most := (held_length (φ := φ) hρ i).trans (tame hρ).counts.1
  have t9 := (tame hρ).sizes.2.2.2.2.2
  have lm : mine.val.length = (g.ρ.held φ i).length := by rw [← hm, nats_length]
  have lh : held.length = (g.ρ.held φ i).length := by simpa [nats] using congrArg List.length hh
  have wide : ∀ S ∈ g.ρ.holders φ, S ⊆ Icc 1 64 := fun _ h =>
    (holders_mem hF hρ h).2.trans (Finset.Icc_subset_Icc le_rfl (tame hρ).sizes.2.2.1)
  unfold party.classes_of
  refine spec_bind (piece_shape_spec hg.row) fun shape hs => spec_bind (kinds_spec hg.row) fun G eG => spec_bind SIZE_spec fun z ez => ?_
  rw [← eG] at t9 ⊢
  refine spec_bind (Usize.mul_spec (x := G) (y := z) (by rw [ez]; omega)) fun n en => ?_
  replace en : n.val = G.val * 2816 := by rw [en, ez]
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨ev, _⟩ => spec_bind (wiped_new_spec _ _) fun out eo => ?_
  unfold party.classes_of_loop
  refine index_loop _ (fun k (t : Bool × alloc.vec.Vec I64) => t.2.val.length = n.val ∧
    (t.1 = true ↔ ∀ m ∈ (g.ρ.held φ i).take k, (F m).isSome) ∧ (t.1 = true → ∀ u < G.val, ∀ c < 2816, wd t.2.val (u * 2816 + c) ≡
      ∑ m ∈ range k with meet held s m = u + 1, coef ((F (g.ρ.held φ i)[m]!).getD 0) c [ZMOD 2 ^ 64])) _ _ _ _
    (by simp) ⟨by rw [eo, ev, List.length_replicate], by simp, fun _ u hu c hc => ?_⟩ ?_ ?_
  · have : u * 2816 + 2816 ≤ G.val * 2816 := by omega
    rw [wd, eo, ev, AllLive.Tie.replicate_get _ _ _ (by omega)]; rfl
  · rintro m it it' ⟨d, o⟩ hlt e ⟨l1, l2, l3⟩
    dsimp only at l1 l2 l3
    have hlt : m.val < mine.val.length := by simpa using hlt
    simp only [party.classes_of_loop.body, e, bind_tc_ok]
    step as ⟨j, e0⟩
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    refine spec_bind (slice_range seeds j j2 (by omega) (by omega)) fun t et => ?_
    refine spec_bind (slice_index mine m hlt) fun j3 e3 => ?_
    have v3 : j3.val = (g.ρ.held φ i)[m.val]! := by rw [e3, ← hm, nats_get _ hlt]
    refine spec_bind (piece_spec hX hs t x.salt j3) ?_
    rintro ⟨y, good⟩ ⟨u, hu, su, eu⟩
    have eF : F (g.ρ.held φ i)[m.val]! = if good then some u else none := by
      rw [← eu, hg.salt, v3, et, e0, show j2.val - 32 * m.val = 32 by omega]
      simp only [F]
      rw [seedAt_get φ g.ρ i _ (by omega), ← Load.bytes_part]; rfl
    refine spec_bind (ct.open_spec _ good) fun b eb => spec_bind (slice_index mine m hlt) fun j4 e4 => ?_
    have mem : (g.ρ.held φ i)[m.val]! ∈ g.ρ.held φ i := Share.get_of (by omega)
    have lt := (mem_holding.1 mem).1
    obtain ⟨lx, ex⟩ := hg.holders.get wide lt
    rw [← e3] at e4
    subst e4
    refine spec_bind (vec_index x.holders j4 (by omega)) fun w ew => ?_
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (count_ones_spec _) fun k ek => ?_
    have em : meet held s m.val = ((g.ρ.holders φ)[(g.ρ.held φ i)[m.val]!]! ∩ setOf s.val).card := by
      rw [meet, (hh.get (held_within hF hρ i) (by simpa using (by omega : m.val < (g.ρ.held φ i).length))).2,
        getElem!_pos (List.map _ _) _ (by simpa using (by omega : m.val < (g.ρ.held φ i).length)), List.getElem_map,
        getElem!_pos (g.ρ.held φ i) m.val (by omega)]
    rw [setOf_and, ew, v3, ex, ← em] at ek
    have mr : 1 ≤ meet held s m.val ∧ meet held s m.val ≤ G.val := by
      rw [em, eG]; exact meets hF hρ (by rw [getElem!_pos (g.ρ.holders φ) _ lt]; exact List.getElem_mem _) hq
    have ec : (UScalar.cast .Usize k).val = k.val := by scalar_tac
    generalize UScalar.cast .Usize k = k' at ec
    step as ⟨k1, ek1⟩
    refine spec_bind SIZE_spec fun z' ez' => ?_
    have m1 : k1.val * 2816 + 2816 ≤ G.val * 2816 := by omega
    refine spec_bind (Usize.mul_spec (x := k1) (y := z') (by rw [ez']; clear * - mr ek ec ek1 t9 big; omega)) fun a ea => ?_
    replace ea : a.val = k1.val * 2816 := by rw [ea, ez']
    refine spec_bind (add_to_class_spec _ a _ (by rw [deref_val]; exact hu.1) (by show _ ≤ o.val.length; omega)) fun r ⟨r1, r2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, r1.trans l1, ?_, fun c u' hu' p hp => ?_⟩
    · rw [forall_take_succ _ (by omega), ← l2, eF, eb, Bool.and_eq_true]
      cases good <;> simp
    · rw [eb, Bool.and_eq_true] at c
      have m2 : u' * 2816 + 2816 ≤ G.val * 2816 := by clear * - hu'; omega
      refine (r2 _ (by show _ < o.val.length; omega)).trans ?_
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases q : meet held s m.val = u' + 1
      · rw [if_pos q, Finset.sum_insert (by simp), if_pos (by rw [ea, show k1.val = u' by omega]; omega), eF, if_pos c.2,
          Option.getD_some, deref_val, ea, show k1.val = u' by omega, Nat.add_sub_cancel_left, hu.2 p hp, add_comm (coef u p)]
        exact (l3 c.1 u' hu' p hp).add_right _
      · rw [if_neg q, if_neg (by rw [ea]; omega), add_zero]
        exact l3 c.1 u' hu' p hp
  · rintro it it' ⟨d, o⟩ e ⟨l1, l2, l3⟩
    simp only [party.classes_of_loop.body, e, bind_tc_ok]
    simp only [Slice.len_val, Slice.length, lm, List.take_length] at l1 l2 l3
    refine (spec_ok _).2 ⟨_, rfl, l2, fun c pieces hp => ⟨l1.trans en, fun u hu p hp' => (l3 c u hu p hp').trans ?_⟩⟩
    rw [classSum, lh]
    refine congrArg (· % 2 ^ 64) (Finset.sum_congr rfl fun m hm => ?_)
    have hm := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
    rw [wd, hp.2 m (by simpa using hm) p hp', getElem!_pos (List.map _ _) m (by simpa using hm), List.getElem_map, getElem!_pos _ m hm]

/-- The party for the one set s. -/
theorem for_set_spec {β₀ β₁ β₂ : ℕ} (he : g.ρ.estimates = .weighed β₀ β₁ β₂) (i : U16) (hi : i.val ∈ g.ρ.parties) (seeds : Slice U8)
    (hl : seeds.val.length = 32 * (g.ρ.held φ i.val).length) (s : U64) (hq : g.ρ.Quorum (setOf s.val) ∧ i.val ∈ setOf s.val) :
    party.Signer.for_set x i seeds s ⦃ (Gives (fun y a => IsKeyed φ y a ∧
      ∃ z, y.fixed = some (s, z) ∧ Both φ a.g.ρ a.piece a.noise a.i z (setOf s.val)) · (expanded φ g i.val (bytes seeds.val))) ⦄ := by
  have hF := hg.fills
  have big := usize_big
  have hρ := hg.row.listed
  have most := (held_length (φ := φ) hρ i.val).trans (tame hρ).counts.1
  have n64 := (tame hρ).sizes.2.2.1
  have ⟨i1, i2⟩ := mem_parties.1 hi
  obtain ⟨size, beta, ee, -⟩ := Share.every_eq hg.row he
  unfold party.Signer.for_set
  refine spec_bind (Pₘ := fun y => y = (x.row.estimates, true)) (by rw [ee]; exact (spec_ok _).2 rfl) ?_
  rintro _ rfl
  simp only [uncurry_apply_pair, if_true]
  refine spec_bind (one_spec i (by omega)) fun t es => ?_
  refine spec_bind (holding_spec _ t (l := g.ρ.holders φ) (by rw [deref_val]; exact hg.holders)
    fun S hS => (holders_mem hF hρ hS).2.trans (Finset.Icc_subset_Icc_right n64)) fun mine em => ?_
  rw [es] at em
  replace em : nats mine.val = g.ρ.held φ i.val := em
  have lm : mine.val.length = (g.ρ.held φ i.val).length := by rw [← em, nats_length]
  step as ⟨n, en⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac)]
  refine spec_bind (has_spec s i) fun b eb => ?_
  rw [if_pos (eb.2 hq.2)]
  refine spec_bind (held_at_spec _ _ (l := g.ρ.holders φ) (by rw [deref_val]; exact hg.holders)
    fun m hm => by rw [deref_val, em] at hm; exact (mem_holding.1 hm).1) fun held eh => ?_
  rw [deref_val, em] at eh
  obtain ⟨⟨pieces, drawn'⟩, -, d1', d2'⟩ := spec_imp_exists (pieces_of_spec hX hg seeds hl mine.deref (by rw [deref_val]; exact em))
  refine spec_bind (classes_of_spec hX hg seeds hl _ (by rw [deref_val]; exact em) held.val eh s hq.1) ?_
  rintro ⟨cl, drawn⟩ ⟨d1, d2⟩
  refine spec_bind (noises_spec hX hg seeds hl i rfl _ (by rw [deref_val]; exact eh)) fun r er => ?_
  unfold seedAt at *
  unfold expanded
  dsimp only
  split_ifs at er with c
  · obtain ⟨v, rfl, hv⟩ := er
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (keys_of_spec hX hF hρ _ (by rw [deref_val]; exact eh) seeds hl _ i hg.row.sizes.2.2.1 rfl hi) fun keys ek => ?_
    cases drawn
    · rw [show every (g.ρ.held φ i.val) _ = none from if_neg fun k => Bool.false_ne_true (d1.2 k)]; exact (spec_ok _).2 rfl
    · obtain ⟨p1, p2⟩ := d2' (d1'.2 (d1.1 rfl))
      rw [every, if_pos (d1.1 rfl), every, if_pos c]
      have hp : Pieces φ g.ρ i.val held.deref.val pieces.val fun m => if m ∈ g.ρ.held φ i.val then
          (piece φ g.ρ (part (bytes seeds.val) (32 * (g.ρ.held φ i.val).idxOf m) 32) g.salt m).getD 0 else 0 :=
        ⟨by rw [deref_val]; exact eh, by rw [List.map_congr_left fun m hm => if_pos hm]; exact p1, fun m hm => by rw [if_pos hm]; exact p2 m hm⟩
      have hn := noises_congr hv (ζ' := fun n => if n ∈ g.ρ.own φ i.val then
        (noise φ g.ρ (fun m => part (bytes seeds.val) (32 * (g.ρ.held φ i.val).idxOf m) 32) g.salt n).getD 0 else 0) fun n hn => if_pos hn
      simp only [if_true]
      refine spec_bind (Share.finish_of hF hg.row hi hq (held := held.deref) (c := alloc.vec.Vec.deref cl)
        (by rw [deref_val, deref_val]; exact d2 rfl pieces.val p1) hp he v.deref (by rw [deref_val]; exact hn)) ?_
      rintro ⟨sh, rest⟩ hb
      refine spec_bind (wiped_new_spec _ _) fun _ _ => spec_bind (wiped_new_spec _ _) fun _ _ => ?_
      simp only [lift, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨hg, ⟨rfl, hi⟩, ek⟩, _, rfl, hb⟩
  · subst er
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    refine (spec_ok _).2 ?_
    rw [show every (g.ρ.own φ i.val) _ = none from if_neg c]
    generalize every (g.ρ.held φ i.val) _ = o
    cases o <;> rfl
end Refine.RimeWider.Measured
