import Refine.OutsideTables.Proof.Hand.Noise
/-! # What a maker sends for an attempt -/
noncomputable section
namespace Refine.OutsideTables.Proof.Hand
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Share)
open outside_tables.forms (Both)
open outside_tables.batch (Made)
open Refine.SeedEngine.Large (P Fp IsP mulP addP)
open Refine.Frazil (signed residues deg ringBits places Sized)
open Refine.Frazil.Proof.Keys (full_slice flattened pack_length)
set_option linter.unusedSimpArgs false
variable {sh : Share} {layer : Layer} {O : Slice Usize} {m : Made} {y : Usize}

theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : Option α) (k : α → Option β) :
    (if c then a.bind k else b.bind k) = (if c then a else b).bind k := by split <;> rfl
theorem arc_take (p : Profile) (x : ℕ) {c k : ℕ} (h : k ≤ c) : (arc p x c).take k = arc p x k := by
  rw [arc, ← List.map_take, List.take_range, min_eq_left h]; rfl
theorem makers_at (p : Profile) : p.makers.index_usize 0#usize ⦃ r => r.val = makers p 0 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, makers, Gr.nats_at, getElem!_pos]
/-- The first k of a list on an arc. -/
theorem first_spec {p : Profile} {x c : ℕ} (R : Slice Usize) (k : Usize) (hR : nats R.val = arc p x c) (hk : k.val ≤ c) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨k⟩ R ⦃ s => nats s.val = arc p x k.val ⦄ := by
  have l : R.val.length = c := by rw [← nats_length, hR, arc_length]
  step as ⟨s, hs, _⟩
  rw [← arc_take p x hk, ← hR, hs]; simp [nats, List.slice, List.map_take]
/-- The name of attempt y. -/
abbrev named (m : Made) (y : Usize) : view.Name := ⟨m.rid, 0#u8, y⟩
theorem points {p : Profile} (M : FitMade p m) (hy : y.val < count m.order 0) (a : Usize) (ha : a.val < 2) {β} (f : alloc.vec.Vec U64 → Result β) (post : β → Prop)
    (h : ∀ v, v.val = (m.x.val.map fun x => (x.val[a.val]!).val).getD y.val [] → v.val.length = deg p.inner * places a.val → f v ⦃ post ⦄) :
    (m.x.index_usize y >>= fun u => u.index_usize a >>= f) ⦃ post ⦄ := by
  have l := M.counts.1
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have e : v = u.val[a.val]! := by rw [hv, getElem!_pos]
  refine h v ?_ (e ▸ (M.x u (hu ▸ List.getElem_mem _) _ ha).1)
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, e, hu]
variable [X : Ext] {aes : Cipher} (A : Standard X aes)
include A
theorem nonce_spec (hs : FitShare sh) (M : FitMade sh.record.profile m) (hy : y.val < count m.order 0) (R : Slice Usize) (fresh : Array U8 48#usize)
    (hR : nats R.val = makersOf sh.record.profile 1 m.order.turn.val y.val) : hand.nonce sh m y R fresh ⦃ wide narrow =>
      (sh.me.val ∈ makersOf sh.record.profile 0 m.order.turn.val y.val → Holds 1280 wide.val.val (noise sh m (bytes fresh.val) y.val 0)) ∧
      Holds 1536 narrow.val.val (noise sh m (bytes fresh.val) y.val 1 +
        if sh.me.val ∈ makersOf sh.record.profile 0 m.order.turn.val y.val then image sh (noise sh m (bytes fresh.val) y.val 0) else 0) ⦄ := by
  have W := A.words; have row := hs.record.row
  have sz := sizes row; have big := umax W
  unfold hand.nonce
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice, deref_mut_eq]
  step with name_bytes_spec W as ⟨a, ha⟩
  step with digest_spec "frazil-outside/noise" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨seed, hseed⟩
  have es : bytes seed.val = digest "frazil-outside/noise" (bytes fresh.val ++ bytes sh.own.val ++ le 1 sh.me.val ++ bytes m.digest.val ++ (itemOf m 0 y.val).title) := by
    rw [hseed, ← low_byte, show (itemOf m 0 y.val).title = _ from ha.symm]; simp [joined, parts, Array.make]
  refine points M hy 1#usize (by simp) _ _ fun v ev lv => ?_
  step with slots_spec W row as ⟨k, hk⟩
  step as ⟨s, hs'⟩
  have lt : s.val < slots sh.record.profile := by rw [hs', hk]; exact Nat.mod_lt _ (by omega)
  have inR : ∀ c, ∀ l ∈ arc sh.record.profile (m.order.turn.val + y.val) c, l < sh.record.profile.m.val := fun c l => arc_lt (by omega)
  refine spec_bind (noise_spec A sh hs v.deref 1#usize s R seed (by simp) lt (by rw [← nats_length, hR]; exact arc_length ..) (hR ▸ inR _)
    (by rw [deref_val]; exact lv)) fun nw hn => ?_
  rw [deref_val, ev, es, hs', hk, hR] at hn
  have hn : Holds 1536 nw.val (noise sh m (bytes fresh.val) y.val 1) := hn
  step with makers_at as ⟨t, ht⟩
  step with first_spec R t hR (by omega) as ⟨F, hF⟩
  rw [ht, ← makersOf] at hF
  rw [contains_eq, bind_tc_ok, hF]
  by_cases c : sh.me.val ∈ makersOf sh.record.profile 0 m.order.turn.val y.val
  swap
  · rw [if_neg (by simpa using c), spec_ok, if_neg c, add_zero]; exact ⟨fun d => absurd d c, hn⟩
  rw [if_pos (decide_eq_true c), if_pos c]
  refine points M hy 0#usize (by simp) _ _ fun v ev lv => ?_
  step with slots_spec W row as ⟨k', hk'⟩
  step as ⟨s', hs''⟩
  refine spec_bind (noise_spec A sh hs v.deref 0#usize s' F seed (by simp) (by rw [hs'', hk']; exact Nat.mod_lt _ (by omega))
    (by rw [← nats_length, hF]; exact arc_length ..) (hF ▸ inR _) (by rw [deref_val]; exact lv)) fun wd hw => ?_
  rw [deref_val, ev, es, hs'', hk', hF] at hw
  have hw : Holds 1280 wd.val (noise sh m (bytes fresh.val) y.val 0) := hw
  step with image_spec sh hs wd.deref (by rw [deref_val]; exact hw) as ⟨z, lz, hz⟩
  step with flattened z.val.deref (by rw [deref_val, lz]; simp; omega) as ⟨f, hf⟩
  refine spec_bind (scaled_spec f 1#u32 nw.slice (c := 1) (by rw [hf, deref_val]; exact hz) ⟨by decide, by simp [res]⟩ hn) fun r hr => (spec_ok _).2 ⟨fun _ => hw, ?_⟩
  exact Holds.congr hr fun i _ => by simp
theorem terms_spec (H : Toward sh layer O) (M : FitMade sh.record.profile m) (hy : y.val < count m.order 0) (R : Slice Usize) (fresh : Array U8 48#usize) {κ tokens b}
    (without) (out : alloc.vec.Vec U8) (hR : nats R.val = makersOf sh.record.profile 1 m.order.turn.val y.val) (hκ : Has (6, 2) tokens κ) (ho : out.val.length < 2 ^ 49)
    (e : makerBytes sh (keysOf layer) (nats O.val) m (bytes fresh.val) y.val κ = some b) :
    hand.terms (sh, layer) (m, y, fresh) (R, O) tokens without out ⦃ r => bytes r.val = bytes out.val ++ b ∧ b.length ≤ 6176 ⦄ := by
  have W := A.words; have row := H.fit.record.row
  have sz := sizes row; have big := umax W
  have inR : ∀ {R : Slice Usize} {c}, nats R.val = arc sh.record.profile (m.order.turn.val + y.val) c → Toward sh layer R := fun e =>
    ⟨W, H.fit, H.keys, fun l hl => by have := arc_lt (by omega) (e ▸ hl); omega⟩
  simp only [makerBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, pro, ← Option.bind_assoc, ite_bind] at e
  obtain ⟨pad, e1, e⟩ := e
  unfold hand.terms
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, deref_mut_eq, ct.open_slice]
  step with nonce_spec A H.fit M hy R fresh hR as ⟨wide, narrow, hw, hn⟩
  refine spec_bind (pad_spec (inR hR) (named m y) streams.NARROW without narrow.val.slice hn
    (by rw [hR, show streams.NARROW.val = 5 by simp [streams.NARROW]]; exact e1)) fun d hd => ?_
  refine spec_bind (show hand.tops _ _ ⦃ _ ⦄ from Frazil.Proof.Commit.tops_spec d sh.record.profile.digits (by omega)
    (Frazil.Proof.Keys.nats_lt (Holds.lt hd))) fun t ht => ?_
  have lt : t.val.length = 1536 := by rw [← nats_length, ht, List.length_map, nats_length, Holds.length hd]
  step with put_values_spec W out (alloc.vec.Vec.deref ⟨t⟩) sh.record.profile.digits (by omega) (by simp [lt]) (by omega) (fun x hx => by
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 (show x.val ∈ _ by rw [← ht]; exact List.mem_map_of_mem (by simpa using hx))
    rw [← eu]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q]; exact Nat.mul_lt_mul_of_pos_left (Frazil.Proof.Keys.nats_lt (Holds.lt hd) u hu) (Nat.two_pow_pos _)))
    as ⟨o1, h1⟩
  replace h1 : bytes o1.val = bytes out.val ++ pack sh.record.profile.digits.val (nats t.val) := by rw [h1, deref_val]; rfl
  rw [ht, show nats d.val = _ from hd] at h1
  have l1 := Frazil.Proof.Keys.grown h1
  have ld : ∀ v : ℕ → Fq, (pack sh.record.profile.digits.val ((residues 1536 v).map fun d => 2 ^ sh.record.profile.digits.val * d / q)).length ≤ 2496 := fun v => by
    rw [pack_length]; simp only [residues, List.length_map, List.length_range]; omega
  have := ld (noise sh m (bytes fresh.val) y.val 1 + (if sh.me.val ∈ makersOf sh.record.profile 0 m.order.turn.val y.val then image sh (noise sh m (bytes fresh.val) y.val 0) else 0) + pad)
  step with makers_at as ⟨t0, h0⟩
  step with first_spec R t0 hR (by omega) as ⟨F, hF⟩
  rw [contains_eq, bind_tc_ok, hF, h0, ← makersOf]
  by_cases c : sh.me.val ∈ makersOf sh.record.profile 0 m.order.turn.val y.val
  swap
  · rw [if_neg c, Option.some.injEq] at e
    rw [if_neg (by simpa using c), spec_ok, ← e]; exact ⟨h1, by omega⟩
  rw [if_pos c] at e
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨pad', e2, off, e3, rfl⟩ := e
  rw [if_pos (decide_eq_true c)]
  step with makers_at as ⟨t1, h1'⟩
  step with first_spec R t1 hR (by omega) as ⟨F', hF'⟩
  rw [h1'] at hF'
  refine spec_bind (pad_spec (inR hF') (named m y) streams.LONG without wide.val.slice (hw c) (by rw [hF', long_val]; exact e2)) fun u hu => ?_
  step with keepers_spec W row as ⟨k, hk⟩
  step with first_spec R k hR (by omega) as ⟨G, hG⟩
  rw [contains_eq, bind_tc_ok, hG, hk, ← keepersOf]
  refine spec_bind (Pₘ := fun (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => Holds 1280 z.val.val (noise sh m (bytes fresh.val) y.val 0 + pad' - off)) ?_ fun z hz => ?_
  · by_cases d : sh.me.val ∈ keepersOf sh.record.profile m.order.turn.val y.val
    swap
    · rw [if_neg d, Option.some.injEq] at e3
      rw [if_neg (by simpa using d), spec_ok, ← e3, sub_zero]; exact hu
    rw [if_pos d] at e3
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e3
    obtain ⟨hid, e4, cov, e5, rfl⟩ := e3
    obtain ⟨dq, e6, rfl⟩ := Option.map_eq_some_iff.1 e5
    rw [if_pos (decide_eq_true d)]
    unfold hand.cover
    simp only [uncurry_apply_pair, bind_assoc]
    refine spec_bind (hide_spec H (.Hand (named m y)) (alloc.vec.Vec.slice ⟨u⟩) hu e4) fun v hv => ?_
    have l2 := (Has.lens hκ).2
    step as ⟨k1, hk1⟩
    have ek : elK k1 = κ.2 1 := hk1 ▸ (has_iff.1 hκ).2.2 1 _
    refine spec_bind (cover_spec W _ _ _ tokens.p.deref k1 without (by rw [deref_val]; exact hκ.1)) fun s hs => ?_
    refine spec_bind (mix_q W hs v false hv (by rw [ek]; exact e6)) ?_
    rintro ⟨_, r⟩ hr
    simp only [uncurry_apply_pair, bind_tc_ok, spec_ok]
    exact Holds.congr hr fun i _ => by simp [signed]; ring
  refine spec_mono (put_values_spec W o1 z.val.deref 23#usize (by omega) (by simp [Holds.length hz]) (by simp)
    fun x hx => (Holds.lt hz x (by simpa using hx)).trans (by decide)) fun r hr => ⟨?_, ?_⟩
  · rw [hr, h1, deref_val, show nats z.val.val = _ from hz, List.append_assoc]; rfl
  · rw [List.length_append, pack_length 23, ← show nats z.val.val = _ from hz, nats_length, Holds.length hz]; omega

end Refine.OutsideTables.Proof.Hand
