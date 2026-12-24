import Refine.OutsideTables.Proof.Keys.Macs
import Refine.OutsideTables.Proof.Pairs.Steps
import Refine.OutsideTables.Proof.Calls.Values
/-! # Records -/
noncomputable section
namespace Refine.OutsideTables.Proof.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Record Share Keygen Host)
open seed_engine.keys (Keys Terms)
open Refine.Frazil (GroupOn Read ShareOn Listed Seeded Serves Sized groupBytes deg heldBits)
open Refine.Frazil.Proof (group_decode_spec group_encode_on group_inj group_bytes_spec groupBytes_length)
open Refine.Frazil.Proof.Keys (full_slice)
open Refine.SeedEngine.Large (P)
open Refine.OutsideTables.Proof.Pairs (array_inj)
set_option linter.unusedSimpArgs false

theorem read_of {g : frazil.key.Group} (h : GroupOn Listed g) : GroupOn Read g := h.mono ⟨h.row.toTabled, h.row.unsigned, Frazil.Proof.namedSet_zero h.row.bare.naming⟩
theorem records_ext {p t b r r'} (h : Records p t b r) (h' : Records p t b r') : r = r' := by
  have g := group_inj (read_of h.1.group.1) (read_of h'.1.group.1) (h.2.2.2.trans h'.2.2.2.symm)
  have e1 := h.2.1.trans h'.2.1.symm
  have e2 := array_inj (h.2.2.1.trans h'.2.2.1.symm)
  have e3 : r.kid = r'.kid := array_inj (by rw [h.1.kid, h'.1.kid, g, e2])
  have e4 : r.«name» = r'.«name» := array_inj (by rw [h.1.title, h'.1.title, g, e1, e2])
  cases r; cases r'
  simp only [Record.mk.injEq] at *
  exact ⟨e1, g, e2, e3, e4⟩
theorem claimed_of {p t b r} (h : Records p t b r) : claimed p t b = .ok r := by
  have ex : ∃ r, Records p t b r := ⟨r, h⟩
  rw [claimed, dif_pos ex, records_ext ex.choose_spec h]
theorem claimed_ok {p t b r} (e : claimed p t b = .ok r) : Records p t b r := by
  unfold claimed at e
  split_ifs at e with c
  cases e; exact c.choose_spec
theorem claimed_err {p t b e} (h : claimed p t b = .error e) : (¬ ∃ r, Records p t b r) ∧ (e = .Order ∨ e = .Malformed) := by
  unfold claimed at h
  split_ifs at h with c <;> cases h
  exacts [⟨c, .inl rfl⟩, ⟨c, .inr rfl⟩]
theorem claim_spec (W : Words64) (p) (t : Digest) (b : Slice U8) :
    Record.claim p t b ⦃ r => Matches (· = ·) r (claimed p (bytes t.val) (bytes b.val)) ⦄ := by
  unfold Record.claim
  step with encode_spec W as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with digest_spec "frazil-outside/record" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨n, hn⟩
  have hn : bytes n.val = digest "frazil-outside/record" (profileBytes p ++ bytes t.val ++ bytes b.val) := by
    rw [hn, ← ha]; simp [joined, parts, Array.make]
  step with group_decode_spec W b as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    rw [claimed, dif_neg fun ⟨r, h⟩ => hr.1 ⟨_, read_of h.1.group.1, h.2.2.2⟩, hr.2, bytes_length]
    simp only [hr.1, false_or]
    split_ifs <;> rfl
  | Ok g =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with digest_spec "frazil-outside/kid" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨k, hk⟩
    have no : (¬ (Row p ∧ g.profile = p.inner)) → (ok (.Err .Order) : Result (core.result.Result Record Abort)) ⦃ r =>
        Matches (· = ·) r (claimed p (bytes t.val) (bytes b.val)) ⦄ := fun c => by
      rw [spec_ok, claimed, dif_neg, if_pos (.inl ⟨g, hr⟩)]; rfl
      rintro ⟨r, h⟩
      rw [← group_inj (read_of h.1.group.1) hr.1 (h.2.2.2.trans hr.2.symm), ← h.2.1] at c
      exact c ⟨h.1.row, h.1.group.2⟩
    step with valid_spec W as ⟨v, hv⟩
    split
    swap; · exact no fun c => ‹¬ _› (hv.2 c.1)
    have row := hv.1 ‹_›
    rw [Frazil.Proof.profile_eq, bind_tc_ok]
    split <;> rename_i c
    swap; · exact no fun d => c (decide_eq_true d.2)
    have c := of_decide_eq_true c
    rw [spec_ok, claimed_of (r := ⟨p, g, t, k, n⟩) ⟨⟨row, ⟨hr.1.mono (c ▸ row.base.1), c⟩, by rw [hk]; simp [joined, parts, Array.make], by rw [hn, hr.2]⟩, rfl, rfl, hr.2⟩]
    rfl
theorem fits_spec (r : Record) (x : Pairs) : Record.fits r x = ok (decide (r.profile = x.profile ∧ r.group.holders = x.helpers)) := by
  unfold Record.fits
  rw [Rows.profile_eq, bind_tc_ok, array_eq]
  by_cases c : r.profile = x.profile <;> simp [c]
theorem layer_length (x : Pairs) (kid) : (layerOf x kid).length = x.keys.val.length := by simp [layerOf, keyList]
theorem key_get {v : alloc.vec.Vec (Array U8 32#usize)} {l : List Bytes} (e : keyList v = l) {i : ℕ} (h : i < v.val.length) : bytes v.val[i].val = l[i]! := by
  rw [← e, getElem!_pos _ _ (by simpa [keyList] using h)]; simp [keyList]
theorem key_label : Label "frazil-outside/key" := ⟨by decide +kernel, by decide +kernel⟩
theorem admit_spec (W : Words64) (x) (b : Slice U8) (hx : FitPairs x) : Record.admit x b ⦃ r => Matches (· = ·) r (admitted x (bytes b.val)) ⦄ := by
  have := umax W; have := sizes hx.row
  unfold Record.admit admitted
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  split
  · rw [spec_ok, if_pos (by rw [bytes_length]; scalar_tac)]; rfl
  have len : b.val.length = 4677 := by scalar_tac
  rw [if_neg (by simp [len])]
  step with Pairs.own_tie_spec as ⟨t, ht⟩
  step as ⟨n', hn'⟩
  step as ⟨s, hs, _⟩
  step with claim_spec W as ⟨y, hy⟩
  rw [ht, show bytes s.val = (bytes b.val).take 4645 by rw [hs, hn', ← bytes_take]; simp [List.slice]] at hy
  generalize e : claimed _ _ _ = z at hy
  rcases y with r | a <;> rcases z with a' | r' <;> cases hy
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches, Except.bind]
  have R := claimed_ok e
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fits_spec, R.2.1, true_and, Except.bind, decide_eq_true_eq]
  by_cases c : r.group.holders = x.helpers
  swap; · rw [if_neg c, if_pos (.inl c)]; exact (spec_ok _).2 rfl
  rw [if_pos c]
  by_cases d : x.me < x.profile.m
  · rw [if_pos d, if_pos (.inr d)]; exact (spec_ok _).2 rfl
  rw [if_neg d, if_neg (not_or.2 ⟨fun a => a c, show ¬ x.me.val < x.profile.m.val from d⟩)]
  step with Pairs.layer_spec as ⟨layer, hl⟩
  have ll : layer.val.val.length = parties x.profile := by
    rw [← hx.keys, ← layer_length x (bytes r.kid.val), ← hl]; simp [keyList]
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun (w : zeroize.Zeroizing (Array U8 32#usize)) => bytes w.val.val =
    xorAll ((everyone x.profile).map fun a => keyMac (layerOf x (bytes r.kid.val))[a]! r a x.me.val)) ?_ fun w hw => ?_
  · unfold Record.admit_loop
    refine index_loop _ (fun k (w : zeroize.Zeroizing (Array U8 32#usize)) => bytes w.val.val =
      xorAll ((List.range k).map fun a => keyMac (layerOf x (bytes r.kid.val))[a]! r a x.me.val)) _ _ _ _ (by simp) Pairs.zero32 ?_ ?_
    · intro a it it' w ha e hw
      have ha : a.val < x.profile.m.val := ha
      simp only [Record.admit_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, Setup.full_index_mut]
      step as ⟨k, hk⟩
      step with mac_spec W k _ _ _ _ _ key_label as ⟨u, hu⟩
      step with xor_spec as ⟨v, hv⟩
      have lv : v.val.length = 32 := by rw [← bytes_length, hv, xorBytes_length]; simp
      refine ⟨_, rfl, ?_⟩
      rw [Setup.filled _ _ lv, hv, List.range_succ, List.map_append, List.map_singleton, xorAll_concat, to_slice_val, to_slice_val, hw, hu, hk, key_get hl]
      rfl
    · intro it it' w e hw
      simp only [Record.admit_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hw⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step as ⟨n'', hn''⟩
  step as ⟨u, hu, _⟩
  step as ⟨c, hc⟩
  rw [← hw, ← bytes_drop, ← hn'', ← hu]
  rw [to_slice_val] at hc
  split
  · rw [if_pos (by rw [hc.1 ‹_›])]; exact (spec_ok _).2 rfl
  · rw [if_neg fun e => ‹¬ _› (hc.2 (bytes_injective e).symm)]; exact (spec_ok _).2 rfl
theorem tell_spec (W : Words64) (r : Record) (h : FitRecord r) (m : Messages) : Record.tell r m ⦃ y => Matches (fun a b => owned a.val = b) y
    ((macSums (owned m.val) r.profile.m.val r.profile.n.val).map (·.map (groupBytes r.group ++ ·))) ⦄ := by
  have := umax W; have := sizes h.row
  unfold Record.tell
  step with sums_spec W as ⟨y, hy⟩
  generalize e : macSums _ _ _ = z at hy
  rcases y with v | a <;> rcases z with a' | v' <;> try cases hy
  swap; · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Matches, Except.map]
  have short : ∀ y ∈ owned v.val, y.length ≤ 32 := by
    unfold macSums at e
    split_ifs at e with c d
    rw [← Except.ok.inj e]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    refine (xorAll_length fun u hu => ?_).le
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    have : w.length = 32 * r.profile.n.val := by by_contra c; exact d ⟨w, hw, c⟩
    have := List.mem_range.1 hi
    simp; omega
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with group_encode_on W _ (h.group.1.mono h.group.1.row.toTabled) as ⟨g, hg, lg⟩
  refine spec_bind (strings_spec ..) fun out ho => ?_
  have lo : out.val.length = v.val.length := by simp [ho]
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (owned v.val).map (groupBytes r.group ++ ·)) ?_ fun o ho => (spec_ok _).2 ho
  unfold Record.tell_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (List.range v.val.length).map fun i =>
    if i < k then groupBytes r.group ++ (owned v.val)[i]! else groupBytes r.group) _ _ _ _ (by simp) (by simp [ho, owned, hg]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa [lo] using hi
    have lx : x.val.length = v.val.length := by simpa [owned] using congrArg List.length hx
    simp only [Record.tell_loop.body, e, bind_tc_ok]
    step as ⟨u, back, hu, hb⟩
    have eu : bytes u.val = groupBytes r.group := by rw [hu, owned_at hx, if_neg (lt_irrefl _)]
    step as ⟨w, hw⟩
    have lw := short (bytes w.val) (by rw [hw]; exact List.mem_map_of_mem (List.getElem_mem _))
    have lu := congrArg List.length eu
    rw [groupBytes_length h.group.1, bytes_length] at lu
    rw [bytes_length] at lw
    step with extend_spec u w.deref (by rw [deref_val]; omega) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, owned_set hx]
    refine List.map_congr_left fun k _ => ?_
    by_cases c : k = i.val
    · rw [c, Function.update_self, if_pos (by omega), hy, bytes_append, eu, deref_val, hw, Setup.owned_at _ hi]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [Record.tell_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (List.ext_getElem (by simp [owned]) fun i a b => ?_)⟩
    have : i < v.val.length := by simpa using a
    simp [lo, this, owned]

theorem recorded_holds : Recorded := fun W => ⟨claim_spec W, fun _ _ _ _ _ => records_ext, admit_spec W, fun r => ⟨rfl, rfl, rfl, tell_spec W r⟩⟩

end Refine.OutsideTables.Proof.Keys
