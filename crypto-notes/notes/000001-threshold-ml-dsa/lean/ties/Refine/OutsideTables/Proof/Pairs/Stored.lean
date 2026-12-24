import Refine.OutsideTables.Statement.Pairs
import Refine.OutsideTables.Proof.Calls.Profile
import Refine.Frazil.Proof.Keys
import Refine.SeedEngine.Proof.Setup
/-! # Stored pair keys and layer keys -/
noncomputable section
namespace Refine.OutsideTables.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.pairs (Pairing)
open Refine.SeedEngine.Proof.Setup
open Refine.Frazil.Proof.Keys (flattened flattened_mut)
set_option linter.unusedSimpArgs false

theorem ends_spec (a b : Usize) : pairs.ends a b ⦃ r => bytes r.val = ends a.val b.val ⦄ := by
  unfold pairs.ends ends
  split <;> rename_i c <;> simp only [lift, bind_tc_ok, spec_ok]
  · rw [min_eq_left (by scalar_tac), max_eq_right (by scalar_tac), ← byte_cast, ← byte_cast]; rfl
  · rw [min_eq_right (by scalar_tac), max_eq_left (by scalar_tac), ← byte_cast, ← byte_cast]; rfl
theorem lists_spec (W : Words64) (p) (hd : Digest) (kems : Slice U8) :
    pairs.lists p hd kems ⦃ r => bytes r.val = listsOf p (bytes hd.val) (bytes kems.val) ⦄ := by
  unfold pairs.lists
  step with encode_spec W as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, listsOf, ← ha]; simp [joined, parts, Array.make]
theorem tie_spec (a b : Digest) : pairs.tie a b ⦃ r => bytes r.val = tieOf (bytes a.val) (bytes b.val) ⦄ := by
  simp only [pairs.tie, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, tieOf]; simp [joined, parts, Array.make]
theorem own_tie_spec (x : Pairs) : pairs.Pairs.tie x ⦃ r => bytes r.val = tie x ⦄ := tie_spec _ _
theorem five : profile.PROFILE_BYTES.val = 5 := by simp [profile.PROFILE_BYTES]
theorem head_spec : pairs.HEAD ⦃ r => r.val = 198 ⦄ := by
  have := five; have := usize_big
  unfold pairs.HEAD; step*
theorem _root_.Refine.OutsideTables.FitPairs.small {x : Pairs} (h : FitPairs x) : parties x.profile ≤ 89 ∧ 5 ≤ parties x.profile := by
  have := sizes h.row; omega
theorem keys_flat (v : alloc.vec.Vec (Array U8 32#usize)) : bytes (v.val.flatMap (·.val)) = (keyList v).flatten := by
  simp [keyList, bytes, List.flatMap_def, List.map_flatten, Function.comp_def]
/-- The stored form before its digest. -/
def body (x : Pairs) : Bytes :=
  profileBytes x.profile ++ le 1 x.me.val ++ bytes x.helpers.val ++ bytes x.lists.val ++ bytes x.«name».val ++ (keyList x.keys).flatten
theorem keys_length (v : alloc.vec.Vec (Array U8 32#usize)) : (keyList v).flatten.length = 32 * v.val.length := by
  rw [← keys_flat, bytes_length, Frazil.Proof.Keys.flat_length fun x _ => x.property]; rfl
theorem body_length (x : Pairs) : (body x).length = 198 + 32 * x.keys.val.length := by
  simp only [body, List.length_append, Rows.profileBytes_length, keys_length, le_length, bytes_length, Array.property]; simp
theorem pairs_encode_spec (W : Words64) (x : Pairs) (h : FitPairs x) : pairs.Pairs.encode x ⦃ r => bytes r.val.val = storedPairs x ⦄ := by
  have := umax W; have := h.small; have := h.keys
  unfold pairs.Pairs.encode
  step as ⟨a, ha⟩
  step with head_spec as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with encode_spec W as ⟨e, he⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 d) e.to_slice (by simp; omega) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, to_slice_val] at h1
  step with alloc.vec.Vec.push_spec x1 _ (by simp [h1]; omega) as ⟨x2, h2⟩
  step with extend_spec x2 x.helpers.to_slice (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  step with extend_spec x3 x.lists.to_slice (by simp [h3, h2, h1]; omega) as ⟨x4, h4⟩
  step with extend_spec x4 x.«name».to_slice (by simp [h4, h3, h2, h1]; omega) as ⟨x5, h5⟩
  step with flattened x.keys.deref (by simp; omega) as ⟨f, hf⟩
  have lf : f.val.length = 32 * x.keys.val.length := by rw [hf, deref_val, ← bytes_length, keys_flat, keys_length]
  step with extend_spec x5 f (by simp [h5, h4, h3, h2, h1, lf]; omega) as ⟨x6, h6⟩
  have e6 : bytes x6.val = body x := by
    rw [h6, h5, h4, h3, h2, h1, hf, body, ← he, ← byte_cast, ← keys_flat]; simp
  have l6 : x6.val.length = 198 + 32 * x.keys.val.length := by rw [← bytes_length, e6, body_length]
  step with digest_spec "frazil-outside/pairs-stored" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨g, hg⟩
  step with extend_spec x6 g.to_slice (by simp [l6]; omega) as ⟨x7, h7⟩
  rw [h7, bytes_append, to_slice_val, hg, storedPairs, ended, ← body, ← e6]
  simp [joined, parts, Array.make]
theorem layer_spec (x : Pairs) (kid : Digest) : pairs.Pairs.layer x kid ⦃ r => keyList r.val = layerOf x (bytes kid.val) ⦄ := by
  unfold pairs.Pairs.layer pairs.Pairs.layer_loop
  step with Store.zero_keys as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  have lv : v.val.length = x.keys.val.length := by simpa using lv
  let f (l : ℕ) := short (keyList x.keys)[l]! "frazil-outside/layer" (bytes kid.val ++ bytes x.«name».val ++ ends x.me.val l)
  have e : layerOf x (bytes kid.val) = (List.range x.keys.val.length).map f :=
    List.ext_getElem (by simp [layerOf, keyList]) fun i a b => by
      have : i < x.keys.val.length := by simpa using b
      simp [layerOf, f, keyList, this]
  refine index_loop _ (fun i (y : zeroize.Zeroizing (alloc.vec.Vec (Array U8 32#usize))) => keyList y.val =
    (List.range x.keys.val.length).map fun l => if l < i then f l else zeros 32) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [keyList, hv, bytes, zeros]; exact .inr rfl
  · intro l it it' y hl e hy
    have hl : l.val < x.keys.val.length := by simpa [lv] using hl
    have ly : y.val.val.length = x.keys.val.length := by simpa [keyList] using congrArg List.length hy
    simp only [pairs.Pairs.layer_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    step with ends_spec as ⟨t, ht⟩
    step with short_spec k "frazil-outside/layer" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨z, hz⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, keyList_set hy]
    refine List.map_congr_left fun j _ => ?_
    by_cases c : j = l.val
    · subst c
      rw [Function.update_self, if_pos (by omega), hz]
      simp [f, joined, parts, Array.make, ht, hk, keyList, hl]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' y e' hy
    simp only [pairs.Pairs.layer_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hy, e]; exact List.map_congr_left fun i hi => if_pos (by simpa [lv] using hi)⟩
theorem body_parts {x : Pairs} (h : FitPairs x) {b : Bytes} (e : storedPairs x = b) : b.length = 262 + 32 * parties x.profile ∧
    b.take 5 = profileBytes x.profile ∧ (b.getD 5 0).val = x.me.val ∧ b.take (198 + 32 * parties x.profile) = body x := by
  have l := body_length x
  have := h.small; have := h.me
  rw [h.keys] at l
  have s : storedPairs x = ended "frazil-outside/pairs-stored" (body x) := rfl
  subst e
  refine ⟨by rw [s, ended_length, l]; omega, ?_, ?_, by rw [s, ← l, ended_take]⟩
  · simp only [storedPairs, ended, List.append_assoc]; exact List.take_left' (Rows.profileBytes_length _)
  · simp only [storedPairs, ended, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by rw [Rows.profileBytes_length]), Rows.profileBytes_length]
    simp [le, Nat.mod_eq_of_lt (show x.me.val < 256 by omega)]
theorem array_inj {N : Usize} {a b : Array U8 N} (e : bytes a.val = bytes b.val) : a = b := Std.Array.ext _ _ (bytes_injective e)
theorem pairs_inj {x x' : Pairs} (h : FitPairs x) (h' : FitPairs x') (e : storedPairs x = storedPairs x') : x = x' := by
  have a := body_parts h e; have a' := body_parts h' rfl
  have p := Rows.profileBytes_inj h.row h'.row (a.2.1.symm.trans a'.2.1)
  have m := UScalar.eq_of_val_eq (a.2.2.1.symm.trans a'.2.2.1)
  obtain ⟨-, -, e3, e4, e5, e6⟩ := Frazil.Proof.Keys.six (ended_inj e) (by simp [Rows.profileBytes_length]) (by simp) (by simp) (by simp) (by simp)
  have k : x.keys = x'.keys := by
    rw [← keys_flat, ← keys_flat, bytes_inj] at e6
    exact (alloc.vec.Vec.eq_iff _ _).2 (Frazil.Proof.Keys.flat_inj (good := fun _ => True) (fun x _ => x.property)
      (fun x y _ _ e => Std.Array.ext _ _ e) (by simp) (by simp) (by rw [h.keys, h'.keys, p]) e6)
  have := array_inj e3; have := array_inj e4; have := array_inj e5
  cases x; cases x'
  simp only [pairs.Pairs.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem cut (l : List U8) (n : ℕ) (h : 198 ≤ l.length) : l.take (198 + n) = l.take 5 ++ [l[5]] ++ l.slice 6 70 ++ l.slice 70 134 ++ l.slice 134 198 ++
    l.slice 198 (198 + n) := by
  have : [l[5]] = (l.drop 5).take 1 := by rw [List.drop_eq_getElem_cons (by omega)]; rfl
  simp only [List.slice, this, Nat.add_sub_cancel_left]
  rw [show 198 + n = 5 + 1 + 64 + 64 + 64 + n by omega, List.take_add, List.take_add, List.take_add, List.take_add, List.take_add]
theorem pairs_decode_spec (W : Words64) (b : Slice U8) : pairs.Pairs.decode b ⦃ r => match r with
    | .Ok x => FitPairs x ∧ storedPairs x = bytes b.val
    | .Err e => (¬ ∃ x, FitPairs x ∧ storedPairs x = bytes b.val) ∧
        e = if 198 ≤ b.val.length ∧ ¬ ∃ p, Row p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ := by
  have := umax W; have := five
  unfold pairs.Pairs.decode pairs.Pairs.read
  step with head_spec as ⟨a, ha⟩
  split
  · refine (spec_ok _).2 ⟨fun ⟨x, h, e⟩ => ?_, (if_neg fun c => by scalar_tac).symm⟩
    have := (body_parts h e).1
    simp only [bytes_length] at this; scalar_tac
  have long : 198 ≤ b.val.length := by scalar_tac
  step as ⟨s, hs, _⟩
  have es : bytes s.val = (bytes b.val).take 5 := by rw [hs, five, ← bytes_take]; simp [List.slice]
  step with Rows.decode_spec as ⟨o, ho⟩
  rw [es] at ho
  rcases o with _ | p
  · have no : ¬ ∃ p, Row p ∧ profileBytes p = (bytes b.val).take 5 := fun ⟨p, c⟩ => nomatch (ho p).2 c
    exact (spec_ok _).2 ⟨fun ⟨x, h, e⟩ => no ⟨_, h.row, (body_parts h e).2.1.symm⟩, (if_pos ⟨long, no⟩).symm⟩
  obtain ⟨row, ep⟩ := (ho p).1 rfl
  have bad : (∀ x, FitPairs x → x.profile = p → storedPairs x = bytes b.val → False) →
      (ok (.Err .Malformed) : Result (core.result.Result Pairs Abort)) ⦃ r => match r with
      | .Ok x => FitPairs x ∧ storedPairs x = bytes b.val
      | .Err e => (¬ ∃ x, FitPairs x ∧ storedPairs x = bytes b.val) ∧
        e = if 198 ≤ b.val.length ∧ ¬ ∃ p, Row p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ := fun c =>
    (spec_ok _).2 ⟨fun ⟨x, h, e⟩ => c x h (Rows.profileBytes_inj h.row row ((body_parts h e).2.1.symm.trans ep.symm)) e,
      (if_neg fun c => c.2 ⟨p, row, ep⟩).symm⟩
  have := sizes row
  dsimp only
  step as ⟨m, hm⟩
  simp only [lift, bind_tc_ok]
  have cm : (UScalar.cast .Usize m).val = m.val := by scalar_tac
  have em : ((bytes b.val).getD 5 0).val = m.val := by rw [bytes_getD (by omega), hm]; simp [five]
  step with parties_spec W row as ⟨n, hn⟩
  step as ⟨k, hk⟩
  step as ⟨e, he⟩
  step as ⟨t, ht⟩
  split
  · refine bad fun x h px e => ?_
    have := (body_parts h e).1
    simp only [bytes_length, px] at this; scalar_tac
  have len : b.val.length = 262 + 32 * parties p := by scalar_tac
  split
  · refine bad fun x h px e => ?_
    have := (body_parts h e).2.2.1; have := h.me
    rw [px] at this; scalar_tac
  step as ⟨u, hu, _⟩
  have eu : u.val = b.val.take (198 + 32 * parties p) := by rw [hu, he, ha, hk, hn]; simp [List.slice]
  step with digest_spec "frazil-outside/pairs-stored" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨g, hg⟩
  have hg : bytes g.val = digest "frazil-outside/pairs-stored" (bytes u.val) := by rw [hg]; simp [joined, parts, Array.make]
  step as ⟨w, hw, _⟩
  have whole : bytes b.val = bytes u.val ++ bytes w.val := by rw [← bytes_append, eu, hw, he, ha, hk, hn, List.take_append_drop]
  step as ⟨same, hsame⟩
  rw [to_slice_val] at hsame
  split
  swap
  · refine bad fun x h px e => ‹¬ _› (hsame.2 (bytes_injective ?_))
    have c := (body_parts h e).2.2.2
    rw [px, ← bytes_take, ← eu] at c
    rw [whole, c] at e
    rw [hg, c]; exact List.append_cancel_left e
  step with Store.zero_keys as ⟨v, hv, lv⟩
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨s6, hs6, l6⟩
  step as ⟨c6, e6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨s9, hs9, l9⟩
  step as ⟨c9, e9⟩
  step as ⟨i9, h9⟩
  step as ⟨s12, hs12, l12⟩
  step as ⟨c12, e12⟩
  have lv : v.slice.val.length = parties p := lv.trans hn
  step with flattened_mut v.slice (by rw [lv]; simp; omega) as ⟨f, back, lf, hback⟩
  step as ⟨s16, hs16, l16⟩
  have l16' : s16.val.length = 32 * parties p := by simp only [Slice.length] at l16; omega
  step as ⟨c16, e16⟩
  subst e6 e9 e12 e16
  obtain ⟨q1, q2⟩ := hback c16 (by rw [lv, l16'])
  refine ⟨⟨row, by scalar_tac, q1.trans lv⟩, ?_⟩
  rw [whole, ← hsame.1 ‹_›, hg]
  refine congrArg (ended "frazil-outside/pairs-stored") (?_ : _ = bytes u.val)
  dsimp only
  rw [eu, cut _ _ long, ← keys_flat, vec_mk_val, q2, filled _ _ (by scalar_tac), filled _ _ (by scalar_tac), filled _ _ (by scalar_tac), ep, cm, le_one,
    hs6, hs9, hs12, hs16, h5, h6, h7, h8, h9, he, ha, hk, hn, hm, ← bytes_take]
  simp only [bytes_append, five]
  rfl

theorem stored_holds : Stored := fun W => ⟨lists_spec W, tie_spec, fun x => ⟨own_tie_spec x, rfl, rfl, rfl, fun h =>
  ⟨pairs_encode_spec W x h, layer_spec x⟩⟩, fun _ _ => pairs_inj, pairs_decode_spec W⟩

end Refine.OutsideTables.Proof.Pairs
