import Refine.RimeEarned.Witness.Prime.Rest
import Refine.RimeEarned.Witness.Prime.Group
import Refine.RimeEarned.Proof.Guards
import Refine.RimeEarned.Proof.Paired
/-! # A store made by hand for each party

Its class has groups of one party and weights of zero, and its table suits all draws that it makes. No load gives such a store. -/
noncomputable section
namespace Refine.RimeEarned.Prime
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly)
open Basics Groups Signed
set_option linter.unusedSectionVars false
open Witness
set_option maxRecDepth 100000

abbrev z32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
abbrev z64 : Array U8 64#usize := Array.repeat 64#usize 0#u8
/-- Unlike pair keys, seeds of zeros and a share with the value v at each place. -/
def keys' : List (Array U8 32#usize) := (List.range 19).map fun j => Array.repeat 32#usize ⟨BitVec.ofNat _ j⟩
def made (v : U32) : groups.store.Body :=
  ⟨vecOf keys', ⟨z32, alloc.vec.Vec.new _⟩, vecOf (List.replicate 7 (Array.repeat 256#usize v)), z64⟩
theorem made_pairs (v : U32) : (made v).pairs.val = keys' := vecOf_val (by simp [keys'])
theorem made_share (v : U32) : (made v).share.val = List.replicate 7 (Array.repeat 256#usize v) := vecOf_val (by simp)
theorem made_fit {v : U32} (h0 : v.val ≠ 0) (h1 : v.val < prime) : BodyFit (made v) := by
  rw [BodyFit, made_pairs, made_share]
  refine ⟨fun x hx => ?_, List.Nodup.of_map (fun a => (a.val[0]!).val) (by decide +kernel)⟩
  rw [List.eq_of_mem_replicate hx, Array.repeat_val]
  exact ⟨fun c hc => by rw [List.eq_of_mem_replicate hc]; exact h1, v, List.mem_replicate.2 ⟨by decide, rfl⟩, h0⟩
/-- The weight of party l in the set S. -/
def lam (S l : ℕ) : ZMod prime := (((members S).erase l).map fun j : ℕ =>
  ((j : ZMod prime) + 1 - (0 : ℕ)) * ((j : ZMod prime) - l)⁻¹).prod
variable [rime_earned.Ext] {φ : Fns}
theorem value_of {l : ℕ} (hl : l < 19) : ∃ v : U32, v.val ≠ 0 ∧ v.val < prime ∧ lam 8191 l * ((v.val : ℤ) : ZMod prime) = 25 := by
  have := Fact.mk prime_prime
  have e : prime = 1048573 := rfl
  have small {n : ℕ} (h0 : 0 < n) (h1 : n < 64) : (n : ZMod prime) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt h0 (by omega)
  have ne : lam 8191 l ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨j, hj, q⟩ := List.mem_map.1 h
    obtain ⟨j1, j2⟩ := (List.Nodup.mem_erase_iff ((Groups.members_sorted _).imp ne_of_lt)).1 hj
    have j3 := (Groups.mem_members.1 j2).1
    rcases mul_eq_zero.1 q with q | q
    · exact small (n := j + 1) (by omega) (by omega) (by simpa using q)
    · have := (ZMod.natCast_eq_natCast_iff' j l prime).1 (sub_eq_zero.1 (inv_eq_zero.1 q))
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact j1 this
  have lt := ZMod.val_lt ((lam 8191 l)⁻¹ * 25)
  have ev : (⟨BitVec.ofNat 32 ((lam 8191 l)⁻¹ * 25).val⟩ : U32).val = ((lam 8191 l)⁻¹ * 25).val := Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  refine ⟨_, ?_, ev ▸ lt, ?_⟩ <;> rw [ev]
  · exact (ZMod.val_eq_zero _).not.2 (mul_ne_zero (inv_ne_zero ne) (small (n := 25) (by omega) (by omega)))
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ ne]
theorem made_pair (C : Computes φ) (st : groups.store.Store) (hi : st.i.val < 19) {v} (hb : st.body = made v) (l : U16) (hl : l.val < 19) :
    groups.store.Store.pair st l ⦃ k => bytes k.val =
      φ.H "pair" [bytes st.gid.val, le 2 (min st.i.val l.val), le 2 (max st.i.val l.val), bytes (keys'[l.val]!).val] 32 ⦄ := by
  have := @usize_big
  have ei : (UScalar.cast .U16 st.i).val = st.i.val := by scalar_tac
  unfold groups.store.Store.pair
  simp only [lift, bind_tc_ok, hb]
  refine spec_bind (vec_index _ _ (by rw [made_pairs]; simpa [keys'] using hl)) fun key hk => ?_
  rw [made_pairs, show (core.convert.num.FromUsizeU16.from l).val = l.val by simp] at hk
  refine spec_bind (Pₘ := fun z : U16 × U16 => z.1.val = min st.i.val l.val ∧ z.2.val = max st.i.val l.val) ?_ fun ⟨lo, hi⟩ ⟨e1, e2⟩ => ?_
  · split_ifs with c
    · have c : (UScalar.cast .U16 st.i).val < l.val := c
      exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have c : ¬ (UScalar.cast .U16 st.i).val < l.val := c
      exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega⟩
  refine spec_bind (h_spec _ "pair" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by simp [l3, l2, l1, l0]; omega)) fun f4 ⟨h4, _⟩ => ?_
  exact spec_mono (secret_spec C h4 _) fun a e => by rw [e, ← hk, ← e1, ← e2]; simp [Head.hash]
theorem three : Three thirteen := ⟨thirteen_mem, rfl⟩
theorem made_form {x : group.Group} (hx : IsRow x.row thirteen) (st : groups.store.Store) {v} (hb : st.body = made v)
    (hc : Lone st.source.class) {u} (hu : Bit st.i u) (hd : Draws st.source st.i u (made v).seeds) {j}
    (hs : groups.store.Store.serves st x j = ok true) (set : U64) (hq : thirteen.Quorum set.val) (hm : st.i.val ∈ thirteen.members set.val) :
    groups.store.Store.form st x j set
      ⦃ (RimeEarned.Forms thirteen · (some ⟨0, fun _ => (lam set.val st.i.val * ((v.val : ℤ) : ZMod prime)).valMinAbs⟩)) ⦄ := by
  have hi := hu.lt
  have lt : set.val < 2 ^ 32 := hq.1.trans_le (Nat.pow_le_pow_right (by norm_num) (show 19 ≤ 32 by omega))
  have es : (UScalar.cast .U32 set).val = set.val := cast_val _ _ lt
  rw [members_row three hq.1] at hm
  let k : Seeds := ⟨thirteen, [], [], st.i.val, [], fun _ => []⟩
  have sv : Serves k set.val := ⟨hq.1, (Groups.mem_members.1 hm).2, .inl (by rw [size, ← members_row three hq.1]; exact hq.2)⟩
  have idle : Idle st.i (524287 ^^^ (UScalar.cast .U32 set).val) := fun a ha h0 => by
    rw [es] at ha
    obtain ⟨-, p2, p3, p4, -⟩ := part_facts (k := k) three hi sv ha h0
    exact ⟨p2, p3, by have : m k.ρ = 7 := rfl; omega⟩
  have ef : groups.rests.FINE = ok 19#u32 := by
    obtain ⟨e, h, he⟩ := spec_imp_exists (show groups.rests.FINE ⦃ e => e.val = 19 ⦄ by
      unfold groups.rests.FINE groups.rests.WHOLE groups.class.BITS groups.class.GRID; step*)
    rw [h, show e = 19#u32 from UScalar.eq_of_val_eq he]
  unfold groups.store.Store.form
  simp only [hs, hb, ef, if_true, lift, bind_tc_ok]
  refine spec_bind (sums_nil hc hu hd (S := UScalar.cast .U32 set) (by simp) (es ▸ sv.2.1) idle) fun o ⟨y, eo, hy⟩ => ?_
  simp only [eo, alloc.vec.Vec.deref_mut]
  refine spec_bind (round_nil hc _ hy) fun r hr => ?_
  have hr' : Holds (thirteen.l + thirteen.k) r.val 0 := ⟨hr.length, fun p hp => by
    rw [hr.at (show p / 256 < 15 by have : p < 256 * 15 := hp; omega), Gauss.repeat_at _ _ _ (show p % 256 < 256 by omega)]; rfl⟩
  refine spec_bind (in_range_spec hx _ (by simpa using hr') fun p _ => by simp) fun f hf => ?_
  rw [hf.2 ⟨fun _ _ => by simp, fun _ _ => by simp⟩]
  simp only [ct.open, bind_tc_ok, if_true]
  refine spec_bind (Groups.members_spec _) fun l hl => ?_
  rw [es] at hl
  refine spec_bind (weight_spec _ st.i 0#usize (by
    rw [deref_val, hl]; exact ⟨(Groups.members_sorted _).imp ne_of_lt, fun u hu => (Groups.mem_members.1 hu).1⟩) (by omega) (by simp)) fun w ⟨_, hw⟩ => ?_
  rw [deref_val, hl] at hw
  replace hw : _ = lam set.val st.i.val := hw
  refine spec_bind (scaled_spec (n := 7) (y := fun _ => v.val) _ ⟨by rw [deref_val, made_share]; simp, fun p hp => by
    rw [deref_val, made_share, getElem!_pos (List.replicate 7 _) (p / 256) (by simp; omega), List.getElem_replicate,
      Gauss.repeat_at _ _ _ (show p % 256 < 256 by omega)]⟩ (by norm_num) w) fun z hz => (spec_ok _).2
    ⟨by simpa using hr', ?_, fun _ _ => by simp, fun _ _ => centre_le _⟩
  rw [hw] at hz
  exact hz
theorem signer_exists (C : Computes φ) {x} (h : IsGroup x grp) {l : ℕ} (hl : l < 13) :
    ∃ own pair s st j, s 8191 = 25 ∧ IsSigner ⟨x, j, .Groups st⟩ (party own pair s l) := by
  have := @usize_big
  obtain ⟨j, ej⟩ : ∃ j : U16, j.val = l := ⟨⟨BitVec.ofNat _ l⟩, Nat.mod_eq_of_lt (show l < 2 ^ 16 by omega)⟩
  obtain ⟨i, ei⟩ : ∃ i : Usize, i.val = l := ⟨core.convert.num.FromUsizeU16.from j, by simpa using ej⟩
  obtain ⟨a, a0, a1, ea⟩ := value_of (show l < 19 by omega)
  obtain ⟨u, hu⟩ := bit_of i (by omega)
  have G := guards_all.1 φ C
  have hx : IsRow x.row thirteen := h.row
  let c : groups.class.Class := ⟨{ x.row with n := 19#usize, h := 1#usize, t := 19#usize, counts := .new _, sizes := .new _ }, Array.repeat 9#usize 0#u64,
    Array.repeat 2#usize (Array.repeat 9#usize (Array.repeat 3#usize 0#i64))⟩
  have hc : Lone c := by
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (l1_spec hx)
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (RimeEarned.both_spec hx)
    exact ⟨rfl, rfl, rfl, ea.trans (congrArg ok (UScalar.eq_of_val_eq ha)), eb.trans (congrArg ok (UScalar.eq_of_val_eq hb)), rfl⟩
  obtain ⟨n, en, -⟩ := spec_imp_exists (show groups.store.size c ⦃ _ => True ⦄ by
    unfold groups.store.size groups.class.Class.seeds groups.store.TAG groups.store.NAME
    simp only [groups.class.Class.n, groups.class.Class.h, hc.n, hc.h, hc.l, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    refine spec_bind (choose_spec p q (by omega)) fun w hw => ?_
    rw [show q.val = 0 by omega, Nat.choose_zero_right] at hw
    step*)
  obtain ⟨v, hv⟩ := draws hc hu z64 z64 (made a).seeds
  obtain ⟨b, eb, hb, -⟩ := spec_imp_exists (G.bodyRead (made a) c i n en hc.l (by simp [made_share])
    (by rw [alloc.vec.Vec.length, made_pairs]; simp [made, keys']))
  obtain ⟨t, et, -⟩ := spec_imp_exists (G.tagRead z64 i b.deref (by omega) (by simpa using hb))
  have lp : (made a).pairs.val.length ≤ 2 ^ 10 := by rw [made_pairs]; simp [keys']
  obtain ⟨ow, eo, -⟩ := spec_imp_exists (own_any C x.gid i (made a) (by omega) lp)
  obtain ⟨r, er, -, lr⟩ := spec_imp_exists (RimeEarned.record_spec hx)
  obtain ⟨r', er', -, lr'⟩ := spec_imp_exists (G.rowRead c.row (by simp [c]) (by simp [c]) (by simp [c]))
  obtain ⟨k, ek, -⟩ := spec_imp_exists (G.groupsRead ⟨x.gid, i, z64, t, ⟨c, z64, z64, v⟩, made a, ow, z32⟩ x.row r' r
    (show i.val < 32 by omega) er' er lr' lr)
  let st : groups.store.Store := ⟨x.gid, i, z64, t, ⟨c, z64, z64, v⟩, made a, ow, k⟩
  replace ek : groups.store.Store.held st x.row = ok k := ek
  have hs : groups.store.Store.serves st x j = ok true := by
    obtain ⟨b1, e1, h1⟩ := spec_imp_exists (same_spec (Array.to_slice t) (Array.to_slice t))
    obtain ⟨b2, e2, h2⟩ := spec_imp_exists (same_spec (Array.to_slice k) (Array.to_slice k))
    obtain ⟨b3, e4, h4⟩ := spec_imp_exists (same_spec (Array.to_slice x.gid) (Array.to_slice x.gid))
    obtain ⟨f, e3, h3⟩ := spec_imp_exists (Guards.fit_any (made a))
    unfold groups.store.Store.serves groups.store.Store.sound
    rw [ek]
    simp only [lift, bind_tc_ok]
    rw [if_pos (show core.convert.num.FromUsizeU16.from j = st.i from UScalar.eq_of_val_eq (by simpa [st, ei] using ej))]
    simp only [st, eb, et, whole_index, bind_tc_ok, e1, e2, e3, e4, h1.2 rfl, h2.2 rfl, h4.2 rfl, h3.2 (made_fit a0 a1), if_true]
  refine ⟨bytes ow.val, fun n => φ.H "pair" [bytes x.gid.val, le 2 (min i.val n), le 2 (max i.val n), bytes (keys'[n]!).val] 32,
    fun S => (lam S l * ((a.val : ℤ) : ZMod prime)).valMinAbs, st, j, by
      show (_ : ZMod prime).valMinAbs = _
      rw [ea]; decide +kernel,
    h, ⟨ej, Nat.zero_le l, show l < 0 + 19 by omega⟩, (spec_ok _).2 rfl,
    fun _ n _ h2 _ => made_pair C st (show i.val < 19 by omega) rfl n (show n.val < 0 + 19 from h2), fun set hq hm => ?_, ?_⟩
  · have := made_form hx st rfl hc hu hv hs set hq (by rwa [show st.i.val = l from ei])
    rwa [show st.i.val = l from ei] at this
  · obtain ⟨r, e, q⟩ := spec_imp_exists (groups_paired st x j ow k eo ek)
    rw [e, q.2 ⟨ej.trans ei.symm, rfl, rfl, rfl⟩]
end Refine.RimeEarned.Prime
