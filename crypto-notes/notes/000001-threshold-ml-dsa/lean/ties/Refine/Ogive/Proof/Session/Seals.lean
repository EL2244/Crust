import Refine.Ogive.Proof.Session.Base
import Refine.Ogive.Proof.Stage.Public
import Refine.Rime.Proof.Base
/-! # The seals of three signers -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Desk (vec_index slice_index vec_index_mut vec_part vec_to vec_from owned_get owned_length nats_get get_set)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

/-- The seals after the first k replies. -/
def sealed (r : ℕ → Bytes) : ℕ → ℕ → Bytes
  | 0 => fun _ => zeros 32
  | k + 1 =>
    let a := (partners .three k)[0]!
    let b := (partners .three k)[1]!
    let B := Function.update (sealed r k) a (xor (sealed r k a) (part (r k) 1600 32))
    Function.update B b (xor (B b) ((r k).drop 1632))
omit X in
theorem sealed_eq (r : List Bytes) (h : ∀ p < 3, (r[p]!).length = 1664) : ∀ l < 3, sealed (r[·]!) 3 l = Session.sealOf r l := by
  have e (p : ℕ) (hp : p < 3) : (r[p]!).drop 1632 = part r[p]! 1632 32 := by
    rw [part, List.take_of_length_le (by rw [List.length_drop, h p hp])]
  have z (p a : ℕ) (hp : p < 3) (ha : a + 32 ≤ 1664) : xor (zeros 32) (part r[p]! a 32) = part r[p]! a 32 :=
    zeros_xor _ (by rw [part_length _ (by rw [h p hp]; exact ha)])
  have p0 : partners .three 0 = [1, 2] := by decide
  have p1 : partners .three 1 = [0, 2] := by decide
  have p2 : partners .three 2 = [0, 1] := by decide
  intro l hl
  simp only [sealed, p0, p1, p2, e 0 (by omega), e 1 (by omega), e 2 (by omega)]
  generalize hr : (fun p : ℕ => r[p]!) = R at *
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  all_goals simp only [Session.sealOf, p0, p1, p2, List.getElem!_cons_zero, List.getElem!_cons_succ, Function.update_self, ne_eq,
    zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne, z 0 1600 (by omega) (by omega), z 0 1632 (by omega) (by omega), z 1 1600 (by omega) (by omega)]
  all_goals rfl
/-- The code's seals hold B. -/
def Seals (v : List (Array U8 32#usize)) (B : ℕ → Bytes) : Prop := v.length = 3 ∧ ∀ l < 3, bytes (v[l]!).val = B l
omit X in
theorem Seals.set {v B} (h : Seals v B) {l : ℕ} (hl : l < 3) (a : Array U8 32#usize) : Seals (v.set l a) (Function.update B l (bytes a.val)) :=
  ⟨by simp [h.1], fun m hm => by
    rw [get_set _ _ _ _ (by rw [h.1]; exact hl)]
    split
    · subst m; simp
    · rename_i c; rw [Function.update_of_ne c, h.2 m hm]⟩
theorem seals_spec (replies : Slice (alloc.vec.Vec U8)) (hr : Shaped replies 3 1664) (v : alloc.vec.Vec (Array U8 32#usize))
    (hv : Seals v.val fun _ => zeros 32) :
    session.Session.unsealed_loop0 ⟨0#usize, 3#usize⟩ replies v ⦃ u => Seals u.val (Session.sealOf (owned replies.val)) ⦄ := by
  unfold session.Session.unsealed_loop0
  refine index_loop _ (fun k (u : alloc.vec.Vec (Array U8 32#usize)) => Seals u.val (sealed ((owned replies.val)[·]!) k)) _ _ _ _
    (by simp) hv ?_ ?_
  · intro i it it' u hi e hu
    have hi : i.val < 3 := hi
    have pp : ∀ k < 3, (partners .three k).length = 2 ∧ (partners .three k)[0]! < 3 ∧ (partners .three k)[1]! < 3 := by decide
    obtain ⟨q0, q1, q2⟩ := pp i.val hi
    simp only [session.Session.unsealed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift, Array.to_slice_mut]
    refine spec_bind (partners_spec .Three i (by omega)) fun o ho => ?_
    rw [form_three] at ho
    have lo : o.val.length = 2 := by rw [← nats_length, ho, q0]
    refine spec_bind (vec_index o 0#usize (by simp [lo])) fun a ha => ?_
    have ea : a.val = (partners .three i.val)[0]! := by rw [ha, ← ho, nats_get _ (by omega)]; rfl
    refine spec_bind (vec_index_mut u a (by rw [hu.1]; omega)) ?_
    rintro ⟨w, back⟩ ⟨hw, hb⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (reply_spec hr i hi) fun t ⟨lt, et⟩ => spec_bind part_len_spec fun n hn => ?_
    step as ⟨n2, hn2⟩
    refine spec_bind part_len_spec fun n3 hn3 => spec_bind (vec_part t n3 n2 32 (by omega) (by omega)) fun s1 h1 => ?_
    have l1 : s1.val.length = 32 := by rw [h1, part_length _ (by omega)]
    refine spec_bind (xor_spec _ s1 (by simp [l1])) fun s2 ⟨l2, e2⟩ => ?_
    have hu2 := hu.set (l := a.val) (by omega) (w.from_slice s2)
    have ew : bytes w.val = _ := hw ▸ hu.2 a.val (by omega)
    rw [← hb, Array.from_slice_val _ _ (by simpa using l2), e2, to_slice_val, ew, h1, bytes_part, et, hn3, ea] at hu2
    refine spec_bind (vec_index o 1#usize (by simp [lo])) fun b hb' => ?_
    have eb : b.val = (partners .three i.val)[1]! := by rw [hb', ← ho, nats_get _ (by omega)]; rfl
    refine spec_bind (Desk.vec_mut _ b (by rw [hu2.1]; omega)) ?_
    rintro ⟨w', back'⟩ ⟨hw', hb''⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (reply_spec hr i hi) fun t' ⟨lt', et'⟩ => spec_bind part_len_spec fun n5 hn5 => ?_
    step as ⟨n6, hn6⟩
    refine spec_bind (vec_from t' n6 (by omega)) fun s4 h4 => ?_
    have l4 : s4.val.length = 32 := by rw [h4, List.length_drop]; omega
    refine spec_bind (xor_spec _ s4 (by simp [l4])) fun s5 ⟨l5, e5⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := hu2.set (l := b.val) (by omega) (w'.from_slice s5)
    have ew' : bytes w'.val = _ := hw' ▸ hu2.2 b.val (by omega)
    rw [← hb'', Array.from_slice_val _ _ (by simpa using l5), e5, to_slice_val, ew', h4, bytes_drop, et', hn6, hn5, eb] at this
    exact this
  · intro it it' u e hu
    simp only [session.Session.unsealed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hu.1, fun l hl => (hu.2 l hl).trans (sealed_eq _ (fun p hp => ?_) l hl)⟩
    rw [owned_get _ (by rw [hr.1]; exact hp), bytes_length]; exact hr.2 p hp
theorem unmask_spec (m mask : alloc.vec.Vec U32) (n : Usize) (hn : n.val = 640) (l1 : m.val.length = 640) (l2 : mask.val.length = 640)
    (h1 : ∀ z ∈ nats m.val, z < P) (h2 : ∀ z ∈ nats mask.val, z < P) :
    session.Session.unsealed_loop1_loop0 ⟨0#usize, n⟩ m mask ⦃ r => nats r.val = minus P (nats m.val) (nats mask.val) ⦄ := by
  have get {v : alloc.vec.Vec U32} (l : v.val.length = 640) (h : ∀ z ∈ nats v.val, z < P) {p : ℕ} (hp : p < 640) : (v.val[p]!).val < P := by
    rw [← nats_get _ (by omega), getElem!_pos (nats v.val) p (by simp; omega)]; exact h _ (List.getElem_mem _)
  unfold session.Session.unsealed_loop1_loop0
  have l2 : (alloc.vec.Vec.val mask).length = 640 := l2
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) => z.2 = mask ∧ z.1.val.length = 640 ∧ ∀ p < 640,
    (z.1.val[p]!).val = if p < k then subMod (m.val[p]!).val (mask.val[p]!).val P else (m.val[p]!).val) _ _ _ _ (by simp)
    ⟨rfl, l1, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, k⟩ hi e ⟨rfl, lu, hu⟩
    dsimp only at lu hu
    have hi : i.val < 640 := hn ▸ hi
    simp only [session.Session.unsealed_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_index u i (by omega)) fun a ha => spec_bind (vec_index _ i (l2 ▸ hi)) fun b hb => ?_
    have ea : a.val = (m.val[i.val]!).val := by rw [ha, hu _ hi, if_neg (by omega)]
    have eP : params.P.val = P := consts.2.2.2.2.2.1
    refine spec_bind (sub_spec a b params.P (by rw [ea, eP]; exact get l1 h1 hi) (by rw [hb, eP]; exact get l2 h2 hi) (by rw [eP]; decide))
      fun d hd => spec_bind (vec_index_mut u i (by omega)) ?_
    rintro ⟨w, back⟩ ⟨-, hb'⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb', lu], fun p hp => ?_⟩
    dsimp only
    rw [hb', get_set _ _ _ _ (by omega)]
    by_cases c : p = i.val
    · rw [if_pos c, if_pos (by omega), hd, ea, hb, eP, c]
    · rw [if_neg c, hu p hp]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨u, k⟩ e ⟨rfl, lu, hu⟩
    dsimp only at lu hu
    simp only [session.Session.unsealed_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [minus, lu, l1, l2]) fun p g1 g2 => ?_⟩
    have hp : p < 640 := by simpa [lu] using g1
    have := hu p hp
    rw [if_pos (by omega), getElem!_pos u.val p (by omega), getElem!_pos m.val p (by omega), getElem!_pos k.val p (l2 ▸ hp)] at this
    simpa [minus, nats] using this
omit X in
theorem minus_shape {a b : List ℕ} (l1 : a.length = 640) (l2 : b.length = 640) : (minus P a b).length = 640 ∧ ∀ z ∈ minus P a b, z < P := by
  refine ⟨by simp [minus, l1, l2], fun z hz => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hz
  simp only [minus, List.getElem_zipWith, subMod]
  exact Nat.mod_lt _ (by decide)
end Refine.Ogive.Sess
