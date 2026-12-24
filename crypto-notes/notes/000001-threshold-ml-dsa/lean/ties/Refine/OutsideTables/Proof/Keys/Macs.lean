import Refine.OutsideTables.Statement.Keys
import Refine.OutsideTables.Proof.Calls.Profile
import Refine.Frazil.Proof.Keys
/-! # Sums of MACs -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)

theorem xorBytes_length (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by simp [xorBytes]
theorem xor_spec (a b : Slice U8) (h : a.val.length ≤ b.val.length) :
    key.xor a b ⦃ r => bytes r.val = xorBytes (bytes a.val) (bytes b.val) ⦄ := by
  unfold key.xor key.xor_loop
  refine index_loop _ (fun k (x : Slice U8) => x.val.length = a.val.length ∧ ∀ j (hj : j < a.val.length),
    (bytes x.val)[j]? = if j < k then (xorBytes (bytes a.val) (bytes b.val))[j]? else (bytes a.val)[j]?) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨l, hx⟩
    have hi : i.val < a.val.length := by simpa using hi
    simp only [key.xor_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, l], fun j hj => ?_⟩
    have old := hx j hj
    by_cases c : j = i.val
    · subst c
      have lt : v.val ^^^ u.val < 256 := Nat.xor_lt_two_pow (n := 8) v.hBounds u.hBounds
      have ev : v = a.val[i.val] := by
        simp only [lt_irrefl, if_false, bytes, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l ▸ hi : i.val < x.val.length),
          Option.map_some, Option.some.injEq] at old
        rw [hv]; exact byte_injective old
      rw [if_pos (by omega), hy]
      simp only [bytes, xorBytes, Slice.set_val_eq, List.getElem?_map, List.getElem?_zipWith, List.getElem?_set_self (l ▸ hi : i.val < x.val.length),
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i.val < b.val.length by omega), Option.map_some, ← ev, ← hu]
      exact congrArg some (Fin.ext (by simp [Nat.mod_eq_of_lt lt]))
    · rw [hy, if_congr (show j < i.val + 1 ↔ j < i.val by omega) rfl rfl, ← old]
      simp [bytes, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' x e ⟨l, hx⟩
    simp only [key.xor_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem? fun j => ?_⟩
    by_cases c : j < a.val.length
    · rw [hx j c, if_pos (by simpa using c)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [xorBytes_length]; omega)]
theorem xorAll_concat (l : List Bytes) (x : Bytes) : xorAll (l ++ [x]) = xorBytes (xorAll l) x := by simp [xorAll]
theorem xorAll_length {l : List Bytes} (h : ∀ x ∈ l, x.length = 32) : (xorAll l).length = 32 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [xorAll_concat, xorBytes_length, ih fun y hy => h y (by simp [hy]), h x (by simp)]; rfl
theorem xor_take (a b : Bytes) : xorBytes a (b.take a.length) = xorBytes a b := by
  unfold xorBytes
  induction a generalizing b with
  | nil => simp
  | cons x a ih => cases b with
    | nil => rfl
    | cons y b => rw [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.zipWith_cons_cons, ih]
theorem mac_length (key label x a j) : (mac key label x a j).length = 32 := by simp [mac, short, Mldsa.read]
theorem deref_mut_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.deref_mut v = (v.slice, fun s => ⟨s⟩) := rfl
theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl
/-- A write of one string in a list of strings. -/
theorem owned_set {v : alloc.vec.Vec (alloc.vec.Vec U8)} {n : ℕ} {f : ℕ → Bytes} (e : owned v.val = (List.range n).map f)
    (l : Usize) (a : alloc.vec.Vec U8) : owned (v.set l a).val = (List.range n).map (Function.update f l.val (bytes a.val)) := by
  have : owned (v.set l a).val = (owned v.val).set l.val (bytes a.val) := by simp [owned, List.map_set]
  rw [this, e]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, eq_comm]
theorem owned_at {v : List (alloc.vec.Vec U8)} {n : ℕ} {f : ℕ → Bytes} (e : owned v = (List.range n).map f) {i : ℕ} (h : i < v.length) :
    bytes v[i].val = f i := by
  have l : v.length = n := by simpa [owned] using congrArg List.length e
  have := congrArg (·[i]?) e
  simpa [owned, h, l ▸ h] using this
theorem strings_spec (v : alloc.vec.Vec U8) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v n ⦃ r => r.val = List.replicate n.val v ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ v n (vec_clone v)) fun _ h => h.1
theorem add_macs (W : Words64) (m : Messages) (a count : Usize) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (f : ℕ → Bytes) (ha : a.val < m.val.length)
    (l : m.val[a.val].val.length = 32 * count.val) (e : owned out.val = (List.range count.val).map f) (hf : ∀ i < count.val, (f i).length = 32) :
    key.sums_loop0_loop0 ⟨0#usize, count⟩ m out a ⦃ r =>
      owned r.val = (List.range count.val).map fun i => xorBytes (f i) (((bytes m.val[a.val].val).drop (32 * i)).take 32) ⦄ := by
  have := umax W
  have big := m.val[a.val].property
  unfold key.sums_loop0_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (List.range count.val).map fun i =>
    if i < k then xorBytes (f i) (((bytes m.val[a.val].val).drop (32 * i)).take 32) else f i) _ _ _ _ (by simp) (by simpa using e) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < count.val := hi
    have lx : x.val.length = count.val := by simpa [owned] using congrArg List.length hx
    simp only [key.sums_loop0_loop0.body, e, bind_tc_ok, deref_mut_eq, lift, uncurry_apply_pair]
    step as ⟨v, back, hv, hb⟩
    have ev : bytes v.val = f i.val := by rw [hv, owned_at hx, if_neg (lt_irrefl _)]
    have lv : v.val.length = 32 := by rw [← bytes_length, ev, hf _ hi]
    step as ⟨w, hw⟩
    step as ⟨j, hj⟩
    step as ⟨s, hs, ls⟩
    step with xor_spec as ⟨y, hy⟩
    · simp only [slice_val, lv, hs, hw, List.length_drop, l]; omega
    refine ⟨_, rfl, ?_⟩
    rw [hb, owned_set hx]
    refine List.map_congr_left fun k _ => ?_
    by_cases c : k = i.val
    · subst c
      rw [Function.update_self, if_pos (by omega), vec_mk_val, hy, slice_val, ev, hs, hw, hj, bytes_drop, ← xor_take, hf _ hi]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [key.sums_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi))⟩
theorem sums_spec (W : Words64) (m : Messages) (n count : Usize) (hc : count.val < 2 ^ 32) :
    key.sums m n count ⦃ r => Matches (fun a b => owned a.val = b) r (macSums (owned m.val) n.val count.val) ⦄ := by
  have := umax W
  unfold key.sums macSums
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => spec_bind (strings_spec ..) fun out ho => ?_
  have lo : (owned m.val).length = m.val.length := by simp [owned]
  dsimp only
  split
  · rw [spec_ok, if_pos (by scalar_tac)]; rfl
  have l : m.val.length = n.val := by scalar_tac
  rw [if_neg (by omega)]
  unfold key.sums_loop0
  refine span_loop stepsSize _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => (∀ y ∈ (owned m.val).take k, y.length = 32 * count.val) ∧
    owned x.val = (List.range count.val).map fun i => xorAll (((owned m.val).take k).map fun y => (y.drop (32 * i)).take 32)) _ _ _ _ ⟨by simp, ?_⟩ ?_ ?_
  · rw [ho]; simp [owned, hv.1, xorAll, zeros, bytes]; exact .inr rfl
  · rintro a it it' x - ha e ⟨h1, h2⟩
    have ha : a.val < m.val.length := l ▸ ha
    simp only [key.sums_loop0.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    have mem : bytes y.val ∈ owned m.val := by rw [hy]; exact List.mem_map_of_mem (List.getElem_mem _)
    split
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [if_pos ⟨_, mem, by simp; scalar_tac⟩]; rfl
    have ly : m.val[a.val].val.length = 32 * count.val := by rw [← hy]; scalar_tac
    have t : (owned m.val).take (a.val + 1) = (owned m.val).take a.val ++ [bytes m.val[a.val].val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp [owned]
    step with add_macs W m a count x _ ha ly h2 as ⟨z, hz⟩
    · intro i hi
      refine xorAll_length fun u hu => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      simp [h1 w hw]; omega
    refine .inl ⟨_, rfl, ?_, ?_⟩
    · rw [t]; intro u hu
      rcases List.mem_append.1 hu with c | c
      exacts [h1 u c, by rw [List.mem_singleton.1 c, bytes_length, ly]]
    · rw [hz, t]; simp only [List.map_append, List.map_singleton, xorAll_concat]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [key.sums_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp; omega)] at h1 h2
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [if_neg fun ⟨y, hy, c⟩ => c (h1 y hy)]
    exact h2

end Refine.OutsideTables.Proof
