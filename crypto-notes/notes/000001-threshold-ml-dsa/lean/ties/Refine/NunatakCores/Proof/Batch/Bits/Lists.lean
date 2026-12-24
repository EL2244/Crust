import Refine.NunatakCores.Proof.Batch.Code
import Refine.NunatakCores.Statement.Forms
import Refine.NunatakCores.Proof.Profile
import Refine.NunatakCores.Proof.Values
import Refine.SeedEngine.Proof.Plan.Planes
import Refine.SeedEngine.Proof.Hash
/-! # Planes of bits, and values at their attempts -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

/-- One plane of words holds these zeros and ones. -/
def HoldsBits (m : ℕ) (w : List U64) (l : List ℕ) : Prop := ∃ y, Planes m 1 l.length w y ∧ l = digitsOf (.k y)
theorem digit_bitK (b : Bool) : (if bitK b = 1 then 1 else 0 : ℕ) = b.toNat := by
  have := isField_K.nontrivial
  cases b <;> simp [bitK]
theorem HoldsBits.at {m : ℕ} {w : List U64} {l : List ℕ} (h : HoldsBits m w l) :
    w.length = (l.length + 63) / 64 ∧ ∀ i < l.length, l[i]! = (bit w i).toNat := by
  obtain ⟨y, h1, h2⟩ := h
  refine ⟨by simpa using h1.words, fun i hi => ?_⟩
  have e := h1.bits
  generalize l.length = n at *
  rw [h2, e, digitsOf]
  simp [Vec.ks, hi, digit_bitK]
/-- The planes of numbers read as the vectors of their bits. -/
theorem lanes_bitVec (m b : ℕ) (w : List U64) (l : List ℕ) (h : ∀ i, bit w i = (l[i]!).testBit b) :
    Vec.k (lanesOf m 1 l.length w) = bitVec b l := by
  rw [bitVec, lanesOf]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp [h, hi]

theorem map_get {T U : Type} [Inhabited T] [Inhabited U] (f : T → U) (hf : f default = default) (l : List T) (i : ℕ) :
    (l.map f)[i]! = f l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hf]
theorem placed_map {T U : Type} [Inhabited T] [Inhabited U] (f : T → U) (hf : f default = default) (o : List Origin) (n : ℕ) (new t : List T) :
    (placed o n new t).map f = placed o n (new.map f) (t.map f) := by
  refine List.ext_getElem (by simp [placed]) fun i h1 h2 => ?_
  simp only [placed, List.getElem_map, List.getElem_mapIdx]
  split <;> simp [map_get f hf]
theorem gathered_map {T U : Type} [Inhabited T] [Inhabited U] (f : T → U) (hf : f default = default) (all : List T) (n : ℕ) (l : List ℕ) :
    (gathered all n l).map f = gathered (all.map f) n l := by
  simp [gathered, List.map_flatMap, map_get f hf, Function.comp_def]
theorem scattered_map {T U : Type} [Inhabited T] [Inhabited U] (f : T → U) (hf : f default = default) (all part : List T) (n : ℕ) (l : List ℕ) :
    (scattered all n l part).map f = scattered (all.map f) n l (part.map f) := by
  refine List.ext_getElem (by simp [scattered]) fun i h1 h2 => ?_
  simp only [scattered, List.getElem_map, List.getElem_mapIdx, List.length_map]
  split <;> simp [map_get f hf]

/-- Lists of n items each, joined. -/
theorem flat_place {α β : Type} [Inhabited β] (f : α → List β) (n : ℕ) : ∀ (l : List α), (∀ a ∈ l, (f a).length = n) →
    (l.flatMap f).length = l.length * n ∧ ∀ i (h : i / n < l.length), 0 < n → (l.flatMap f)[i]! = (f l[i / n])[i % n]!
  | [], _ => ⟨by simp, fun _ h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨e, ih⟩ := flat_place f n l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    refine ⟨by simp [e, ha]; ring, fun i hi hn => ?_⟩
    rw [List.flatMap_cons]
    by_cases c : i < n
    · simp only [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, List.getElem_cons_zero, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
      have d : (n + j) / n = j / n + 1 := Nat.add_div_left _ hn
      have := ih j (by simp only [d, List.length_cons] at hi; omega) hn
      simp only [d, Nat.add_mod_left, List.getElem_cons_succ, List.getElem!_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left, this]

theorem place_run {T : Type} [Inhabited T] (copy : core.marker.Copy T) (o : Slice (alloc.vec.Vec Origin)) (side n parts e : Usize)
    (new t : Slice T) (O : List Origin) (hp : 0 < parts.val) (hn : 0 < n.val) (he : e.val = O.length) (ht : t.val.length = O.length * n.val)
    (hO : ∀ i < O.length, ∃ h : i / parts.val < o.val.length, side.val + i % parts.val < (o.val[i / parts.val]).val.length ∧
      O[i]! = (o.val[i / parts.val]).val[side.val + i % parts.val]!)
    (hx : ∀ x, .New x ∈ O → (x.val + 1) * n.val ≤ new.val.length) :
    batch.place_loop copy ⟨0#usize, e⟩ o side n new t parts ⦃ r => r.val = placed O n.val new.val t.val ⦄ := by
  have lt := t.property
  have ln := new.property
  unfold batch.place_loop
  refine index_loop _ (fun k (y : Slice T) => y.val.length = t.val.length ∧ ∀ j < t.val.length,
    y.val[j]! = if j / n.val < k then (placed O n.val new.val t.val)[j]! else t.val[j]!) _ _ _ _ (by simp) ⟨rfl, fun j _ => by simp⟩ ?_ ?_
  · rintro i it it' y hi en ⟨ly, h⟩
    obtain ⟨h1, h2, h3⟩ := hO i.val (by omega)
    have lo := (o.val[i.val / parts.val]).property
    have big : (i.val + 1) * n.val ≤ t.val.length := ht ▸ Nat.mul_le_mul_right _ (by omega)
    have e1 : (i.val + 1) * n.val = i.val * n.val + n.val := by ring
    have at' : ∀ j < t.val.length, (placed O n.val new.val t.val)[j]! = match O[j / n.val]! with
        | .New x => new.val[x.val * n.val + j % n.val]!
        | .Carried _ _ => t.val[j]! := fun j hj => by
      rw [getElem!_pos _ j (by simpa [placed] using hj), getElem!_pos t.val j hj]; simp only [placed, List.getElem_mapIdx]; rfl
    simp only [batch.place_loop.body, en, bind_tc_ok]
    step as ⟨i1, a1⟩
    step as ⟨v, av⟩
    step as ⟨i2, a2⟩
    simp only [a1] at av
    step as ⟨i3, a3⟩
    step as ⟨o1, ao⟩
    have eo : O[i.val]! = o1 := by rw [h3, ao, getElem!_pos (o.val[i.val / parts.val]).val _ h2]; simp only [av, a3, a2]
    cases o1 with
    | New x =>
      have mem : Origin.New x ∈ O := by rw [← eo, getElem!_pos O _ (by omega)]; exact List.getElem_mem _
      have bx := hx x mem
      have e2 : (x.val + 1) * n.val = x.val * n.val + n.val := by ring
      have : i.val + 1 ≤ (i.val + 1) * n.val := Nat.le_mul_of_pos_right _ hn
      have : x.val + 1 ≤ (x.val + 1) * n.val := Nat.le_mul_of_pos_right _ hn
      dsimp only
      step as ⟨i4, a4⟩
      step as ⟨i5, a5⟩
      step as ⟨i6, a6⟩
      rw [a5] at a6
      step as ⟨s, back, s1, s2, s3⟩
      step as ⟨i7, a7⟩
      step as ⟨i8, a8⟩
      step as ⟨i9, a9⟩
      rw [a8] at a9
      step as ⟨u, u1, u2⟩
      have lu : u.val.length = n.val := by have : u.val.length = _ := u2; omega
      have : s.length = u.length := by rw [s2, u2]; omega
      step as ⟨c, hc⟩
      refine ⟨_, rfl, by simp [s3, ly], fun j hj => ?_⟩
      have dm := Nat.div_add_mod j n.val
      have ml := Nat.mod_lt j hn
      rw [s3, hc, show (y.setSlice! i4.val u.val).val = y.val.setSlice! i4.val u.val by simp]
      by_cases c1 : j / n.val = i.val
      · rw [c1, Nat.mul_comm] at dm
        rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), if_pos (by omega), at' j hj, c1, eo, u1,
          List.getElem!_slice _ _ _ _ (by omega)]
        congr 1; omega
      · have : j < i4.val ∨ i4.val + u.val.length ≤ j := by
          rcases Nat.lt_or_gt_of_ne c1 with c2 | c2
          · have := Nat.mul_le_mul_left n.val (show j / n.val + 1 ≤ i.val from c2)
            rw [Nat.mul_add, Nat.mul_comm n.val i.val] at this; omega
          · have := Nat.mul_le_mul_left n.val (show i.val + 1 ≤ j / n.val from c2)
            rw [Nat.mul_add, Nat.mul_comm n.val i.val] at this; omega
        rw [List.getElem!_setSlice!_same _ _ _ _ this, h j hj]
        exact if_congr (by omega) rfl rfl
    | Carried a b =>
      refine (spec_ok _).2 ⟨_, rfl, ly, fun j hj => ?_⟩
      rw [h j hj]
      by_cases c1 : j / n.val = i.val
      · rw [if_neg (by omega), if_pos (by omega), at' j hj, c1, eo]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' y en ⟨ly, h⟩
    simp only [batch.place_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [placed, ly]) fun j h1 h2 => ?_⟩
    have hj : j < t.val.length := ly ▸ h1
    have := h j hj
    rwa [if_pos (by rw [he]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)), getElem!_pos y.val _ h1,
      getElem!_pos (placed O n.val new.val t.val) _ h2] at this

set_option linter.unusedVariables false in
@[step] theorem place_spec {T : Type} [Inhabited T] (copy : core.marker.Copy T) (hc : ∀ x, copy.cloneInst.clone x = .ok x)
    (o : Slice (alloc.vec.Vec Origin)) (side n : Usize) (new t : Slice T) (parts : ℕ) (hs : side.val < 2) (ho : 0 < o.val.length)
    (h64 : o.val.length ≤ 64) (hp : ∀ a ∈ o.val, a.val.length = 1 + parts) (hparts : 1 ≤ parts ∧ parts ≤ 6) (hn : 0 < n.val ∧ n.val ≤ 1536)
    (ht : t.val.length = (originsOf (o.val.map (·.val)) side.val).length * n.val)
    (hx : ∀ x, .New x ∈ originsOf (o.val.map (·.val)) side.val → (x.val + 1) * n.val ≤ new.val.length) :
    batch.place copy o side n new t ⦃ r => r.val = placed (originsOf (o.val.map (·.val)) side.val) n.val new.val t.val ⦄ := by
  have := @usize_big
  have key : ∀ k : Usize, k.val = (if side.val = 0 then 1 else parts) → (do
      let i1 ← o.len * k
      batch.place_loop copy ⟨0#usize, i1⟩ o side n new t k) ⦃ r => r.val = placed (originsOf (o.val.map (·.val)) side.val) n.val new.val t.val ⦄ := by
    intro k hk
    have k6 : 0 < k.val ∧ k.val ≤ 6 := by split at hk <;> omega
    obtain ⟨e1, e2⟩ := flat_place (fun a : List Origin => if side.val = 0 then a.take 1 else a.drop 1) k.val (o.val.map (·.val)) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      have := hp b hb
      split <;> simp_all <;> omega)
    rw [List.length_map] at e1
    have : o.val.length * k.val ≤ 64 * 6 := Nat.mul_le_mul h64 k6.2
    step as ⟨i1, a1⟩
    refine place_run copy o side n k i1 new t _ k6.1 hn.1 (by rw [a1, originsOf, e1]; simp) ht (fun i hi => ?_) hx
    have h1 : i / k.val < o.val.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← e1]; exact hi)
    have h2 := hp _ (List.getElem_mem h1)
    have h3 := Nat.mod_lt i k6.1
    refine ⟨h1, by split at hk <;> omega, ?_⟩
    rw [originsOf, e2 i (by simpa using h1) k6.1, List.getElem_map]
    split
    · rename_i c
      have : i % k.val = 0 := by simp only [c, if_true] at hk; omega
      simp [this, c, List.getElem!_eq_getElem?_getD]
    · simp [List.getElem!_eq_getElem?_getD, show side.val = 1 by omega, Nat.add_comm]
  unfold batch.place
  split
  · rename_i c
    simp only [bind_tc_ok]
    exact key _ (by simp [c])
  · rename_i c
    have c' : side.val ≠ 0 := fun e => c (by scalar_tac)
    have := hp _ (List.getElem_mem ho)
    simp only [bind_assoc]
    step as ⟨v, hv⟩
    step as ⟨k, hk⟩
    exact key _ (by rw [if_neg c']; scalar_tac)

@[step] theorem new_nonces_spec (l : layout.Layout) (h : ∀ a ∈ l.from.val, 0 < a.val.length) :
    batch.new_nonces l ⦃ r => r.val = (originsOf (l.from.val.map (·.val)) 0).countP IsNew ⦄ := by
  have lv := l.from.property
  unfold batch.new_nonces batch.new_nonces_loop
  refine index_loop _ (fun k (c : Usize) => c.val ≤ k ∧ c.val = (originsOf ((l.from.val.take k).map (·.val)) 0).countP IsNew) _ _ _ _
    (by simp) (by simp [originsOf]) ?_ ?_
  · rintro k it it' c hk en ⟨h1, h2⟩
    have hk' : k.val < l.from.val.length := by simpa using hk
    have h3 := h _ (List.getElem_mem hk')
    have e : originsOf ((l.from.val.take (k.val + 1)).map (·.val)) 0 =
        originsOf ((l.from.val.take k.val).map (·.val)) 0 ++ [(l.from.val[k.val]).val[0]] := by
      rw [List.take_succ_eq_append_getElem hk']
      simp only [originsOf, List.map_append, List.flatMap_append, if_true, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h3]; rfl
    simp only [batch.new_nonces_loop.body, en, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨o1, ho⟩
    simp only [hv] at ho
    have ho' : (l.from.val[k.val]).val[0] = o1 := ho.symm
    cases o1 with
    | New x =>
      dsimp only
      step as ⟨c1, hc⟩
      exact ⟨_, rfl, by omega, by rw [e, ho', List.countP_append, ← h2, hc]; simp [IsNew]⟩
    | Carried a b => exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [e, ho', List.countP_append, ← h2]; simp [IsNew]⟩
  · rintro it it' c en ⟨-, h2⟩
    simp only [batch.new_nonces_loop.body, en, bind_tc_ok]
    rw [vec_len_val, List.take_length] at h2
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

end Refine.NunatakCores.Prep
