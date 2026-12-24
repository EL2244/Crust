import Refine.Frazil.Statement.MadeShared
import Refine.Frazil.Proof.Honest.Team
import Refine.Frazil.Proof.Batch.Base
/-! # The points of nonces are shared -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Batch
open frazil.profile (Profile)
open seed_engine.run (Run)

/-! ## Sharings -/
theorem lifted_shares {m n count i d S e : ℕ} {z : GR m n} {r : ℕ → Run} {r₀ : Run} {l : batch.Lift}
    (pub : ∀ j ∈ members S, (r j).store.publics = r₀.store.publics)
    (h : Lifting m n count i d S z r r₀ e l) :
    Shares (pointG m n) z d S (fun j => 2 ^ e * lifted (r j) m n count l i) (2 ^ e * lifted r₀ m n count l i) := by
  unfold Lifting at h
  unfold lifted
  cases l.square with
  | none => exact h
  | some s =>
    simp only []
    generalize hθ : (((nats (numbers r₀.store.publics s))[i]! : ℕ) : Zn n) = θ
    generalize hb : (l.kept.any fun e => bit (packedBits r₀.store.publics e) i) = b
    let c : GR m n := (1 - 2 * (b.toNat : GR m n)) * AdjoinRoot.of _ (Ring.inverse (-1 - 2 * evenRoot n θ))
    refine ((h.mul_left c).add (Shares.const _ _ _ _ (2 ^ e * (b.toNat : GR m n) - c * 2 ^ e * AdjoinRoot.of _ (evenRoot n θ)))).congr
      (fun j hj => ?_) ?_
    · rw [pub j hj, hθ, hb, liftedG]; simp only [c]; ring
    · rw [liftedG]; simp only [c]; ring
theorem sum_mapIdx {α R : Type} [AddCommMonoid R] (l : List α) (f : ℕ → α → R) :
    (l.mapIdx f).sum = (l.zipIdx.map fun x => f x.2 x.1).sum := by rw [List.mapIdx_eq_zipIdx_map]
theorem binary_shares {m n count i d S c : ℕ} {z : GR m n} {r : ℕ → Run} {r₀ : Run} {lifts : List batch.Lift}
    (pub : ∀ j ∈ members S, (r j).store.publics = r₀.store.publics) (h : ∀ e : ℕ, ∀ l ∈ lifts[e]?, Lifting m n count i d S z r r₀ (c + e) l) :
    Shares (pointG m n) z d S (fun j => 2 ^ c * binary (r j) m n count lifts i) (2 ^ c * binary r₀ m n count lifts i) := by
  have e : ∀ r : Run, 2 ^ c * binary r m n count lifts i = (lifts.zipIdx.map fun x => 2 ^ (c + x.2) * lifted r m n count x.1 i).sum := fun r => by
    rw [binary, sum_mapIdx, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun x _ => by rw [pow_add, mul_assoc])
  rw [e r₀]
  have one : ∀ x ∈ lifts.zipIdx, Shares (pointG m n) z d S (fun j => 2 ^ (c + x.2) * lifted (r j) m n count x.1 i)
      (2 ^ (c + x.2) * lifted r₀ m n count x.1 i) := by
    rintro ⟨l, k⟩ hx
    have := h k l (List.mem_zipIdx_iff_getElem?.1 hx)
    generalize c + k = e at this
    exact lifted_shares pub this
  exact (Shares.list_sum _ one).congr (fun j _ => (e (r j)).symm) rfl
theorem signed_shares {m n count i d S c : ℕ} {z : GR m n} {r : ℕ → Run} {r₀ : Run} {lifts : List batch.Lift}
    (pub : ∀ j ∈ members S, (r j).store.publics = r₀.store.publics) (h : UnderLifts m n count i d S z r r₀ c lifts) :
    Shares (pointG m n) z d S (fun j => 2 ^ c * Batch.signed (r j) m n count lifts i) (2 ^ c * Batch.signed r₀ m n count lifts i) := by
  simp only [Batch.signed, mul_sub, mul_left_comm (2 ^ c : GR m n) (_ - 1)]
  refine (binary_shares pub h.1).sub (Shares.mul_left ?_ _)
  cases e : lifts.getLast? with
  | none => exact Shares.const ..
  | some l => exact lifted_shares pub (h.2 l e)

/-! ## From w bits to n bits -/
/-- An element modulo 2^w, read modulo 2^n. -/
def narrow (m : ℕ) {n w : ℕ} (h : n ≤ w) : GR m w →+* GR m n :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (ZMod.castHom (pow_dvd_pow 2 h) (Zn n))) (genG m n) (by
    rw [← Polynomial.coe_eval₂RingHom, modulusE_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, root_G])
theorem narrow_gen {m n w : ℕ} (h : n ≤ w) : narrow m h (genG m w) = genG m n := AdjoinRoot.lift_root _
theorem narrow_of {m n w : ℕ} (h : n ≤ w) (a : Zn w) :
    narrow m h (AdjoinRoot.of _ a) = AdjoinRoot.of _ (ZMod.castHom (pow_dvd_pow 2 h) (Zn n) a) := AdjoinRoot.lift_of _
theorem narrow_lane {m n w : ℕ} (h : n ≤ w) (count : ℕ) (l : List U64) (i : ℕ) : narrow m h (laneG m w count l i) = laneG m n count l i := by
  rw [laneG, along_map, narrow_gen, laneG]
theorem narrow_lifted {m n w : ℕ} (h1 : 1 ≤ n) (h : n ≤ w) (ρ : GR m w) {θ : ℕ} (even : 2 ∣ θ) (b : Bool) :
    narrow m h (liftedG ρ (θ : Zn w) b) = liftedG (narrow m h ρ) (θ : Zn n) b := by
  let φ := ZMod.castHom (pow_dvd_pow 2 h) (Zn n)
  obtain ⟨y, ⟨⟨a, ha⟩, root⟩, -⟩ := exists_evenRoot (θ := (θ : Zn w)) (by omega) (by exact_mod_cast Nat.cast_dvd_cast even)
  have e1 := eq_evenRoot (n := w) (by omega) ⟨a, ha⟩ root
  have e2 : φ y = evenRoot n θ := eq_evenRoot h1 ⟨φ a, by rw [ha, map_mul, map_ofNat]⟩ (by rw [← map_pow, ← map_add, root, map_natCast])
  have unit : IsUnit (-1 - 2 * y) := unit_of_odd (two_pow_Z w) (b := -1) ⟨y, by ring⟩
  have e3 : Ring.inverse (-1 - 2 * φ y) = φ (Ring.inverse (-1 - 2 * y)) := inverse_eq (by
    simpa [map_ofNat] using congrArg φ (Ring.mul_inverse_cancel _ unit))
  rw [liftedG, liftedG, ← e1, ← e2, e3]
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_natCast, narrow_of, φ]
theorem narrow_signed {m n w count i : ℕ} (h1 : 1 ≤ n) (h : n ≤ w) (r : Run) {lifts : List batch.Lift} (even : ¬ OddIn r lifts) :
    narrow m h (Batch.signed r m w count lifts i) = Batch.signed r m n count lifts i := by
  have one : ∀ l ∈ lifts, narrow m h (lifted r m w count l i) = lifted r m n count l i := fun l hl => by
    unfold lifted
    cases e : l.square with
    | none => exact narrow_lane ..
    | some s =>
      simp only []
      rw [narrow_lifted h1 h, narrow_lane]
      by_cases c : i < (nats (numbers r.store.publics s)).length
      · rw [getElem!_pos _ i c]
        exact (Nat.not_odd_iff_even.1 fun o => even ⟨l, hl, s, e, _, List.getElem_mem c, o⟩).two_dvd
      · rw [getElem!_neg _ i c]; exact dvd_zero 2
  unfold Batch.signed binary
  simp only [sum_mapIdx, map_sub, map_mul, map_list_sum, List.map_map, map_pow, map_ofNat, map_one]
  congr 2
  · refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp, map_mul, map_pow, map_ofNat]
    rw [one x.1 (List.mem_of_mem_dropLast (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx)))]
  · cases e : lifts.getLast? with
    | none => simp
    | some l => simpa using one l (List.mem_of_getLast? e)

/-! ## Planes -/
theorem planes_get {m n count : ℕ} (y : ℕ → GR m n) {c i : ℕ} (hc : c < m) (hi : i < count) :
    (planes count y)[c * count + i]! = (coordsG m n (y i))[c]! := by
  have key : ∀ k, c < k → ((List.range k).flatMap fun c => (List.range count).map fun i => (coordsG m n (y i))[c]!)[c * count + i]? =
      some (coordsG m n (y i))[c]! := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have len : ((List.range k).flatMap fun c => (List.range count).map fun i => (coordsG m n (y i))[c]!).length = k * count := by
        simp [List.length_flatMap]
      rw [List.range_succ, List.flatMap_append]
      by_cases e : c = k
      · subst e
        rw [List.getElem?_append_right (by omega), len]
        simp [hi]
      · rw [List.getElem?_append_left, ih (by omega)]
        have := Nat.mul_le_mul_right count (show c + 1 ≤ k by omega)
        rw [len]; rw [Nat.succ_mul] at this; omega
  rw [planes, getElem!_def, key m hc]
theorem lane_planes {m n count : ℕ} (hm : Degree m) (h1 : 1 ≤ n) {y : ℕ → GR m n} {v : List U64} (h : nats v = planes count y) {i : ℕ}
    (hi : i < count) : laneG m n count v i = y i := by
  rw [laneG, h, along_congr _ (g := ((coordsG m n (y i))[·]!)) fun c hc => by rw [planes_get y hc hi]]
  exact ((galois_holds n h1).2.2.2.2.2.2 m hm).2.1 (y i)
theorem nats_words {l : List ℕ} (h : l.length < 2 ^ 32) (hl : ∀ x ∈ l, x < 2 ^ 64) : nats (words l).val = l := by
  rw [Batch.words, toVec_val (by simpa using h), nats, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hl x hx)

theorem liftsShared_holds : LiftsShared := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => signed_shares, ?_⟩
  intro aes p all k rid o L shown B m H r r₀ y x l s each hl a ha i hi z n lane under
  obtain ⟨row, -, ho, -⟩ := H.row
  have sz := row.sizes
  have dg := row.deg_le
  have bits := ringBits_le p
  have hn : 1 ≤ n ∧ n ≤ 64 := by
    show 1 ≤ ringBits p a ∧ ringBits p a ≤ 64
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> omega
  refine (signed_shares (fun j hj => (each j (members_all hj)).2.2.2.2) under).congr (fun j hj => ?_) (by rw [pow_zero, one_mul, nonce, if_neg row.bare.redraws])
  rw [pow_zero, one_mul]
  have jn := members_all hj
  obtain ⟨e1, e2, e3, e4, -⟩ := each j jn
  obtain ⟨eo, eL, -, drew, γ, made⟩ := H.each j jn
  have hy : y < o.attempts.val := by
    have := (List.getElem?_eq_some_iff.1 e1).1
    rwa [made.counts.1, eo] at this
  have hs : s < p.slots.val := Nat.mod_lt _ (by omega)
  have ht : y / p.slots.val < tries p o s := (lt_inSlot hs).2 (by rw [Nat.mul_comm, Nat.div_add_mod]; exact hy)
  have tr : tries p o s ≤ 128 := (inSlot_le row ..).trans ho.1
  have pl : places a ≤ 1536 := by unfold places; split <;> omega
  have hlane : lane < places a * tries p o s := by
    have := Nat.mul_le_mul_left (places a) (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at this; omega
  have fine : ∀ w ∈ L.nonces.val.zipIdx, ¬ OddIn (r j) (ofNonces w.1 0 ++ ofNonces w.1 1) := fun w hw odd =>
    e4 (.inr (.inl ⟨w, e3 ▸ hw, odd⟩))
  have mem : (l, s) ∈ L.nonces.val.zipIdx := List.mem_zipIdx_iff_getElem?.2 hl
  have even : ¬ OddIn (r j) (ofNonces l a) := fun ⟨e, he, odd⟩ => fine _ mem ⟨e, by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    exacts [List.mem_append_left _ he, List.mem_append_right _ he], odd⟩
  obtain ⟨d, hd⟩ : ∃ d, (B j).drawn.attempts.val[y]? = some d := ⟨_, List.getElem?_eq_getElem (drew.attempts.1 ▸ hy)⟩
  obtain ⟨u, hu⟩ : ∃ u, (m j).attempts.val[y]? = some u := ⟨_, List.getElem?_eq_getElem (by rw [made.counts.2.1, eo]; exact hy)⟩
  let part (a : ℕ) := words (planes (places a * tries p o s) (nonce p o (r j) 64 (l, s) a))
  have hv : (B j).x.val.val[s]? = some (.make 2#usize [part 0, part 1]) := by
    rw [e2, Frazil.Batch.formed, e3, List.takeWhile_eq_self_iff.2 fun w hw => by simpa using fine w hw, List.getElem?_map, List.getElem?_zipIdx, hl]
    simp [part]
  have pts := (made.attempts y d hd _ e1 u hu).points a ha _ hv
  have pa : ((Array.make 2#usize [part 0, part 1]).val[a]! : alloc.vec.Vec U64) = part a := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp [Array.make]
  rw [eo, pa] at pts
  have big : (planes (places a * tries p o s) (nonce p o (r j) 64 (l, s) a)).length < 2 ^ 32 := by
    rw [planes_length]
    have := Nat.mul_le_mul dg.2.1 (Nat.mul_le_mul pl tr); omega
  rw [lane_planes row.degree.1 hn.1 pts hi, ← narrow_lane hn.2, lane_planes row.degree.1 (by omega)
    (nats_words big (planes_lt row.degree.1 (by omega) _)) hlane, nonce, if_neg row.bare.redraws, narrow_signed hn.1 hn.2 _ even]

end Refine.Frazil.Honest
