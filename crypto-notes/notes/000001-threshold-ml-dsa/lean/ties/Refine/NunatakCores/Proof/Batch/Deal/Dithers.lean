import Refine.NunatakCores.Proof.Batch.Deal.Base
/-! # The own u_j -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
open zeroize.Zeroizing.Insts.CoreOpsDerefDeref (deref)
open zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut (deref_mut)

theorem nonce_eq : profile.NONCE.val = 1280 := by unfold profile.NONCE; rfl
/-- The values at the places of carried items of n places, among the first i places. -/
def oldOf (n : ℕ) (o : List Origin) (own : List ℕ) (i : ℕ) : List ℕ := ((own.take i).zipIdx.filter fun a => !IsNew o[a.2 / n]!).map (·.1)
theorem oldOf_succ (n : ℕ) (o : List Origin) (own : List ℕ) (i : ℕ) (h : i < own.length) :
    oldOf n o own (i + 1) = oldOf n o own i ++ if IsNew o[i / n]! then [] else [own[i]!] := by
  have e : (own.take i).length = i := by simp; omega
  rw [oldOf, take_succ' own i h, List.zipIdx_append, List.filter_append, List.map_append, e]
  simp only [oldOf, Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, List.filter_nil]
  generalize IsNew o[i / n]! = c
  cases c <;> simp
theorem oldOf_within (n : ℕ) (o : List Origin) (own : List ℕ) (k t : ℕ) (ht : t ≤ n) (h : k * n + t ≤ own.length) :
    (oldOf n o own (k * n + t)).length = (oldOf n o own (k * n)).length + if IsNew o[k]! then 0 else t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : (k * n + t) / n = k := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [← Nat.add_assoc, oldOf_succ n o own _ (by omega), List.length_append, ih (by omega) (by omega), e]
    split <;> simp [Nat.add_assoc]
theorem oldOf_length (n : ℕ) (o : List Origin) (own : List ℕ) (k : ℕ) (hk : k ≤ o.length) (h : k * n ≤ own.length) :
    (oldOf n o own (k * n)).length + (o.take k).countP IsNew * n = k * n := by
  induction k with
  | zero => simp [oldOf]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul] at h
    have := ih (by omega) (by omega)
    rw [Nat.add_mul, Nat.one_mul, oldOf_within n o own k n le_rfl h, take_succ' o k (by omega), List.countP_append, List.countP_singleton,
      Nat.add_mul]
    split <;> omega
theorem firsts_eq (l : List (alloc.vec.Vec Origin)) (h : ∀ a ∈ l, 0 < a.val.length) : originsOf (l.map (·.val)) 0 = l.map (·.val[0]!) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := ih fun b hb => h b (by simp [hb])
    have := h a (by simp)
    simp only [originsOf, if_true, List.map_cons, List.flatMap_cons] at e ⊢
    rw [e]
    match ha : a.val with
    | [] => simp [ha] at this
    | c :: _ => simp
/-- The two reads of the origin of the nonce at place i. -/
theorem origin_read {β : Type} (v : alloc.vec.Vec (alloc.vec.Vec Origin)) (i : Usize) (h : ∀ a ∈ v.val, 0 < a.val.length)
    (hi : i.val < v.val.length * 1280) {f : Origin → Result β} {post : β → Prop}
    (hf : f (originsOf (v.val.map (·.val)) 0)[i.val / 1280]! ⦃ post ⦄) :
    (do let k ← i / profile.NONCE
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Origin)) v k
        let o ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Origin) a 0#usize
        f o) ⦃ post ⦄ := by
  have hN := nonce_eq
  step as ⟨k, hk⟩
  rw [hN] at hk
  step as ⟨a, ha⟩
  have := h a (ha ▸ List.getElem_mem _)
  step as ⟨o, ho⟩
  have e : (originsOf (v.val.map (·.val)) 0)[i.val / 1280]! = o := by
    subst ha
    rw [firsts_eq _ h, getElem!_pos _ _ (by simp; omega), List.getElem_map, ho, ← getElem!_pos _ 0 this]
    simp only [hk]
  rwa [← e]

theorem old_loop (l : Layout) (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (old : zeroize.Zeroizing (alloc.vec.Vec U32))
    (h : ∀ a ∈ l.from.val, 0 < a.val.length) (hz : z.val.val.length = l.from.val.length * 1280) (h0 : old.val.val = []) :
    batch.Batch.dithers_loop0 ⟨0#usize, z.val.len⟩ l z old ⦃ l' w => l' = l ∧
      nats w.val.val = oldOf 1280 (originsOf (l.from.val.map (·.val)) 0) (nats z.val.val) z.val.val.length ⦄ := by
  unfold batch.Batch.dithers_loop0
  refine index_loop _ (fun i (w : zeroize.Zeroizing (alloc.vec.Vec U32)) => w.val.val.length ≤ i ∧
    nats w.val.val = oldOf 1280 (originsOf (l.from.val.map (·.val)) 0) (nats z.val.val) i) _ _ _ _ (by simp) ⟨by simp [h0], by simp [h0, oldOf, nats]⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi' : i.val < z.val.val.length := by simpa using hi
    have st := oldOf_succ 1280 (originsOf (l.from.val.map (·.val)) 0) (nats z.val.val) i.val (by simpa [nats] using hi')
    unfold batch.Batch.dithers_loop0.body
    simp only [e, bind_tc_ok]
    refine origin_read l.from i h (by omega) ?_
    generalize (originsOf (l.from.val.map (·.val)) 0)[i.val / 1280]! = c at st
    cases c with
    | New a => exact ⟨w, rfl, by omega, by rw [st, h2]; simp [IsNew]⟩
    | Carried a c =>
      simp only [deref_mut, deref, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨g, hg⟩
      step as ⟨v, hv⟩
      refine ⟨_, rfl, by simp [hv]; omega, ?_⟩
      rw [st, ← h2, getElem!_pos _ _ (by simpa [nats] using hi')]
      simp [hv, nats, IsNew, hg, hu]
  · rintro it it' w e ⟨-, h2⟩
    unfold batch.Batch.dithers_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, by simpa using h2⟩

theorem givenIn_zero (l : Slot) : givenIn l 0 = nats (l.carried.val[0]!).val := by
  have := l.carried.property
  match hc : l.carried.val with
  | [] => simp [hc] at this
  | a :: _ => simp [givenIn, lists, hc]

theorem enter_dithers_spec {p : Profile} (hp : Row p) (L : Live r x) (l : Slot) (j : Usize) (old : Slice U32) {s : ℕ} (hs : s < p.slots.val)
    (hr : pairs l.runs.val[0]! = runs p 1280 s) (hj : j.val < 32) (hg : givenIn l 0 = [] ∨ 3 * j.val + 3 ≤ (givenIn l 0).length)
    (ho : old.val.length < 2 ^ 30)
    (e : each (if givenIn l 0 = [] then 0 else 3) x (fun x e => enter x (givenIn l 0)[3 * j.val + e]! e (toSlot p 1280 s (nats old.val))) = .ok x') :
    batch.enter_dithers r l j old ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  have W := L.W
  have hN := nonce_eq
  have g0 := givenIn_zero l
  have lc := l.carried.property
  have lr := l.runs.property
  unfold batch.enter_dithers
  step as ⟨v, hv⟩
  have ev : givenIn l 0 = nats v.val := by rw [g0, hv, getElem!_pos _ _ (by simp)]
  step as ⟨em, hem⟩
  have hc : (if em = true then (ok 0#usize : Result Usize) else ok 3#usize) ⦃ c => c.val = if givenIn l 0 = [] then 0 else 3 ⦄ := by
    rw [ev, hem]
    cases v.val <;> simp [nats]
  step with hc as ⟨count, hcount⟩
  step as ⟨v1, hv1⟩
  step with gather_slot W hp (side := 0) hs old profile.NONCE v1 (by simp [size, hN]) (by rw [hv1, ← getElem!_pos]; exact hr) (by omega) as ⟨v2, hv2⟩
  simp only [zeroize.Zeroizing.new, deref, bind_tc_ok]
  have e2 : nats v2.val = toSlot p 1280 s (nats old.val) := by rw [hv2, nats_toSlot]; rfl
  have l2 : v2.val.length < 2 ^ 32 := by
    have := inSlot_length p 1280 s
    rw [hv2, toSlot_length]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ this).trans (Nat.div_mul_le_self ..)) (by omega)
  step with planes_spec W (alloc.vec.Vec.deref v2) count (by simpa [alloc.vec.Vec.deref] using l2) (by split at hcount <;> omega) as ⟨digits, d1, d2⟩
  have hl : Left digits.val count.val 0 (toSlot p 1280 s (nats old.val)) := by
    rw [← e2]; exact Left.of d1 (by simpa [nats, alloc.vec.Vec.deref] using d2)
  unfold batch.enter_dithers_loop
  rw [← hcount] at e
  refine each_loop _ (fun k (w : seed_engine.run.Run × alloc.vec.Vec (alloc.vec.Vec U64)) a => Live w.1 a ∧ Still x a ∧
    Left w.2.val count.val k (toSlot p 1280 s (nats old.val))) _ count _ e ⟨L, .refl x, hl⟩ ?_ ?_
  · rintro i it it' ⟨q, d⟩ a a' hi en ⟨h1, h2, h3⟩ ea
    have h3' : count.val = 3 ∧ 3 * j.val + 3 ≤ v.val.length := by
      rcases hg with hg | hg
      · rw [if_pos hg] at hcount; omega
      · rw [ev] at hg hcount
        rw [if_neg (by intro h; rw [h] at hg; simp at hg)] at hcount
        exact ⟨hcount, by simpa [nats] using hg⟩
    have dl := h3.1
    unfold batch.enter_dithers_loop.body
    simp only [en, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    obtain rfl : u = v := by rw [hu, hv]
    step as ⟨w, hw⟩
    step as ⟨c, back, hc1, hb⟩
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    have ew : (givenIn l 0)[3 * j.val + i.val]! = w.val := by
      rw [ev, nats_at _ _ (by omega), hw]; simp only [hi2, hi1]
    rw [ew] at ea
    step with enter_spec h1 w c ea (hc1 ▸ h3.2 i.val (by omega) le_rfl) as ⟨q', hq⟩
    exact ⟨_, rfl, hq, h2.trans (enter_still ea), by simpa [hb] using h3.set (e := i.val) (by omega) _⟩
  · rintro it it' ⟨q, d⟩ en ⟨h1, h2, -⟩
    unfold batch.enter_dithers_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, h1, h2⟩

theorem shift_small : ∀ i < 3, 1 <<< i % U32.size = 1 * 2 ^ i ∧ 0 + 1 * 2 ^ (i + 1) < 2 ^ 32 := by
  intro i h; interval_cases i <;> simp [U32.size, U32.numBits]
theorem read_dithers_spec {p : Profile} (hp : Row p) (L : Live r x) (l : Slot) (j : Usize) (all : Slice U32) {s n : ℕ} {new : List ℕ}
    (hs : s < p.slots.val) (hr : pairs l.runs.val[0]! = runs p 1280 s) (hj : j.val < 32) (hn : n ≤ 64) (ha : all.val.length = n * 1280)
    (h8 : ∀ a ∈ nats all.val, a < 8)
    (hF : ∀ F ∈ l.nonces, 3 * j.val + 3 ≤ F.kept.val.length ∧ ∀ w ∈ F.kept.val, IsWire x.plan w.val .Bit (n * placesIn p 0 s))
    (e : (match l.nonces with
      | none => pure (nats all.val)
      | some F => do
        let u ← (List.range 3).mapM fun e => known x (nats F.kept.val)[3 * j.val + e]! (n * placesIn p 0 s)
        pure (fromSlot p 1280 s (weighed 1 u (List.replicate (n * placesIn p 0 s) 0)) (nats all.val)) : Halts (List ℕ)) = .ok new) :
    batch.read_dithers r l j all ⦃ z => nats z.val = new ∧ ∀ a ∈ new, a < 8 ⦄ := by
  have W := L.W
  have hN := nonce_eq
  have lr := l.runs.property
  unfold batch.read_dithers
  cases hl : l.nonces with
  | none =>
    rw [hl] at e
    obtain rfl := pure_ok.1 e
    exact ⟨rfl, h8⟩
  | some F =>
    rw [hl] at e
    simp only [bind_ok, pure_ok] at e
    obtain ⟨u, eu, rfl⟩ := e
    obtain ⟨u1, u2⟩ := mapM_ok eu
    obtain ⟨k1, k2⟩ := hF F hl
    have hp' : placesIn p 0 s ≤ 1280 := inSlot_length p 1280 s
    have hc : n * placesIn p 0 s ≤ 64 * 1280 := Nat.mul_le_mul hn hp'
    generalize hm : n * placesIn p 0 s = c at *
    simp only [List.length_range] at u1 u2
    step with plan_spec L as ⟨P, hP⟩
    step as ⟨w, hw⟩
    have iw := k2 w (hw ▸ List.getElem_mem _)
    subst hP
    step with Batch.Proof.count_spec x.plan w iw.1 as ⟨k, hk⟩
    step as ⟨v, hv⟩
    have ev : nats v.val = List.replicate c 0 := by rw [hv, hk, iw.2.2]; simp [nats]
    simp only [zeroize.Zeroizing.new, deref, bind_tc_ok]
    have key : batch.read_dithers_loop ⟨0#usize, 3#usize⟩ r j F.kept ⟨v⟩ ⦃ z => nats z.val.val = weighed 1 u (List.replicate c 0) ∧
        ∀ row ∈ u, ∀ i : ℕ, row[i]! ≤ 1 ⦄ := by
      unfold batch.read_dithers_loop
      refine index_loop _ (fun i (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => nats z.val.val = weighed 1 (u.take i) (List.replicate c 0) ∧
        ∀ row ∈ u.take i, ∀ i : ℕ, row[i]! ≤ 1) _ _ _ _ (by simp) ⟨by simp [weighed_nil, ev], by simp⟩ ?_ ?_
      · rintro i it it' z hi en ⟨h1, h2⟩
        have hi' : i.val < 3 := hi
        unfold batch.read_dithers_loop.body
        simp only [en, bind_tc_ok, deref_mut, lift, alloc.vec.Vec.deref_mut]
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨w', hw'⟩
        have ek := u2 i.val hi'
        rw [getElem!_pos (List.range 3) _ (by simpa using hi'), List.getElem_range,
          show (nats F.kept.val)[3 * j.val + i.val]! = w'.val by rw [nats_at _ _ (by omega), hw']; simp only [hi2, hi1]] at ek
        step with known_spec L w' ek as ⟨t, t1, t2⟩
        step as ⟨g, hg⟩
        have lt : (u.take i.val).length = i.val := by simp; omega
        have eg : g.val = 1 * 2 ^ (u.take i.val).length := by
          rw [hg, lt]; exact (shift_small i.val hi').1
        step with add_row W (k := 0) _ t g h1 t1 (by simpa using t2) (by simp; omega) eg h2 (by simp) (by rw [lt]; exact (shift_small i.val hi').2)
          as ⟨q, hq⟩
        refine ⟨_, rfl, by rw [take_succ' u _ (by omega)]; exact hq, fun row hrow => ?_⟩
        rw [take_succ' u _ (by omega)] at hrow
        rcases List.mem_append.1 hrow with h | h
        · exact h2 row h
        · rw [List.mem_singleton.1 h]; exact t1.le_one
      · rintro it it' z en h
        unfold batch.read_dithers_loop.body
        simp only [en, bind_tc_ok]
        rw [List.take_of_length_le (by simp [u1])] at h
        exact ⟨_, rfl, h⟩
    step with key as ⟨z, z1, z2⟩
    step as ⟨v1, hv1⟩
    have lz : z.val.val.length = c := by simpa [nats, weighed_length] using congrArg List.length z1
    refine spec_mono (scatter_slot W hp (side := 0) hs all _ profile.NONCE v1 (by simp [size, hN]) (by rw [hv1, ← getElem!_pos]; exact hr)
      (by omega) (by simp [size, ha, alloc.vec.Vec.deref, lz, hm])) fun q hq => ⟨?_, ?_⟩
    · rw [hq, nats_fromSlot, ← z1]; simp [size, alloc.vec.Vec.deref]
    · refine fromSlot_all (P := (· < 8)) (by decide) h8 fun a h => ?_
      have := weighed_le (m := 0) z2 (by simp) a h
      rw [u1] at this; omega

theorem own_loop (v : alloc.vec.Vec (alloc.vec.Vec Origin)) (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (all : zeroize.Zeroizing (alloc.vec.Vec U32))
    (h : ∀ a ∈ v.val, 0 < a.val.length) (hz : z.val.val.length = v.val.length * 1280) (h8 : ∀ a ∈ nats all.val.val, a < 8)
    (hx : ∀ a, .New a ∈ originsOf (v.val.map (·.val)) 0 → (a.val + 1) * 1280 ≤ all.val.val.length) :
    batch.Batch.dithers_loop3 ⟨0#usize, z.val.len⟩ v z all ⦃ w =>
      nats w.val.val = placed (originsOf (v.val.map (·.val)) 0) 1280 (nats all.val.val) (nats z.val.val) ⦄ := by
  have hN := nonce_eq
  have lo : (originsOf (v.val.map (·.val)) 0).length = v.val.length := by rw [firsts_eq _ h]; simp
  generalize ho : originsOf (v.val.map (·.val)) 0 = o at *
  have lp : (placed o 1280 (nats all.val.val) (nats z.val.val)).length = z.val.val.length := by simp [placed, nats]
  unfold batch.Batch.dithers_loop3
  refine index_loop _ (fun i (w : zeroize.Zeroizing (alloc.vec.Vec U8)) => w.val.val.length = z.val.val.length ∧ ∀ k, (nats w.val.val)[k]! =
    if k < i then (placed o 1280 (nats all.val.val) (nats z.val.val))[k]! else (nats z.val.val)[k]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi' : i.val < z.val.val.length := by simpa using hi
    have st : (placed o 1280 (nats all.val.val) (nats z.val.val))[i.val]! = match o[i.val / 1280]! with
        | .New a => (nats all.val.val)[a.val * 1280 + i.val % 1280]!
        | .Carried _ _ => (nats z.val.val)[i.val]! := by
      rw [getElem!_pos _ _ (by omega), getElem!_pos (nats z.val.val) _ (by simpa [nats] using hi')]
      simp only [placed, List.getElem_mapIdx]
      split <;> simp_all
    have mem : o[i.val / 1280]! ∈ o := by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
    unfold batch.Batch.dithers_loop3.body
    simp only [e, bind_tc_ok]
    refine origin_read v i h (by omega) ?_
    rw [ho]
    generalize o[i.val / 1280]! = c at st mem
    cases c with
    | Carried a c =>
      refine ⟨w, rfl, h1, fun k => ?_⟩
      rw [h2 k]
      by_cases hk : k = i.val
      · rw [hk, if_neg (by omega), if_pos (by omega), st]
      · simp only [show k < i.val + 1 ↔ k < i.val by omega]
    | New a =>
      have := hx a mem
      simp only [deref_mut, deref, bind_tc_ok]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      rw [hN] at hi2 hi3
      step as ⟨i4, hi4⟩
      step as ⟨u, hu⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨g, hg⟩
      have eu : (nats all.val.val)[a.val * 1280 + i.val % 1280]! = u.val := by
        rw [getElem!_pos _ _ (by simp [nats]; omega), hu]; simp only [nats, List.getElem_map, hi4, hi2, hi3]
      have u8 : u.val < 8 := h8 _ (by rw [hu]; exact List.mem_map_of_mem (List.getElem_mem _))
      have eg : g.val = u.val := by rw [hg, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      refine ⟨_, rfl, by simpa [hb] using h1, fun k => ?_⟩
      have es : nats (back g).val = (nats w.val.val).set i.val g.val := by simp [hb, nats, List.map_set]
      show (nats (back g).val)[k]! = _
      rw [es]
      by_cases hk : k = i.val
      · rw [hk, if_pos (by omega), st.trans eu, getElem!_pos (List.set _ _ _) _ (by simp [nats]; omega), List.getElem_set_self, eg]
      · simp only [show k < i.val + 1 ↔ k < i.val by omega]
        rw [← h2 k]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]
  · rintro it it' w e ⟨h1, h2⟩
    unfold batch.Batch.dithers_loop3.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem (by rw [lp, ← h1]; simp [nats]) fun k k1 k2 => ?_⟩
    have := h2 k
    rwa [if_pos (by simpa [lp] using k2), getElem!_pos (nats w.val.val) k k1, getElem!_pos (placed ..) k k2] at this

theorem dithers_spec (W : Words64) (h : Prepares sh b y) (j : Usize) (hj : y.rank = some j.val) (e : dithers sh.group.profile y j.val = .ok y') :
    batch.Batch.dithers b j ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  obtain ⟨hb, lays⟩ := h.layout
  have hp := lays.row
  obtain ⟨f1, f2, f3, f4⟩ := lays.from_length
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := lays.side (side := 0) (by omega)
  have jT := (h.rank_lt hj).1
  have hf := hp.f_le
  have hT : T sh.group.profile = sh.group.profile.f.val + 1 := rfl
  have pos : ∀ a ∈ b.layout.from.val, 0 < a.val.length := fun a ha => by rw [f4 a (hb ▸ ha)]; omega
  have lown : b.own.val.val.length = b.layout.from.val.length * 1280 := by
    rw [hb, f1, ← h.own.2, ← h.own.1]; simp [nats]
  have ls : b.layout.slots.val.length = sh.group.profile.slots.val := hb ▸ lays.slots.1
  have at' : ∀ (s : Usize) (hs : s.val < b.layout.slots.val.length), b.layout.slots.val[s.val] = slot y.layout s.val := fun s hs => by
    rw [slot, ← hb, getElem!_pos b.layout.slots.val s.val hs]
  simp only [if_true, Nat.mul_one] at s2
  simp only [dithers, bind_ok, pure_ok, need_ok] at e
  obtain ⟨x1, e1, _, ready, new, e2, rfl⟩ := e
  unfold batch.Batch.dithers
  simp only [zeroize.Zeroizing.new, deref, bind_tc_ok]
  step with old_loop b.layout b.own ⟨alloc.vec.Vec.with_capacity U32 b.own.val.len⟩ pos lown rfl as ⟨l, old, el, eo⟩
  subst el
  rw [hb, s1, h.own.1] at eo
  have eold : nats old.val.val = (y.own.zipIdx.filter fun a => !IsNew (sideOf y.order 0)[a.2 / 1280]!).map (·.1) := by
    rw [eo, oldOf, List.take_of_length_le (by rw [← h.own.1]; simp [nats])]
  have lold : old.val.val.length + tally y.order 0 false * 1280 = b.own.val.val.length := by
    have := oldOf_length 1280 (sideOf y.order 0) y.own (attempts y.order) s2.ge h.own.2.ge
    rw [List.take_of_length_le s2.le, s3, ← f1, ← hb, ← lown, ← eo] at this
    simpa [nats] using this
  rw [← eold, ← ls] at e1
  have k1 : batch.Batch.dithers_loop1 ⟨0#usize, b.layout.slots.len⟩ b.run b.layout.slots j old ⦃ q => Live q x1 ∧ Still y.x x1 ⦄ := by
    unfold batch.Batch.dithers_loop1
    refine each_loop _ (fun _ q a => Live q a ∧ Still y.x a) _ b.layout.slots.len _ e1 ⟨h.live W, .refl _⟩ ?_ ?_
    · rintro s it it' q a a' hs en ⟨h1, h2⟩ ea
      have hs' : s.val < b.layout.slots.val.length := hs
      have low := lays.lower (s := s.val) (by omega)
      unfold batch.Batch.dithers_loop1.body
      simp only [en, bind_tc_ok, deref]
      step as ⟨L, hL⟩
      rw [at' s hs'] at hL
      subst hL
      have hg : givenIn (slot y.layout s.val) 0 = [] ∨ 3 * j.val + 3 ≤ (givenIn (slot y.layout s.val) 0).length := by
        obtain ⟨c, d, e1, e2, -⟩ := low.carried
        rw [givenIn, e1]
        split at e2
        · right; simp [nats, e2]; omega
        · left; simp [nats, List.length_eq_zero_iff.1 e2]
      step with enter_dithers_spec hp h1 _ j (alloc.vec.Vec.deref old.val) (s := s.val) (by omega) (Lower.runs_at low (side := 0) (by omega)).1 (by omega) hg
        (by have : b.layout.from.val.length ≤ 64 := by rw [hb]; omega
            simp [alloc.vec.Vec.deref]; omega) (x' := a') (by simpa [alloc.vec.Vec.deref] using ea) as ⟨q', g1, g2⟩
      exact ⟨_, rfl, g1, h2.trans g2⟩
    · rintro it it' q en hq
      unfold batch.Batch.dithers_loop1.body
      simp only [en, bind_tc_ok]
      exact ⟨_, rfl, hq⟩
  step with k1 as ⟨q, live1, still1⟩
  step with settle_spec live1 ready as ⟨o, q2, eo2, live2⟩
  subst eo2
  simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  have ec : c.val = tally y.order 0 false * 1280 := by simp at hc; omega
  have still2 : Still y.x x1.form := still1.trans (form_still x1)
  have tl : tally y.order 0 false ≤ 64 := by omega
  rw [← ls] at e2
  have k2 : batch.Batch.dithers_loop2 ⟨0#usize, b.layout.slots.len⟩ q2 b.layout.slots j ⟨v⟩ ⦃ z => nats z.val.val = new ∧
      new.length = tally y.order 0 false * 1280 ∧ ∀ a ∈ new, a < 8 ⦄ := by
    unfold batch.Batch.dithers_loop2
    refine each_loop _ (fun _ (z : zeroize.Zeroizing (alloc.vec.Vec U32)) a => nats z.val.val = a ∧ a.length = tally y.order 0 false * 1280 ∧
      ∀ c ∈ a, c < 8) _ b.layout.slots.len _ e2 ⟨by rw [hv, ec]; simp [nats], by simp, by simp⟩ ?_ ?_
    · rintro s it it' z a a' hs en ⟨h1, h2, h3⟩ ea
      have hs' : s.val < b.layout.slots.val.length := hs
      have low := lays.lower (s := s.val) (by omega)
      unfold batch.Batch.dithers_loop2.body
      simp only [en, bind_tc_ok, deref_mut, lift, alloc.vec.Vec.deref_mut]
      step as ⟨L, hL⟩
      rw [at' s hs'] at hL
      subst hL h1
      have hF : ∀ F ∈ (slot y.layout s.val).nonces, 3 * j.val + 3 ≤ F.kept.val.length ∧
          ∀ w ∈ F.kept.val, IsWire x1.form.plan w.val .Bit (tally y.order 0 false * placesIn sh.group.profile 0 s.val) := fun F hF => by
        have m := (low.nonces.2 F hF).kept
        rw [if_pos rfl] at m
        exact ⟨by omega, fun w hw => still2.1 ▸ (m.2 w hw).1⟩
      step with read_dithers_spec hp live2 _ j _ (s := s.val) (by omega) (Lower.runs_at low (side := 0) (by omega)).1 (by omega) tl
        (show z.val.val.length = _ by simpa [nats] using h2) h3 hF ea as ⟨w, g1, g2⟩
      refine ⟨_, rfl, g1, ?_, g2⟩
      revert ea
      cases (slot y.layout s.val).nonces with
      | none => intro ea; rw [← pure_ok.1 ea]; exact h2
      | some F =>
        intro ea
        simp only [bind_ok, pure_ok] at ea
        obtain ⟨u, -, eu⟩ := ea
        rw [← eu, fromSlot_length]; exact h2
    · rintro it it' z en hz
      unfold batch.Batch.dithers_loop2.body
      simp only [en, bind_tc_ok]
      exact ⟨_, rfl, hz⟩
  step with k2 as ⟨all, a1, a2, a3⟩
  have la : all.val.val.length = tally y.order 0 false * 1280 := by rw [← a2, ← a1]; simp [nats]
  step with own_loop b.layout.from b.own all pos lown (a1 ▸ a3) (fun a ha => by
    have := s5 a (by rwa [hb, s1] at ha)
    rw [la]; exact Nat.mul_le_mul_right _ this) as ⟨z, hz⟩
  rw [hb, s1, a1, h.own.1] at hz
  have base := h.with live2 still2
  exact ⟨⟨base.run, base.layout, base.rank, base.nonce, base.core, base.carried, base.g, ⟨hz, by simpa [placed] using h.own.2⟩, base.masks,
    base.joint, base.difference⟩, rfl, rfl, still2⟩

end Refine.NunatakCores.Prep
