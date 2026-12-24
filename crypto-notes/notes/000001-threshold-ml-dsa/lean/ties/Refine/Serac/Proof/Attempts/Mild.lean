import Refine.Serac.Statement.Attempts
import Refine.Serac.Proof.Turns
import Refine.Serac.Proof.Profile.Facts
import Refine.NunatakCores.Proof.Batch.Deal.Summed
/-! # Steps that neither refuse nor change the plan, and the places of a slot -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open ControlFlow
variable {α β τ : Type} {r r' : run.Run}

theorem unc {γ : Type} (f : α → β → γ) (x : α × β) : Std.uncurry f x = f x.1 x.2 := rfl
/-- x never refuses, and keeps the plan. -/
def Mild (x : Turn α) : Prop := ∀ r z, x r = some z → ∃ a s, z = (.ok a, s) ∧ s.plan = r.plan
theorem Mild.of_reads {x : Turn α} (h : Reads x) : Mild x := fun r z e => (h r z e).imp fun _ e => ⟨_, e, rfl⟩
theorem Mild.calm {x : Turn α} (h : Mild x) : Calm x := fun r z e => (h r z e).imp fun _ e => e.imp fun _ e => e.1
theorem Mild.plan {x : Turn α} (h : Mild x) {a} (e : x r = some (a, r')) : r'.plan = r.plan := by
  obtain ⟨_, _, e, p⟩ := h _ _ e
  cases e; exact p
theorem Mild.then {x : Turn α} {f : α → Turn β} (c : Mild x) (d : ∀ a, Mild (f a)) : Mild (x >>= f) := fun _ _ h => by
  obtain ⟨a, s, e, h⟩ := c.calm.bind h
  obtain ⟨b, t, e', p⟩ := d a _ _ h
  exact ⟨b, t, e', p.trans (c.plan e)⟩
theorem Reads.mild {x : Turn α} {f : α → Turn β} (c : Reads x) (d : ∀ a, Mild (f a)) : Mild (x >>= f) := (Mild.of_reads c).then d
theorem mild_pure (a : α) : Mild (pure a : Turn α) := .of_reads (reads_pure a)
theorem Mild.ite {p : Prop} [Decidable p] {x y : Turn α} (a : Mild x) (b : Mild y) : Mild (if p then x else y) := by split <;> assumption
theorem Mild.foldlM {l : List α} {f : τ → α → Turn τ} (c : ∀ t a, Mild (f t a)) (t : τ) : Mild (l.foldlM f t) := by
  induction l generalizing t with
  | nil => exact mild_pure _
  | cons a l ih => rw [List.foldlM_cons]; exact (c t a).then ih
theorem Mild.forM {l : List α} {f : α → Turn Unit} (c : ∀ a, Mild (f a)) : Mild (l.forM f) := by
  rw [forM_fold]; exact Mild.foldlM (fun _ a => c a) ()
theorem mild_give (w ring c d) : Mild (give w ring c d) := fun _ _ h => ⟨_, _, (give_some h).1, rfl⟩
theorem mild_giveBits (m w x) : Mild (giveBits m w x) := Reads.mild (reads_look _) fun _ => Reads.mild (reads_need _) fun _ => mild_give _ _ _ _
theorem mild_reveal (u x) : Mild (reveal u x) := fun r z h => by
  unfold reveal at h; dsimp only at h; split at h <;> cases h; exact ⟨_, _, rfl, rfl⟩
theorem mild_enter (u x) : Mild (enter u x) := fun r z h => by
  unfold enter at h; dsimp only at h; split at h <;> cases h; exact ⟨_, _, rfl, rfl⟩
theorem mild_hand (p ring c d) : Mild (hand p ring c d) := fun r z h => by
  unfold hand at h; dsimp only at h; split at h <;> cases h; exact ⟨_, _, rfl, rfl⟩

/-- A loop on 0..b against steps on the items of a list with their numbers. -/
theorem loop_each {σ ρ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) ρ)) (l : List α) (f : α × ℕ → Turn Unit)
    (R : ℕ → σ → run.Run → Prop) (post : ρ → Prop) (b : Usize) (s : σ) {u} (hb : b.val = l.length)
    (e : l.zipIdx.forM f r = some (.ok u, r')) (h0 : R 0 s r)
    (hs : ∀ (i : Usize) (hi : i.val < l.length) it it' s r r₁, nextOf it = ok (some i, it') → R i.val s r →
      f (l[i.val], i.val) r = some (.ok (), r₁) → body (it, s) ⦃ u => ∃ s', u = cont (it', s') ∧ R (i.val + 1) s' r₁ ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R l.length s r' → body (it, s) ⦃ u => ∃ y, u = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  rw [forM_fold] at e
  refine loop_calm body l.zipIdx _ (fun k s _ r => R k s r) post _ b s (by simpa using hb) e h0 ?_ (by simpa using hd)
  intro i k it it' s _ r x _ r₁ e1 e2 en h u
  obtain rfl : k = i.val := by simpa using e1.symm
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e2
  rw [List.getElem_zipIdx, Nat.zero_add] at u
  exact hs i (by simpa using hk) it it' s r r₁ en h u

/-- The same against steps on the items alone. -/
theorem loop_all {σ ρ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) ρ)) (l : List α) (f : α → Turn Unit)
    (R : ℕ → σ → run.Run → Prop) (post : ρ → Prop) (b : Usize) (s : σ) {u} (hb : b.val = l.length)
    (e : l.forM f r = some (.ok u, r')) (h0 : R 0 s r)
    (hs : ∀ (i : Usize) (hi : i.val < l.length) it it' s r r₁, nextOf it = ok (some i, it') → R i.val s r →
      f l[i.val] r = some (.ok (), r₁) → body (it, s) ⦃ u => ∃ s', u = cont (it', s') ∧ R (i.val + 1) s' r₁ ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → R l.length s r' → body (it, s) ⦃ u => ∃ y, u = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine loop_each body l (fun x => f x.1) R post b s hb (u := u) ?_ h0 hs hd
  rw [forM_fold] at e ⊢
  rw [← e, ← List.foldlM_map (f := Prod.fst) (g := fun _ a => f a), List.zipIdx_map_fst]

/-! ## The places of a slot -/
variable {c : nunatak_cores.profile.Profile}
theorem size_one (c : nunatak_cores.profile.Profile) : size c 1 = block c := rfl
theorem gather_slot (W : Words64) (h : Cores c) {s : ℕ} (hs : s < c.slots.val) (all : Slice U32) (n : Usize) (v : alloc.vec.Vec (Usize × Usize))
    (hn : n.val = block c) (hv : pairs v = runs c (block c) s) (ha : all.val.length < 2 ^ 32) :
    nunatak_cores.values.gather core.marker.CopyU32 all n v ⦃ r => r.val = toSlot c (block c) s all.val ⦄ := by
  have e := h.spread_runs (n := block c) (.inr rfl) hs
  have := inSlot_length c (block c) s
  have := h.block_eq
  refine spec_mono (gather_spec W _ (fun _ => rfl) all n v (by rw [hv, e]; omega) (by omega) ha (by rw [hv, hn]; exact h.within (.inr rfl) hs))
    fun r er => ?_
  rw [er, hv, e, hn, toSlot]
theorem scatter_slot (W : Words64) (h : Cores c) {s : ℕ} (hs : s < c.slots.val) (all part : Slice U32) (n : Usize)
    (v : alloc.vec.Vec (Usize × Usize)) (hn : n.val = block c) (hv : pairs v = runs c (block c) s) (ha : all.val.length < 2 ^ 32)
    (hp : all.val.length / block c * placesIn c 1 s ≤ part.val.length) :
    nunatak_cores.values.scatter core.marker.CopyU32 all n v part ⦃ r => r.val = fromSlot c (block c) s part.val all.val ⦄ := by
  have e := h.spread_runs (n := block c) (.inr rfl) hs
  have := inSlot_length c (block c) s
  have := h.block_eq
  refine spec_mono (scatter_spec W _ (fun _ => rfl) all n v part (by rw [hv, e]; omega) (by omega) ha
    (by rw [hv, hn]; exact h.within (.inr rfl) hs) (by rw [hv, e]; exact inSlot_nodup ..) (by rw [hv, e, hn]; exact hp)) fun r er => ?_
  rw [er, hv, e, hn, fromSlot]
theorem runs_one (l : Slot) : Array.index_usize l.runs 1#usize ⦃ v => v = l.runs.val[1]! ⦄ := Mldsa.read_spec l.runs 1#usize (by simp)
theorem placesIn_le (c : nunatak_cores.profile.Profile) (s : ℕ) : placesIn c 1 s ≤ block c := inSlot_length ..

/-- Polynomials as one run of words. -/
theorem flat_mut (W : Words64) (s : Slice Mldsa.Poly) (n : ℕ) (hs : s.val.length = n) (hN : n ≤ 8) :
    core.slice.SliceArray.as_flattened_mut s ⦃ x back => x.val.length = 256 * n ∧ ∀ y : Slice U32, y.val.length = 256 * n → Red y.val →
      (back y).val.length = n ∧ Mldsa.AllRed (back y).val n ∧ Mldsa.vq (back y).val n = polysAt n (y.val.map res) 0 ⦄ := by
  subst hs
  have M := SeedEngine.Proof.Copy.usize_max W
  have lf : (s.val.flatMap (·.val)).length = 256 * s.val.length := by
    rw [(NunatakCores.Prep.flat_place (fun a : Mldsa.Poly => a.val) 256 s.val fun a _ => a.property).1, Nat.mul_comm]
  unfold core.slice.SliceArray.as_flattened_mut core.slice.SliceArray.as_flattened
  rw [dif_pos (lf.trans_le (by omega)), bind_tc_ok]
  refine (spec_ok _).2 ⟨by simpa using lf, fun y hy hr => ?_⟩
  dsimp only
  generalize hu : Slice.from (s.val.mapIdx _) _ = u
  have lu : u.val.length = s.val.length := by rw [← hu]; simp
  have key : ∀ l < 256 * s.val.length, wordAt u.val l = (y.val[l]!).val := fun l hl => by
    have h1 : l / 256 < s.val.length := by omega
    have l1 : ((y.val.drop (256 * (l / 256))).take 256).length = 256 := by rw [List.length_take, List.length_drop]; omega
    rw [wordAt, getElem!_pos u.val _ (by omega)]
    simp only [← hu, Slice.from_val, List.getElem_mapIdx]
    split
    · simp only [Array.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
      rw [if_pos (by simpa using Nat.mod_lt l (by norm_num))]
      simp [Nat.div_add_mod]
    · exact absurd l1 ‹_›
  refine ⟨lu, allUnder_iff.2 ⟨lu.ge, fun l hl => key l hl ▸ red_get hr l⟩, ?_⟩
  rw [vq_eq, polysAt]
  exact byPlace_congr fun l hl => by rw [key l hl, Nat.mul_zero, Nat.zero_add, map_res_get]; rfl
theorem wipe (z : zeroize.Zeroizing (alloc.vec.Vec U32)) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) z ⦃ y => y.val.val = [] ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns _ Mldsa.u32_returns z.val.val
  simp [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

end Refine.Serac.Proof.Step
