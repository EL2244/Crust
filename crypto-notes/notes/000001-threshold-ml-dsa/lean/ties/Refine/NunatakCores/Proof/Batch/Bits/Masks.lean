import Refine.NunatakCores.Proof.Batch.Bits.Draw
import Refine.Mldsa.Proof.Secret
/-! # The masks of the coarse form -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.Mldsa (AllRed vq rq used expand_s_spec zeroize_polys_spec)
open Fips204 (ml65 real expandS modq)

@[step] theorem seed_spec (sh : key.Share) (rid : Array U8 64#usize) (fresh : Slice U8) (k : Usize) : batch.seed sh rid fresh k ⦃ r =>
    bytes r.val = maskSeed sh (bytes rid.val) (bytes fresh.val) k.val ⦄ := by
  unfold batch.seed maskSeed
  split
  · simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    refine spec_bind (prf_spec _ "nunatak-cores/seed" _ (by constructor <;> decide +kernel)) fun s hs => ?_
    refine spec_bind (squeeze_array s _ hs) fun ⟨_, y⟩ ⟨hy, _⟩ => (spec_ok _).2 ?_
    rw [hy, ← byte_low k, ← byte_low sh.me]
    simp [joined, Rust.parts]
  refine spec_bind (Pₘ := fun d : Slice U8 => d.val = sh.own.val) (by simp [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]) fun s hs => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, ← byte_low k, ← byte_low sh.me]
  simp [joined, Rust.parts, hs]

/-- The words of the first n polynomials, end to end. -/
def spelled (v : List Mldsa.Poly) (n : ℕ) : List U32 := (v.take n).flatMap (·.val)
theorem spelled_holds {v : List Mldsa.Poly} {n : ℕ} (h : AllRed v n) : HoldsN (spelled v n) ((flat (vq v n)).map ZMod.val) := by
  obtain ⟨e1, e2⟩ := flat_place (fun a : Mldsa.Poly => a.val) 256 (v.take n) fun a _ => a.property
  have ln : (v.take n).length = n := by have := h.1; simp; omega
  have one : ∀ l < 256 * n, (spelled v n)[l]! = (v[l / 256]!).val[l % 256]! := fun l hl => by
    have a : l / 256 < n := by omega
    rw [spelled, e2 l (by omega) (by norm_num), List.getElem_take, getElem!_pos v _ (a.trans_le h.1)]
  have len : (spelled v n).length = 256 * n := by rw [spelled, e1, ln, Nat.mul_comm]
  have red : ∀ l < 256 * n, ((v[l / 256]!).val[l % 256]!).val < q := fun l hl => h.2 _ (by omega) _ (by omega)
  refine ⟨fun x hx => ?_, List.ext_getElem (by simp [len, flat]) fun l h1 h2 => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos (spelled v n) l hl, one l (len ▸ hl)]
    exact red l (len ▸ hl)
  · have hl : l < 256 * n := by simpa [len] using h1
    have a : l / 256 < n := by omega
    have b : l % 256 < 256 := by omega
    simp only [nats, flat, List.getElem_map, List.getElem_range, place]
    rw [← getElem!_pos (spelled v n) l (by omega), one l hl, getElem!_pos (vq v n) _ a, Mldsa.vq_getElem, getElem!_pos (rq _) _ b, rq,
      Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (red l hl)]
theorem HoldsN.append {a b : List U32} {x y : List ℕ} (h : HoldsN a x) (h' : HoldsN b y) : HoldsN (a ++ b) (x ++ y) :=
  ⟨fun z hz => (List.mem_append.1 hz).elim (h.1 z) (h'.1 z), by rw [nats_append, h.2, h'.2]⟩

theorem spell_run {N : Usize} (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (a : Array Mldsa.Poly N) (v : alloc.vec.Vec U32) (hv : v.val.length + 256 * N.val ≤ Usize.max)
    (hb : ∀ it y, body (it, y) = do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done y)
      | some i => do
        let x ← Array.index_usize a i
        let s ← lift (Array.to_slice x)
        let y' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 y s
        ok (.cont (it', y'))) :
    loop body (⟨0#usize, N⟩, v) ⦃ r => r.val = v.val ++ spelled a.val N.val ∧ r.val.length = v.val.length + 256 * N.val ⦄ := by
  have la : a.val.length = N.val := a.property
  refine index_loop _ (fun k (y : alloc.vec.Vec U32) => y.val = v.val ++ spelled a.val k ∧ y.val.length = v.val.length + 256 * k) _ _ _ _
    (by simp) (by simp [spelled]) ?_ ?_
  · rintro i it it' y hi en ⟨h1, h2⟩
    simp only [hb, en, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have lx : x.val.length = 256 := x.property
    refine spec_bind (extend_spec' _ (fun _ => rfl) y x.to_slice (by simp; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hz, h1, spelled, spelled, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, hx]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, to_slice_val]
    · rw [hz]; simp; omega
  · rintro it it' y en h
    simp only [hb, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem mapM_succ {α : Type} (f : ℕ → Option α) (k : ℕ) :
    (List.range (k + 1)).mapM f = ((List.range k).mapM f).bind fun l => (f k).map fun a => l ++ [a] := by
  rw [List.range_succ, List.mapM_append]
  cases (List.range k).mapM f <;> cases e : f k <;> simp [e]

theorem masks_spec (W : Words64) (sh : key.Share) (rid : Array U8 64#usize) (fresh : Slice U8) (count : Usize) (mask low : alloc.vec.Vec U32)
    (hc : count.val ≤ 64) (h1 : mask.val = []) (h2 : low.val = []) : batch.masks sh rid fresh count mask low ⦃ b m l =>
      Option.Rel (fun _ c => HoldsN m.val c.1 ∧ HoldsN l.val c.2) (if b then some () else none)
        (coarseMasks sh (bytes rid.val) (bytes fresh.val) count.val) ⦄ := by
  have M := umax W
  unfold batch.masks batch.masks_loop0
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) =>
    x.1.val.length = 1280 * k ∧ x.2.1.val.length = 1536 * k ∧ Option.Rel (fun _ c => HoldsN x.1.val c.1 ∧ HoldsN x.2.1.val c.2)
      (if x.2.2 then some () else none) (coarseMasks sh (bytes rid.val) (bytes fresh.val) k))
    (fun x => Option.Rel (fun _ c => HoldsN x.1.val c.1 ∧ HoldsN x.2.1.val c.2)
      (if x.2.2 then some () else none) (coarseMasks sh (bytes rid.val) (bytes fresh.val) count.val)) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · simp [h1, h2, coarseMasks, HoldsN, Red, nats]
  · rintro k it it' ⟨m, l, good⟩ hk en ⟨l1, l2, h⟩
    dsimp only at l1 l2 h
    simp only [batch.masks_loop0.body, en, bind_tc_ok]
    step as ⟨seed, hs⟩
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    refine spec_bind (expand_s_spec .MlDsa65 seed _ _ (by simp [Mldsa.par, ml65]) (by simp [Mldsa.par, ml65])) ?_
    rintro ⟨b, s, s'⟩ ⟨r1, r2, f1, f2, eb, ev⟩
    have z1 : s.val.length = 5 := by simpa using f1.1
    have z2 : s'.val.length = 6 := by simpa using f2.1
    simp only [step_simps]
    generalize hA : Array.from_slice _ s = A
    generalize hB : Array.from_slice _ s' = B
    have eA : A.val = s.val := by rw [← hA]; simp [z1]
    have eB : B.val = s'.val := by rw [← hB]; simp [z2]
    unfold batch.masks_loop0_loop0 batch.masks_loop0_loop1
    refine spec_bind (spell_run _ A m (by simp; omega) fun _ _ => rfl) fun m' ⟨a1, a2⟩ => ?_
    refine spec_bind (spell_run _ B l (by simp; omega) fun _ _ => rfl) fun l' ⟨b1, b2⟩ => ?_
    refine spec_bind (wipe_u8 _) fun _ _ => spec_bind (zeroize_polys_spec _) fun _ _ => spec_bind (zeroize_polys_spec _) fun _ _ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp at a2 ⊢; omega, by simp at b2 ⊢; omega, ?_⟩
    dsimp only
    rw [hs] at eb ev
    rw [coarseMasks] at h ⊢
    rw [mapM_succ]
    generalize List.mapM (m := Option) _ (List.range k.val) = old at h ⊢
    change (b = true ↔ (expandS ml65 real used _).isSome = true) at eb
    change ∀ x ∈ expandS ml65 real used _, vq s.val 5 = modq x.1 ∧ vq s'.val 6 = modq x.2 at ev
    generalize expandS ml65 real used _ = new at eb ev ⊢
    have p1 := spelled_holds r1
    have p2 := spelled_holds r2
    cases old <;> cases good <;> cases new <;> cases b <;> simp at h eb ⊢
    obtain ⟨e1, e2⟩ := ev _ rfl
    rw [a1, b1, eA, eB, ← e1, ← e2]
    exact ⟨h.1.append p1, h.2.append p2⟩
  · rintro it it' ⟨m, l, good⟩ en ⟨-, -, h⟩
    simp only [batch.masks_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨m, l, good⟩ h
    simp only [ct.open, bind_tc_ok]
    exact (spec_ok _).2 h

@[step] theorem own_masks_spec (W : Words64) (sh : key.Share) (rid : Array U8 64#usize) (fresh : Slice U8) (count : Usize) (rank : Option Usize)
    (hc : count.val ≤ 64) : batch.own_masks sh rid fresh count rank ⦃ r =>
      Option.Rel (fun a c => HoldsN a.1.val.val c.1 ∧ HoldsN a.2.val.val c.2) r
        (if rank.isSome ∧ sh.group.profile.form = .Coarse then coarseMasks sh (bytes rid.val) (bytes fresh.val) count.val else some ([], [])) ⦄ := by
  have M := umax W
  have := nonce_size
  have := core_eq
  have nil : HoldsN [] [] := ⟨fun _ h => (by cases h), rfl⟩
  unfold batch.own_masks
  refine spec_bind (show _ ⦃ (n : Usize) => n.val = if rank.isSome then count.val else 0 ⦄ by cases rank <;> simp) fun n hn => ?_
  have n64 : n.val ≤ 64 := by split at hn <;> omega
  step as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨b, hb⟩
  cases b
  · have c : sh.group.profile.form = .Coarse := by
      cases e : sh.group.profile.form
      · simp [e] at hb
      · rfl
    simp only [Bool.false_eq_true, if_false, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, step_simps]
    refine spec_bind (masks_spec W sh rid fresh n _ _ n64 rfl rfl) ?_
    rintro ⟨g, m, l⟩ h
    have e : coarseMasks sh (bytes rid.val) (bytes fresh.val) n.val = if rank.isSome ∧ sh.group.profile.form = .Coarse then
        coarseMasks sh (bytes rid.val) (bytes fresh.val) count.val else some ([], []) := by
      rw [hn]; cases rank <;> simp [c, coarseMasks]
    rw [← e]
    generalize coarseMasks .. = x at h
    cases g <;> cases x <;> simp at h ⊢
    exact h
  · have c : sh.group.profile.form = .Exact := hb.1 rfl
    simp [c, nil]

end Refine.NunatakCores.Prep
