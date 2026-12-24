import Refine.Serac.Proof.Attempts.Mild
import Refine.SeedEngine.Proof.ListsK
import Refine.SeedEngine.Proof.K.Pack
/-! # The forms of the tags -/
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
open Refine.NunatakCores.Prep (polysAt_drop flat_place)
open Refine.SeedEngine.Proof (dotF_spec dotK_spec pack_spec powers_spec)
open Fips204 (ntt)
variable {r r' : run.Run}

theorem elements_spec (W : Words64) (core : Slice U32) (h2 : core.val.length = 1536) (r2 : Red core.val) :
    attempts.elements core ⦃ x => RedF x.val.val ∧ elsF x.val.val =
      (List.range 256).map (slotF (polysAt 5 [] 0) ((polysAt 6 (core.val.map res) 0).map ntt)) ⦄ := by
  have big := @usize_big
  unfold attempts.elements
  simp only [lift, bind_tc_ok, Array.to_slice_mut, zeroize.Zeroizing.new]
  refine spec_bind (flat_mut W _ 6 (by simp) (by simp)) ?_
  rintro ⟨x, back⟩ ⟨x1, x2⟩
  have : x.length = core.length := by simp only [Slice.length]; rw [h2]; exact x1
  step as ⟨s2, e2⟩
  subst e2
  obtain ⟨b1, b2, b3⟩ := x2 s2 h2 r2
  generalize hv : (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice (back s2) = w
  have ev : w.val = (back s2).val := by rw [← hv, Array.from_slice_val _ _ b1]
  refine spec_bind (Mldsa.vector_ntt_spec w.to_slice 6#usize (by rw [to_slice_val, ev]; exact b2)) ?_
  rintro b ⟨c1, c2, c3, -⟩
  have eb : (w.from_slice b).to_slice.val = b.val := by rw [to_slice_val, Array.from_slice_val _ _ (by simpa using c3)]
  have c2 : Mldsa.vq b.val 6 = (polysAt 6 (s2.val.map res) 0).map ntt := by rw [to_slice_val, ev] at c2; exact c2.trans (congrArg _ b3)
  have z1 : Mldsa.AllRed (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice.val 5 :=
    allUnder_iff.2 ⟨by simp, fun l hl => by rw [to_slice_val, wordAt_zero 5#usize hl]; decide⟩
  have z2 : Mldsa.vq (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice.val 5 = polysAt 5 [] 0 := by
    rw [vq_eq, polysAt]; exact byPlace_congr fun l hl => by rw [to_slice_val, wordAt_zero 5#usize hl]; rfl
  rw [← c2, ← z2]
  refine spec_bind (Pₘ := fun r : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F) => RedF r.val.val ∧ elsF r.val.val =
    (List.range 256).map (slotF (Mldsa.vq (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice.val 5) (Mldsa.vq b.val 6))) ?_
    fun r hr => spec_bind (Mldsa.zeroize_polys_spec _) fun _ _ => (spec_ok _).2 hr
  unfold attempts.elements_loop
  refine index_loop _ (fun i r => r.val.val.length = i ∧ RedF r.val.val ∧ elsF r.val.val = (List.range i).map
    (slotF (Mldsa.vq (Array.repeat 5#usize (Array.repeat 256#usize 0#u32)).to_slice.val 5) (Mldsa.vq b.val 6)))
    _ _ _ _ (by simp) ⟨rfl, by simp [RedF, alloc.vec.Vec.with_capacity], by simp [elsF, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    rw [Keys.slots_val] at hi
    simp only [attempts.elements_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (slot_spec _ _ i z1 (eb ▸ c1) hi) fun f hf => ?_
    rw [eb] at hf
    step as ⟨x, hx⟩
    refine ⟨_, rfl, by dsimp only; rw [hx, List.length_append, h1]; rfl, ?_, ?_⟩
    · dsimp only; rw [hx]; intro y hy
      rcases List.mem_append.1 hy with c | c
      · exact h2 y c
      · rw [List.mem_singleton.1 c]; exact hf.1
    · dsimp only; rw [hx, List.range_succ, List.map_append, ← h3]; simp [elsF, hf.2]
  · intro it it' r e h
    simp only [attempts.elements_loop.body, e, bind_tc_ok]
    rw [Keys.slots_val] at h
    exact (spec_ok _).2 ⟨r, rfl, h.2⟩

/-- The turn of one attempt appends one form for each signer. -/
theorem forms_once (keys : Slice seed_engine.fq.F) (signers : Slice Usize) (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
    (all : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F)) (hk : RedF keys.val) (hs : ∀ j ∈ signers.val, 256 * (j.val + 1) ≤ keys.val.length)
    (hf : forms.val.length = signers.val.length) (hl : ∀ x ∈ forms.val, x.val.length < 128) (h1 : all.val.val.length = 256) (h2 : RedF all.val.val) :
    attempts.residue_tags_loop1_loop0 ⟨0#usize, signers.len⟩ keys signers forms all ⦃ x => x.val.length = forms.val.length ∧
      ∀ v < forms.val.length, ∃ y, (x.val[v]!).val = (forms.val[v]!).val ++ [y] ∧
        IsF y (dot (elsF (chunk keys.val 256 (nats signers.val)[v]!)) (elsF all.val.val)) ⦄ := by
  have big := @usize_big
  have := keys.property
  unfold attempts.residue_tags_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) => x.val.length = forms.val.length ∧
    ∀ v < forms.val.length, if v < k then ∃ y, (x.val[v]!).val = (forms.val[v]!).val ++ [y] ∧
        IsF y (dot (elsF (chunk keys.val 256 (nats signers.val)[v]!)) (elsF all.val.val))
      else x.val[v]! = forms.val[v]!) _ _ _ _ (by simp) ⟨rfl, fun v _ => by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨g1, g2⟩
    have hi : i.val < signers.val.length := by simpa using hi
    simp only [attempts.residue_tags_loop1_loop0.body, e, bind_tc_ok]
    have old := g2 i.val (by omega)
    rw [if_neg (by omega)] at old
    step as ⟨u, back, ex, eb⟩
    have ex' : u = forms.val[i.val]! := by rw [← old, ex, getElem!_pos]
    step as ⟨j, ej⟩
    have ej' : j.val = (nats signers.val)[i.val]! := by rw [nats_get, ej, getElem!_pos]
    have hj := hs j (ej ▸ List.getElem_mem _)
    have := Keys.slots_val
    step as ⟨a, ea⟩
    have ea : a.val = 256 * j.val := by rw [ea, Keys.slots_val]
    step as ⟨s, es, ls⟩
    have hfit : nunatak_cores.key.SLOTS.val ≤ s.val.length := by rw [es, List.length_drop]; omega
    step as ⟨s1, es1, l1⟩
    have e1 : s1.val = chunk keys.val 256 (nats signers.val)[i.val]! := by rw [es1, es, ← ej', ea, Keys.slots_val]; rfl
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (dotF_spec s1 _ (fun y hy => hk y (List.mem_of_mem_drop (List.mem_of_mem_take (e1 ▸ hy))))
      (by rw [deref_val]; exact h2) (by rw [e1, deref_val, h1, ← ej']; simp [chunk]; omega)) fun f hf' => ?_
    have hx : u.val.length < 128 := hl u (by rw [ex', getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    step as ⟨y, ey⟩
    refine ⟨_, rfl, by simp [eb, g1], fun v hv => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    by_cases c : v = i.val
    · subst c
      rw [if_pos (by omega)]
      refine ⟨f, ?_, by rw [e1, deref_val] at hf'; exact hf'⟩
      rw [← ex', ← ey]; simp [g1, hv]
    · rw [show (x.val.set i.val y)[v]! = x.val[v]! by simp [List.getElem?_set_ne (Ne.symm c)]]
      exact (if_congr (by omega) rfl rfl).mp (g2 v hv)
  · rintro it it' x e ⟨g1, g2⟩
    simp only [attempts.residue_tags_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, fun v hv => ?_⟩
    exact (if_pos (by simpa [← hf] using hv)).mp (g2 v hv)
theorem residue_tags_spec (W : Words64) (keys : Slice seed_engine.fq.F) (signers : Slice Usize) (core : Slice U32) (n : ℕ) (hk : RedF keys.val)
    (hs : ∀ j ∈ signers.val, 256 * (j.val + 1) ≤ keys.val.length) (h32 : signers.val.length ≤ 32) (hn : n ≤ 128)
    (h2 : core.val.length = n * 1536) (r2 : Red core.val) :
    attempts.residue_tags keys signers core ⦃ x => x.val.length = signers.val.length ∧ ∀ v (h : v < x.val.length),
      RedF x.val[v].val ∧ elsF x.val[v].val = (List.range n).map fun k => dot (elsF (chunk keys.val 256 (nats signers.val)[v]!))
        ((List.range 256).map (slotF (polysAt 5 [] 0) ((polysAt 6 (core.val.map res) k).map ntt))) ⦄ := by
  have big := @usize_big
  have hC := core_val
  unfold attempts.residue_tags
  step as ⟨count, ec⟩
  have ec : count.val = n := by simp only [ec, Slice.len_val, Slice.length, h2, hC]; omega
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F) =>
    x.val.length = signers.val.length ∧ ∀ y ∈ x.val, y.val = []) ?_ ?_
  · unfold attempts.residue_tags_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) => x.val.length = k ∧ ∀ y ∈ x.val, y.val = [])
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' x hi e ⟨g1, g2⟩
      have hi : i.val < signers.val.length := by simpa using hi
      simp only [attempts.residue_tags_loop0.body, e, bind_tc_ok]
      step as ⟨y, ey⟩
      refine ⟨_, rfl, by simp [ey, g1], fun x hx => ?_⟩
      rcases List.mem_append.1 (ey ▸ hx) with c | c
      exacts [g2 x c, by rw [List.mem_singleton.1 c]; rfl]
    · rintro it it' x e h
      simp only [attempts.residue_tags_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro forms ⟨f1, f2⟩
  unfold attempts.residue_tags_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) =>
    x.val.length = signers.val.length ∧ ∀ v < signers.val.length, RedF (x.val[v]!).val ∧ elsF (x.val[v]!).val = (List.range k).map fun k =>
      dot (elsF (chunk keys.val 256 (nats signers.val)[v]!)) ((List.range 256).map (slotF (polysAt 5 [] 0) ((polysAt 6 (core.val.map res) k).map ntt))))
    _ _ _ _ (by simp) ⟨f1, fun v hv => ?_⟩ ?_ ?_
  · have : (forms.val[v]!).val = [] := f2 _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    simp [this, RedF, elsF, -List.getElem!_eq_getElem?_getD]
  · rintro k it it' x hk' e ⟨g1, g2⟩
    have a2 : (k.val + 1) * 1536 ≤ n * 1536 := Nat.mul_le_mul_right _ (by omega)
    simp only [attempts.residue_tags_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨a1, ea1⟩
    step as ⟨b, eb⟩
    rw [hC] at ea eb
    step as ⟨t, et, lt⟩
    have lt : t.val.length = 1536 := by have : t.val.length = _ := lt; omega
    have ep : polysAt 6 (t.val.map res) 0 = polysAt 6 (core.val.map res) k.val := by
      unfold polysAt
      refine byPlace_congr fun l hl => ?_
      rw [map_res_get, map_res_get, et, List.getElem!_slice _ _ _ _ (by omega)]
      congr 2; omega
    refine spec_bind (elements_spec W t lt fun y hy => r2 y (List.mem_of_mem_drop (List.mem_of_mem_take (by rw [et] at hy; exact hy)))) ?_
    rintro all ⟨s1, s2⟩
    rw [ep] at s2
    refine spec_bind (forms_once keys signers x all hk hs g1 (fun y hy => ?_) (by simpa [elsF] using congrArg List.length s2) s1) ?_
    · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hy
      have := congrArg List.length (g2 v (by omega)).2
      rw [getElem!_pos x.val _ hv] at this
      simp only [elsF, List.length_map, List.length_range] at this
      omega
    rintro x' ⟨j1, j2⟩
    refine (spec_ok _).2 ⟨_, rfl, j1.trans g1, fun v hv => ?_⟩
    obtain ⟨y, y1, y2⟩ := j2 v (by omega)
    obtain ⟨g5, g6⟩ := g2 v hv
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_append.1 (y1 ▸ hz) with d | d
      exacts [g5 z d, by rw [List.mem_singleton.1 d]; exact y2.1]
    · rw [y1, List.range_succ (n := k.val), List.map_append, ← g6, List.map_singleton, ← s2, ← y2.2]; simp [elsF]
  · rintro it it' x e ⟨g1, g2⟩
    simp only [attempts.residue_tags_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, fun v hv => ?_⟩
    have := g2 v (by omega)
    rwa [getElem!_pos x.val _ hv, ec] at this

/-- Element i of attempt k. -/
def element (V : List (List K)) (k i : ℕ) : K := ∑ a ∈ Finset.range 256, gen ^ a * (V.flatMap (chunk · 1536 k))[256 * i + a]!
theorem packed_spec (W : Words64) {m : ℕ} (e : seed_engine.small.Small) (w : Slice Wire) (count : Usize) {V : List (List K)} (he : IsSmall e m)
    (hw : w.val.length = 4) (hc : count.val ≤ 128) (h : (w.val.mapM fun w => do planes m (← point w)) r = some (.ok V, r'))
    (hV : ∀ v ∈ V, v.length = count.val * 1536) :
    attempts.packed r e w count ⦃ x => elsK x.val.val = (List.range (24 * count.val)).map fun i => element V (i / 24) (i % 24) ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have f := mapM_reads (fun w _ => (reads_point w).then (reads_planes m)) h
  have lV : V.length = 4 := f.length_eq.symm.trans hw
  unfold attempts.packed
  refine spec_bind (powers_spec e he) fun z hz => ?_
  step as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨i1, hi1⟩
  unfold attempts.packed_loop
  refine index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) =>
    elsK x.val.val = (List.range k).map fun i => element V (i / 24) (i % 24)) _ _ _ _ (by simp) (by simp [elsK, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' x hk en hx
    have lx : x.val.val.length = k.val := by simpa [elsK] using congrArg List.length hx
    simp only [attempts.packed_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨w1, e3⟩
    have d4 : a2.val < V.length := by omega
    obtain ⟨y, hy, hp⟩ := (reads_point _).bind (List.forall₂_iff_get.1 f |>.2 a2.val (by omega) d4)
    obtain ⟨v, ev, lv, -, ey⟩ := planes_some hp
    simp only [List.get_eq_getElem, ← e3] at hy ey
    have ly : y.2 = count.val * 1536 := by rw [← hV _ (List.getElem_mem d4), ey]; simp [lanesOf]
    rw [bits_eq hy ev, bind_tc_ok]
    step as ⟨a3, e4⟩
    step as ⟨a4, e5⟩
    step as ⟨a5, e6⟩
    step as ⟨a6, e7⟩
    step as ⟨a7, e8⟩
    step as ⟨a8, e9⟩
    have wy : (y.2 + 63) / 64 = a3.val := by omega
    have dm := he.1
    refine spec_bind (pack_spec z e.m v.deref a3 a8 he.1 hz (by rw [he.2.1]; rcases dm with h | h | h <;> omega) he.2.1.le
      (by rw [deref_val, lv, he.2.1, wy]) (by omega)) fun k' hk' => ?_
    step as ⟨x', ex⟩
    refine ⟨_, rfl, ?_⟩
    show elsK x'.val = _
    rw [ex, elsK, List.map_append, show x.val.val.map elK = _ from hx, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hk',
      Finset.filter_true_of_mem fun t ht => by have := Finset.mem_range.1 ht; omega]
    refine congrArg (fun u => _ ++ [u]) (Finset.sum_congr rfl fun t ht => ?_)
    have ht := Finset.mem_range.1 ht
    have b1 : (k.val / 24 + 1) * 1536 ≤ count.val * 1536 := Nat.mul_le_mul_right _ (by omega)
    have d1 : (256 * (k.val % 24) + t) / 1536 = a2.val := by omega
    rw [(flat_place (chunk · 1536 (k.val / 24)) 1536 V fun a ha => by simp [chunk, hV a ha]; omega).2 _ (by omega) (by norm_num)]
    simp only [d1, ey, chunk, lanesOf, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
    rw [if_pos (by omega), List.getElem?_range (by omega), deref_val, he.2.1, wy]
    simp only [Option.map_some, Option.getD_some, Batch.bitK]
    rw [show 1536 * (k.val / 24) + (256 * (k.val % 24) + t) % 1536 = 64 * a8.val + t by omega]
  · intro it it' x en hx
    simp only [attempts.packed_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hi1 ▸ hx⟩
theorem bit_tags_spec (key all : Slice seed_engine.k.K) {n : ℕ} {E : ℕ → ℕ → K} (hk : key.val.length = 24) (hn : n ≤ 128)
    (h : elsK all.val = (List.range (24 * n)).map fun i => E (i / 24) (i % 24)) :
    attempts.bit_tags key all ⦃ x => elsK x.val = (List.range n).map fun k => dot (elsK key.val) ((List.range 24).map (E k)) ⦄ := by
  have big := @usize_big
  have la : all.val.length = 24 * n := by simpa [elsK] using congrArg List.length h
  unfold attempts.bit_tags
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = n := by simp only [e3, Slice.len_val, Slice.length, la]; omega
  unfold attempts.bit_tags_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec seed_engine.k.K) =>
    elsK x.val = (List.range k).map fun k => dot (elsK key.val) ((List.range 24).map (E k))) _ _ _ _ (by simp)
    (by simp [elsK, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' x hk' en hx
    have lx : x.val.length = k.val := by simpa [elsK] using congrArg List.length hx
    simp only [attempts.bit_tags_loop.body, en, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨s, es, ls⟩
    have : 24 ≤ s.val.length := by rw [es, List.length_drop]; omega
    step as ⟨s1, es1, l1⟩
    have l1 : s1.val.length = 24 := by simpa using l1
    refine spec_bind (dotK_spec key s1 (by omega)) fun d hd => ?_
    step as ⟨x', ex⟩
    refine ⟨_, rfl, ?_⟩
    have : elsK s1.val = (List.range 24).map (E k.val) := by
      rw [es1, es, List.slice, elsK, List.map_take, List.map_drop, List.map_drop, show all.val.map elK = _ from h]
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      have : j < 24 := by simpa using h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      congr 1 <;> omega
    rw [ex, elsK, List.map_append, show x.val.map elK = _ from hx, List.range_succ (n := k.val), List.map_append, List.map_singleton, List.map_singleton, hd, this]
  · intro it it' x en hx
    simp only [attempts.bit_tags_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e3 ▸ hx⟩

end Refine.Serac.Proof.Step
