import Refine.SeedEngineFirm.Proof.Crew.Pieces
import Refine.SeedEngineFirm.Proof.Crew.Search
import Refine.SeedEngineFirm.Proof.Sweep.Tables
/-! # Sums of pieces -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Crew
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)
open Fips204.Keccak (readByte)
open Refine.Mldsa (read)
open Start Reader
open seed_engine.firm.crew (Pieces Wanted)
variable {σ β : Type}

theorem at_mem' {T : Type} [Inhabited T] {l : List T} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by rw [getElem!_pos l i h]; exact List.getElem_mem h
/-- A loop over the groups of four items. -/
theorem group_loop (W : Words64) (all : Slice Usize) (hl : all.val.length < 2 ^ 40) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : List ℕ → σ → Prop)
    (post : β → Prop) (c : Usize) (hc : c.val = (all.val.length + 3) / 4) (s : σ) (h0 : I [] s)
    (hs : ∀ (k : Usize) it it' x l these, nextOf it = ok (some k, it') → firm.crew.group all k = ok these → these.val.length ≤ 4 → (∀ a ∈ these.val, a ∈ all.val) →
      I l x → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ I (l ++ nats these.val) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → I (nats all.val) x → body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, c⟩, s) ⦃ post ⦄ := by
  have := umax W
  have h4 := lanes_val
  refine index_loop body (fun k x => I (nats (all.val.take (4 * k))) x) post _ c s (by simp) h0 ?_ fun it it' x e h =>
    hd it it' x e (by rwa [List.take_of_length_le (by omega)] at h)
  intro k it it' x hk e h
  have g : firm.crew.group all k ⦃ r => r.val = (all.val.drop (4 * k.val)).take 4 ⦄ := by
    unfold firm.crew.group
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨z, hz⟩
    have ez : z.val = min all.val.length (4 * (k.val + 1)) := by scalar_tac
    step as ⟨r, hr, _⟩
    rw [hr, List.slice, ha, h4, List.take_eq_take_iff, List.length_drop]; omega
  obtain ⟨these, e1, e2⟩ := spec_imp_exists g
  rw [Nat.mul_succ, List.take_add, nats_append, ← e2]
  exact hs k it it' x _ these e e1 (by rw [e2]; exact List.length_take_le ..) (fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take (e2 ▸ ha))) h
/-- The sum of g i over the items i that h sends to j. -/
def hits (l : List ℕ) (h : ℕ → ℕ) (g : ℕ → K) (j : ℕ) : K := (l.map fun i => if h i = j then g i else 0).sum
theorem hits_append (a b : List ℕ) (h g j) : hits (a ++ b) h g j = hits a h g j + hits b h g j := by simp [hits]
/-- The elements of a list. -/
abbrev Sums (l : List k.K) (n : ℕ) (u : ℕ → K) : Prop := Cells (elK · = ·) l n u
/-- A loop that adds lane i to the sum at the place of item i. -/
theorem scatter_loop (p : Pieces) (which : Slice Usize) (h4 : which.val.length ≤ 4) (h : ℕ → ℕ) (g : ℕ → K) {n u} (sum : Slice k.K) (h0 : Sums sum.val n u)
    (hg : ∀ l < which.val.length, kOf (read (readByte (side p.states l)) 0 32) = g (nats which.val)[l]!)
    (body : Span × Slice k.K → Result (ControlFlow (Span × Slice k.K) (Slice k.K)))
    (hs : ∀ (i : Usize) it it' x, i.val < which.val.length → nextOf it = ok (some i, it') → ∃ a : Usize, a.val = h (nats which.val)[i.val]! ∧ a.val < n ∧
      body (it, x) = do let (y, back) ← Slice.index_mut_usize x a; let z ← Pieces.add p i y; ok (cont (it', back z)))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, which.len⟩, sum) ⦃ r => Sums r.val n fun j => u j + hits (nats which.val) h g j ⦄ := by
  refine index_loop body (fun i (x : Slice k.K) => Sums x.val n fun j => u j + hits ((nats which.val).take i) h g j) _ _ _ _ (by simp)
    (by simpa [hits] using h0) ?_ fun it it' x e k => by rw [hd it it' x e]; exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at k⟩
  intro i it it' x hi e k
  have hi : i.val < which.val.length := by simpa using hi
  obtain ⟨a, a1, a2, a3⟩ := hs i it it' x hi e
  have := k.1
  rw [a3]
  step as ⟨y, back, hy, hback⟩
  step with add_spec p i y (by omega) as ⟨z, hz⟩
  refine ⟨_, rfl, by simp [hback, k.1], fun j hj => ?_⟩
  simp only [take_next (show i.val < (nats which.val).length by rwa [nats_length]), hits_append, ← add_assoc, ← k.2 j hj, hback, Slice.set_val_eq]
  rw [hits, List.map_singleton, List.sum_singleton, ← a1]
  split <;> rename_i c
  · subst c; rw [getElem!_pos _ _ (by simpa using by omega), List.getElem_set_self, hz, hg _ hi, hy, getElem!_pos x.val _ (by omega)]
  · simp [List.getElem!_eq_getElem?_getD, c]
theorem add_all_spec (p : Pieces) (which : Slice Usize) (h4 : which.val.length ≤ 4) (g : ℕ → K) {n u} (sum : Slice k.K) (h0 : Sums sum.val n u)
    (hn : ∀ i ∈ which.val, i.val < n) (hg : ∀ l < which.val.length, kOf (read (readByte (side p.states l)) 0 32) = g (nats which.val)[l]!) :
    Pieces.add_all p which sum ⦃ r => Sums r.val n fun j => u j + hits (nats which.val) id g j ⦄ := by
  unfold Pieces.add_all Pieces.add_all_loop
  refine scatter_loop p which h4 id g sum h0 hg _ (fun i it it' y lt e => ⟨which.val[i.val]!, nats_bang .., hn _ (at_mem' lt), ?_⟩) fun it it' y e => ?_
  · simp only [Pieces.add_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at which i lt]
  · simp [Pieces.add_all_loop.body, e]
variable {nm : Bytes}
theorem spread_spec (W : Words64) (p : Pieces) (l : Usize) (sets : Slice U32) (into : Slice Usize) (sum : Slice k.K) {n seed U u} (hp : Ready p nm)
    (ht : Took p nm n seed U) (hl : l.val < n) (h4 : n ≤ 4) (hi : ∀ i ∈ into.val, i.val < sets.val.length) (hn : into.val.length < 2 ^ 40)
    (h0 : Sums sum.val sets.val.length u) : Pieces.spread p l sets into sum ⦃ q r => (Ready q nm ∧ Took q nm n seed U) ∧
      Sums r.val sets.val.length fun j => u j + hits (nats into.val) id (fun i => piece nm (seed l.val) (U l.val) (nats sets.val)[i]!) j ⦄ := by
  unfold Pieces.spread Pieces.spread_loop
  have := lanes_val
  step as ⟨c, hc⟩
  refine group_loop W into hn _ (fun L (x : Pieces × Slice k.K) => (Ready x.1 nm ∧ Took x.1 nm n seed U) ∧
    Sums x.2.val sets.val.length fun j => u j + hits L id (fun i => piece nm (seed l.val) (U l.val) (nats sets.val)[i]!) j) _ c (by simp [hc, this]) _
    ⟨⟨hp, ht⟩, by simpa [hits] using h0⟩ ?_ ?_
  · rintro k it it' ⟨q, x⟩ L which e g w4 sub ⟨⟨k1, k2⟩, k3⟩
    simp only [Pieces.spread_loop.body, e, g, bind_tc_ok, uncurry_apply_pair]
    step with make_spec q (some l) sets which k1 k2 w4 (fun i m => hi i (sub i m)) (by simp; omega) as ⟨q1, m1, m2, m3⟩
    step with add_all_spec q1 which w4 (fun i => piece nm (seed l.val) (U l.val) (nats sets.val)[i]!) x k3 (fun i m => hi i (sub i m))
      (fun i lt => m3 i lt _ rfl hl) as ⟨r, hr⟩
    exact ⟨_, rfl, m1, m2, by simpa only [hits_append, add_assoc] using hr⟩
  · rintro it it' ⟨q, x⟩ e k
    simp only [Pieces.spread_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k.1.1, k.1.2, k.2⟩
/-- The piece of held set number i for the set B, if they are apart. -/
def term (k : keys.Keys) (nm : Bytes) (B i : ℕ) : K :=
  if (nats k.sets.val)[i]! &&& B = 0 then piece nm (keyList k.seeds)[i]! (nats k.sets.val)[i]! B else 0
/-- The rows mark the members of the sets, and the room is ready. -/
def Wants (w : Wanted) (n : ℕ) (sets : List U32) : Prop := w.met.val.length = (sets.length + 63) / 64 ∧ w.into = alloc.vec.Vec.new Usize ∧
  Marks w.holds.val n ((sets.length + 63) / 64) fun u j => decide (j < sets.length) && (sets[j]!).val.testBit u
theorem add_spec' (W : Words64) (w : Wanted) (k : keys.Keys) (p : Pieces) (these : Slice Usize) (sets : Slice U32) (sum : Slice seed_engine.k.K) {u} (hk : Keyed k)
    (hw : Wants w k.terms.n.val sets.val) (hp : Ready p nm) (h4 : these.val.length ≤ 4) (hl : ∀ l ∈ these.val, l.val < k.sets.val.length)
    (ht : Took p nm these.val.length (fun l => (keyList k.seeds)[(nats these.val)[l]!]!) fun l => (nats k.sets.val)[(nats these.val)[l]!]!)
    (hn : sets.val.length < 2 ^ 40) (h0 : Sums sum.val sets.val.length u) : Wanted.add w k p these sets sum ⦃ w' q r => Wants w' k.terms.n.val sets.val ∧ Ready q nm ∧
      Sums r.val sets.val.length fun j => u j + ((nats these.val).map (term k nm (nats sets.val)[j]!)).sum ⦄ := by
  unfold Wanted.add Wanted.add_loop
  refine index_loop _ (fun i (x : Wanted × Pieces × Slice seed_engine.k.K) => Wants x.1 k.terms.n.val sets.val ∧ (Ready x.2.1 nm ∧
    Took x.2.1 nm these.val.length (fun l => (keyList k.seeds)[(nats these.val)[l]!]!) fun l => (nats k.sets.val)[(nats these.val)[l]!]!) ∧
    Sums x.2.2.val sets.val.length fun j => u j + (((nats these.val).take i).map (term k nm (nats sets.val)[j]!)).sum) _ _ _ _ (by simp)
    ⟨hw, ⟨hp, ht⟩, by simpa using h0⟩ ?_ ?_
  · rintro l it it' ⟨v, q, x⟩ lt e ⟨⟨k1, k2, k3⟩, ⟨k4, k5⟩, k6⟩
    dsimp only at k1 k2 k3 k4 k5 k6
    have lt : l.val < these.val.length := by simpa using lt
    have lo := hl _ (at_mem' lt)
    simp only [Wanted.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at these l lt, alloc.vec.Vec.index_slice_index, vec_at k.sets _ lo, Std.lift,
      alloc.vec.Vec.deref_mut, k2, alloc.vec.Vec.clear]
    have eU : (k.sets.val[(these.val[l.val]!).val]!).val = (nats k.sets.val)[(nats these.val)[l.val]!]! := by rw [nats_bang, nats_bang]
    have hU := hk.sets.2 _ (List.mem_map_of_mem (at_mem' lo))
    step with meet_spec v.holds.deref _ v.met.slice (by rw [deref_val]; exact k1 ▸ k3) hU as ⟨m, m1, m2⟩
    step with free_spec W (alloc.vec.Vec.deref ⟨m⟩) sets.len (by simpa using hn) (by simpa [m1] using (show v.met.slice.val.length = _ from k1)) as ⟨f, f1, f2⟩
    have fl (i) (hi : i ∈ nats f.val) : i < sets.val.length := by simpa using ((f2 i).1 hi).1
    step with spread_spec W q l sets f.deref x k4 k5 lt h4 (fun i hi => fl _ (List.mem_map_of_mem (by simpa using hi)))
      (by have := few_items f1 fl; rw [nats_length] at this; simp; omega) k6 as ⟨q1, r, r1, r2, r3⟩
    refine ⟨_, rfl, ⟨m1.trans k1, rfl, k3⟩, r1, r2, r3.1, fun j hj => (r3.2 j hj).trans ?_⟩
    simp only [take_next (show l.val < (nats these.val).length by rwa [nats_length]), List.map_append, List.sum_append, add_assoc, List.map_singleton,
      List.sum_singleton, hits, deref_val, id]
    congr 2
    rw [← List.sum_toFinset _ f1, sum_ite_eq', term]
    refine if_congr ?_ rfl rfl
    rw [List.mem_toFinset, f2, deref_val, vec_mk_val, ← Bool.not_eq_true, m2, eU, ← nats_bang sets.val]
    simp only [Slice.len_val, Slice.length, hj, true_and, decide_true, Bool.true_and, not_exists, not_and]
    refine ⟨fun h => Nat.zero_of_testBit_eq_false fun i => ?_, fun h i a b => ?_⟩
    · simpa [Nat.testBit_and] using h i
    · have := congrArg (·.testBit i) h
      simp only [Nat.testBit_and, a, b, Nat.zero_testBit] at this
      cases this
  · rintro it it' ⟨v, q, x⟩ e ⟨k1, k2, k3⟩
    simp only [Wanted.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1, k2.1, by rwa [List.take_of_length_le (by simp)] at k3⟩
theorem sums_spec (W : Words64) (k : keys.Keys) (kid : Array U8 64#usize) (sets : Slice U32) (hk : Keyed k) (hn : sets.val.length < 2 ^ 40) :
    firm.crew.sums k kid sets ⦃ r => keyList r = (nats sets.val).map (setKey k (bytes kid.val)) ⦄ := by
  unfold firm.crew.sums
  have := lanes_val
  have ls := hk.sets.1
  step with rows_spec k.terms.n sets (by have := (sizes hk.valid).1; omega) as ⟨holds, hh⟩
  step as ⟨w, hw⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl w as ⟨met, hm⟩
  step with new_spec k kid as ⟨p, hp⟩
  step with fromElem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO rfl sets.len as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
  generalize hnm : digest "seed-engine/firm-key-name" (bytes k.«name».val ++ bytes kid.val) = nm at hp
  have all : Wanted.add_all ⟨holds, met, alloc.vec.Vec.new Usize⟩ k p sets v.slice ⦃ _ _ r =>
      Sums r.val sets.val.length fun j => ((List.range k.sets.val.length).map (term k nm (nats sets.val)[j]!)).sum ⦄ := by
    unfold Wanted.add_all Wanted.add_all_loop
    step with places_spec k.sets.len as ⟨all, ha⟩
    have la : all.val.length = k.sets.val.length := by rw [← nats_length, ha]; simp
    step as ⟨c, hc⟩
    refine group_loop W all.deref (by simp; omega) _ (fun L (x : Wanted × Pieces × Slice seed_engine.k.K) => Wants x.1 k.terms.n.val sets.val ∧ Ready x.2.1 nm ∧
      Sums x.2.2.val sets.val.length fun j => (L.map (term k nm (nats sets.val)[j]!)).sum) _ c (by simp [hc, this]) _
      ⟨⟨by simp [hm, hw], rfl, hh⟩, hp, by rw [show v.slice.val = _ from hv]; simpa using Cells.fill (Is := (elK · = ·)) elK_zero _⟩ ?_ ?_
    · rintro i it it' ⟨w1, q, x⟩ L these e g t4 sub ⟨k1, k2, k3⟩
      have hl (l) (m : l ∈ these.val) : l.val < k.sets.val.length := by
        have : l.val ∈ nats all.val := List.mem_map_of_mem (by simpa using sub l m)
        simpa [ha] using this
      simp only [Wanted.add_all_loop.body, e, g, bind_tc_ok, uncurry_apply_pair]
      step with take_spec q k these k2 t4 hl hk.seeds as ⟨q1, t1, t2⟩
      step with add_spec' W w1 k q1 these sets x hk k1 t1 t4 hl t2 hn k3 as ⟨w2, q2, r, r1, r2, r3⟩
      exact ⟨_, rfl, r1, r2, by simpa only [List.map_append, List.sum_append] using r3⟩
    · rintro it it' ⟨w1, q, x⟩ e ⟨-, -, k3⟩
      simp only [Wanted.add_all_loop.body, e, bind_tc_ok]
      simp only [deref_val, ha, vec_len_val] at k3
      exact (spec_ok _).2 ⟨_, rfl, k3⟩
  step with all as ⟨_, _, s, hs⟩
  unfold firm.crew.encoded firm.crew.encoded_loop
  step with fromElem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) _ (array_clone _) (alloc.vec.Vec.deref ⟨s⟩).len as ⟨out, ho⟩
  refine cells_loop (Is := fun _ _ => True) (Is' := fun a y => bytes a.val = y) (n := sets.val.length) (u := fun _ => ()) (fun j => setKey k (bytes kid.val) (nats sets.val)[j]!)
    (fun x : alloc.vec.Vec (Array U8 32#usize) => x.val) (fun _ _ => True) _ _ _ _ (by simpa using hs.1) ⟨by simpa [ho] using hs.1, by simp⟩ trivial ?_ ?_
  · intro i it it' x hi e lx _ _
    simp only [firm.crew.encoded_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at _ i (show i.val < (alloc.vec.Vec.deref ⟨s⟩).val.length by simpa [hs.1])]
    step with key_spec as ⟨a, ea⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, a, rfl, by simp [hb], ?_⟩
    rw [ea, deref_val, vec_mk_val, hs.2 _ hi, setKey, overMissing, sum_filter, Finset.sum_range_list, ← hnm]
    simp only [one_mul]; rfl
  · intro it it' x e h _
    simp only [firm.crew.encoded_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (map_of_get h.1 h.2).trans (List.ext_getElem (by simp) fun i a b => ?_)⟩
    simp only [List.getElem_map, List.getElem_range, getElem!_pos (nats sets.val) i (by simpa using b)]

end Refine.SeedEngineFirm.Proof.Crew
