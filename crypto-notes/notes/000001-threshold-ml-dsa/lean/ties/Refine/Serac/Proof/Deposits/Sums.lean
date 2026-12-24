import Refine.Serac.Proof.Deposits.Send
/-! # The sums of deposits -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

/-- The part of each message that holds the item from byte a on. -/
def cutAt (all : List Bytes) (a : ℕ) (n : ℕ × ℕ) : List Bytes := all.map fun m => (m.drop a).take (bothBytes n)

theorem sum_spec (W : Words64) (t : Usize) (y : deposits.Places) (all : Slice (alloc.vec.Vec U8)) (a : Usize) (ht : t.val ≤ 32)
    (ha : a.val < 2 ^ 40) (hl : ∀ m ∈ all.val, a.val + bothBytes ((lotOf y).sizes t.val) ≤ m.val.length) :
    deposits.sum t y all a ⦃ r => Matches IsBoth r (orElse .Malformed ((Both.zeros ((lotOf y).sizes t.val)).sum ((lotOf y).sizes t.val)
      (cutAt (strings all.val) a.val ((lotOf y).sizes t.val)))) ⦄ := by
  have big := Take.usize_max W
  unfold deposits.sum
  refine spec_bind (sizes_spec y t ht) ?_
  rintro ⟨p, k⟩ hn
  refine spec_bind (zeros_spec p k) fun x ⟨hx, ex⟩ => spec_bind (placeBytes_spec W y t ht) fun len hlen => ?_
  dsimp only at hn
  rw [hn] at hx ex
  have small : ((lotOf y).sizes t.val).1 ≤ 256 ∧ ((lotOf y).sizes t.val).2 ≤ 256 := by
    cases y <;> simp only [lotOf, Lot.sizes] <;> omega
  generalize (lotOf y).sizes t.val = n at *
  have : bothBytes n ≤ 2 ^ 20 := by rw [bothBytes]; omega
  unfold deposits.sum_loop
  refine spec_bind (index_loop _ (fun j (s : deposits.Both × Bool) => Summed (.zeros n) n ((cutAt (strings all.val) a.val n).take j) s.1 s.2)
    (fun s => Summed (.zeros n) n (cutAt (strings all.val) a.val n) s.1 s.2) _ _ _ (by simp) (ex ▸ Summed.start hx) ?_ ?_) ?_
  · rintro j it it' ⟨o, good⟩ hj en I
    have hj : j.val < all.val.length := by simpa using hj
    have := hl _ (List.getElem_mem hj)
    simp only [deposits.sum_loop.body, en, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec all j hj) ?_
    rintro _ rfl
    step as ⟨i, hi⟩
    step as ⟨s, hs, _⟩
    refine spec_bind (addBoth_spec W o s I.1 (by omega) (by omega)) ?_
    rintro ⟨r, o'⟩ hr
    refine spec_bind (I.step hr) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [cutAt, strings] using hj)]
    convert hb using 3
    simp [cutAt, strings, hs, List.slice, bytes, hi, hlen]
  · rintro it it' ⟨o, good⟩ en I
    simp only [deposits.sum_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [cutAt, strings])] at I⟩
  rintro ⟨o, good⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  split at h2
  · obtain ⟨rfl, h2⟩ := h2
    exact (spec_ok _).2 (Take.accept ‹_› ⟨h1.2.2, h2⟩)
  · subst h2
    exact (spec_ok _).2 (Take.refuse ‹_›)

/-- The vector v holds the sums o, or the flag says that one was refused. -/
def Gathered (o : Option (List Both)) (v : alloc.vec.Vec deposits.Both) (good : Bool) : Prop := match o with
  | some l => good = true ∧ List.Forall₂ IsBoth v.val l
  | none => good = false
theorem mapM_next {α β : Type} (g : α × ℕ → Option β) (l : List α) {k : ℕ} (h : k < l.length) :
    (l.zipIdx.take (k + 1)).mapM g = ((l.zipIdx.take k).mapM g).bind fun m => (g (l[k], k)).map fun x => m ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.mapM_append]
  cases List.mapM g _ <;> simp
  cases g _ <;> simp
theorem gather {o : Option (List Both)} {z : Option Both} {v good r} (h : Gathered o v good) (hv : v.val.length < 2 ^ 20)
    (hr : Matches IsBoth r (orElse .Malformed z)) : (match r with
      | .Ok x => do let v' ← alloc.vec.Vec.push v x; ok (v', good)
      | .Err _ => ok (v, false) : Result _)
      ⦃ s => s.1.val.length ≤ v.val.length + 1 ∧ Gathered (o.bind fun m => z.map fun x => m ++ [x]) s.1 s.2 ⦄ := by
  obtain ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, hx⟩ := Take.cases hr
  · exact (spec_ok _).2 ⟨by simp, by cases o <;> rfl⟩
  · dsimp only
    step as ⟨v', hv'⟩
    refine ⟨by simp [hv'], ?_⟩
    cases o with
    | none => exact h
    | some l => exact ⟨h.1, hv' ▸ List.rel_append h.2 (.cons hx .nil)⟩
theorem placeBytes_le (y : deposits.Places) {t : ℕ} (ht : t ≤ 32) : bothBytes ((lotOf y).sizes t) ≤ 2 ^ 14 := by
  cases y <;> simp only [lotOf, Lot.sizes, bothBytes] <;> omega
/-- The bytes of the items before number y. -/
def before (sizes : List (ℕ × ℕ)) (y : ℕ) : ℕ := ((sizes.take y).map bothBytes).sum
theorem before_next (sizes : List (ℕ × ℕ)) {y : ℕ} (h : y < sizes.length) : before sizes (y + 1) = before sizes y + bothBytes sizes[y] := by
  rw [before, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; simp [before]
theorem before_le (sizes : List (ℕ × ℕ)) (y : ℕ) : before sizes y ≤ (sizes.map bothBytes).sum := by
  conv_rhs => rw [← List.take_append_drop y sizes, List.map_append, List.sum_append]
  exact Nat.le_add_right ..

theorem sums_loop (W : Words64) (t : Usize) (first : Option deposits.Places) (each : deposits.Places) (n : Usize)
    (all : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec deposits.Both) (sizes : List (ℕ × ℕ)) (ht : t.val ≤ 32) (ho : out.val = [])
    (hn : n.val = sizes.length) (hn' : n.val ≤ 1025) (hs : (sizes.map bothBytes).sum < 2 ^ 30)
    (at' : ∀ y (h : y < sizes.length), sizes[y] = (lotOf (if y = 0 then first.getD each else each)).sizes t.val)
    (hl : ∀ m ∈ all.val, m.val.length = (sizes.map bothBytes).sum) :
    deposits.sums_loop1 ⟨0#usize, n⟩ t first each all out 0#usize true ⦃ s => Gathered (sizes.zipIdx.mapM fun x =>
      (Both.zeros x.1).sum x.1 (cutAt (strings all.val) (before sizes x.2) x.1)) s.1 s.2 ⦄ := by
  have big := Take.usize_max W
  generalize hg : (fun x : (ℕ × ℕ) × ℕ => (Both.zeros x.1).sum x.1 (cutAt (strings all.val) (before sizes x.2) x.1)) = g
  unfold deposits.sums_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec deposits.Both × Usize × Bool) => s.2.1.val = before sizes k ∧ s.1.val.length ≤ k ∧
    Gathered ((sizes.zipIdx.take k).mapM g) s.1 s.2.2) _ _ _ _ (by simp) ⟨by simp [before], by simp [ho], by simp [Gathered, ho]⟩ ?_ ?_
  · rintro y it it' ⟨v, a, good⟩ hy en ⟨ha, l0, J⟩
    have hy' : y.val < sizes.length := hn ▸ hy
    dsimp only at ha l0 J
    have n1 := before_next sizes hy'
    have m1 := before_le sizes (y.val + 1)
    simp only [deposits.sums_loop1.body, en, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => (lotOf r).sizes t.val = sizes[y.val]) ?_ fun p hp => ?_
    · rw [at' _ hy']
      split
      · rw [if_pos (by scalar_tac)]; cases first <;> simp [core.option.Option.unwrap_or]
      · rw [if_neg (by scalar_tac)]; simp
    refine spec_bind (sum_spec W t p all a ht (by omega) fun m hm => by rw [hl m hm, hp]; omega) fun r hr => ?_
    rw [hp, ha] at hr
    refine spec_bind (gather J (by omega) hr) ?_
    rintro ⟨v', good'⟩ ⟨l1, J'⟩
    refine spec_bind (placeBytes_spec W p t ht) fun i hi => ?_
    rw [hp] at hi
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by dsimp only; omega, by dsimp only at l1 ⊢; omega, ?_⟩
    subst hg
    rw [mapM_next _ sizes hy']
    exact J'
  · rintro it it' ⟨v, a, good⟩ en ⟨_, _, J⟩
    simp only [deposits.sums_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hn])] at J⟩

theorem lengths_loop (all : Slice (alloc.vec.Vec U8)) (len : Usize) :
    deposits.sums_loop0 ⟨0#usize, all.len⟩ all true len ⦃ r => (r = true ↔ ∀ m ∈ all.val, m.val.length = len.val) ⦄ := by
  unfold deposits.sums_loop0
  refine spec_mono (all_loop _ (fun i => ∀ x ∈ all.val[i]?, x.val.length = len.val) _ _ _ (by simp) ?_ ?_) fun good hg => ?_
  · intro i it it' x _ hi e
    have hi : i.val < all.val.length := by simpa using hi
    simp only [deposits.sums_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by simp [hi, hv, UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [deposits.sums_loop0.body, e]
  rw [hg]
  refine ⟨fun h m hm => ?_, fun h => ⟨rfl, fun j _ _ x hx => h _ (List.mem_of_getElem? hx)⟩⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  exact h.2 j (by simp) (by simpa using hj) _ (by simp [hj])

theorem sums_spec (W : Words64) (t : Usize) (first : Option deposits.Places) (each : deposits.Places) (count : Usize)
    (all : Slice (alloc.vec.Vec U8)) (ht : t.val ≤ 32) (hc : count.val ≤ 1024) :
    deposits.sums t first each count all ⦃ r => Matches (fun v l => List.Forall₂ IsBoth v.val l) r (orElse .Malformed
      (summed ((first.toList ++ List.replicate count.val each).map fun y => (lotOf y).sizes t.val) (strings all.val))) ⦄ := by
  have big := Take.usize_max W
  generalize hP : ((first.toList ++ List.replicate count.val each).map fun y => (lotOf y).sizes t.val) = sizes
  have lP : sizes.length = count.val + first.isSome.toNat := by rw [← hP]; cases first <;> simp
  have at' : ∀ y (h : y < sizes.length), sizes[y] = (lotOf (if y = 0 then first.getD each else each)).sizes t.val := by
    subst hP
    intro y h
    cases first with
    | none => simp
    | some x => cases y <;> simp
  unfold deposits.sums
  step as ⟨_, _⟩
  refine spec_bind (Pₘ := fun r : Usize => r.val = (first.toList.map fun y => bothBytes ((lotOf y).sizes t.val)).sum ∧ r.val ≤ 2 ^ 14) ?_
    fun i1 ⟨h1, h1'⟩ => ?_
  · cases first with
    | none => simp
    | some x => exact spec_mono (placeBytes_spec W x t ht) fun r hr => ⟨by simpa using hr, hr ▸ placeBytes_le x ht⟩
  refine spec_bind (placeBytes_spec W each t ht) fun i2 h2 => ?_
  have : count.val * i2.val ≤ 1024 * 2 ^ 14 := Nat.mul_le_mul hc (h2 ▸ placeBytes_le each ht)
  step as ⟨i3, h3⟩
  step as ⟨len, hlen⟩
  have total : (sizes.map bothBytes).sum = len.val := by simp [← hP, hlen, h1, h3, h2, Function.comp_def]
  refine spec_bind (lengths_loop all len) fun good hg => ?_
  have hg' : good = true ↔ ∀ m ∈ strings all.val, m.length = (sizes.map bothBytes).sum := by simp [hg, total, strings, bytes]
  split
  swap
  · exact (spec_ok _).2 (Take.refuse (if_neg fun c => ‹¬ _› (hg'.2 c)))
  have hl := hg.1 ‹_›
  rw [show summed _ _ = _ from if_pos (hg'.1 ‹_›)]
  step as ⟨b, hb⟩
  have hb : b.val = first.isSome.toNat := by rw [hb]
  have := first.isSome.toNat_le
  step as ⟨n, hn⟩
  refine spec_bind (sums_loop W t first each n all _ sizes ht (by simp) (by omega) (by omega) (by omega) at' (total ▸ hl)) ?_
  rintro ⟨v, good⟩ J
  unfold Gathered at J
  dsimp only at J
  split at J
  · obtain ⟨rfl, J⟩ := J
    exact (spec_ok _).2 (Take.accept ‹_› J)
  · subst J
    exact (spec_ok _).2 (Take.refuse ‹_›)

theorem pool_sums_spec (W : Words64) (t count : Usize) (all : Slice (alloc.vec.Vec U8)) (ht : t.val ≤ 32) (hc : count.val ≤ 1024) :
    deposits.pool_sums t count all ⦃ r => Matches (fun v l => List.Forall₂ IsBoth v.val l) r
      (orElse .Malformed (summed ((129, 1) :: .replicate count.val (1 + t.val, 63 + t.val)) (strings all.val))) ⦄ := by
  simpa [lotOf, Lot.sizes, deposits.pool_sums] using sums_spec W t (some .Pool) (.Kit 0#usize) count all ht hc
theorem nonce_sums_spec (W : Words64) (count : Usize) (all : Slice (alloc.vec.Vec U8)) (hc : count.val ≤ 1024) :
    deposits.nonce_sums count all ⦃ r => Matches (fun v l => List.Forall₂ IsBoth v.val l) r
      (orElse .Malformed (summed (.replicate count.val (256, 0)) (strings all.val))) ⦄ := by
  simpa [lotOf, Lot.sizes, deposits.nonce_sums] using sums_spec W 0#usize none (.Nonce (Array.repeat 64#usize 0#u8) 0#usize) count all (by simp) hc

end Refine.Serac.Proof
