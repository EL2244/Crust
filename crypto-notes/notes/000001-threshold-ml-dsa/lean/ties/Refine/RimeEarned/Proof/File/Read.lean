import Refine.RimeEarned.Proof.File.Base
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Params
import Refine.Mldsa.Proof.Encode
/-! # The reading of a file -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics Files ControlFlow
namespace Reads
omit [rime_earned.Ext] in section
theorem part_succ (l : List U8) (i n : ℕ) (h : i < l.length) :
    part (bytes l) i (n + 1) = byte l[i]! :: part (bytes l) (i + 1) n := by
  rw [part, part, List.drop_eq_getElem_cons (by simpa using h), List.take_succ_cons, getElem!_pos l i h]; simp [bytes]
theorem part_zero (l : Bytes) (i : ℕ) : part l i 0 = [] := List.take_zero
theorem shift24 (n : ℕ) : ((0 + 256 * n : ℕ) : ℤ).bmod (2 ^ 32) / (2 ^ 8 : ℕ) = sgn 24 n := by
  have (x : ℤ) : (256 * x).bmod 4294967296 / 256 = (x + 8388608) % 16777216 - 8388608 := by
    rw [Int.bmod_def]; omega
  simpa [sgn] using this n
theorem sgn16 (x : ℤ) : sgn 16 x = x.bmod (2 ^ 16) := by simp only [sgn, Int.bmod]; omega
theorem rows {T : Type} [Inhabited T] {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (z : T) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) (Array.repeat N z) n ⦃ v =>
      v.val.length = n.val ∧ ∀ k < n.val, ∀ i < N.val, (v.val[k]!).val[i]! = z ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst (Array.repeat N z) fun x _ => h x)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (by rw [← e'] at e; exact e)) fun u ⟨eu, lu⟩ => ⟨lu, fun k hk i hi => ?_⟩
  rw [eu, getElem!_pos (List.replicate _ _) k (by simpa using hk), List.getElem_replicate, Mldsa.repeat_get _ _ _ hi]
theorem snoc_get {T : Type} [Inhabited T] (l : List T) (x : T) (k : ℕ) : (l ++ [x])[k]! = if k = l.length then x else l[k]! := by
  rcases lt_trichotomy k l.length with c | rfl | c
  · rw [if_neg c.ne, getElem!_pos _ k (by simp; omega), List.getElem_append_left c, getElem!_pos l k c]
  · simp
  · rw [if_neg c.ne', getElem!_neg _ k (by simp; omega), getElem!_neg l k (by omega)]
end

theorem signed24_spec (s : Slice U8) (h : 768 ≤ s.val.length) :
    file.signed24 s ⦃ a => ∀ p < 256, (a.val[p]!).val = sgn 24 (num (bytes s.val) (3 * p) 3) ⦄ := by
  have := usize_big
  unfold file.signed24 file.signed24_loop
  refine spec_mono (fill_loop _ (fun p (v : I32) => v.val = sgn 24 (num (bytes s.val) (3 * p) 3)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr p hp => hr.1 p (Nat.zero_le _) hp
  · intro p it it' z _ hp e _ _
    have hp : p.val < 256 := hp
    simp only [file.signed24_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    step with slice_index s i (by omega) as ⟨a, ea⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with slice_index s i3 (by omega) as ⟨b, eb⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with slice_index s i6 (by omega) as ⟨c, ec⟩
    step as ⟨v, ev⟩
    step as ⟨z', ez⟩
    refine ⟨v, ?_, by rw [ez]⟩
    rw [num, part_succ _ _ _ (by omega), part_succ _ _ _ (by omega), part_succ _ _ _ (by omega), part_zero, ← ei, ← ea,
      show i.val + 1 = i3.val by omega, ← eb, show i3.val + 1 = i6.val by omega, ← ec, ev, Int.shiftRight_eq_div_pow,
      UScalar.hcast_val_eq, u32_from_le]
    simp only [Array.make, Array.from_val, bytes_cons, bytes_nil]
    rw [number_cons]
    generalize number _ = n
    exact shift24 n
  · intro it it' z e; simp [file.signed24_loop.body, e]
theorem tail_spec (b : Slice U8) (i : Usize) (h : i.val + 768 ≤ b.val.length) {β} (k : SignedPoly → Result β) (P)
    (hk : ∀ a : SignedPoly, (∀ p < 256, (a.val[p]!).val = sgn 24 (num (bytes b.val) (i.val + 3 * p) 3)) → k a ⦃ P ⦄) :
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨i⟩
        let a ← file.signed24 s
        k a) ⦃ P ⦄ := by
  step as ⟨s, es, ls⟩
  step with signed24_spec s (by simp only [Slice.length] at *; omega) as ⟨a, ea⟩
  exact hk a fun p hp => by rw [ea p hp, es, num, num, part, part, bytes_drop, List.drop_drop]

variable {F : File}
theorem read_dual_spec (b : Slice U8) (lb : b.val.length = 619072) (hF : F.bytes = bytes b.val) : file.read_dual b
    ⦃ v => v.length = 512 ∧ ∀ j < 512, ∀ p < 256, (((v.val[j]!).val[p]!).val : ℤ) = F.dual j p ⦄ := by
  have := usize_big
  unfold file.read_dual file.read_dual_loop0
  rw [dim_val]
  step with rows core.clone.CloneU8 (fun _ => rfl) 0#u8 512#usize as ⟨d, ld, _⟩
  have ld : d.val.length = 512 := ld
  refine spec_mono (fill_list (·.val) _ (fun j (a : Array U8 256#usize) => ∀ p < 256, ((a.val[p]!).val : ℤ) = F.dual j p) _ _ d
    (by simp) (by simp [ld]) ?_ ?_) fun r ⟨h1, h2, _⟩ => ⟨h1.trans ld, fun j hj => h2 j (Nat.zero_le _) hj⟩
  · intro j it it' v _ hj e lv _ _
    have hj : j.val < 512 := hj
    have lv : v.val.length = 512 := lv.trans ld
    simp only [file.read_dual_loop0.body, e, bind_tc_ok]
    refine spec_bind (?_ : WP.spec _ fun u : alloc.vec.Vec (Array U8 256#usize) => ∃ a : Array U8 256#usize,
      u.val = v.val.set j.val a ∧ ∀ p < 256, ((a.val[p]!).val : ℤ) = F.dual j.val p) fun u ⟨a, e1, e2⟩ => (spec_ok _).2 ⟨u, a, e2, e1, rfl⟩
    unfold file.read_dual_loop0_loop0
    refine index_loop _ (fun k (u : alloc.vec.Vec (Array U8 256#usize)) => ∃ a : Array U8 256#usize,
      u.val = v.val.set j.val a ∧ ∀ p < k, ((a.val[p]!).val : ℤ) = F.dual j.val p) _ _ _ _ (by simp)
      ⟨v.val[j.val]!, by rw [getElem!_pos _ _ (by omega), List.set_getElem_self], nofun⟩ ?_ ?_
    · rintro p it it' u hp e ⟨a, h1, h2⟩
      have hp : p.val < 256 := hp
      simp only [file.read_dual_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with slice_index b i2 (by omega) as ⟨y, ey⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      refine spec_bind (vec_mut u j (by rw [h1, List.length_set]; omega)) ?_
      rintro ⟨a0, back⟩ ⟨ea, eb⟩
      dsimp only at ea eb ⊢
      step as ⟨a1, e7⟩
      rw [h1, get_set _ _ _ _ (by omega), if_pos rfl] at ea
      refine ⟨_, rfl, a1, by rw [eb, h1, List.set_set], fun k hk => ?_⟩
      rw [e7, Mldsa.set_get _ _ _ _ hp, ea]
      split
      · next c =>
        rw [c, RimeCappedLevers.File.dual, hF, num, part_succ _ _ _ (by omega), part_zero, number_one, ← e1, ← ei, ← e2, ← ey,
          Scalar.and_low (k := 4) (by rfl), e6, Nat.shiftRight_eq_div_pow, e5, e4, pow_mul]
        push_cast; rfl
      · exact h2 k (by omega)
    · intro it it' u e h
      simp only [file.read_dual_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' v e; simp [file.read_dual_loop0.body, e]

theorem read_y_spec (b : Slice U8) (lb : b.val.length = 619072) (hF : F.bytes = bytes b.val) : file.read_y b
    ⦃ v => v.length = 512 ∧ ∀ j < 512, ∀ p < 256, ((v.val[j]!).val[p]!).val = F.y j p ⦄ := by
  have := usize_big
  have c2 : file.Y_AT.val = 225088 := by simp [file.Y_AT]
  unfold file.read_y file.read_y_loop
  rw [dim_val]
  refine index_loop _ (fun n (v : alloc.vec.Vec SignedPoly) => v.val.length = n ∧ ∀ j < n, ∀ p < 256, ((v.val[j]!).val[p]!).val = F.y j p)
    _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < 512 := hj
    simp only [file.read_y_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    refine tail_spec b i1 (by omega) _ _ fun a ha => ?_
    step as ⟨v', ev⟩
    refine ⟨_, rfl, by rw [ev]; simp [h1], fun k hk p hp => ?_⟩
    rw [ev, snoc_get, h1]
    split
    · next c => rw [ha p hp, c, RimeCappedLevers.File.y, hF, e1, c2, ei]
    · exact h2 k (by omega) p hp
  · intro it it' v e h
    simp only [file.read_y_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem read_mu_spec (b : Slice U8) (lb : b.val.length = 619072) (hF : F.bytes = bytes b.val) : file.read_mu b
    ⦃ v => v.length = 192 ∧ ∀ j < 192, ∀ i < 512, ((v.val[j]!).val[i]!).val = if j < i then F.mu j i else 0 ⦄ := by
  have := usize_big
  have c3 : file.MU_AT.val = 65536 := by simp [file.MU_AT]
  unfold file.read_mu file.read_mu_loop0
  rw [planes_val]
  step with rows core.clone.CloneI16 (fun _ => rfl) 0#i16 192#usize as ⟨mu, lm, zm⟩
  have top (n : ℕ) (hn : n ≤ 192) : ∑ r ∈ range n, (511 - r) ≤ 79776 :=
    (sum_le_sum_of_subset (range_subset_range.2 hn)).trans (by decide +kernel)
  refine index_loop _ (fun n (s : alloc.vec.Vec (Array I16 512#usize) × Usize) => s.1.val.length = 192 ∧
    s.2.val = 65536 + 2 * ∑ r ∈ range n, (511 - r) ∧ ∀ j < 192, ∀ i < 512,
      ((s.1.val[j]!).val[i]!).val = if j < i ∧ j < n then F.mu j i else 0) _ _ _ _ (by simp)
    ⟨lm, c3, fun j hj i hi => by rw [if_neg (by simp), zm j hj i hi]; rfl⟩ ?_ ?_
  · rintro j it it' ⟨m, t⟩ hj e ⟨a1, a2, a3⟩
    have hj : j.val < 192 := hj
    dsimp only at a1 a2 a3
    have := top (j.val + 1) hj
    rw [sum_range_succ] at this
    simp only [file.read_mu_loop0.body, e, bind_tc_ok, dim_val]
    step as ⟨i0, e0⟩
    refine spec_bind (?_ : WP.spec _ fun s : alloc.vec.Vec (Array I16 512#usize) × Usize => s.1.val.length = 192 ∧
      s.2.val = 65536 + 2 * ∑ r ∈ range (j.val + 1), (511 - r) ∧ ∀ k < 192, ∀ i < 512,
        ((s.1.val[k]!).val[i]!).val = if k < i ∧ k < j.val + 1 then F.mu k i else 0)
      fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
    unfold file.read_mu_loop0_loop0
    refine span_loop stepsSize _ (fun n (s : alloc.vec.Vec (Array I16 512#usize) × Usize) => s.1.val.length = 192 ∧
      s.2.val = 65536 + 2 * (∑ r ∈ range j.val, (511 - r) + (n - j.val - 1)) ∧ ∀ k < 192, ∀ i < 512, ((s.1.val[k]!).val[i]!).val =
        if k < i ∧ (k < j.val ∨ k = j.val ∧ i < n) then F.mu k i else 0) _ _ _ _
      ⟨a1, by rw [a2, e0]; simp, fun k hk i hi => (a3 k hk i hi).trans (if_congr (by omega) rfl rfl)⟩ ?_ ?_
    · rintro i it it' ⟨m, t⟩ lo hi e ⟨b1, b2, b3⟩
      have hi : i.val < 512 := hi
      dsimp only at b1 b2 b3
      simp only [file.read_mu_loop0_loop0.body, e, bind_tc_ok, lift]
      step with slice_index b t (by omega) as ⟨y, ey⟩
      step as ⟨t1, e1⟩
      step with slice_index b t1 (by omega) as ⟨z, ez⟩
      refine spec_bind (vec_mut m j (by omega)) ?_
      rintro ⟨a, back⟩ ⟨ea, eb⟩
      dsimp only at ea eb ⊢
      step as ⟨a', e2⟩
      step as ⟨t2, e3⟩
      refine .inl ⟨_, rfl, by simp [eb, b1], by dsimp only; omega, fun k hk n hn => ?_⟩
      dsimp only
      rw [eb, get_set _ _ _ _ (by omega)]
      by_cases d : k = j.val
      · rw [if_pos d, e2, Mldsa.set_get _ _ _ _ hi]
        split
        · rename_i d'
          rw [if_pos (by omega), d, d', UScalar.hcast_val_eq, u16_from_le, RimeCappedLevers.File.mu, hF, ← b2, num, part_succ _ _ _ (by omega),
            part_succ _ _ _ (by omega), part_zero, ← ey, ← e1, ← ez]
          simp only [Array.make, Array.from_val, bytes_cons, bytes_nil]
          exact (sgn16 _).symm
        · rw [ea, ← d, b3 k hk n hn]; exact if_congr (by omega) rfl rfl
      · rw [if_neg d, b3 k hk n hn]; exact if_congr (by omega) rfl rfl
    · rintro it it' ⟨m, t⟩ e ⟨b1, b2, b3⟩
      simp only [file.read_mu_loop0_loop0.body, e, bind_tc_ok]
      rw [show max i0.val (512#usize : Usize).val = 512 by simp; omega] at b2 b3
      exact (spec_ok _).2 ⟨_, rfl, b1, by rw [b2, sum_range_succ]; omega,
        fun k hk i hi => (b3 k hk i hi).trans (if_congr (by omega) rfl rfl)⟩
  · rintro it it' ⟨m, t⟩ e ⟨a1, -, a3⟩
    simp only [file.read_mu_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun j hj i hi => (a3 j hj i hi).trans (if_congr (and_iff_left hj) rfl rfl)⟩

theorem shift_spec {k : ℕ} (n : Usize) (hn : n.val = 256 * k) (t : alloc.vec.Vec Poly) (lt : t.val.length = k)
    (ht : ∀ p < 256 * k, ((t.val[p / 256]!).val[p % 256]!).val < 1024) :
    file.high_part_loop ⟨0#usize, n⟩ t ⦃ v => v.val.length = k ∧
      ∀ p < 256 * k, ((v.val[p / 256]!).val[p % 256]!).val = 2 ^ 13 * ((t.val[p / 256]!).val[p % 256]!).val ⦄ := by
  unfold file.high_part_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec Poly) => v.val.length = k ∧ ∀ p < 256 * k, ((v.val[p / 256]!).val[p % 256]!).val =
    (if p < j then 2 ^ 13 else 1) * ((t.val[p / 256]!).val[p % 256]!).val) _ _ _ _ (by simp) ⟨lt, fun p _ => by simp⟩ ?_ ?_
  · rintro p it it' v hp e ⟨h1, h2⟩
    have hp : p.val < 256 * k := hn ▸ hp
    simp only [file.high_part_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    refine spec_bind (vec_mut v i (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ea, eb⟩
    dsimp only at ea eb ⊢
    step as ⟨i1, e1⟩
    have hi : i1.val < 256 := by omega
    step with array_index a i1 hi as ⟨y, ey⟩
    have vy : y.val = ((t.val[p.val / 256]!).val[p.val % 256]!).val := by
      rw [ey, ea, ei, e1, h2 _ hp, if_neg (lt_irrefl _), one_mul]
    have := ht _ hp
    step as ⟨z, ez⟩
    have vz : z.val = 2 ^ 13 * y.val := by
      rw [ez, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega), mul_comm]
    step as ⟨a1, e2⟩
    refine ⟨_, rfl, by rw [eb, List.length_set, h1], fun j hj => ?_⟩
    rw [eb, get_set _ _ _ _ (by omega)]
    by_cases c : j = p.val
    · rw [if_pos (by omega), e2, Mldsa.set_get _ _ _ _ hi, if_pos (by omega), if_pos (by omega), vz, vy, c]
    · rw [if_congr (show j < p.val + 1 ↔ j < p.val by omega) rfl rfl, ← h2 j hj]
      split
      · next d => rw [e2, Mldsa.set_get _ _ _ _ hi, if_neg (by omega), ea, ← d]
      · rfl
  · rintro it it' v e ⟨h1, h2⟩
    simp only [file.high_part_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun p hp => by rw [h2 p hp, if_pos (hn ▸ hp)]⟩
theorem high_part_spec (set : mldsa.params.Set) {P : Params} (hP : Mldsa.par set = P) (pk : Slice U8) (h : pk.val.length = P.pkLen) :
    file.high_part set pk ⦃ v => AllRed v.val P.k ∧ v.length = P.k ∧ ∀ p < 256 * P.k,
      (((v.val[p / 256]!).val[p % 256]!).val : ℤ) = 2 ^ 13 * co (pkDecode P (bytes pk.val)).2[p / 256]! (p % 256) ⦄ := by
  subst hP
  have := usize_big
  have k8 : (Mldsa.par set).k ≤ 8 := by cases set <;> decide
  unfold file.high_part
  refine spec_bind (Mldsa.params_spec set) fun pp hp => ?_
  step with rows core.clone.CloneU32 (fun _ => rfl) 0#u32 pp.k as ⟨t0, l0, _⟩
  rw [hp.k] at l0
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (Mldsa.pk_decode_spec set pk _ h.ge (show _ ≤ t0.val.length by omega)) ?_
  rintro ⟨rho, t⟩ ⟨h1, h2, h3⟩
  have e : (pkDecode (Mldsa.par set) (bytes pk.val)).2 = Mldsa.vi t.val _ := (congrArg Prod.snd h2).symm
  have lt : t.val.length = (Mldsa.par set).k := h3.1.trans l0
  have small (p : ℕ) (hp : p < 256 * (Mldsa.par set).k) : ((t.val[p / 256]!).val[p % 256]!).val < 1024 :=
    h1.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num))
  rw [e]
  have ln : (alloc.vec.Vec.len (⟨t⟩ : alloc.vec.Vec Poly)).val = (Mldsa.par set).k := lt
  dsimp only
  step as ⟨n, en⟩
  refine spec_mono (shift_spec n (en.trans (by rw [ln])) ⟨t⟩ lt small) fun v ⟨g1, g2⟩ => ⟨⟨g1.ge, fun r hr i hi => ?_⟩, g1, fun p hp => ?_⟩
  · have a := g2 (256 * r + i) (by omega)
    have b := small (256 * r + i) (by omega)
    rw [show (256 * r + i) / 256 = r by omega, show (256 * r + i) % 256 = i by omega] at a b
    rw [a]
    show 2 ^ 13 * ((t.val[r]!).val[i]!).val < 8380417
    omega
  · have hi : p % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have hr : p / 256 < (Mldsa.par set).k := by omega
    have : (Mldsa.vi t.val (Mldsa.par set).k)[p / 256]! = ri t.val[p / 256]! :=
      (getElem!_pos (Mldsa.vi t.val _) _ hr).trans (Vector.getElem_ofFn _)
    rw [this, co, getElem!_pos (ri _) _ hi, Mldsa.ri_getElem, g2 p hp]
    push_cast; rfl
end Reads
open Reads

theorem install_spec (C : Laws φ) (h : IsGroup gx g) (b : Slice U8) :
    file.File.install gx b ⦃ (Gives IsFile · (install φ g (bytes b.val))) ⦄ := by
  have := usize_big
  have c1 : file.FILE_BYTES.val = 619072 := by simp [file.FILE_BYTES]
  have c2 : file.Y_AT.val = 225088 := by simp [file.Y_AT]
  unfold file.File.install install
  by_cases lb : b.val.length = 619072
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv, c1] using lb), need_neg (by simpa using lb)]
    exact (spec_ok _).2 rfl
  rw [if_neg (by simpa [UScalar.eq_equiv, c1] using lb), need_pos (by simpa using lb), dim_val]
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "file" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by simp [l1, l0, lb]; omega)) fun f2 ⟨h2, _⟩ => ?_
  refine spec_bind (public_spec C h2 _) fun fd hfd => ?_
  let F : File := ⟨⟨g.gid, φ.H "file" [g.gid, bytes b.val], bytes b.val, fun p => 2 ^ 13 * co (pkDecode g.ρ.P g.pk).2[p / 256]! (p % 256)⟩, g.ρ.k⟩
  refine spec_bind (read_dual_spec (F := F) b lb rfl) fun dual hd => ?_
  refine spec_bind (read_mu_spec (F := F) b lb rfl) fun mu hm => ?_
  refine spec_bind (read_y_spec (F := F) b lb rfl) fun y hy => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine tail_spec b i2 (by omega) _ _ fun a ha => ?_
  have ek : bytes (alloc.vec.Vec.deref gx.pk).val = g.pk := by rw [deref_val]; exact h.names.2.2.1
  have lk : (alloc.vec.Vec.deref gx.pk).val.length = g.ρ.P.pkLen := by
    rw [← Rust.bytes_length, ek, h.key.2.1, h.key.1, h.row.set]
  refine spec_bind (high_part_spec _ h.row.set _ lk) fun hi hh => (spec_ok _).2 ?_
  rw [ek] at hh
  show IsFile _ F
  refine ⟨⟨h.names.2.1, ?_⟩, hd, hm, hy, fun p hp => ?_, hh⟩
  · show bytes fd.val = _
    rw [hfd, Array.val_to_slice, h.names.2.1]; rfl
  · show (a.val[p]!).val = _
    rw [ha p hp, e2, e1, c2]; rfl
end Refine.RimeEarned
