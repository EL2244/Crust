import Refine.FrazilRobust.Proof.Rebuild.Masks
/-! # The masks of a dispute on all sets -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open Refine.Frazil.Sources (window window_read at_spec cast128)
open frazil_robust.rebuild (Masks)
open Refine.Mldsa (read)
variable {σ : Source} {S : U32} {J : List ℕ}

variable [X : Ext]
omit X in
theorem new_spec (W : Words64) (T : Tags) (hk : Seeded σ.keys) (provers : Slice Usize) (hJ : nats provers.val = J) (l32 : J.length ≤ 32)
    (hp : ∀ j ∈ provers.val, j.val < σ.keys.terms.n.val) : Masks.new σ.keys S provers ⦃ x => Laid σ S J x ∧ x.words.val.length = 10 * x.runs.val.length ∧
      Tally σ.deg J.length (fun _ => 0) (fun _ _ => 0) (fun _ => 1) x ⦄ := by
  have := huge W
  have := rising_le S.val
  have lJ : provers.val.length = J.length := by simp [← hJ]
  unfold Masks.new Masks.new_loop
  refine spec_bind (rising_spec S) fun all ha => ?_
  have la : all.val.length = (rising S.val).length := by simp [← ha]
  step as ⟨c, hc⟩
  refine spec_bind (zeros_spec _ _ rfl c) fun place hp' => spec_bind (index_loop _ (fun a (s : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec Usize) =>
    Pairs (rising S.val) a 0 s.1.val s.2.val) (fun s => Pairs (rising S.val) (rising S.val).length 0 s.1.val s.2.val) _ _ _ (by simp)
    ⟨by rw [hp', List.length_replicate, hc], by simp, by simp, by simp⟩ ?_ ?_) fun ⟨runs, place⟩ h => ?_
  · rintro a it it' ⟨r, p⟩ hi en h
    simp only [Masks.new_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    exact spec_bind (pair_up_spec W T all.deref (fun j hj => (mem_rising.1 (ha ▸ show j.val ∈ nats all.val from List.mem_map_of_mem (deref_val all ▸ hj))).1) (by simp; omega) a (by simpa using hi) r
      p.slice (by rw [deref_val, ha]; exact h)) fun ⟨r', p'⟩ h' => (spec_ok _).2 ⟨_, rfl, by rw [deref_val, ha] at h'; exact h'⟩
  · rintro it it' ⟨r, p⟩ en h
    simp only [Masks.new_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [la] using h⟩
  have := h.2.1
  simp only [uncurry_apply_pair] at this ⊢
  refine spec_bind (factors_spec W hk provers (by omega) hp) fun f hf => ?_
  step as ⟨a, e1⟩
  refine spec_bind (zeros_spec _ _ rfl a) fun w hw => ?_
  step as ⟨b, e2⟩
  refine spec_bind (zeros_spec _ _ rfl b) fun u hu => ?_
  step as ⟨d, e3⟩
  refine spec_bind (zeros_spec _ _ rfl d) fun v hv => spec_bind (SeedEngine.Proof.small_spec _ hk.valid) fun e he => (spec_ok _).2
    ⟨⟨⟨he, rfl, rfl⟩, h, by rw [hJ, lJ] at hf; exact hf⟩, by simp [hw, e1], by simp [hu, e2, lJ], by simp [hv, e3, lJ], fun i hi => ⟨?_, fun c hc => ?_⟩⟩
  · refine sum_eq_zero fun c hc => ?_
    have := he.1.bounds.2.1
    have := mem_range.1 hc
    beta_reduce
    rw [hu, List.getElem!_replicate _ (by simp [e2, lJ, Source.deg] at *; omega), SeedEngine.Proof.elK_zero, mul_zero]
  · rw [hv, List.getElem!_replicate _ (by simp [e3, lJ]; omega)]; simp
omit X in
theorem over_p_spec (x : Masks) (i : Usize) (h : 6 * i.val + 6 ≤ x.sums.val.length) :
    Masks.over_p x i ⦃ r => IsSix r (∑ c ∈ range 6, inSix ((x.sums.val[6 * i.val + c]!).val : Fp) * Large.genS ^ c) ⦄ := by
  have := x.sums.property
  unfold Masks.over_p Masks.over_p_loop
  refine spec_bind Large.defaultSix_spec fun z _ => spec_mono (fill_loop _ (fun c r => IsP r ((x.sums.val[6 * i.val + c]!).val : Fp)) 0#usize 6#usize z (by simp)
    (by simp) ?_ ?_) fun r h => Large.isSix_of _ (fun c hc => h.1 c (by simp) hc) rfl
  · intro c it it' y _ hc en _ _
    have hc : c.val < 6 := hc
    simp only [Masks.over_p_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [SeedEngine.Proof.Roots.vget' _ b (by omega), bind_tc_ok, hb, ha]
    refine spec_bind (Large.reduce_longP _) fun r hr => ?_
    step as ⟨y', hy⟩
    exact ⟨r, hr, by rw [hy]⟩
  · intro it it' y en
    simp [Masks.over_p_loop.body, en]

/-! ## The sums, pair by pair -/
omit X in
theorem swap_sums {R : Type} [CommRing R] (l : List ℕ) (n : ℕ) (p : ℕ → ℕ → Prop) [∀ a t, Decidable (p a t)] (x : ℕ → ℕ → R) (φ : ℕ → R) :
    ∑ a ∈ range n, ((l.filter (p a ·)).map (x a)).sum * φ a = (l.map fun t => ∑ a ∈ (range n).filter (p · t), x a t * φ a).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by by_cases c : p a t <;> simp [c, add_mul]
omit X in
theorem six_swap {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B) (g : B) (n : ℕ) (L : ℕ → List ℕ) (s : ℕ → Prop) [DecidablePred s] (v : ℕ → ℕ → ℕ → A)
    (φ : ℕ → A) : ∑ c ∈ range 6, ι (∑ a ∈ range n, ((L a).map fun l => (if s l then 1 else -1) * v a l c).sum * φ a) * g ^ c =
      ∑ a ∈ range n, ((L a).map fun l => (if s l then 1 else -1) * ∑ c ∈ range 6, ι (v a l c) * g ^ c).sum * ι (φ a) := by
  simp only [map_sum, sum_mul, map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_right_comm _ (ι (φ a)), ← sum_mul]
  congr 1
  induction L a with
  | nil => simp
  | cons l L ih => simp only [List.map_cons, List.sum_cons, map_add, add_mul, sum_add_distrib, ih]; split <;> simp
omit X in
theorem phi_six (z : Fp) (U j : ℕ) : phi (fun j => inSix (pointP j)) (inSix z) U j = inSix (phi pointP z U j) := by
  have e : ∀ s : Finset ℕ, ∀ f : ℕ → Fp, inSix (∏ u ∈ s, f u) = ∏ u ∈ s, inSix (f u) := fun s f => map_prod (AdjoinRoot.of _) f s
  rw [phi, phi, e]
  refine prod_congr rfl fun u _ => ?_
  rw [Large.inSix_mul, Large.inSix_sub, ← Large.inSix_sub z]
  congr 1
  generalize z - pointP u = y
  rcases eq_or_ne y 0 with rfl | c
  · rw [Ring.inverse_zero, Large.inSix_zero, Ring.inverse_zero]
  · haveI := Fact.mk Large.P_prime
    exact SeedEngine.Proof.inverse_eq (by rw [← Large.inSix_mul, Ring.mul_inverse_cancel _ c.isUnit, Large.inSix_one])
omit X in
theorem masks_eq (aes k x) (S j : ℕ) : let σ := ofBatch aes k (Feud.masks x); let n := k.sets.val.length
    masksAt aes k x S j = (∑ a ∈ range n, overK σ S a j, ∑ c ∈ range 6, inSix (∑ a ∈ range n, overP σ S a j c) * Large.genS ^ c) := by
  intro σ n
  refine Prod.ext ?_ ?_
  · simp only [overK, mul_comm (phi ..), beyond]
    exact (swap_sums _ n (fun a l => σ.set a &&& (2 ^ j ||| 2 ^ l) = 0) (fun a l => σ.pieceK (pairBlock j l) a) _).symm
  refine .symm ((six_swap (AdjoinRoot.of _) Large.genS n (fun a => beyond S (σ.set a) j) (j < ·) (fun a l c => (σ.value P a (4 * (pairBlock j l + 2) + 2 * c) : Fp))
    fun a => phi pointP (pointP j) (σ.set a) σ.me).trans ((swap_sums _ n (fun a l => σ.set a &&& (2 ^ j ||| 2 ^ l) = 0) _ _).trans (congrArg _ ?_)))
  refine List.map_congr_left fun l _ => ?_
  dsimp only
  rw [Source.form, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc, phi_six, Source.pieceSix, Large.sixFrom]
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun c hc => ?_) rfl)
  rw [getElem!_pos _ c (by simpa using hc), List.getElem_map, List.getElem_range, ← Large.inSix_nat]
  rfl
theorem masks_spec {aes} (R : Sound aes) (T : Tags) {k : Keys} (hk : Seeded k) (x) (S : U32) (provers : Slice Usize) (hS : S.val < 2 ^ k.terms.n.val)
    (l32 : provers.val.length ≤ 32) (hp : ∀ j ∈ provers.val, S.val.testBit j.val) :
    rebuild.masks k x S provers ⦃ a b => let y := (nats provers.val).map (masksAt aes k (feud x) S.val)
      elsK a.val.val = y.map (·.1) ∧ RedSix b.val.val ∧ elsSix b.val.val = y.map (·.2) ⦄ := by
  have W := R.words
  have := huge W
  let σ := ofBatch aes k (feud x).masks
  have js : ∀ j ∈ nats provers.val, j ∈ rising S.val := fun j hj => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hj
    exact mem_rising.2 ⟨by_contra fun c => by simpa [Nat.testBit_lt_two_pow (S.hBounds.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))] using hp u hu, hp u hu⟩
  have H := Sources.hands W _ _ R.cipher _ hk
  unfold rebuild.masks rebuild.masks_loop0 rebuild.masks_loop1
  refine spec_bind (new_spec (σ := σ) W T hk provers rfl (by simpa using l32) fun j hj => rising_lt hS (js _ (List.mem_map_of_mem hj))) fun y ⟨L, lw, Y⟩ => ?_
  refine spec_bind ((T W default default 0#usize 0#usize 0#usize 0#usize 0#u8).2.2.2.2 x).1 fun d hd => spec_bind (Sources.name_spec d) fun nm hn =>
    spec_bind (H.1 nm) fun p hp' => spec_bind (H.2 p _ hp').1 fun s hs => ?_
  rw [hn, hd] at hp'
  refine spec_bind (index_loop _ (fun a (z : Masks × seed_engine.pieces.Pieces) => SeedEngine.Opens z.2 k σ.title ∧ Laid σ S (nats provers.val) z.1 ∧
    z.1.words.val.length = 10 * z.1.runs.val.length ∧ Tally σ.deg (nats provers.val).length (fun i => ∑ b ∈ range a, overK σ S.val b (nats provers.val)[i]!)
      (fun i c => ∑ b ∈ range a, overP σ S.val b (nats provers.val)[i]! c) (fun _ => a % 2 ^ 14 + 1) z.1)
    (fun z => IsSmall z.e σ.deg ∧ ∃ b, Tally σ.deg (nats provers.val).length (fun i => ∑ b ∈ range k.sets.val.length, overK σ S.val b (nats provers.val)[i]!)
      (fun i c => ∑ b ∈ range k.sets.val.length, overP σ S.val b (nats provers.val)[i]! c) b z) _ _ _ (by simp) ⟨hp', L, lw, by simpa using Y⟩ ?_ ?_)
    fun z ⟨he, _, t1, t2, t3⟩ => spec_bind (SeedEngine.Proof.powers_spec _ he) fun w hw => ?_
  · rintro a it it' ⟨y, p⟩ ha en ⟨h1, h2, h3, h4⟩
    simp only [rebuild.masks_loop0.body, en, bind_tc_ok, uncurry_apply_pair, sum_range_succ]
    exact spec_bind (add_set_spec (σ := σ) R hk h1 a (show _ < k.sets.val.length by simpa [hs] using ha) provers rfl (by simpa using l32) js h2 h3 h4) fun ⟨y', p'⟩ h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨y, p⟩ en ⟨-, h2, -, h4⟩
    simp only [rebuild.masks_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2.small.1, _, by simpa only [Slice.len_val, Slice.length, hs] using h4⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, nats_length] at t1 t2 t3 ⊢
  refine index_loop _ (fun i (r : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K) × zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)) =>
    let y := ((nats provers.val).take i).map (masksAt aes k (feud x) S.val)
    elsK r.1.val.val = y.map (·.1) ∧ RedSix r.2.val.val ∧ elsSix r.2.val.val = y.map (·.2)) _ _ _ _ (by simp) (by simp [elsK, elsSix, RedSix]) ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi en ⟨h1, h2, h3⟩
    have hi : i.val < provers.val.length := by simpa using hi
    have l1 := congrArg List.length h1
    have l3 := congrArg List.length h3
    have m8 := he.1.bounds.2.1
    simp only [elsK, elsSix, List.length_map, List.length_take] at l1 l3
    simp only [rebuild.masks_loop1.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.index]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine spec_bind (window_read z.planes.slice a c 8 (by omega) (by show _ ≤ z.planes.val.length; omega)) fun t ⟨q1, q2⟩ =>
      spec_bind (SeedEngine.Proof.dotK_spec _ t (by simp [q1])) fun r hr => ?_
    step as ⟨u', hu⟩
    refine spec_bind (over_p_spec _ i (by dsimp only; omega)) fun o ho => ?_
    step as ⟨v', hv⟩
    have ej : (nats provers.val)[i.val]'(by simpa using hi) = (nats provers.val)[i.val]! := (getElem!_pos ..).symm
    refine ⟨_, rfl, ?_, fun y hy => (List.mem_append.1 (hv ▸ hy)).elim (h2 y) fun c => List.mem_singleton.1 c ▸ ho.1, ?_⟩
    · rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.map_append, ← h1, hu, elsK, List.map_append, ej]
      refine congrArg (_ ++ [·]) ?_
      rw [masks_eq, hr, elsK, elsK, dot_range elK (n := 8) (by simp) q1, ← (t3 _ hi).1, planed,
        ← sum_subset (range_subset_range.2 m8) fun c hc hc' => by rw [Array.val_to_slice, SeedEngine.Proof.power_at hw (mem_range.1 hc), if_neg (by simpa using hc'), zero_mul]]
      exact sum_congr rfl fun c hc => by have := mem_range.1 hc; rw [Array.val_to_slice, SeedEngine.Proof.power_at hw (by omega), if_pos this, q2 c (by omega), ha]; rfl
    · rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.map_append, ← h3, hv, elsSix, List.map_append, ej]
      refine congrArg (_ ++ [·]) ?_
      rw [masks_eq, ho.2]
      exact sum_congr rfl fun c hc => by rw [((t3 _ hi).2 c (mem_range.1 hc)).2]
  · rintro it it' ⟨u, v⟩ en h
    simp only [rebuild.masks_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem redraws (D : Draws) (T : Tags) : Redraws := fun _ R _ _ H =>
  have e := H.keys.2.1
  ⟨fun w s h1 h2 h3 => expand_spec R H.keys.1.seeded w s h1 h2 (e.2.2 ▸ h3), numbers_spec D R H,
    fun hash u o hu ho => spec_mono (number_told_spec R hash u o hu ho) fun _ h => h.val, fun x S p hS => masks_spec R T H.keys.1.seeded x S p (e.1 ▸ hS)⟩

end Refine.FrazilRobust.Proof.Parts
