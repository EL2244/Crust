import Refine.Glaze.Proof.Game.Laws.Nonce
/-! # The nonce can end at each row -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory Aeneas.Std glaze
open Common (Bytes each unif q Pair)
open Mldsa (read)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open _root_.JointTest (images programNonce)
open Rime.Lemmas.Sampler
set_option maxRecDepth 100000

theorem round_at (c : ℤ) (u : ℕ) (hu : u < 2 ^ 128) (m : ℕ) (hm : (List.range 449).countP (Normal.mass · ≤ u) = m) (lt : m < 449) :
    Normal.round c (opening (wideBytes u ++ le 8 0)) 0 = some (roundedUp c 64 + ((m : ℤ) - 224), 0 + 24) := by
  have r : read (opening (wideBytes u ++ le 8 0)) 0 24 = wideBytes u ++ le 8 0 := read_opening _ (by simp [wideBytes])
  have n : number ((wideBytes u ++ le 8 0).drop 16) = 0 := by
    rw [List.drop_left' (by simp [wideBytes]), number_word (by norm_num)]
  refine firstKept_first ?_
  rw [r]
  simp only [wide_bytes hu, hm, n]
  refine if_pos ⟨lt, lt_of_lt_of_le (by norm_num) (Tb.keep_ge ?_)⟩
  have r := Nm.rest_le c
  have s := abs_le.1 (Nm.square_le r)
  have t := abs_le.1 (Nm.twice_le (y := (m : ℤ) - 224) (by rw [abs_le]; omega) r)
  rw [abs_le]; omega
theorem c0 : (List.range 449).countP (Normal.mass · ≤ 2 ^ 127) = 224 := by decide +kernel
theorem c1 : (List.range 449).countP (Normal.mass · ≤ 2 ^ 127 + 2 ^ 123) = 225 := by decide +kernel
def Q (v : ℕ × ℕ) : Prop := Int.fdiv ((blk v.1 v.2).thr.getD 255 0) (2 ^ 60) ≠ 2 ^ 36 - 1
def rowAt (i : ℕ) : Row := rows.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, none, []⟩
theorem q0 : ∀ b, Q (Spec.variance (rowAt 0) b) := by unfold Q; decide +kernel
theorem q1 : ∀ b, Q (Spec.variance (rowAt 1) b) := by unfold Q; decide +kernel
theorem q2 : ∀ b, Q (Spec.variance (rowAt 2) b) := by unfold Q; decide +kernel
theorem q3 : ∀ b, Q (Spec.variance (rowAt 3) b) := by unfold Q; decide +kernel
theorem q4 : ∀ b, Q (Spec.variance (rowAt 4) b) := by unfold Q; decide +kernel
theorem q5 : ∀ b, Q (Spec.variance (rowAt 5) b) := by unfold Q; decide +kernel
theorem q6 : ∀ b, Q (Spec.variance (rowAt 6) b) := by unfold Q; decide +kernel
theorem q7 : ∀ b, Q (Spec.variance (rowAt 7) b) := by unfold Q; decide +kernel
theorem q8 : ∀ b, Q (Spec.variance (rowAt 8) b) := by unfold Q; decide +kernel
theorem q9 : ∀ b, Q (Spec.variance (rowAt 9) b) := by unfold Q; decide +kernel
theorem q10 : ∀ b, Q (Spec.variance (rowAt 10) b) := by unfold Q; decide +kernel
theorem q11 : ∀ b, Q (Spec.variance (rowAt 11) b) := by unfold Q; decide +kernel
theorem thr_rows {ρ} (h : Listed ρ) (b) : Q (Spec.variance ρ b) := by
  obtain ⟨r, h, e⟩ := h
  rw [show Spec.variance ρ b = Spec.variance r b by rw [e]; cases b <;> rfl]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  rw [show rows[i] = rowAt i by rw [rowAt, List.getD_eq_getElem _ _ hi]]
  have l : i < 12 := hi
  clear hi h e
  interval_cases i
  exacts [q0 b, q1 b, q2 b, q3 b, q4 b, q5 b, q6 b, q7 b, q8 b, q9 b, q10 b, q11 b]
theorem lanes : ∀ g < 44, Gauss.index 44 (fun p => decide (p < 5440)) g = 255 ∧ Gauss.high 44 (fun p => decide (p < 5440)) g = 2 ^ 36 - 1 := by
  decide +kernel
theorem draw_ends {ρ t x} (hρ : Listed ρ) (h : Holding ρ t x) : ∃ f i, (drawn t f i).isSome := by
  refine ⟨fun _ => 255, 0, ?_⟩
  have X (i) (hi : i < 64) : Nonce.bit 5 (read (fun _ => 255) 0 43520) i = fun p => decide (p < 5440) := by
    funext p
    by_cases hp : p < 5440
    · have b : ∀ r < 8, Nat.testBit 255 r = true := by decide
      rw [Nonce.bit, getElem!_pos _ _ (by rw [Nm.read_length]; omega)]
      unfold Mldsa.read
      rw [List.getElem_ofFn]
      rw [decide_eq_true hp, decide_eq_true (by omega), Bool.true_and]
      exact b _ (by omega)
    · rw [Nonce.bit, decide_eq_false hp, decide_eq_false (by omega), Bool.false_and]
  have no : ¬ Gauss.fails 5 6 (Nonce.bit 5 (read (fun _ => 255) 0 43520)) (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) = true := by
    rw [Gauss.fails, List.any_eq_true]
    rintro ⟨i, hi, e⟩
    rw [X i (List.mem_range.1 hi), List.filter_eq_nil_iff.2] at e
    · simp at e
    intro g hg
    have l := lanes g (List.mem_range.1 hg)
    rw [Gauss.tied, show 4 * (5 + 6) = 44 from rfl, l.1, l.2, decide_eq_true_eq]
    have a := thr_rows hρ false
    have b := thr_rows hρ true
    rw [← h.2.2.1] at a
    rw [← h.2.2.2.1] at b
    split
    · exact fun e => a (e.symm.trans (by norm_num))
    · exact fun e => b (e.symm.trans (by norm_num))
  have : ∃ y, Nonce.draw₂ 5 6 t (fun _ => 255) 0 = some y := ⟨_, firstKept_first (if_neg no)⟩
  obtain ⟨y, e⟩ := this
  rw [← Nonce.draw_plain h.2.2.2.2, draw_eq h.2.2.2.2] at e
  cases z : drawn t (fun _ => 255) 0 with
  | none => rw [z] at e; cases e
  | some _ => rfl
theorem build_ends {ρ t x A} {k : Public} (hρ : Listed ρ) (h : Holding ρ t x) (hA : SameMatrix A k) (g : List ℤ) :
    ∃ p, Law (Nonce.build t A 8184 g) p := by
  let σ : Shape := fun _ _ => default
  let c (n : V) : V := fun i => ((Nonce.centres 5 6 t g (lift n))[i.val / 256]!)[i.val % 256]!
  have ce (n : V) : Nonce.centres 5 6 t g (lift n) = lift (c n) :=
    lift_get (by rw [Nonce.centres, List.length_map, List.length_range]) fun i => rfl
  have at' (f i) : Nonce.attempt t A 8184 g f i = (drawn t f i).bind fun y =>
      (Nonce.roundAll f (lift (c y.1)) y.2).map fun z => (⟨z.1, (Nonce.image A z.1).map (· / 8184)⟩, z.2) := by
    rw [Nonce.attempt, draw_eq h.2.2.2.2]
    cases drawn t f i with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ce]
      cases Nonce.roundAll f (lift (c y.1)) y.2 <;> rfl
  have all (n : V) := (law_all (law_round σ) (c n)).map fun z => (⟨z, (Nonce.image A z).map (· / 8184)⟩ : Glaze.Nonce)
  have d := law_drawn h (draw_ends hρ h)
  have one := (d.bind (fun n => (all n).near) fun n _ => all n).congr at' rfl
  obtain ⟨n, hn⟩ := (Spec.sampled ρ).support_nonempty
  let r : V := fun i => roundedUp (c n i) 64
  let w := Common.image k.1.2 (JointTest.parts r)
  let y : V := fun i => if h : 1280 ≤ i.val then (if w ⟨i.val - 1280, by omega⟩ = -1 then r i + 1 else r i) else r i
  have s0 (z : ℤ) := (law_round σ z).pos (round_at z _ (by norm_num) _ c0 (by norm_num))
  have s1 (z : ℤ) := (law_round σ z).pos (round_at z _ (by norm_num) _ c1 (by norm_num))
  have good : q - 1 ∉ Nonce.image A (lift y) := by
    rw [good_iff hA]
    simp only [images, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have e1 : (JointTest.parts y).1 = (JointTest.parts r).1 := funext fun j => dif_neg (by have := j.isLt; simp only; omega)
    have e2 : (JointTest.parts y).2 i = if w i = -1 then (JointTest.parts r).2 i + 1 else (JointTest.parts r).2 i := by
      simp only [JointTest.parts, y]
      rw [dif_pos (by omega)]
      simp only [show 5 * 256 + i.val - 1280 = i.val by omega]
    have wi : w i = k.1.2.app (Common.modq (JointTest.parts r).1) i + (((JointTest.parts r).2 i : ℤ) : Common.Fq) := rfl
    show k.1.2.app (Common.modq (JointTest.parts y).1) i + (((JointTest.parts y).2 i : ℤ) : Common.Fq) ≠ -1
    rw [e1, e2]
    split
    · rename_i e
      rw [Int.cast_add, ← add_assoc, ← wi, e]
      decide +kernel
    · rename_i e
      exact e
  refine ⟨_, one.again (fun x => q - 1 ∉ Nonce.image A x.y) ⟨⟨lift y, (Nonce.image A (lift y)).map (· / 8184)⟩, ?_, good⟩⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨n, hn, ?_⟩
  rw [PMF.support_map]
  refine ⟨lift y, ?_, rfl⟩
  rw [PMF.support_map]
  refine ⟨y, ?_, rfl⟩
  rw [PMF.mem_support_iff, Common.indep_apply, Finset.prod_ne_zero_iff]
  intro i _
  have a := s0 (c n i)
  have b := s1 (c n i)
  simp only [y, r]
  split
  · split
    · simpa using b
    · simpa using a
  · simpa using a
/-- At each row of the game the premise of the second law holds. -/
theorem nonce_ends {ρ t x A} {k : Public} (hρ : Listed ρ) (h : Holding ρ t x) (hA : SameMatrix A k) fixed s r (f : Flow) (i : ℕ) :
    ∃ f' : Flow, (∀ j < i + 16, f' j = f j) ∧ (committing t A fixed s r f' i).isSome := by
  obtain ⟨p, hp⟩ := build_ends hρ h hA ((Sample.latent fixed s r f i).1.g.take 256)
  obtain ⟨a, ha⟩ := p.support_nonempty
  have m := hp.mass (i + 16) a
  obtain ⟨f'', j, e⟩ := nonempty_of_measure_ne_zero (m ▸ (PMF.mem_support_iff _ _).1 ha)
  let f' : Flow := fun n => if n < i + 16 then f n else f'' n
  have l : Sample.latent fixed s r f' i = Sample.latent fixed s r f i := by
    simp only [Sample.latent, Normal.radius]
    rw [read_congr (f := f) (f' := f') (a := 0) (b := i + 16) (fun n _ c => if_pos c) (by omega) le_rfl]
  refine ⟨f', fun n c => if_pos c, ?_⟩
  rw [committing, l, Option.isSome_map, show (Sample.latent fixed s r f i).2 = i + 16 from rfl,
    (hp.near f'' _ _ _ e).2 f' fun n a _ => if_neg (by omega)]
  rfl

end Refine.Glaze.Play
