import Refine.MoulinUnaided.Proof.Program.NoisePure
/-! # src/gadgets.rs: the numbers, pairs and comparisons of an attempt's noise -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable {V : View} {R : Run} {p p' : program.Program} {ls : List Lab} {h c a r level : ℕ} {rw rc : Prop} {N : gadgets.Noise}

/-- The bits of number u, if all opened squares are squares. -/
def NumIs (V : View) (R : Run) (p : program.Program) (a u : ℕ) (w : program.Wires) : Prop :=
  V.Squares → Means V R p w (2 * (numOf a u).g) (bitOf V (numOf a u)) ∧ Rdys p w ∧ InRow w
theorem NumIs.mono {u w} (n : NumIs V R p a u w) (l : Later R p p') : NumIs V R p' a u w :=
  fun sq => let x := n sq; ⟨x.1.mono l, x.2.1.mono x.1.valid l, x.2.2⟩

variable [Ext] (T : Told V R) (s : St V R p ls h c)
include T s
theorem bits_loop {runs : Slice program.Wires} {o m : ℕ} {e : Usize} (he : e.val = m) (hm : o + m ≤ 14)
    (hr : Fill (fun j w => Names V p w (2 * (numOf a (o + j)).g) fun t => .sign (bitSign (numOf a (o + j)) t)) m runs.val)
    (sound : Bool) {v : alloc.vec.Vec program.Wires} (hv : Fill (NumIs V R p a) o v.val) (hc : c + m * 95 < 2 ^ 31) :
    gadgets.Noise.new_loop0 ⟨0#usize, e⟩ p runs sound v ⦃ y => Go V R p y.1 ls [] h c (m * 95) ∧
      (y.2.1 = true ↔ sound = true ∧ ∀ j < m, ∀ e t, Sq (V.sq (.bit (numOf a (o + j)) e t))) ∧
      Fill (NumIs V R y.1 a) (o + m) y.2.2.val ⦄ := by
  unfold gadgets.Noise.new_loop0
  refine index_loop _ (fun k (y : program.Program × Bool × alloc.vec.Vec program.Wires) => Go V R p y.1 ls [] h c (k * 95) ∧
    (y.2.1 = true ↔ sound = true ∧ ∀ j < k, ∀ e t, Sq (V.sq (.bit (numOf a (o + j)) e t))) ∧
    Fill (NumIs V R y.1 a) (o + k) y.2.2.val) _ _ _ _ (by simp) ⟨by simpa using Go.refl s, by simp, hv⟩ ?_ ?_
  · rintro i it it' ⟨q, so, w⟩ hi e ⟨g, hs, f⟩
    simp only [gadgets.Noise.new_loop0.body, e, bind_tc_ok]
    have small : (numOf a (o + i)).g ≤ 23 := by rw [numOf_g, gOf]; split_ifs <;> omega
    have names := (hr.2 i (by omega)).mono g.later
    refine spec_bind (slice_gives _ (by rw [hr.1]; omega)) ?_; rintro _ rfl
    refine spec_bind (bits_spec T g.stays names so (by omega)) ?_
    rintro ⟨x, q', so'⟩ ⟨g', rdy, row, hs', hx⟩
    refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_, ?_⟩
    · exact Nat.succ_mul _ _ ▸ g.then0 (g'.weaken (by omega))
    · rw [hs', hs, Nat.forall_lt_succ_right, and_assoc, all_bits _ fun x => Sq (V.sq x)]
    · rw [hw]
      exact (f.imp fun _ _ _ a => a.mono g'.later).push fun sq => ⟨hx fun t ht => sq _ (names.uses t ht), rdy, row⟩
  · rintro it it' ⟨q, so, w⟩ e hI
    simp only [gadgets.Noise.new_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, he ▸ hI⟩
theorem noise_form {numbers candidates : Slice program.Wires} {low masks : program.Wires}
    (hn : Fill (fun j w => Names V p w (2 * (numOf a (0 + j)).g) fun t => .sign (bitSign (numOf a (0 + j)) t)) 12 numbers.val)
    (hl : Names V p low 124 fun j => .sign (.nb (tn a) (.ofNat _ j)))
    (hd : Fill (fun j w => Names V p w (2 * (numOf a (12 + j)).g) fun t => .sign (bitSign (numOf a (12 + j)) t)) 2 candidates.val)
    (hm : FreeAt V p masks 1165 (V.k.tryAt (tn a) + 764)) (sound : Bool) (hc : c + 2 ^ 11 < 2 ^ 31) :
    gadgets.Noise.new p numbers low candidates masks sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 11) ∧
      (y.2.2 = true ↔ sound = true ∧ (∀ u < 14, ∀ e j, Sq (V.sq (.bit (numOf a u) e j))) ∧ ∀ j, Sq (V.sq (.nb (tn a) j))) ∧
      (V.Squares → NoiseIs V R y.2.1 y.1 a false [] 0 0 True True []) ⦄ := by
  have := numbers_val; have := candidates_val
  unfold gadgets.Noise.new
  refine spec_bind (len_spec _) fun n hn' => ?_
  have e : n = gadgets.NOISE_MASKS := UScalar.eq_of_val_eq (by rw [hn', hm.len]; unfold gadgets.NOISE_MASKS; rfl)
  simp only [massert, e, if_true, bind_tc_ok]
  step as ⟨i1, _⟩
  refine spec_bind (bits_loop T s (o := 0) numbers_val (by decide) hn sound Fill.nil (by omega)) ?_
  rintro ⟨p2, so1, all1⟩ ⟨g2, hs1, f1⟩
  refine spec_bind (bits_spec T g2.stays (hl.mono g2.later) so1 (by omega)) ?_
  rintro ⟨lo, p3, so2⟩ ⟨g3', rdy, -, hs2, hlo⟩
  have g3 := g2.then0 g3'
  refine spec_bind (bits_loop T g3.stays (o := 12) candidates_val (by decide) (hd.imp fun _ _ _ x => x.mono g3.later) so2
    (f1.imp fun _ _ _ x => x.mono g3'.later) (by omega)) ?_
  rintro ⟨p4, so3, all2⟩ ⟨g4', hs3, f2⟩
  have g4 := g3.then0 g4'
  simp only [gadgets.Masks.new, gadgets.Comparisons.new, bind_tc_ok]
  refine spec_bind sets_val fun i2 h2 => ?_
  step as ⟨i3, h3⟩
  rw [candidates_val, h2] at h3
  step as ⟨v, hv⟩
  · rfl
  refine ⟨g4.weaken (by norm_num), ?_, fun sq => ⟨⟨f2.1, fun u hu => f2.2 u hu sq⟩, ?_, ⟨rfl, fun u hu => absurd hu (by simp)⟩,
    ⟨hm.mono g4.later, rfl⟩, List.Forall₂.nil, ⟨by show v.val.length = 256; rw [hv, List.length_replicate]; omega, fun _ _ _ f => f.elim⟩, fun x => by simp at x⟩⟩
  · rw [hs3, hs2, hs1]
    refine ⟨fun ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ => ⟨a0, fun u hu => ?_, fun j => ?_⟩, fun ⟨a0, a1, a2⟩ =>
      ⟨⟨⟨a0, fun j hj => a1 _ (by omega)⟩, fun j _ => a2 _⟩, fun j hj => a1 _ (by omega)⟩⟩
    · by_cases lt : u < 12
      · have := a1 u lt
        rwa [Nat.zero_add] at this
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
        exact a3 j (by omega)
    · simpa only [ofNat_fin] using a2 j j.isLt
  · have m := hlo fun t ht => sq _ (hl.uses t ht)
    exact ⟨m.mono g4'.later, rdy.mono m.valid g4'.later⟩
theorem noise_new {pl : placement.Placement} (hl : PlacementIs V.k pl) {i : Usize} (hi : i.val < 4 * V.k.blocks) (sound : Bool)
    (hc : c + 2 ^ 13 < 2 ^ 31) :
    batch.program.noise p pl i sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 13) ∧
      (y.2.2 = true ↔ sound = true ∧ (∀ u < 14, ∀ e j, Sq (V.sq (.bit (numOf i u) e j))) ∧ ∀ j, Sq (V.sq (.nb (tn i) j))) ∧
      (V.Squares → NoiseIs V R y.2.1 y.1 i false [] 0 0 True True []) ⦄ := by
  have := numbers_val; have := candidates_val; have := number_bits_val; have := noise_bits_val; have := candidate_bits_val
  have block := (try_block T.valid hi).1
  have names {q w u} (hu : u < 14) (f : FreeAt V q w (2 * gOf u) (V.k.tryAt (tn i) + if u < 12 then 46 * u else 676 + 44 * (u - 12))) :
      Names V q w (2 * (numOf i u).g) fun t => .sign (bitSign (numOf i u) t) := by
    rw [numOf_g]
    exact f.signs fun t ht => ⟨numOf_uses block u, bitSign_no hu ht⟩
  unfold batch.program.noise
  refine spec_bind (Pₘ := fun y => Go V R p y.1 ls [] h c (12 * 47) ∧ Fill (fun j w => Names V y.1 w (2 * (numOf i (0 + j)).g)
    fun t => .sign (bitSign (numOf i (0 + j)) t)) 12 y.2.val) ?_ ?_
  · unfold batch.program.noise_loop0
    refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Go V R p y.1 ls [] h c (k * 47) ∧
      Fill (fun j w => Names V y.1 w (2 * (numOf i (0 + j)).g) fun t => .sign (bitSign (numOf i (0 + j)) t)) k y.2.val)
      _ _ _ _ (by simp) ⟨by simpa using Go.refl s, Fill.nil⟩ ?_ ?_
    · rintro u it it' ⟨q, w⟩ hu e ⟨g, f⟩
      simp only [batch.program.noise_loop0.body, e, bind_tc_ok]
      step as ⟨first, hf⟩
      rw [number_bits_val] at hf
      refine spec_bind (attempt_bits_spec T.valid hl g.stays.good g.stays.oneAt hi (by omega) (g.stays.room (by omega))) ?_
      rintro ⟨x, q'⟩ ⟨l, hx⟩
      rw [number_bits_val] at l hx
      refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_⟩
      · exact (g.then0 (g.stays.listed l)).weaken (by omega)
      · rw [hw]
        refine (f.imp fun _ _ _ a => a.mono l.quiet.toLater).push (names (by omega) ?_)
        rw [Nat.zero_add, gOf, if_pos (by omega), if_pos (by omega), ← hf]
        exact hx
    · rintro it it' ⟨q, w⟩ e hI
      simp only [batch.program.noise_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, numbers_val ▸ hI⟩
  rintro ⟨p2, numbers⟩ ⟨g2, f2⟩
  step as ⟨first, hf⟩
  rw [numbers_val, number_bits_val] at hf
  refine spec_bind (attempt_bits_spec T.valid hl g2.stays.good g2.stays.oneAt hi (by omega) (g2.stays.room (by omega))) ?_
  rintro ⟨low, p3⟩ ⟨l3, hlow⟩
  rw [noise_bits_val] at l3 hlow
  have g3 := g2.then0 (g2.stays.listed l3)
  have s3 := g3.stays
  refine spec_bind (Pₘ := fun y => Go V R p3 y.1 ls [] h (c + (12 * 47 + (124 + 1))) (2 * 45) ∧
    Fill (fun j w => Names V y.1 w (2 * (numOf i (12 + j)).g) fun t => .sign (bitSign (numOf i (12 + j)) t)) 2 y.2.val) ?_ ?_
  · unfold batch.program.noise_loop1
    refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) =>
      Go V R p3 y.1 ls [] h (c + (12 * 47 + (124 + 1))) (k * 45) ∧
      Fill (fun j w => Names V y.1 w (2 * (numOf i (12 + j)).g) fun t => .sign (bitSign (numOf i (12 + j)) t)) k y.2.val)
      _ _ _ _ (by simp) ⟨by simpa using Go.refl s3, Fill.nil⟩ ?_ ?_
    · rintro u it it' ⟨q, w⟩ hu e ⟨g, f⟩
      simp only [batch.program.noise_loop1.body, e, bind_tc_ok]
      step as ⟨i0, h0⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨first, hf⟩
      rw [numbers_val, number_bits_val] at h0; rw [candidate_bits_val] at h2
      refine spec_bind (attempt_bits_spec T.valid hl g.stays.good g.stays.oneAt hi (by omega) (g.stays.room (by omega))) ?_
      rintro ⟨x, q'⟩ ⟨l, hx⟩
      rw [candidate_bits_val] at l hx
      refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_⟩
      · exact (g.then0 (g.stays.listed l)).weaken (by omega)
      · rw [hw]
        refine (f.imp fun _ _ _ a => a.mono l.quiet.toLater).push (names (by omega) ?_)
        rw [gOf, if_neg (by omega), if_neg (by omega), show 676 + 44 * (12 + u.val - 12) = first.val by omega]
        exact hx
    · rintro it it' ⟨q, w⟩ e hI
      simp only [batch.program.noise_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, candidates_val ▸ hI⟩
  rintro ⟨p4, candidates⟩ ⟨g4', f4⟩
  have g4 := g3.then0 g4'
  refine spec_bind (noise_masks_spec T.valid hl g4.stays.good g4.stays.oneAt hi (g4.stays.room (by omega))) ?_
  rintro ⟨masks, p5⟩ ⟨l5, hm⟩
  have g5 := g4.then0 (g4.stays.listed l5)
  have l45 := l5.quiet.toLater
  have l35 := g4'.later.trans l45
  refine spec_mono (noise_form T g5.stays (numbers := numbers.deref) (candidates := candidates.deref)
    (by simpa only [deref_val] using f2.imp fun _ _ _ x => (x.mono l3.quiet.toLater).mono l35)
    ((FreeAt.signs (σ := fun j => .nb (tn i) (.ofNat _ j)) hlow fun t ht => ⟨block, rfl, ?_⟩).mono l35)
    (by simpa only [deref_val] using f4.imp fun _ _ _ x => x.mono l45) hm sound (by omega))
    fun y ⟨g6, hy⟩ => ⟨(g5.then0 g6).weaken (by norm_num), hy⟩
  simp only [Kind.signNo, Fin.val_ofNat, hf]; omega
end Refine.MoulinUnaided.Prog
