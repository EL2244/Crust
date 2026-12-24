-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegCarried
import Refine.FlatRegistered.Proof.Same.Merkle
import Refine.FlatRegistered.Proof.Same.OpeningSums
import Refine.Flat203.Proof.Turns
import Rust.FlatVerifyRegistered.Funs.RegisteredRounds
/-! # The rounds on places and on folds -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust ControlFlow Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid)
open Aggregate.Flat (after)

theorem KEY_VALUES_spec : registered.rounds.KEY_VALUES ⦃ r => r.val = 7 ⦄ := by
  unfold registered.rounds.KEY_VALUES mldsa.L; step as ⟨r, h⟩; simpa using h
theorem RING_COLUMN_BITS_spec : registered.rounds.RING_COLUMN_BITS ⦃ r => r.val = 2 ⦄ := by
  unfold registered.rounds.RING_COLUMN_BITS primes.COEFFICIENT_BITS registered.LOG_PLACES; step as ⟨r, h⟩; simpa using h
theorem DIGEST_COLUMN_BITS_spec : registered.rounds.DIGEST_COLUMN_BITS ⦃ r => r.val = 6 ⦄ := by
  unfold registered.rounds.DIGEST_COLUMN_BITS primes.DIGEST_BITS primes.COEFFICIENT_BITS primes.DIGIT_BITS registered.LOG_PLACES
  step as ⟨r, h⟩; step as ⟨r', h'⟩; simp at h h'; omega

/-- The points have nF and nG coordinates, and the claims began at x and y. -/
def RegBoundIs (b : registered.rounds.Bound) (nF nG : ℕ) (x : Fq) (y : Fp) (st : (Fq × (ℕ → Fq)) × Fp × (ℕ → Fp)) : Prop :=
  Pt IsF b.ring.val nF st.1.2 ∧ Pt IsG b.digest.val nG st.2.2 ∧ CarF b.ring_claim x st.1.1 ∧ CarG b.digest_claim y st.2.1
theorem reg_pt_replicate {α β : Type} [Inhabited α] [Zero β] {R : α → β → Prop} {z : α} (h : R z 0) (n : ℕ) :
    Pt R (List.replicate n z) n 0 := ⟨List.length_replicate, fun i hi => by rw [getElem!_pos _ i (by simpa)]; simpa using h⟩
theorem reg_bound_new_spec (u v : Usize) (x : Fq) (y : Fp) :
    registered.rounds.Bound.new u v ⦃ b => RegBoundIs b u.val v.val x y ((x, 0), y, 0) ⦄ := by
  unfold registered.rounds.Bound.new
  refine WP.spec_bind (alloc.vec.from_elem_spec _ _ u rfl) fun t ht => WP.spec_bind (alloc.vec.from_elem_spec _ _ v rfl) fun t' ht' =>
    WP.spec_bind fq_ONE_spec fun f hf => WP.spec_bind fp_ONE_spec fun f' hf' => (WP.spec_ok _).2 ⟨?_, ?_, ⟨_, _, hf, IsF.zero, by simp⟩,
      ⟨_, _, hf', IsG.zero, by simp⟩⟩
  · show Pt IsF t.val _ 0
    rw [ht.1]; exact reg_pt_replicate IsF.zero _
  · show Pt IsG t'.val _ 0
    rw [ht'.1]; exact reg_pt_replicate IsG.zero _
theorem reg_batched_spec {p q : ℕ → Fq} (u v : Array fq.F 7#usize) (hu : Pt IsF u.val 7 p) (hv : Pt IsF v.val 7 q) :
    registered.rounds.batched u v ⦃ r => IsF r (∑ k ∈ range 7, p k * q k) ⦄ := by
  unfold registered.rounds.batched registered.rounds.batched_loop
  refine WP.spec_bind KEY_VALUES_spec fun n hn => ?_
  refine index_loop _ (fun i x => IsF x (∑ k ∈ range i, p k * q k)) _ _ n _ (by simp) (by simpa using IsF.zero) ?_ ?_
  · intro i it it' x hi e h
    simp only [registered.rounds.batched_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨f', hf'⟩
    refine WP.spec_bind (fq_mul_spec (hf ▸ hu.get _) (hf' ▸ hv.get _)) fun w hw => WP.spec_bind (fq_add_spec h hw) fun z hz => ?_
    exact (WP.spec_ok _).2 ⟨z, rfl, by rwa [sum_range_succ]⟩
  · intro it it' x e h
    simp only [registered.rounds.batched_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨x, rfl, hn ▸ h⟩
theorem position_spec (w : U64) : registered.position w ⦃ r => r.val = Aggregate.Registered.position w.val ∧ r.val < 8192 * 1023 ⦄ := by
  unfold registered.position registered.LOG_COSET registered.COSETS
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hj' : j.val = 1023 := by simp [hj]
  step as ⟨k, hk⟩
  step as ⟨t, ht⟩
  have ht' : t.val = 8192 := by simp [ht, U64.size, U64.numBits]
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨o, ho⟩
  have hk' : k.val < 1023 := by rw [hk, hj']; exact Nat.mod_lt _ (by omega)
  have hy' : y.val < 2 ^ 13 := by rw [hy, ht']; exact Nat.mod_lt _ (by omega)
  have hz' : z.val = k.val * 2 ^ 13 := by
    rw [hz, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits]; exact Nat.mod_eq_of_lt (by simp; omega)
  have ho' : o.val = k.val * 2 ^ 13 + y.val := by
    rw [ho, UScalar.val_or, hz', Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hy']
  have hc : (UScalar.cast .U32 o).val = o.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [hc, ho', Aggregate.Registered.position]
  refine ⟨?_, by omega⟩
  rw [hk, hy, hj', ht', hi, Nat.shiftRight_eq_div_pow]; simp; omega

variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop} {P : Pub} {g : ℕ}

/-! ## Rounds -/

/-- One round over F', and one over both fields, on coordinate j. -/
def regDigitRound (c : Ctx) (j : ℕ) (st : Fp × (ℕ → Fp)) : Soft (St c) (Fp × (ℕ → Fp)) := do
  let u ← (tape c).readOf B; let v ← (tape c).readOf B; let y ← (tape c).drawOf B
  pure (after st.1 u v y, Function.update st.2 j y)
@[inherit_doc regDigitRound]
def regBothRound (c : Ctx) (j : ℕ) (st : (Fq × (ℕ → Fq)) × Fp × (ℕ → Fp)) : Soft (St c) ((Fq × (ℕ → Fq)) × Fp × (ℕ → Fp)) := do
  let u ← (tape c).readOf A; let v ← (tape c).readOf A; let u' ← (tape c).readOf B; let v' ← (tape c).readOf B
  let x ← (tape c).drawOf A; let y ← (tape c).drawOf B
  pure ((after st.1.1 u v x, Function.update st.1.2 j x), after st.2.1 u' v' y, Function.update st.2.2 j y)
theorem reg_digitRounds_cons (j : ℕ) (ks st) : (tape c).digitRounds B (j :: ks) st = regDigitRound c j st >>= (tape c).digitRounds B ks := by
  simp only [Tape.digitRounds, regDigitRound, bind_assoc, pure_bind]
theorem reg_grind_zero : (tape c).grind 0 = pure () := by
  show Flat203.grind (F := c.F) c.g 0 = _
  unfold Flat203.grind
  exact if_pos rfl
theorem reg_bothRounds_cons (j : ℕ) (ks st) : (tape c).bothRounds A B true 0 (fun _ => after) (j :: ks) st =
    regBothRound c j st >>= (tape c).bothRounds A B true 0 (fun _ => after) ks := by
  simp only [Tape.bothRounds, regBothRound, bind_assoc, pure_bind, Tape.ifDigest, if_true, reg_grind_zero]

theorem both_rounds_spec {nF nG : ℕ} {x y st b} (h : Rep c a k tr s m) (n : Usize) (hF : n.val ≤ nF) (hG : n.val ≤ nG)
    (hb : RegBoundIs b nF nG x y st) : registered.rounds.both_rounds tr n b ⦃ o => Agrees (Rep c a 0) m
      (fun _ z => RegBoundIs o.2.2 nF nG x y z) o.1 o.2.1 ((tape c).bothRounds A B true 0 (fun _ => after) (List.range n.val).reverse st s) ⦄ := by
  unfold registered.rounds.both_rounds registered.rounds.both_rounds_loop
  refine agreed_loop _ 0#usize n (by simp) Prod.fst (fun i => regBothRound c (n.val - 1 - i))
    (fun i => (tape c).bothRounds A B true 0 (fun _ => after) (List.range (n.val - i)).reverse)
    (fun _ z w => RegBoundIs z.2 nF nG x y w) (fun _ => Rep c a 0) ?_ ?_ ?_ hb (h.mono le_rfl (Nat.zero_le _))
  · intro i _ hi w
    rw [show n.val - i = n.val - (i + 1) + 1 by omega, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, reg_bothRounds_cons, show n.val - 1 - i = n.val - (i + 1) by omega]
  · rintro i it it' ⟨t, b⟩ w s m - hi e ⟨b1, b2, b3, b4⟩ h
    dsimp only at b1 b2 b3 b4 h
    simp only [registered.rounds.both_rounds_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    have el : n.val - 1 - i.val = l.val := by omega
    rw [el]
    refine Agrees.read (read_f_spec h) (fun u t1 u' s1 m1 hu h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.read (read_f_spec h) (fun v t2 v' s2 m2 hv h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.read (read_fp_spec h) (fun p t3 p' s3 m3 hp h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.read (read_fp_spec h) (fun q t4 q' s4 m4 hq h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Returns.draw (draw_f_spec (k := dp) (h.mono le_rfl (by decide))) fun z t5 z' s5 m5 hz h => ?_
    conv => arg 1; simp only [uncurry_apply_pair]
    refine Returns.draw (draw_fp_spec (k := 0) (h.mono le_rfl (by decide))) fun z₂ t6 z₂' s6 m6 hz₂ h => ?_
    conv => arg 1; simp only [uncurry_apply_pair]
    refine WP.spec_bind (carF_after b3 (by simpa using hu) (by simpa using hv) hz) fun cF hcF => ?_
    refine WP.spec_bind (carG_after b4 (by simpa using hp) (by simpa using hq) hz₂) fun cG hcG => ?_
    have l1 := b1.1
    have l2 := b2.1
    step as ⟨_, back, _, hback⟩
    step as ⟨_, back', _, hback'⟩
    refine Agrees.pure ⟨rfl, ?_, ?_, hcF, hcG⟩ h
    · rw [hback]; show Pt IsF (b.ring.set l z).val _ _
      rw [alloc.vec.Vec.set_val_eq]; exact b1.set hz
    · rw [hback']; show Pt IsG (b.digest.set l z₂).val _ _
      rw [alloc.vec.Vec.set_val_eq]; exact b2.set hz₂
  · rintro it it' ⟨t, b⟩ w s m e q h
    simp only [registered.rounds.both_rounds_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Nat.sub_self]
    exact Agrees.pure q h

theorem digest_rounds_spec {nF nG : ℕ} {x y u st b} (h : Rep c a k tr s m) (lo hi : Usize) (hl : lo.val ≤ hi.val) (h1 : 1 ≤ hi.val)
    (hG : hi.val ≤ nG) (hb : RegBoundIs b nF nG x y (u, st)) : registered.rounds.digest_rounds tr lo hi b ⦃ o => Agrees (Rep c a 0) m
      (fun _ z => RegBoundIs o.2.2 nF nG x y (u, z)) o.1 o.2.1 ((tape c).digitRounds B (List.range' lo.val (hi.val - lo.val)).reverse st s) ⦄ := by
  unfold registered.rounds.digest_rounds registered.rounds.digest_rounds_loop
  refine agreed_loop _ lo hi hl Prod.fst (fun i => regDigitRound c (hi.val - 1 - (i - lo.val)))
    (fun i => (tape c).digitRounds B (List.range' lo.val (hi.val - i)).reverse)
    (fun _ z w => RegBoundIs z.2 nF nG x y (u, w)) (fun _ => Rep c a 0) ?_ ?_ ?_ hb (h.mono le_rfl (Nat.zero_le _))
  · intro i h0 hi' w
    rw [show hi.val - i = hi.val - (i + 1) + 1 by omega, List.range'_concat, List.reverse_append, List.reverse_singleton,
      List.singleton_append, reg_digitRounds_cons, show hi.val - 1 - (i - lo.val) = lo.val + 1 * (hi.val - (i + 1)) by omega]
  · rintro i it it' ⟨t, b⟩ w s m h0 hi' e ⟨b1, b2, b3, b4⟩ h
    dsimp only at b1 b2 b3 b4 h
    simp only [registered.rounds.digest_rounds_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    step as ⟨l, hl'⟩
    have el : hi.val - 1 - (i.val - lo.val) = l.val := by omega
    rw [el]
    refine Agrees.read (read_fp_spec h) (fun p t3 p' s3 m3 hp h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.read (read_fp_spec h) (fun q t4 q' s4 m4 hq h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Returns.draw (draw_fp_spec (k := 0) (h.mono le_rfl (by decide))) fun z₂ t6 z₂' s6 m6 hz₂ h => ?_
    conv => arg 1; simp only [uncurry_apply_pair]
    refine WP.spec_bind (carG_after b4 (by simpa using hp) (by simpa using hq) hz₂) fun cG hcG => ?_
    have l2 := b2.1
    step as ⟨_, back', _, hback'⟩
    refine Agrees.pure ⟨rfl, b1, ?_, b3, hcG⟩ h
    rw [hback']; show Pt IsG (b.digest.set l z₂).val _ _
    rw [alloc.vec.Vec.set_val_eq]; exact b2.set hz₂
  · rintro it it' ⟨t, b⟩ w s m e q h
    simp only [registered.rounds.digest_rounds_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Nat.sub_self]
    exact Agrees.pure q h

/-! ## Places -/

omit X in
theorem pt_seven : Pt IsF (Array.repeat 7#usize fq.F.ZERO).val 7 0 := by simpa using reg_pt_replicate IsF.zero 7
theorem read_keys_spec (h : Rep c a k tr s m) : registered.rounds.read_keys tr ⦃ r tr' =>
    Agrees (Rep c a 0) m (fun v y => Pt IsF v.val 7 y) r tr' (many ((tape c).readOf A) 7 s) ⦄ := by
  unfold registered.rounds.read_keys registered.rounds.read_keys_loop
  refine WP.spec_bind KEY_VALUES_spec fun n hn => ?_
  rw [many_eq]
  refine WP.spec_mono (agreed_loop (res' := Prod.fst) (rd' := Prod.snd) (R' := fun _ v y => Pt IsF v.val 7 y) _ 0#usize n (by simp) Prod.fst
    (fun i p => (tape c).readOf A >>= fun x => pure (Function.update p i x)) (fun i => manyFrom ((tape c).readOf A) i (7 - i))
    (fun _ z w => Pt IsF z.2.val 7 w) (fun _ => Rep c a 0) (fun i _ hi => manyFrom_step _ (hn ▸ hi)) ?_ ?_ pt_seven
    (h.mono le_rfl (Nat.zero_le _))) fun ⟨_, _⟩ h => h
  · rintro i it it' ⟨t, v⟩ w s m - hi e q h
    simp only [registered.rounds.read_keys_loop.body, e, bind_tc_ok]
    refine Agrees.read (read_f_spec h) (fun u t1 u' s1 m1 hu h => ?_) fun _ _ => by simp [branch_err, residual_err, turn]
    conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨v', hv'⟩
    refine Agrees.pure ⟨rfl, ?_⟩ (h.mono le_rfl (Nat.zero_le _))
    rw [hv', Array.set_val_eq]; exact Pt.set q hu
  · rintro it it' ⟨t, v⟩ w s m e q h
    simp only [registered.rounds.read_keys_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn]
    exact Agrees.pure q h
theorem draw_batch_spec (h : Rep c a (dq * 7) tr s m) : registered.rounds.draw_batch tr ⦃ v tr' =>
    Returns (Rep c a 0) m (fun v y => Pt IsF v.val 7 y) v tr' (many ((tape c).drawOf A) 7 s) ⦄ := by
  unfold registered.rounds.draw_batch registered.rounds.draw_batch_loop
  refine WP.spec_bind KEY_VALUES_spec fun n hn => ?_
  rw [many_eq]
  refine WP.spec_bind (agreed_loop (ε := Refusal) (res' := fun o => .Ok o.2.2) (rd' := fun o => (⟨o.1, o.2.1⟩ : Reader))
    (R' := fun _ v y => Pt IsF v.val 7 y) (Rep' := Rep c a 0) _ 0#usize n (by simp) Prod.fst
    (fun i p => (tape c).drawOf A >>= fun x => pure (Function.update p i x)) (fun i => manyFrom ((tape c).drawOf A) i (7 - i))
    (fun _ z w => Pt IsF z.2.val 7 w) (fun i => Rep c a (dq * (7 - i))) (fun i _ hi => manyFrom_step _ (hn ▸ hi)) ?_ ?_ pt_seven h)
    fun ⟨_, _, _⟩ h => by have := Agrees.ok.1 h; exact (WP.spec_ok _).2 this
  · rintro i it it' ⟨t, v⟩ w s m - hi e q h
    simp only [registered.rounds.draw_batch_loop.body, e, bind_tc_ok]
    refine Returns.draw (draw_f_spec (k := dq * (7 - (i.val + 1))) (h.mono le_rfl ?_)) fun u t1 u' s1 m1 hu h => ?_
    · rw [show 7 - i.val = 7 - (i.val + 1) + 1 by omega, Nat.mul_succ]
    conv => arg 1; simp only [uncurry_apply_pair]
    step as ⟨v', hv'⟩
    refine Agrees.pure ⟨rfl, ?_⟩ h
    rw [hv', Array.set_val_eq]; exact Pt.set q hu
  · rintro it it' ⟨t, v⟩ w s m e q h
    simp only [registered.rounds.draw_batch_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn] at h ⊢
    exact Agrees.pure q h

theorem places_spec (h : Rep c a k tr s m) : registered.rounds.places tr ⦃ r tr' =>
    Agrees (Rep c a 0) m PlacesIs r tr' (Flat203.Reg.places (tape c) A B s) ⦄ := by
  refine Agrees.paired ?_
  unfold registered.rounds.places Flat203.Reg.places
  refine Agrees.read (read_keys_spec h) (fun key t1 key' s1 m1 hkey h => ?_) fun _ _ => by
    simp [branch_err, residual_err]
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.read (read_fp_spec h) (fun mat t2 mat' s2 m2 hmat h => ?_) fun _ _ => by
    simp [branch_err, residual_err]
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.draw (draw_batch_spec (h.mono le_rfl (by decide))) fun φ t3 φ' s3 m3 hφ h => ?_
  conv => arg 1; simp only [uncurry_apply_pair]
  obtain ⟨u, eu, hu⟩ := WP.spec_imp_exists RING_COLUMN_BITS_spec
  obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists DIGEST_COLUMN_BITS_spec
  simp only [eu, ev, bind_tc_ok]
  refine WP.spec_bind (reg_bound_new_spec u v (∑ k ∈ range 7, φ' k * key' k) mat') fun b hb => ?_
  have e1 := digest_rounds_spec h u v (by omega) (by omega) le_rfl hb
  rw [hu, hv] at e1
  refine Agrees.seq e1 ?_ ?_
  swap
  · rintro ⟨r, t, b⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨r, t4, b1⟩ _ o s4 m4 rfl hb1 h
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have e2 := both_rounds_spec h u (by omega) (by omega) hb1
  rw [hu] at e2
  refine Agrees.seq e2 ?_ ?_
  swap
  · rintro ⟨r, t, b⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨r, t5, b2⟩ _ z s5 m5 rfl ⟨c1, c2, c3, c4⟩ h
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (reg_batched_spec φ key hφ hkey) fun f hf => WP.spec_bind (carF_from c3 hf) fun f1 hf1 =>
    WP.spec_bind (carG_from c4 hmat) fun f2 hf2 => (WP.spec_ok _).2 (Agrees.pure ⟨hkey, hmat, hφ, c1, c2, hf1, hf2⟩ h)

/-! ## Folds -/

theorem reg_bare_first (n : ℕ) : (tape c).bare (n + 1) = (tape c).bare 1 >>= fun u => (tape c).bare n >>= fun v => pure (u ++ v) := by
  show Flat203.bare (F := c.F) c.g (n + 1) = Flat203.bare (F := c.F) c.g 1 >>= fun u => Flat203.bare (F := c.F) c.g n >>= fun v => pure (u ++ v)
  induction n with
  | zero => simp [Flat203.bare]
  | succ n ih =>
    rw [Flat203.bare.eq_2 (F := c.F) c.g (n + 1)]
    conv => lhs; rw [ih]
    conv => rhs; rw [Flat203.bare.eq_2 (F := c.F) c.g n]
    simp only [bind_assoc, pure_bind, List.append_assoc]
/-- The positions that the words name. -/
def RegPlaced (n : ℕ) (v : alloc.vec.Vec U32) (w : List Word) : Prop :=
  v.val.map (·.val) = w.map (fun x => Aggregate.Registered.position x.val) ∧ w.length = n ∧ ∀ x ∈ v.val, x.val < 8192 * 1023
theorem draw_positions_spec (n : Usize) (hn : n.val ≤ 60) (h : Rep c a (k + n.val) tr s m) :
    registered.rounds.draw_positions tr n ⦃ v tr' => Returns (Rep c a k) m (RegPlaced n.val) v tr' ((tape c).bare n.val s) ⦄ := by
  unfold registered.rounds.draw_positions registered.rounds.draw_positions_loop
  refine WP.spec_bind (agreed_loop (ε := Refusal) (res' := fun o => .Ok o.2.2) (rd' := fun o => (⟨o.1, o.2.1⟩ : Reader))
    (R' := fun _ => RegPlaced n.val) (Rep' := Rep c a k) _ 0#usize n (by simp) Prod.fst
    (fun _ l => (tape c).bare 1 >>= fun u => pure (l ++ u)) (fun i l => (tape c).bare (n.val - i) >>= fun u => pure (l ++ u))
    (fun i z w => RegPlaced i z.2 w) (fun i => Rep c a (k + (n.val - i))) ?_ ?_ ?_ (y := []) ⟨rfl, rfl, by simp⟩ h) ?_
  · intro i _ hi l
    rw [show n.val - i = n.val - (i + 1) + 1 by omega, reg_bare_first]
    simp only [bind_assoc, pure_bind, List.append_assoc]
  · rintro i it it' ⟨t, v⟩ w s m - hi e ⟨q1, q2, q3⟩ h
    dsimp only at q1 q2 q3 h
    simp only [registered.rounds.draw_positions_loop.body, e, bind_tc_ok]
    refine Returns.draw (draw_spec (k := k + (n.val - (i.val + 1))) (h.mono le_rfl (by omega))) fun u t1 u' s1 m1 hu h => ?_
    conv => arg 1; simp only [uncurry_apply_pair]
    refine WP.spec_bind (position_spec u) fun x hx => ?_
    have hl : v.val.length = i.val := by simpa [q2] using congrArg List.length q1
    step as ⟨v', hv'⟩
    subst hu
    refine Agrees.pure ⟨rfl, ?_, by simp [q2], ?_⟩ h
    · simp [hv', q1, hx.1]
    · rw [hv']; exact List.forall_mem_append.2 ⟨q3, List.forall_mem_singleton.2 hx.2⟩
  · rintro it it' ⟨t, v⟩ w s m e q h
    simp only [registered.rounds.draw_positions_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Nat.sub_self] at h ⊢
    refine Agrees.after (y := []) (m' := False) rfl ?_
    rw [List.append_nil, or_false]
    exact Agrees.pure q h
  · rintro ⟨_, _, _⟩ h
    simp only [List.nil_append, bind_pure] at h
    have := Agrees.ok.1 h
    exact (WP.spec_ok _).2 this

omit X in
theorem reg_to_vec {T : Type} (i : core.clone.Clone T) (hi : ∀ x, i.clone x = ok x) (v : Slice T) :
    alloc.slice.Slice.to_vec i v ⦃ r => r.val = v.val ⦄ :=
  WP.spec_mono (alloc.slice.Slice.to_vec_spec i v fun x _ => hi x) fun _ h => by rw [h]; rfl
theorem key_rows_spec (h : Rep c a k tr s m) (nm root) (xs : Slice U32) (hl : xs.length ≤ 60) :
    registered.open tr (nm, root) xs ⦃ r tr' => Agrees (Rep c a k) m (fun o z => o.name = nm ∧ o.root = root ∧
      o.queries.val = xs.val ∧ o.distinct.val.map (·.val) = Flat203.distinct (xs.val.map (·.val)) ∧ wds o.rows.val = z.1 ∧
        z.1.length = (Flat203.distinct (xs.val.map (·.val))).length * 136 ∧ wds o.siblings.val = z.2) r tr'
      (((tape c).hint ((Flat203.distinct (xs.val.map (·.val))).length * 136) >>= fun rows =>
        (tape c).hint (Flat203.siblings 23 (Flat203.distinct (xs.val.map (·.val))) * c.F.hw) >>= fun sibs => pure (rows, sibs)) s) ⦄ := by
  refine Agrees.paired ?_
  unfold registered.open registered.LEAF_WORDS registered.DEPTH
  refine WP.spec_bind (distinct_spec xs) fun d hd => ?_
  have l1 : d.val.length = (Flat203.distinct (xs.val.map (·.val))).length := by rw [← hd, List.length_map]
  have l2 : d.val.length ≤ 60 := by have := distinct_length (xs.val.map (·.val)); simp at this hl; omega
  step as ⟨n, hn⟩
  have e1 := hints_spec h n
  rw [show n.val = (Flat203.distinct (xs.val.map (·.val))).length * 136 by simpa [l1] using hn] at e1
  refine Agrees.read e1 (fun w t1 w' s1 m1 hw' h => ?_) fun _ _ => by simp [branch_err, residual_err]
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (reg_to_vec _ (fun _ => rfl) w) fun rows hrows => ?_
  refine WP.spec_bind (siblings_spec 23#usize _ (by simp) (by simp; omega)) fun j hj => ?_
  have hr := hw_range
  have j2 := hj.2
  simp only [deref_val] at hj j2
  rw [DIGEST_eq]
  have j3 : j.val * HW.val ≤ Usize.max := by
    have : j.val ≤ 23 * 60 := j2.trans (Nat.mul_le_mul_left _ l2)
    exact (Nat.mul_le_mul this hr.2).trans (le_trans (by norm_num) usize_big)
  step as ⟨n', hn'⟩
  have e2 := hints_spec h n'
  rw [show n'.val = Flat203.siblings 23 (Flat203.distinct (xs.val.map (·.val))) * c.F.hw by
    rw [hn', hj.1, c.hw, ← hd]; rfl] at e2
  refine Agrees.read e2 (fun u t2 u' s2 m2 hu h => ?_) fun _ _ => by simp [branch_err, residual_err]
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (reg_to_vec _ (fun _ => rfl) u) fun sibs hsibs => WP.spec_bind (reg_to_vec _ (fun _ => rfl) xs) fun q hq => ?_
  refine (WP.spec_ok _).2 (Agrees.pure ⟨rfl, rfl, hq, hd, hrows ▸ hw'.1, ?_, hsibs ▸ hu.1⟩ h)
  rw [← hw'.1, wds_length]; exact hw'.2

theorem folds_spec (h : Rep c a k tr s m) {st} (hs : RegStIs st P g) (first) : registered.rounds.folds tr st ⦃ r tr' =>
    Agrees (Rep c a 0) m (fun x f => FoldsIs x P first f ∧ x.opened.name = st.name ∧ x.opened.root = st.root) r tr'
      (Flat203.Reg.folds (tape c) A B P g c.F.hw first s) ⦄ := by
  refine Agrees.paired ?_
  obtain ⟨q1, q2, q3⟩ := hs.pin.tq
  obtain ⟨g1, g2, g3⟩ := hs.pin.nonce
  unfold registered.rounds.folds Flat203.Reg.folds
  have e0 := grind_spec h st.pin.grind_queries (by rw [g1]; exact g3)
  rw [g1, show afterGrind g k = 207 from if_neg (by omega)] at e0
  refine Agrees.read e0 (fun _ t0 _ s0 m0 _ h => ?_) fun _ _ => by simp [branch_err, residual_err]
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have e1 := draw_positions_spec (k := dp + dq) st.pin.queries (by omega) (h.mono le_rfl (by show 5 + 9 + _ ≤ _; omega))
  rw [q1] at e1
  refine Returns.draw e1 fun xs t1 w s1 m1 ⟨x1, x2, x3⟩ h => ?_
  conv => arg 1; simp only [uncurry_apply_pair]
  refine Returns.draw (draw_f_spec h) fun γ t2 γ' s2 m2 hγ h => ?_
  conv => arg 1; simp only [uncurry_apply_pair]
  refine Returns.draw (draw_fp_spec (k := 0) (h.mono le_rfl (by simp))) fun δ t3 δ' s3 m3 hδ h => ?_
  conv => arg 1; simp only [uncurry_apply_pair]
  have lx : xs.val.length = P.tq := by simpa [x2] using congrArg List.length x1
  have e2 := key_rows_spec h st.name st.root (alloc.vec.Vec.deref xs) (by simp; omega)
  simp only [deref_val, x1] at e2
  have assoc : ∀ {α β γ : Type} (x : Soft (St c) α) (y : Soft (St c) β) (f : α → β → Soft (St c) γ),
      (x >>= fun u => y >>= fun v => f u v) = (x >>= fun u => y >>= fun v => pure (u, v)) >>= fun z => f z.1 z.2 := by
    intros; simp only [bind_assoc, pure_bind]
  rw [assoc]
  refine Agrees.read e2 (fun o t4 z s4 m4 ⟨o1, o2, o3, o4, o5, o6, o7⟩ h => ?_) fun _ _ => by
    simp [branch_err, residual_err]
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hn := hs.pin.n
  have n14 : P.n ≤ 14 := by
    have := hs.pin.ok.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  unfold pins.registered.RegisteredPin.log_entries registered.LOG_PLACES
  step as ⟨n, en⟩
  have en' : n.val = P.n + 6 := by simpa [hn] using en
  let q : Flat203.Reg.Queried Fq Fp := ⟨w.map fun v => Aggregate.Registered.position v.val, γ', δ', z.1, z.2⟩
  refine WP.spec_bind (reg_bound_new_spec n n (first q).1 (first q).2) fun b hb => ?_
  have e3 := both_rounds_spec h n le_rfl le_rfl hb
  rw [en'] at e3
  refine Agrees.seq e3 ?_ ?_
  swap
  · rintro ⟨r, t, b⟩ e rfl; simp [branch_err, residual_err]
  rintro ⟨r, t5, b2⟩ _ y s5 m5 rfl ⟨c1, c2, c3, c4⟩ h
  conv => arg 1; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (WP.spec_ok _).2 (Agrees.pure ⟨⟨⟨⟨o3 ▸ x1, by simpa using x2, fun v hv => ?_⟩, o4, ⟨o5, o6⟩, o7⟩, x1, c1, c2, ⟨hγ, hδ⟩,
    c3, c4⟩, o1, o2⟩ h)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (x1 ▸ hv)
  exact x3 u hu

end Refine.FlatRegistered.Code
