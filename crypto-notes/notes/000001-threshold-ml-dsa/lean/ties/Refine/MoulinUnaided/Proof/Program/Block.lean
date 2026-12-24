import Refine.MoulinUnaided.Proof.Program.NoiseDefs
/-! # src/gadgets.rs: a block of nonces -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable {V : View} {R : Run} {p p' : program.Program} {ls : List Lab} {h c b : ℕ} {rdy : Prop} {B : gadgets.NonceBlock}

deriving instance Inhabited for gadgets.Signs
theorem signs_val : moulin_core.dist.SIGNS.val = 14 := by unfold moulin_core.dist.SIGNS; rfl
theorem bits_val : moulin_core.dist.BITS.val = 7 := by unfold moulin_core.dist.BITS; rfl
theorem runs_val : moulin_core.dist.SIGNS + moulin_core.dist.BITS ⦃ (r : Usize) => r.val = 21 ⦄ := by
  have := signs_val; have := bits_val
  step as ⟨r, hr⟩
  omega
theorem m_val : ∀ j < 14, (moulin_core.dist.M.val[j]!).val = Moulin.Proof.Nonce.M (.ofNat 14 j) := by
  unfold moulin_core.dist.M; decide
theorem v_val : ∀ j < 14, (moulin_core.dist.V.val[j]!).val = Moulin.Proof.Nonce.V (.ofNat 14 j) := by
  unfold moulin_core.dist.V; decide
theorem invRoot_sq (sq : V.Squares) {s : Sign} (hs : s.Uses V.k) : invRoot (V.sq s) = (MoulinUnaided.Box.root (V.sq s))⁻¹ :=
  if_pos (sq s hs)
theorem ev_sign (sq : V.Squares) {s : Sign} (hs : s.Uses V.k) :
    ev V.k (V.sign s) = invRoot (V.sq s) • ev V.k (atom (.cell (.sign s))) := by
  rw [View.sign, map_smul, invRoot_sq sq hs]
theorem ofNat_fin {n : ℕ} [NeZero n] (j : Fin n) : Fin.ofNat n j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
theorem hadamard_eq {g j : ℕ} (hg : g < 11264) (j' : Fin 11264) (hj : j = j'.val) :
    mat .Hadamard g j = (Moulin.Proof.Nonce.Hd (.ofNat _ g) j' : Fp) := by
  have pop (x k : ℕ) : ones x k = Moulin.Proof.Nonce.pop x k := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp only [ones, Moulin.Proof.Nonce.pop, ih]
  subst hj
  simp only [mat, Moulin.Proof.Nonce.Hd, Fin.val_ofNat, Nat.mod_eq_of_lt hg, pop]
  rfl

variable [Ext]
theorem half_call (x : I64) : gadgets.half x ⦃ r => Word r ((x.val : Fp) * 2⁻¹) ⦄ :=
  spec_bind (fp_from_i64 x) fun _ h => spec_bind half_spec fun _ h' => fp_mul h h'

variable (T : Told V R) (s : St V R p ls h c)
include T s
theorem multiply_spec (n : BlockIs V R p B b 0 rdy) (hp : ls ++ twinTies 11264 (fun g => .lc (.ofNat _ b) (.ofNat _ g)) <+: plan V)
    (hc : c + 2 ^ 17 < 2 ^ 31) : B.multiply p ⦃ y =>
      Go V R p y.2 ls (twinTies 11264 fun g => .lc (.ofNat _ b) (.ofNat _ g)) h c (2 ^ 17) ∧ BlockIs V R y.2 y.1 b 1 False ⦄ := by
  unfold gadgets.NonceBlock.multiply
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  have s1 := n.sums 1 (by decide); have s2 := n.sums 2 (by decide)
  refine spec_bind (twin_ties T s s1.2 s2.2 s1.1 s2.1 n.left n.right hp (fun i _ => ⟨rfl, rfl⟩) (by omega)) ?_
  rintro ⟨w, q⟩ ⟨g, m⟩
  have n' := n.mono g.later
  exact spec.ret ⟨g.weaken (by norm_num), n'.sign, n'.sign_masks, n'.left, n'.right, n'.sums, fun _ => ⟨m, False.elim⟩,
    fun h => absurd h (by decide)⟩
theorem mix_spec (sq : V.Squares) (n : BlockIs V R p B b 1 True)
    (hp : ls ++ ties 11264 (fun g => .sg (.ofNat _ b) (.ofNat _ g)) <+: plan V) (hc : c + 2 ^ 17 < 2 ^ 31) : B.mix p ⦃ y =>
      Go V R p y.2 ls (ties 11264 fun g => .sg (.ofNat _ b) (.ofNat _ g)) h c (2 ^ 17) ∧ BlockIs V R y.2 y.1 b 2 False ⦄ := by
  unfold gadgets.NonceBlock.mix
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  have s0 := n.sums 0 (by decide); have pr := n.product le_rfl
  refine spec_bind (combine_spec s.good s0.2 pr.1 fp_one fp_one (s.room (by omega))) ?_
  rintro ⟨e, p2⟩ ⟨q2, he, re⟩
  have g2 := s.quiet q2
  refine spec_bind (map_spec g2.stays.good he (m := .Hadamard) rfl (g2.stays.room (by omega))) ?_
  rintro ⟨m, p3⟩ ⟨q3, hm, rm⟩
  have g3 := g2.then0 (g2.stays.quiet q3)
  have n3 := n.mono g3.later
  have s3 := g3.stays
  have use (i) (hi : i < 11264) : (Pr.sg (.ofNat _ b) (.ofNat _ i)).Uses V.k := ⟨n.sign.a.uses i hi, n.sign_masks.uses i hi⟩
  have j := joined T (x := fun i => .sg (.ofNat _ b) (.ofNat _ i)) (a := fun i => .sign (.sg (.ofNat _ b) (.ofNat _ i)))
    (b := fun i => .mask (.sg (.ofNat _ b) (.ofNat _ i))) use fun i _ => .inl rfl
  refine spec_bind (times_sign_call s3.good s3.layout n3.sign.a.wires n3.sign.inverses hm (rm (re s0.1 (pr.2 trivial)))
    (unused_ties T s3 n3.sign_masks hp) j (s3.room (by omega))) ?_
  rintro ⟨w, p4⟩ ⟨t, hw⟩
  have g4 := step_ties s3 n3.sign_masks.uses (fun i hi => ?_) t
  · have n4 := n3.mono g4.later
    refine spec.ret ⟨(g3.then0 g4).weaken (by norm_num), n4.sign, n4.sign_masks, n4.left, n4.right, n4.sums,
      fun _ => ⟨(n4.product le_rfl).1, False.elim⟩, fun _ => ⟨hw.congr fun i hi => ?_, False.elim⟩⟩
    have u : (Sign.sg (.ofNat 8 b) (.ofNat 11264 i)).Uses V.k := n.sign.a.uses i hi
    simp only [s3.count, T.value hp (ties_at hi), View.nx, map_smul, map_add, invRoot_sq sq u, ev_name (n.sign.a.uses i hi),
      ev_prod (use i hi)]
  · show _ = ev V.k (V.mixed _ _)
    rw [View.mixed, map_sum, ← Fin.sum_univ_eq_sum_range (fun j => mat .Hadamard i j • _)]
    refine sum_congr rfl fun j _ => ?_
    rw [hadamard_eq hi j rfl, map_smul, map_add, one_smul, one_smul]
    simp only [ofNat_fin, if_true]

/-- An input of a sum of lanes: its wires denote Y and do not wait, and its factor is F. -/
def InputIs (R : Run) (p : program.Program) (n : ℕ) (Y : ℕ → Val) (F : ℕ → Fp) (x : program.Input) : Prop :=
  (Has R p x.wires n Y ∧ Scales R p x.factor 0 n F) ∧ Rdys p x.wires
omit T s in
theorem InputIs.mono {n Y F x} (a : InputIs R p n Y F x) (l : Later R p p') : InputIs R p' n Y F x :=
  ⟨⟨a.1.1.mono l, a.1.2.mono l le_rfl⟩, a.2.mono a.1.1.valid l⟩
theorem times_input {x : gadgets.Signs} {n σ} (a : SignsAre V p x n σ) {f : U64} {t : Fp} (hf : Word f t) :
    x.times f ⦃ y => InputIs R p n (fun i => ev V.k (atom (.cell (.sign (σ i))))) (fun i => t * invRoot (V.sq (σ i))) y ⦄ :=
  spec_mono (signs_times (R := R) a hf 0) fun _ y =>
    let m := a.a.means T s; ⟨⟨y.1 ▸ m.1, y.2⟩, y.1 ▸ m.2⟩
theorem lanes_go {v : alloc.vec.Vec program.Input} {m n : ℕ} {Y : ℕ → ℕ → Val} {F : ℕ → ℕ → Fp} (pos : 0 < m)
    (f : Fill (fun j => InputIs R p n (Y j) (F j)) m v.val) (hc : c + (m + n + 1) < 2 ^ 31) :
    p.lanes v.deref ⦃ y => Go V R p y.2 ls [] h c (m + n + 1) ∧ Has R y.2 y.1 n (fun i => ∑ j ∈ range m, F j i • Y j i) ∧
      Rdys y.2 y.1 ⦄ :=
  spec_mono (lanes_spec s.good (inputs := v.deref) (by simpa using f.1) pos (Nat.zero_le _)
    (fun j hj => by simpa using (f.2 j hj).1) (s.room hc)) fun _ y =>
      ⟨s.quiet y.1, y.2.1, y.2.2.2.2 (Nat.zero_le _) fun j hj => by simpa using (f.2 j hj).2⟩
omit T s in
theorem half_eq (sq : V.Squares) (w : Fin 14 → ℤ) {g : ℕ} (use : ∀ j < 14, (runSign b j g).Uses V.k) :
    ∑ j ∈ range 14, ((w (.ofNat 14 j) : Fp) * 2⁻¹ * invRoot (V.sq (runSign b j g))) • ev V.k (atom (.cell (.sign (runSign b j g)))) =
      ev V.k (V.half w (.ofNat _ b) (.ofNat _ g)) := by
  rw [View.half, map_smul, map_sum, smul_sum, ← Fin.sum_univ_eq_sum_range (fun j => _ • ev V.k (atom (.cell (.sign (runSign b j g)))))]
  refine sum_congr rfl fun j _ => ?_
  have e : runSign b j g = .e (.ofNat _ b) (.ofNat _ g) j := by rw [runSign, if_pos j.isLt, ofNat_fin]
  rw [map_smul, ev_sign sq (e ▸ use j j.isLt), e, ofNat_fin, smul_smul, smul_smul]
  congr 1
  ring
omit T in
theorem bits_eq (sq : V.Squares) {g : ℕ} (use : ∀ j < 21, (runSign b j g).Uses V.k) :
    ∑ j ∈ range 8, (if j = 0 then (7 : Fp) * 2⁻¹ else 2⁻¹ * invRoot (V.sq (runSign b (13 + j) g))) •
      (if j = 0 then unit p else ev V.k (atom (.cell (.sign (runSign b (13 + j) g))))) =
      ev V.k (∑ e, V.bit (.lc (.ofNat _ b) (.ofNat _ g) e)) := by
  have e (j : Fin 7) : runSign b (13 + (j + 1)) g = .lc (.ofNat _ b) (.ofNat _ g) j := by
    rw [runSign, if_neg (by omega), show 13 + (j.val + 1) - 14 = j by omega, ofNat_fin]
  have t (j : Fin 7) : ev V.k (V.bit (.lc (.ofNat _ b) (.ofNat _ g) j)) = (2⁻¹ : Fp) • unit p +
      (2⁻¹ * invRoot (V.sq (runSign b (13 + (j + 1)) g))) • ev V.k (atom (.cell (.sign (runSign b (13 + (j + 1)) g)))) := by
    rw [View.bit, map_smul, map_add, ← s.unit, ev_sign sq (e j ▸ use _ (by omega)), e, smul_add, smul_smul]
  rw [sum_range_succ', map_sum, sum_congr rfl fun j _ => t j, sum_add_distrib, add_comm,
    ← Fin.sum_univ_eq_sum_range (fun j => (if j + 1 = 0 then _ else _) • (if j + 1 = 0 then _ else _))]
  simp only [if_true, Nat.add_one_ne_zero, if_false, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul Fp, smul_smul,
    Nat.cast_ofNat]

theorem signs_loop {runs : Slice program.Wires} {n m : ℕ} {σ : ℕ → ℕ → Sign} {e : Usize} (he : e.val = m) (hm : m < 100)
    (hr : Fill (fun j w => Names V p w n fun g => .sign (σ j g)) m runs.val) (sound : Bool) {v : alloc.vec.Vec gadgets.Signs}
    (hv : v.val = []) (hc : c + m * n < 2 ^ 31) :
    gadgets.NonceBlock.new_loop0 ⟨0#usize, e⟩ p runs sound v ⦃ y => Go V R p y.1 ls [] h c (m * n) ∧
      (y.2.1 = true ↔ sound = true ∧ ∀ j < m, ∀ g < n, Sq (V.sq (σ j g))) ∧ Fill (fun j x => SignsAre V y.1 x n (σ j)) m y.2.2.val ⦄ := by
  unfold gadgets.NonceBlock.new_loop0
  refine index_loop _ (fun k (y : program.Program × Bool × alloc.vec.Vec gadgets.Signs) => Go V R p y.1 ls [] h c (k * n) ∧
    (y.2.1 = true ↔ sound = true ∧ ∀ j < k, ∀ g < n, Sq (V.sq (σ j g))) ∧ Fill (fun j x => SignsAre V y.1 x n (σ j)) k y.2.2.val)
    _ _ _ _ (by simp) ⟨by simpa using Go.refl s, by simp, hv ▸ Fill.nil⟩ ?_ ?_
  · rintro i it it' ⟨q, so, w⟩ hi e ⟨g, hs, f⟩
    simp only [gadgets.NonceBlock.new_loop0.body, e, bind_tc_ok]
    have lt : i.val * n + n ≤ m * n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (slice_gives _ (by rw [hr.1]; omega)) ?_; rintro _ rfl
    refine spec_bind (signs_new T g.stays ((hr.2 i (by omega)).mono g.later) so (by omega)) ?_
    rintro ⟨x, q', so'⟩ ⟨g', hx, hs'⟩
    refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_, ?_⟩
    · exact Nat.succ_mul _ _ ▸ g.then0 g'
    · rw [hs', hs, Nat.forall_lt_succ_right, and_assoc]
    · rw [hw]; exact (f.imp fun _ _ _ a => a.mono g'.later).push hx
  · rintro it it' ⟨q, so, w⟩ e hI
    simp only [gadgets.NonceBlock.new_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, he ▸ hI⟩

theorem block_form {runs : Slice program.Wires} {last products : Array program.Wires 2#usize}
    (hr : Fill (fun j w => Names V p w 11264 fun g => .sign (runSign b j g)) 21 runs.val)
    (l0 : Names V p last.val[0]! 11264 fun g => .sign (.sg (.ofNat _ b) (.ofNat _ g)))
    (l1 : Names V p last.val[1]! 11264 fun g => .mask (.sg (.ofNat _ b) (.ofNat _ g)))
    (p0 : Names V p products.val[0]! 11264 fun g => .mask (.left (.lc (.ofNat _ b) (.ofNat _ g))))
    (p1 : Names V p products.val[1]! 11264 fun g => .mask (.right (.lc (.ofNat _ b) (.ofNat _ g))))
    (sound : Bool) (hc : c + 2 ^ 19 < 2 ^ 31) :
    gadgets.NonceBlock.new p runs last products sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 19) ∧
      (y.2.2 = true ↔ (sound = true ∧ ∀ j < 21, ∀ g < 11264, Sq (V.sq (runSign b j g))) ∧
        ∀ g < 11264, Sq (V.sq (.sg (.ofNat _ b) (.ofNat _ g)))) ∧ (V.Squares → BlockIs V R y.2.1 y.1 b 0 True) ⦄ := by
  unfold gadgets.NonceBlock.new
  refine spec_bind runs_val fun _ _ => spec_bind runs_val fun e he => ?_
  refine spec_bind (signs_loop T s he (by decide) hr sound rfl (by omega)) ?_
  rintro ⟨p2, so1, signs⟩ ⟨g2, hs1, f2⟩
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (signs_new T g2.stays (l0.mono g2.later) so1 (by omega)) ?_
  rintro ⟨sign, q, so2⟩ ⟨g3', hsign, hs2⟩
  have g3 := g2.then0 g3'
  have s3 := g3.stays
  have f3 := f2.imp fun _ _ _ a => a.mono g3'.later
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (len_spec _) fun n hn => ?_
  have hn : n.val = 11264 := hn.trans l0.wires.len
  refine spec_bind (ones_spec s3.good.toFormed (by omega)) fun ones ho => ?_
  have seven : ((UScalar.hcast .I64 moulin_core.dist.BITS).val : Fp) = 7 := by
    have : (UScalar.hcast .I64 moulin_core.dist.BITS).val = 7 := by unfold moulin_core.dist.BITS; simp [UScalar.hcast_val_eq]
    rw [this]; rfl
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (half_call _) fun f hf => spec_bind (factor_number R q 0 11264 hf) fun f1 hf1 => ?_
  have at' {i : Usize} (hi : i.val < 21) := vec_gives signs (i := i) (by rw [f3.1]; exact hi)
  let A (j i : ℕ) := ev V.k (atom (.cell (.sign (runSign b j i))))
  let W (w : Fin 14 → ℤ) (j i : ℕ) : Fp := (w (.ofNat 14 j) : Fp) * 2⁻¹ * invRoot (V.sq (runSign b j i))
  refine spec_bind (Pₘ := fun y => Fill (fun j => InputIs R q 11264 (A j) (W Moulin.Proof.Nonce.M j)) 14 y.1.val ∧
    Fill (fun j => InputIs R q 11264 (A j) (W Moulin.Proof.Nonce.V j)) 14 y.2.val) ?_ ?_
  · unfold gadgets.NonceBlock.new_loop1
    refine index_loop _ (fun k (y : alloc.vec.Vec program.Input × alloc.vec.Vec program.Input) =>
      Fill (fun j => InputIs R q 11264 (A j) (W Moulin.Proof.Nonce.M j)) k y.1.val ∧ Fill (fun j => InputIs R q 11264 (A j) (W Moulin.Proof.Nonce.V j)) k y.2.val)
      _ _ _ _ (by simp) ⟨Fill.nil, Fill.nil⟩ ?_ ?_
    · rintro i it it' ⟨la, lb⟩ hi e ⟨fa, fb⟩
      rw [signs_val] at hi
      simp only [gadgets.NonceBlock.new_loop1.body, e, bind_tc_ok]
      refine spec_bind (at' (by omega)) ?_; rintro _ rfl
      refine spec_bind (array_gives _ hi) ?_; rintro _ rfl
      refine spec_bind (half_call _) fun u hu => spec_bind (times_input T s3 (f3.2 i (by omega)) hu) fun x hx => ?_
      refine spec_bind (vec_push la x (by rw [fa.1]; omega)) fun la' ea => ?_
      refine spec_bind (at' (by omega)) ?_; rintro _ rfl
      refine spec_bind (array_gives _ hi) ?_; rintro _ rfl
      refine spec_bind (half_call _) fun u' hu' => spec_bind (times_input T s3 (f3.2 i (by omega)) hu') fun x' hx' => ?_
      refine spec_bind (vec_push lb x' (by rw [fb.1]; omega)) fun lb' eb => spec.ret ⟨_, rfl, ?_, ?_⟩
      · rw [ea]; exact fa.push (by rw [m_val i hi] at hx; exact hx)
      · rw [eb]; exact fb.push (by rw [v_val i hi] at hx'; exact hx')
    · rintro it it' ⟨la, lb⟩ e hI
      simp only [gadgets.NonceBlock.new_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, signs_val ▸ hI⟩
  rintro ⟨la, lb⟩ ⟨fa, fb⟩
  refine spec_bind runs_val fun e' he' => ?_
  let Y (j i : ℕ) : Val := if j = 0 then unit q else A (13 + j) i
  let F (j i : ℕ) : Fp := if j = 0 then (7 : Fp) * 2⁻¹ else 2⁻¹ * invRoot (V.sq (runSign b (13 + j) i))
  refine spec_bind (Pₘ := fun y => Fill (fun j => InputIs R q 11264 (Y j) (F j)) 8 y.val) ?_ fun lc fc => ?_
  · unfold gadgets.NonceBlock.new_loop2
    refine span_loop stepsSize _ (fun k (y : alloc.vec.Vec program.Input) => Fill (fun j => InputIs R q 11264 (Y j) (F j)) (k - 13) y.val)
      _ _ _ _ ?_ ?_ ?_
    · rw [signs_val]
      have one : InputIs R q 11264 (Y 0) (F 0) ⟨ones, f1⟩ := ⟨⟨hn ▸ ho.1, by rw [seven] at hf1; exact hf1⟩, ho.2⟩
      exact (Fill.nil (P := fun j => InputIs R q 11264 (Y j) (F j))).push one
    · rintro i it it' lc lo hi e fc
      rw [signs_val] at lo
      simp only [gadgets.NonceBlock.new_loop2.body, e, bind_tc_ok]
      refine spec_bind (at' (by omega)) ?_; rintro _ rfl
      refine spec_bind half_spec fun u hu => spec_bind (times_input T s3 (f3.2 i (by omega)) hu) fun x hx => ?_
      refine spec_bind (vec_push lc x (by rw [fc.1]; omega)) fun lc' ec => spec.ret (.inl ⟨_, rfl, ?_⟩)
      rw [ec, show i.val + 1 - 13 = i.val - 13 + 1 by omega]
      refine fc.push ?_
      simp only [Y, F, if_neg (show i.val - 13 ≠ 0 by omega), show 13 + (i.val - 13) = i.val by omega]
      exact hx
    · rintro it it' lc e hI
      simp only [gadgets.NonceBlock.new_loop2.body, e, bind_tc_ok]
      rw [signs_val, he'] at hI
      exact spec.ret ⟨_, rfl, hI⟩
  refine spec_bind (lanes_go T s3 (by decide) fa (by omega)) ?_
  rintro ⟨w3, p4⟩ ⟨g4, h3, r3⟩
  refine spec_bind (lanes_go T g4.stays (by decide) (fb.imp fun _ _ _ a => a.mono g4.later) (by omega)) ?_
  rintro ⟨w4, p5⟩ ⟨g5, h4, r4⟩
  have g45 := g4.then0 g5
  refine spec_bind (lanes_go T g45.stays (by decide) (fc.imp fun _ _ _ a => a.mono g45.later) (by omega)) ?_
  rintro ⟨w5, p6⟩ ⟨g6, h5, r5⟩
  have g46 := g45.then0 g6
  have all := g3.then0 g46
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec.ret ⟨all.weaken (by norm_num), by rw [hs2, hs1], fun sq => ⟨hsign.mono g46.later, l1.mono all.later,
    p0.mono all.later, p1.mono all.later, fun j hj => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  have use (g) (hg : g < 11264) (j) (hj : j < 21) : (runSign b j g).Uses V.k := (hr.2 j hj).uses g hg
  have l56 := g5.later.trans g6.later
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact ⟨r3.mono h3.valid l56, (h3.mono l56).congr fun g hg => half_eq sq _ fun j hj => use g hg j (by omega)⟩
  · exact ⟨r4.mono h4.valid g6.later, (h4.mono g6.later).congr fun g hg => half_eq sq _ fun j hj => use g hg j (by omega)⟩
  · exact ⟨r5, h5.congr fun g hg => bits_eq s3 sq (use g hg)⟩

theorem block_new {pl : placement.Placement} (hl : PlacementIs V.k pl) {i : Usize} (hi : i.val < V.k.blocks) (sound : Bool)
    (hc : c + 2 ^ 20 < 2 ^ 31) :
    batch.program.block p pl i sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 20) ∧
      (y.2.2 = true ↔ sound = true ∧ ∀ g, Sq (V.sq (.sg (.ofNat _ i) g)) ∧ (∀ j, Sq (V.sq (.e (.ofNat _ i) g j))) ∧
        ∀ j, Sq (V.sq (.lc (.ofNat _ i) g j))) ∧
      (V.Squares → BlockIs V R y.2.1 y.1 i 0 True) ⦄ := by
  unfold batch.program.block placement.BLOCK_RUNS
  refine spec_bind runs_val fun _ _ => spec_bind runs_val fun e he => ?_
  refine spec_bind (Pₘ := fun y => Go V R p y.1 ls [] h c (21 * 11265) ∧
    Fill (fun j w => Names V y.1 w 11264 fun g => .sign (runSign i j g)) 21 y.2.val) ?_ ?_
  · unfold batch.program.block_loop
    refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Go V R p y.1 ls [] h c (k * 11265) ∧
      Fill (fun j w => Names V y.1 w 11264 fun g => .sign (runSign i j g)) k y.2.val) _ _ _ _ (by simp)
      ⟨by simpa using Go.refl s, Fill.nil⟩ ?_ ?_
    · rintro j it it' ⟨q, w⟩ hj e ⟨g, f⟩
      simp only [batch.program.block_loop.body, e, bind_tc_ok]
      refine spec_bind (block_run_spec T.valid hl g.stays.good g.stays.oneAt hi (by omega) (g.stays.room (by omega))) ?_
      rintro ⟨x, q'⟩ ⟨l, hx⟩
      refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_⟩
      · exact Nat.succ_mul _ _ ▸ g.then0 (g.stays.listed l)
      · rw [hw]; exact (f.imp fun _ _ _ a => a.mono l.quiet.toLater).push hx
    · rintro it it' ⟨q, w⟩ e hI
      simp only [batch.program.block_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, he ▸ hI⟩
  rintro ⟨p2, runs⟩ ⟨g2, f⟩
  refine spec_bind (last_signs_spec T.valid hl g2.stays.good g2.stays.oneAt hi (g2.stays.room (by omega))) ?_
  rintro ⟨last, p3⟩ ⟨l3, a0, a1⟩
  have g3 := g2.then0 (g2.stays.listed l3)
  refine spec_bind (entry_masks_spec T.valid hl g3.stays.good g3.stays.oneAt hi (g3.stays.room (by omega))) ?_
  rintro ⟨products, p4⟩ ⟨l4, b0, b1⟩
  have g4 := g3.then0 (g3.stays.listed l4)
  have later := l4.quiet.toLater
  refine spec_mono (block_form T g4.stays (runs := runs.deref) (by
    simpa using f.imp fun _ _ _ a => (a.mono l3.quiet.toLater).mono later) (a0.mono later) (a1.mono later) b0 b1 sound (by omega))
    fun y ⟨g5, hs, hB⟩ => ⟨(g4.then0 g5).weaken (by norm_num), hs.trans ?_, hB⟩
  rw [and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ g => ⟨?_, fun j => ?_, fun j => ?_⟩, fun a => ⟨fun j hj g _ => ?_, fun g _ => (a _).1⟩⟩
  · simpa only [ofNat_fin] using h2 g g.isLt
  · simpa only [runSign, if_pos j.isLt, ofNat_fin] using h1 j (by omega) g g.isLt
  · simpa only [runSign, if_neg (show ¬ 14 + j.val < 14 by omega), Nat.add_sub_cancel_left, ofNat_fin] using
      h1 (14 + j) (by omega) g g.isLt
  · unfold runSign
    split_ifs
    exacts [(a _).2.1 _, (a _).2.2 _]
end Refine.MoulinUnaided.Prog
