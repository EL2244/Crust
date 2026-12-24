import Refine.GraupelKeygen.Proof.Program.LateEnds
import Refine.GraupelKeygen.Proof.Program.Ranges
/-! # Rounds 11 to 17 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
open Late
theorem test_ten (V) : test V 10 = if (∀ c < 6, told V .good c = 0 ∨ told V .good c = 1) ∧ 2 ≤ (goods V).length then .ok ()
    else .error (if ∀ c < 6, told V .good c = 0 ∨ told V .good c = 1 then .FewCandidates else .OpenedValue) := by
  rw [test, if_neg (by decide), if_pos rfl]
  unfold Wire.check
  by_cases a : ∀ c < 6, told V .good c = 0 ∨ told V .good c = 1 <;> by_cases b : 2 ≤ (goods V).length
  · rw [if_pos a, if_pos b, if_pos ⟨a, b⟩]; rfl
  · rw [if_pos a, if_neg b, if_neg fun z : _ ∧ _ => b z.2, if_pos a]; rfl
  all_goals rw [if_neg a, if_neg fun z : _ ∧ _ => a z.1, if_neg a]; rfl
theorem ends_facts : ∀ r : Fin 5, rounds (12 + r) = [.ends r] ∧
    total ((before (12 + r + 1)).filter Line.Squares) = total ((before (12 + r)).filter Line.Squares) + 4 * joins r ∧
    total ((before (12 + r + 1)).filter Line.Squares) ≤ 183945 ∧ 0 < joins r ∧ joins r ≤ 21 := by decide +kernel
theorem came {l : Line} {n m : ℕ} (hn : n ≤ 18) (hl : l ∈ before n) (hm : l.len = m) : l.start + m ≤ shown.length + total (before n) :=
  hm ▸ start_le (before_prefix hn) hl
theorem secrets_val : graupel_keygen.draws.places.SECRETS ⦃ r => r.val = 222784 ⦄ := by
  unfold graupel_keygen.draws.places.SECRETS graupel_keygen.draws.places.A graupel_keygen.draws.places.S
    graupel_keygen.draws.places.G_OK graupel_keygen.draws.places.G graupel_keygen.draws.places.OK graupel_keygen.draws.places.MAIN
    graupel_keygen.draws.places.OPENING graupel_keygen.draws.places.LOCK_KEYS graupel_keygen.draws.places.LOCK_KEY
    graupel_keygen.draws.places.SIGNING graupel_keygen.draws.places.GAMMA
  step*
variable [graupel_keygen.Ext] (R : Prog.Run)
theorem stage11 : Stage R 11 := fun s p st w a => by
  have r := a.round
  have w := w (by omega)
  have hp : before 11 ++ [.masked] <+: order := before_prefix (n := 12) (by omega)
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 8) (by simp; omega) (by norm_num)) fun i hi => ?_
  rw [no_key_steps (by simp [hi])]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi, Nat.add_one_sub_one, test_ten]
  refine spec_bind (tested_spec st w (a.gram (by omega)).1 (a.gram (by omega)).2 (a.norm (by omega)) (by norm_num)) ?_
  rintro ⟨x, p1⟩ ⟨g1, hx, rx⟩
  refine spec_bind (test_masked g1.st0 (a.candidates.1.mono g1.later)
    (fun j hj => (all_rdy w _).mono (a.candidates.1.2 j hj).valid g1.later) hx rx (a.good rfl)
    (came (by omega) (by decide) rfl) hp (by norm_num)) ?_
  rintro ⟨e, kt, p2⟩ he
  by_cases ok : (∀ c < 6, told R.vals .good c = 0 ∨ told R.vals .good c = 1) ∧ 2 ≤ (goods R.vals).length
  · simp only [if_pos ok] at he ⊢
    obtain ⟨rfl, g2, ch, o, rfl, hch⟩ := he
    have l := g1.later.trans g2.later
    have b := a.mono l
    refine spec_bind (branch_ok ()) ?_
    rintro _ rfl
    exact spec.ret ⟨rfl, go l g2.st (by norm_num), { b with
      round := by simp [hi], sets := b.sets.frame (ms := [.masked]) (by simp), squares := b.squares, start := nofun, trits := by omega
      cubes := nofun, locks := nofun, mirror := nofun, points := nofun, good := nofun, chosen := fun _ => hch, ranges := b.ranges
      pairs := fun _ => b.pairs (by omega), gram := fun _ => b.gram (by omega), norm := fun _ => b.norm (by omega) }⟩
  · simp only [if_neg ok] at he ⊢
    subst he
    refine spec_bind (branch_err _) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
theorem ends_step (r : Fin 5) {s p p1 C c H} {i : Usize} (a : Inv R p (12 + r) s) (l : Later R p p1) (st : St R p1 (before (12 + r)) H c)
    (hC : CmpsAre R p1 C ((List.range 4).map (ends R.vals · r)) True) (hi : i.val + 4 = 12 + r + 1)
    (hc : c ≤ 2 ^ 26 * (12 + r) + 2 ^ 16) : C.round p1 s.squares ⦃ z =>
      Go R p z.2.1 (before (12 + r)) (rounds (12 + r)) H (2 ^ 26 * (12 + r)) (2 ^ 26) ∧
      Inv R z.2.1 (12 + r + 1) { s with round := i, squares := z.2.2, tests := { s.tests with ends := z.1 } } ⦄ := by
  obtain ⟨e1, e2, e3, e4⟩ := ends_facts r
  have lt := r.2
  have nx := before_succ (n := 12 + r) (by omega)
  rw [e1] at nx ⊢
  have hp : before (12 + r) ++ [.ends r] <+: order := nx ▸ before_prefix (by omega)
  refine spec_mono (round_spec st hp rfl hC e4 ?_ (by simp) rfl ?_ (a.squares.mono l) (blind_eq hp) (e2 ▸ e3) (by omega)) ?_
  · simp only [List.forall_mem_map]
    exact fun c _ => segments_length _ _ _ (by simp [digits]) (by omega)
  · intro t ht
    have : t / joins r < 4 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht)
    simp [value, this]
  rintro ⟨C', q, m⟩ ⟨g, hC', hm⟩
  have l2 := l.trans g.later
  have b := a.mono l2
  refine ⟨go l2 g.st (by omega), { b with
    round := hi, sets := nx ▸ b.sets.frame (ms := [.ends r]) (by simp), squares := e2 ▸ hm, start := by omega, trits := by omega
    cubes := by omega, locks := by omega, mirror := by omega, points := by omega, good := by omega
    chosen := fun _ => b.chosen (by omega), ranges := ?_, sk := ?_, ends := ?_
    pairs := fun _ => b.pairs (by omega), gram := fun _ => b.gram (by omega), norm := fun _ => b.norm (by omega) }⟩
  · have := b.sk; rwa [show min (12 + r.val - 4) 3 = min (12 + r.val + 1 - 4) 3 by omega] at this
  · have := b.ranges
    rw [if_neg (by omega)] at this ⊢
    rwa [show min (12 + r.val - 5) 5 = min (12 + r.val + 1 - 5) 5 by omega] at this
  · rw [if_neg (by omega), show min (12 + r.val + 1 - 12) 5 = r.val + 1 by omega]; exact hC'
theorem stage12 : Stage R 12 := fun s p st w a => by
  have r := a.round
  have w := w (by omega)
  obtain ⟨ch, c0, c1, mk⟩ := a.chosen le_rfl
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 9) (by simp; omega) (by norm_num)) fun i hi => ?_
  rw [no_key_steps (by simp [hi])]
  have c1 : 2#usize ≤ i := by scalar_tac
  have c2 : ¬ i ≤ 6#usize := by scalar_tac
  have c3 : 9#usize ≤ i := by scalar_tac
  have c4 : i ≤ 13#usize := by scalar_tac
  have c5 : i = 9#usize := by scalar_tac
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi, if_pos c1, if_neg c2, if_pos c3,
    if_pos c4, if_pos c5]
  refine spec_bind (test_ends st w mk (came (by omega) (by decide) rfl) a.candidates.1
    (a.pairs (by omega)) ch c0 ‹_› (a.ends.ready w) (by norm_num)) ?_
  rintro ⟨_, p1⟩ ⟨g, C, rfl, hC⟩
  refine spec_bind (ends_step R 0 (i := i) a g.later g.st0 hC (by simp [hi]) le_rfl) ?_
  rintro ⟨C', q, m⟩ h
  exact spec.ret ⟨rfl, h⟩
theorem stage_ends (k : Fin 5) (pos : 0 < k.val) : Stage R (12 + k) := fun s p st w a => by
  have r := a.round
  have lt := k.2
  have w := w (by omega)
  have hC := a.ends.ready w
  rw [if_neg (by omega), show min (12 + k.val - 12) 5 = k.val by omega] at hC
  have ok : test R.vals (12 + k.val - 1) = .ok () := by rw [test, if_neg (by omega), if_neg (by omega)]; rfl
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 9 + k) (by simp; omega) (by omega)) fun i hi => ?_
  rw [no_key_steps (by simp [hi]; omega)]
  have c1 : 2#usize ≤ i := by scalar_tac
  have c2 : ¬ i ≤ 6#usize := by scalar_tac
  have c3 : 9#usize ≤ i := by scalar_tac
  have c4 : i ≤ 13#usize := by scalar_tac
  have c5 : ¬ i = 9#usize := by scalar_tac
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, if_pos c1, if_neg c2, if_pos c3,
    if_pos c4, if_neg c5, ok]
  split
  any_goals omega
  refine spec_bind (ends_step R k (i := i) a (.refl R p) st hC (by omega) (by omega)) ?_
  rintro ⟨C', q, m⟩ h
  exact spec.ret ⟨rfl, h⟩
theorem stage17 : Stage R 17 := fun s p st w a => by
  have r := a.round
  have w := w (by omega)
  have hp : before 17 ++ [.tie 222784 2] <+: order := before_prefix (n := 18) (by omega)
  unfold graupel_keygen.program.Secrets.stage
  refine spec_bind (Pl.add_is (n := 14) (by simp; omega) (by norm_num)) fun i hi => ?_
  rw [no_key_steps (by simp [hi])]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hi]
  refine spec_bind (show gadgets.Masks.spent s.squares ⦃ b => b = true ⦄ from ?_) ?_
  · unfold gadgets.Masks.spent
    refine spec_bind (len_spec _) fun n hn => spec.ret (decide_eq_true (UScalar.eq_of_val_eq ?_))
    rw [hn, a.squares.1.len, a.squares.2]; decide +kernel
  rintro _ rfl
  refine spec_bind (Pl.assert_ok rfl) fun _ _ => ?_
  refine spec_bind (test_bits st (a.chosen (by omega)).2.2.2 (came (by omega) (by decide) rfl)
    (a.ends.ready w) (by norm_num)) ?_
  rintro ⟨x, p1⟩ ⟨g1, hx, rx⟩
  refine spec_bind secrets_val fun f hf => ?_
  refine spec_bind (tie_spec g1.st0 (by exact a.sets) hp hf (hx.congr fun t ht => ?_) rx (by norm_num)) ?_
  · rw [secret]; simp only [if_neg (show ¬ 222784 + t < 61440 by omega), if_neg (show ¬ 222784 + t < 122880 by omega),
      if_neg (show ¬ 222784 + t < 138240 by omega), if_neg (show ¬ 222784 + t < 143040 by omega),
      if_neg (show ¬ 222784 + t < 219840 by omega), if_neg (show ¬ 222784 + t < 222656 by omega),
      if_neg (show ¬ 222784 + t < 222784 by omega), Nat.add_sub_cancel_left]
  rintro ⟨_, p2⟩ ⟨g2, z, rfl, hz⟩
  have l := g1.later.trans g2.later
  have b := a.mono l
  exact spec.ret ⟨rfl, go l g2.st (by norm_num), { b with
    round := by simp [hi], sets := hz, squares := b.squares, start := nofun, trits := by omega
    cubes := nofun, locks := nofun, mirror := nofun, points := nofun, good := nofun, chosen := fun _ => b.chosen (by omega)
    ranges := b.ranges, pairs := fun _ => b.pairs (by omega), gram := fun _ => b.gram (by omega), norm := fun _ => b.norm (by omega) }⟩
theorem stage_late {n : ℕ} (h9 : 9 ≤ n) (h17 : n ≤ 17) : Stage R n := by
  interval_cases n
  exacts [stage9 R, stage10 R, stage11 R, stage12 R, stage_ends R 1 (by decide), stage_ends R 2 (by decide),
    stage_ends R 3 (by decide), stage_ends R 4 (by decide), stage17 R]
end Refine.GraupelKeygen.Program
