import Refine.MoulinUnaided.Proof.Program.KeyAfter
/-! # src/keygen/program.rs up to keep, with the trits of src/gadgets.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open keygen.program
variable {V : View} {R : Run} {p : program.Program} {ls : List Lab} {h c n : ℕ} {y : KeygenProgram}

theorem range_blinds : ∀ r : Fin 5, (keyRanges.flatMap fun x => (List.range (x.len r - 1)).map fun t =>
    Kind.keygen.blindNo (roundBlind x r t)) = List.range' (30984 + ![132, 258, 445, 475, 487] r) (![126, 60, 30, 12, 6] r) := by
  decide +kernel
theorem cap_blinds : ∀ r : Fin 5, (keyCaps.flatMap fun x => (List.range (x.len r - 1)).map fun t =>
    Kind.keygen.blindNo (roundBlind x r t)) = List.range' (30984 + ![493, 577, 617, 637, 645] r) (![84, 40, 20, 8, 4] r) := by
  decide +kernel
theorem noRows_rounds {cs r} (hr : r < 5) : NoRows (roundTies cs r) :=
  noRows_of fun l hl => by obtain ⟨_, -, _, _, -, rfl⟩ := (Ord.mem_rounds hr).1 hl; simp
theorem of_eq {α : Type} {x x' : Result α} {Q} (e : x = x') (h : x' ⦃ Q ⦄) : x ⦃ Q ⦄ := e ▸ h
theorem all_rdy (w : p.waiting.val = []) (ws : program.Wires) : Rdys p ws := fun _ _ => rdy_of_none w _
theorem KeyPart.up (a : KeyPart V R n y p) (h : 8 ≤ n) : KeyPart V R (n + 1) y p :=
  ⟨fun _ => a.trits (by omega), fun _ => a.cubes (by omega), fun _ => a.s (by omega), fun _ => a.vector h⟩
/-- What a stage that passes gives. -/
def Passed (V : View) (R : Run) (n : ℕ) (p : program.Program) (z : core.result.Result Bool error.Abort × KeygenProgram × program.Program) : Prop :=
  z.1 = .Ok true ∧ St V R z.2.2 (before V (n + 1)) (before V n).length (2 ^ 26 * (n + 1)) ∧ KeyInv V R (n + 1) z.2.1 z.2.2 ∧
    z.2.2.layout = p.layout
theorem passed (hk : V.k = .keygen) (hn : 4 ≤ n) {y' p' c'} (l : Later R p p') (s : St V R p' (before V n ++ keygenRound n) (before V n).length c')
    (hc : c' ≤ 2 ^ 26 * (n + 1)) (sets : AllCarried V y'.sets.val (before V n ++ keygenRound n))
    (inv : AllCarried V y'.sets.val (before V (n + 1)) → KeyInv V R (n + 1) y' p') : Passed V R n p (.Ok true, y', p') := by
  rw [← round_make hk, ← before_succ hn] at s sets
  exact ⟨rfl, s.weaken hc, inv sets, l.layout⟩
theorem planned (hk : V.k = .keygen) (hn : 4 ≤ n) (h17 : n ≤ 17) : before V n ++ keygenRound n <+: plan V := by
  rw [← round_make hk, ← before_succ hn]; exact before_prefix (by rw [hk]; exact Nat.succ_le_succ h17)

variable [Ext] (T : Told V R) (hk : V.k = .keygen)
include T hk
theorem early_spec (s : St V R p ls h c) (r : Fin 5) (hr : y.round.val = r + 2) (a : CandsAre V R p y.test.candidates.val 6)
    (b : PairsAre V R p y.test.pairs.val 6) (rdy : ∀ x : Fin 6, Rdys p y.test.pairs.val[x.val]!)
    (h0 : r.val = 0 → y.test.ranges.lists.val = []) (h1 : r.val ≠ 0 → CmpsAre V R p y.test.ranges keyRanges r True)
    (hm : MasksAt V p y.masks 649 30984 (![132, 258, 445, 475, 487] r)) (hp : ls ++ roundTies keyRanges r <+: plan V)
    (hc : c + 2 ^ 18 < 2 ^ 31) : early y p ⦃ z => ∃ C m, z.1 = .Ok true ∧ z.2.1 = { y with masks := m, test := { y.test with ranges := C } } ∧
      Go V R p z.2.2 ls (roundTies keyRanges r) h c (2 ^ 18) ∧ CmpsAre V R z.2.2 C keyRanges (r + 1) False ∧
      MasksAt V z.2.2 m 649 30984 (![258, 318, 475, 487, 493] r) ⦄ := by
  unfold early
  refine spec_bind (show _ ⦃ (z : KeyTest × program.Program) => Go V R p z.2 ls [] h c (2 ^ 16) ∧ ∃ C, z.1 = { y.test with ranges := C } ∧
    CmpsAre V R z.2 C keyRanges r True ⦄ from ?_) ?_
  · by_cases z : r.val = 0
    · rw [if_pos (by scalar_tac), z]; exact test_ranges T s a b rdy (h0 z) (by omega)
    · rw [if_neg (by scalar_tac)]; exact spec.ret ⟨(Go.refl s).weaken (by norm_num), _, rfl, h1 z⟩
  rintro ⟨_, p1⟩ ⟨g, C, rfl, hC⟩
  have small : ![126, 60, 30, 12, 6] r ≤ 126 ∧ ![132, 258, 445, 475, 487] r + ![126, 60, 30, 12, 6] r = ![258, 318, 475, 487, 493] r ∧
    ![258, 318, 475, 487, 493] r ≤ 649 := by fin_cases r <;> decide
  refine spec_bind (round_spec T g.st0 hC r.2 (hm.mono g.later) (hk ▸ range_blinds r) (by omega) hp (by omega)) ?_
  rintro ⟨C', p2, m⟩ ⟨g2, hC', hm'⟩
  exact spec.ret ⟨C', m, rfl, rfl, .of (g.later.trans g2.later) g2.st (by omega), hC', small.2.1 ▸ hm'⟩
theorem late_spec (s : St V R p ls h c) (r : Fin 5) (hr : y.round.val = r + 9) (a : CandsAre V R p y.test.candidates.val 6)
    (b : PairsAre V R p y.test.pairs.val 6) (rdy : ∀ x : Fin 6, Rdys p y.test.pairs.val[x.val]!)
    (caps : ∀ i : Fin 2, y.params.caps.val[i.val]!.val = V.cap i) (back : Back V R p y.test.masked.first.val 2 fun i => .o (.ofNat _ i))
    (ch : ∀ i : Fin 2, y.test.chosen.val[i.val]!.val = (V.goods.getD i 0).val)
    (h0 : r.val = 0 → y.test.tests.lists.val = []) (h1 : r.val ≠ 0 → CmpsAre V R p y.test.tests keyCaps r True)
    (hm : MasksAt V p y.masks 649 30984 (![493, 577, 617, 637, 645] r)) (hp : ls ++ roundTies keyCaps r <+: plan V)
    (hc : c + 2 ^ 18 < 2 ^ 31) : late y p ⦃ z => ∃ C m, z.1 = .Ok true ∧ z.2.1 = { y with masks := m, test := { y.test with tests := C } } ∧
      Go V R p z.2.2 ls (roundTies keyCaps r) h c (2 ^ 18) ∧ CmpsAre V R z.2.2 C keyCaps (r + 1) False ∧
      MasksAt V z.2.2 m 649 30984 (![577, 617, 637, 645, 649] r) ⦄ := by
  unfold late
  have := r.2
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  refine spec_bind (show _ ⦃ (z : moulin_core.params.Params × KeyTest × program.Program) => z.1 = y.params ∧
    Go V R p z.2.2 ls [] h c (2 ^ 16) ∧ ∃ C, z.2.1 = { y.test with tests := C } ∧ CmpsAre V R z.2.2 C keyCaps r True ⦄ from ?_) ?_
  · by_cases z : r.val = 0
    · rw [if_pos (by scalar_tac), z]
      refine spec_bind (test_ends T s caps back a b rdy ch (h0 z) (by omega)) ?_
      rintro ⟨_, _⟩ h
      exact spec.ret ⟨rfl, h⟩
    · rw [if_neg (by scalar_tac)]; exact spec.ret ⟨rfl, (Go.refl s).weaken (by norm_num), _, rfl, h1 z⟩
  rintro ⟨_, _, p1⟩ ⟨rfl, g, C, rfl, hC⟩
  have small : ![84, 40, 20, 8, 4] r ≤ 126 ∧ ![493, 577, 617, 637, 645] r + ![84, 40, 20, 8, 4] r = ![577, 617, 637, 645, 649] r ∧
    ![577, 617, 637, 645, 649] r ≤ 649 := by fin_cases r <;> decide
  refine spec_bind (round_spec T g.st0 hC r.2 (hm.mono g.later) (hk ▸ cap_blinds r) (by omega) hp (by omega)) ?_
  rintro ⟨C', p2, m⟩ ⟨g2, hC', hm'⟩
  exact spec.ret ⟨C', m, rfl, rfl, .of (g.later.trans g2.later) g2.st (by omega), hC', small.2.1 ▸ hm'⟩

theorem step_4 {toss g} (ht : Tossed toss g) (hg : V.g = fun l x => g l (spotNo x))
    (s : St V R p (before V 4) (before V 4).length (2 ^ 26 * 4)) (a : KeyInv V R 4 y p) : y.stage p toss ⦃ Passed V R 4 p ⦄ := by
  have hp := planned hk (n := 4) le_rfl (by decide)
  have e : keygenRound 4 = sums ++ links V.k ++ twTies ++ candTies 6 := by rw [hk]; rfl
  rw [e] at hp
  simp only [← List.append_assoc] at hp
  have hp3 := (List.prefix_append _ _).trans hp
  have hp2 := (List.prefix_append _ _).trans hp3
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  rw [stage_eq]
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i hi => ?_
  rw [if_pos (by scalar_tac)]
  refine spec_bind (dealing_sums T s ht hg a.fixed.dealt a.fixed.sums ((List.prefix_append _ _).trans hp2) (by norm_num)) ?_
  rintro ⟨_, p1⟩ ⟨rfl, g1⟩
  refine spec_bind (branch_ok ()) ?_
  rintro _ rfl
  simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine spec_bind (link_keys_spec T g1.st (by exact a.sets.frame (ms := sums) (by simp [NoRows, sums])) hp2 (by norm_num)) ?_
  rintro ⟨p2, ss⟩ ⟨g2, sets⟩
  have l2 := g1.later.trans g2.later
  refine from_ok ?_
  refine of_eq (steps_1 (by exact (key_params hs).1) (by scalar_tac)) ?_
  step as ⟨w0, e0⟩
  step as ⟨w1, e1⟩
  rw [← getElem!_pos y.trit_sources.val _ (by simp)] at e0 e1
  subst e0 e1
  refine spec_bind (trits_new T g2.st (a.fixed.sources.mono l2) (a.fixed.twMasks.mono l2) hp3 (by norm_num)) ?_
  rintro ⟨t, p3⟩ ⟨g3, ht⟩
  have l3 := l2.trans g3.later
  refine spec.ret ⟨rfl, ?_⟩
  unfold afterKey
  rw [show i.val = 1 by scalar_tac]
  refine spec_bind (test_pairs T g3.st hk (a.fixed.cands.mono l3) (a.test.noPairs le_rfl) (a.masks.mono l3) hp (by norm_num)) ?_
  rintro ⟨_, p4, m⟩ ⟨g4, hm, v, rfl, hv⟩
  have l4 := l3.trans g4.later
  refine spec.ret (passed hk le_rfl l4 (by rw [e]; simpa only [List.append_assoc] using g4.st) (by norm_num) ?_ fun sets =>
    ⟨by scalar_tac, { a.fixed.mono l4 with }, ⟨fun _ => ht.mono g4.later, by omega, by omega, by omega⟩,
      ⟨by omega, fun _ => hv, fun _ => a.test.noRanges (by omega), by omega, by omega, by omega, fun _ => a.test.noTests (by omega),
        by omega⟩, sets, hm, by omega⟩)
  rw [e]
  have := (sets.frame (ms := twTies) (noRows_of fun l hl => by obtain ⟨_, rfl⟩ := Ord.mem_tw.1 hl; simp)).frame (ms := candTies 6)
    (noRows_of fun l hl => by obtain ⟨_, _, rfl⟩ := Ord.mem_cands.1 hl; simp)
  simpa [List.append_assoc] using this
variable {toss : toss.Coin} (w : p.waiting.val = [])
include w
theorem step_5 (s : St V R p (before V 5) (before V 5).length (2 ^ 26 * 5)) (a : KeyInv V R 5 y p) :
    y.stage p toss ⦃ Passed V R 5 p ⦄ := by
  have hp := planned hk (n := 5) (by decide) (by decide)
  have e : keygenRound 5 = cubeLabs ++ roundTies keyRanges 0 := rfl
  rw [e, ← List.append_assoc] at hp
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_ok ?_
  refine of_eq (steps_2 (by exact (key_params hs).1) (by dsimp only; omega)) ?_
  refine spec_bind (trits_open T s (a.key.trits le_rfl) (all_rdy w _) ((List.prefix_append _ _).trans hp) (by norm_num)) ?_
  rintro ⟨t, p1⟩ ⟨g1, ht, o⟩
  refine spec.ret ⟨rfl, ?_⟩
  refine of_eq (after_early (by dsimp only; omega) (by dsimp only; omega)) ?_
  have b := a.test.pairs le_rfl
  refine spec_mono (early_spec T hk g1.st 0 (by dsimp only; omega) (a.fixed.cands.mono g1.later) (b.mono g1.later)
    (fun x => (all_rdy w _).mono (b.2 x x.2).valid g1.later) (fun _ => a.test.noRanges le_rfl) (by simp) (a.masks.mono g1.later) hp
    (by norm_num)) ?_
  rintro ⟨_, _, p2⟩ ⟨C, m, rfl, rfl, g2, hC, hm⟩
  have l := g1.later.trans g2.later
  exact passed hk (by decide) l (by rw [e, ← List.append_assoc]; exact g2.st) (by norm_num)
    (by rw [e, ← List.append_assoc]
        exact (a.sets.frame (noRows_of fun l hl => by obtain ⟨_, rfl⟩ := Ord.mem_cube.1 hl; simp)).frame (noRows_rounds (by decide)))
    fun sets => ⟨by dsimp only; omega, { a.fixed.mono l with }, ⟨fun _ => ht.mono g2.later, fun _ => o, by omega, by omega⟩,
      ⟨by omega, fun _ => b.mono l, by omega, fun _ => hC, by omega, by omega, fun _ => a.test.noTests (by omega), by omega⟩,
      sets, hm, by omega⟩
theorem step_6 (s : St V R p (before V 6) (before V 6).length (2 ^ 26 * 6)) (a : KeyInv V R 6 y p) :
    y.stage p toss ⦃ z => if V.Cubes then Passed V R 6 p z else z.1 = .Err .OpenedValue ⦄ := by
  have hp := planned hk (n := 6) (by decide) (by decide)
  have e : keygenRound 6 = convTies ++ tzTies ++ twinTies 1408 gmTwin ++ roundTies keyRanges 1 := rfl
  rw [e, ← List.append_assoc] at hp
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => ?_
  have back : Back V R p y.trits.opened.first.val 5632 fun i => .cube (tritAt i) := by
    rw [a.key.cubes le_rfl]
    refine back_of T s (by rw [hk]; decide) (by decide) (by decide) fun i hi => ?_
    rw [round_make hk, keygenRound, List.getElem?_append_left (by simpa using hi)]; simp [hi]
  have tr := trits_spec T s (a.key.trits (by decide)) hk back (by norm_num)
  by_cases ok : V.Cubes
  · simp only [if_pos ok] at tr ⊢
    refine from_ok ?_
    refine of_eq (steps_3 (by exact (key_params hs).1) (by dsimp only; omega)) ?_
    refine spec_bind tr ?_
    rintro ⟨_, p1⟩ ⟨t, rfl, g1, ht, rt⟩
    refine spec_bind (branch_ok t) ?_
    rintro _ rfl
    refine spec_bind (fips_key_spec g1.st0 ht rt (by norm_num)) ?_
    rintro ⟨k, p2⟩ ⟨g2, hs2, rs⟩
    have l2 := g1.later.trans g2.later
    have f := a.fixed.mono l2
    refine spec_bind (carry_key_spec T hk g2.st0 a.sets hs2 rs f.quotient.1 f.quotient.2 f.left f.right
      ((List.prefix_append _ _).trans hp) (by norm_num)) ?_
    rintro ⟨_, p3⟩ ⟨g3, v, gp, rfl, sets, hgp⟩
    have l3 := l2.trans g3.later
    refine spec.ret ⟨rfl, ?_⟩
    refine of_eq (after_early (by dsimp only; omega) (by dsimp only; omega)) ?_
    have b := a.test.pairs (by decide)
    refine spec_mono (early_spec T hk g3.st 1 (by dsimp only; omega) (a.fixed.cands.mono l3) (b.mono l3)
      (fun x => (all_rdy w _).mono (b.2 x x.2).valid l3) (by simp) (fun _ => ((a.test.ranges le_rfl).ready w).mono l3)
      (a.masks.mono l3) hp (by norm_num)) ?_
    rintro ⟨_, _, p4⟩ ⟨C, m, rfl, rfl, g4, hC, hm⟩
    have l := l3.trans g4.later
    have l24 := g3.later.trans g4.later
    exact passed hk (by decide) l (by rw [e, ← List.append_assoc]; exact g4.st) (by norm_num)
      (by rw [e, ← List.append_assoc]; exact sets.frame (noRows_rounds (by decide)))
      fun sets => ⟨by dsimp only; omega, { a.fixed.mono l with }, ⟨fun _ => (a.key.trits (by decide)).mono l, fun _ => a.key.cubes le_rfl,
          fun _ => ⟨⟨hs2.mono l24, rs.mono hs2.valid l24⟩, hgp.mono g4.later⟩, by omega⟩,
        ⟨by omega, fun _ => b.mono l, by omega, fun _ => hC, by omega, by omega, fun _ => a.test.noTests (by omega), by omega⟩,
        sets, hm, by omega⟩
  · simp only [if_neg ok] at tr ⊢
    unfold fromKey
    refine spec_bind (show _ ⦃ (z : core.result.Result Unit error.Abort × KeygenProgram × program.Program) =>
      z.1 = .Err .OpenedValue ⦄ from ?_) ?_
    · refine of_eq (steps_3 (by exact (key_params hs).1) (by dsimp only; omega)) (spec_bind tr ?_)
      rintro ⟨_, p1⟩ rfl
      refine spec_bind (branch_err error.Abort.OpenedValue) ?_
      rintro _ rfl
      exact spec_bind (residual_err _) fun _ e => spec.ret e
    rintro ⟨_, _, _⟩ rfl
    refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
theorem step_7 (s : St V R p (before V 7) (before V 7).length (2 ^ 26 * 7)) (a : KeyInv V R 7 y p) :
    y.stage p toss ⦃ Passed V R 7 p ⦄ := by
  have hp := planned hk (n := 7) (by decide) (by decide)
  have e : keygenRound 7 = tagTies ++ gramTies ++ roundTies keyRanges 2 := rfl
  rw [e, ← List.append_assoc] at hp
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_ok ?_
  refine of_eq (steps_4 (by exact (key_params hs).1) (by dsimp only; omega)) ?_
  obtain ⟨⟨hs2, rs⟩, hgp⟩ := a.key.s le_rfl
  refine spec_bind (carry_vector_spec T hk s hs a.sets hs2 rs hgp (all_rdy w _) a.masks ((List.prefix_append _ _).trans hp)
    (by norm_num)) ?_
  rintro ⟨_, p1⟩ ⟨g1, v, m1, k, u, q, rfl, sets, hm1, h1, h2, h3, h4, h5⟩
  refine spec.ret ⟨rfl, ?_⟩
  refine of_eq (after_early (by dsimp only; omega) (by dsimp only; omega)) ?_
  have b := a.test.pairs (by decide)
  refine spec_mono (early_spec T hk g1.st 2 (by dsimp only; omega) (a.fixed.cands.mono g1.later) (b.mono g1.later)
    (fun x => (all_rdy w _).mono (b.2 x x.2).valid g1.later) (by simp) (fun _ => ((a.test.ranges (by decide)).ready w).mono g1.later)
    hm1 hp (by norm_num)) ?_
  rintro ⟨_, _, p2⟩ ⟨C, m, rfl, rfl, g2, hC, hm⟩
  have l := g1.later.trans g2.later
  have k7 := a.key.mono l
  exact passed hk (by decide) l (by rw [e, ← List.append_assoc]; exact g2.st) (by norm_num)
    (by rw [e, ← List.append_assoc]; exact sets.frame (noRows_rounds (by decide)))
    fun sets => ⟨by dsimp only; omega, { a.fixed.mono l with }, ⟨fun _ => k7.trits (by decide), fun _ => k7.cubes (by decide),
        fun _ => k7.s le_rfl, fun _ => ⟨⟨h1.mono g2.later, h2.mono h1.valid g2.later⟩, ⟨h3.mono g2.later, h4.mono h3.valid g2.later⟩,
          h5.mono g2.later⟩⟩,
      ⟨by omega, fun _ => b.mono l, by omega, fun _ => hC, by omega, by omega, fun _ => a.test.noTests (by omega), by omega⟩,
      sets, hm, by omega⟩
variable (s : St V R p (before V n) (before V n).length (2 ^ 26 * n)) (a : KeyInv V R n y p)
include s a
theorem step_ranges (hn : n = 8 ∨ n = 9) : y.stage p toss ⦃ Passed V R n p ⦄ := by
  obtain ⟨r, rfl, r3⟩ : ∃ r : Fin 5, n = 5 + r.val ∧ 3 ≤ r.val := by
    rcases hn with rfl | rfl
    exacts [⟨3, rfl, by decide⟩, ⟨4, rfl, by decide⟩]
  have := r.2
  have hp := planned hk (n := 5 + r) (by omega) (by omega)
  have e : keygenRound (5 + r) = roundTies keyRanges r ∧ usedBy (5 + r) = ![132, 258, 445, 475, 487] r ∧
      usedBy (5 + r + 1) = ![258, 318, 475, 487, 493] r := by
    obtain rfl | rfl : r = 3 ∨ r = 4 := by omega
    exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]
  rw [e.1] at hp
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_none (by exact (key_params hs).1) (by dsimp only; omega) ?_
  refine of_eq (after_early (by dsimp only; omega) (by dsimp only; omega)) ?_
  have b := a.test.pairs (by omega)
  have hC := (a.test.ranges (by omega)).ready w
  rw [show min (5 + r.val - 5) 5 = r by omega] at hC
  refine spec_mono (early_spec T hk s r (by dsimp only; omega) a.fixed.cands b (fun x => all_rdy w _) (by omega) (fun _ => hC)
    (e.2.1 ▸ a.masks) hp (by omega)) ?_
  rintro ⟨_, _, p2⟩ ⟨C, m, rfl, rfl, g, hC, hm⟩
  exact passed hk (by omega) g.later (e.1 ▸ g.st) (by omega) (e.1 ▸ a.sets.frame (noRows_rounds r.2))
    fun sets => ⟨by dsimp only; omega, { a.fixed.mono g.later with }, { (a.key.mono g.later).up (by omega) with },
      ⟨by omega, fun _ => b.mono g.later, by omega, fun _ => by rwa [show min (5 + r.val + 1 - 5) 5 = r + 1 by omega], by omega,
        by omega, fun _ => a.test.noTests (by omega), by omega⟩, sets, e.2.2 ▸ hm, by omega⟩
theorem step_10 (hn : n = 10) : y.stage p toss ⦃ Passed V R n p ⦄ := by
  subst hn
  have hp := planned hk (n := 10) (by decide) (by decide)
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_none (by exact (key_params hs).1) (by dsimp only; omega) ?_
  unfold afterKey
  rw [show i.val = 7 by omega]
  refine spec_bind (test_open T s ((a.test.ranges (by decide)).ready w) hp (by norm_num)) ?_
  rintro ⟨_, p1⟩ ⟨g, o, rfl, ho⟩
  have t := a.test.mono g.later
  exact spec.ret (passed hk (by decide) g.later g.st (by norm_num) (a.sets.frame (by simp [NoRows, keygenRound]))
    fun sets => ⟨by dsimp only; omega, { a.fixed.mono g.later with }, { (a.key.mono g.later).up (by omega) with },
      ⟨by omega, fun _ => t.pairs (by omega), by omega, fun _ => t.ranges (by omega), fun _ => ho, by omega,
        fun _ => t.noTests (by omega), by omega⟩, sets, a.masks.mono g.later, by omega⟩)
theorem step_11 (hn : n = 11) : y.stage p toss ⦃ z => if V.Goods then Passed V R n p z else
    z.1 = .Err (if ∀ c, V.sh (.good (.key c)) = 0 ∨ V.sh (.good (.key c)) = 1 then .FewCandidates else .OpenedValue) ⦄ := by
  subst hn
  have hp := planned hk (n := 11) (by decide) (by decide)
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_none (by exact (key_params hs).1) (by dsimp only; omega) ?_
  unfold afterKey
  rw [show i.val = 8 by omega]
  obtain ⟨-, ⟨hu, ru⟩, hq⟩ := a.key.vector (by decide)
  have back : Back V R p y.test.in_range.first.val 6 fun i => .good (.key (.ofNat _ i)) := by
    rw [a.test.inRange le_rfl]
    refine back_of T s (by rw [hk]; decide) (by decide) (by decide) fun i hi => ?_
    rw [round_make hk, keygenRound, ofNat_lt hi]; simp [hi]
  refine spec_bind (tested_spec s hu ru hq (all_rdy w _) (by norm_num)) ?_
  rintro ⟨x, p1⟩ ⟨g1, hx, rx⟩
  refine spec_bind (test_masked T g1.st0 hk (a.fixed.cands.mono g1.later) hx rx (back.mono g1.later) hp (by norm_num)) ?_
  rintro ⟨r, kt, p2⟩ hr
  by_cases ok : V.Goods
  · simp only [if_pos ok] at hr ⊢
    obtain ⟨rfl, g2, ch, o, rfl, hch, ho⟩ := hr
    refine spec_bind (branch_ok ()) ?_
    rintro _ rfl
    have l := g1.later.trans g2.later
    have t := a.test.mono l
    exact spec.ret (passed hk (by decide) l g2.st (by norm_num) (a.sets.frame (by simp [NoRows, keygenRound]))
      fun sets => ⟨by dsimp only; omega, { a.fixed.mono l with }, { (a.key.mono l).up (by omega) with },
        ⟨by omega, fun _ => t.pairs (by omega), by omega, fun _ => t.ranges (by omega), fun _ => t.inRange le_rfl, fun _ => ⟨hch, ho⟩,
          fun _ => t.noTests (by omega), by omega⟩, sets, a.masks.mono l, by omega⟩)
  · simp only [if_neg ok] at hr ⊢
    subst hr
    refine spec_bind (branch_err _) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
omit w in
theorem masked_back (hn : 12 ≤ n) (h17 : n ≤ 17) : Back V R p y.test.masked.first.val 2 fun i => .o (.ofNat _ i) := by
  rw [(a.test.chosen hn).2]
  refine back_of T s (by rw [hk]; exact h17.trans (by decide)) (by decide) hn fun i hi => ?_
  rw [round_make hk]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
theorem step_caps (hn : 12 ≤ n) (h16 : n ≤ 16) : y.stage p toss ⦃ Passed V R n p ⦄ := by
  have back := masked_back T hk s a hn (by omega)
  obtain ⟨r, rfl⟩ : ∃ r : Fin 5, n = 12 + r.val := ⟨⟨n - 12, by omega⟩, by dsimp only; omega⟩
  have hp := planned hk (n := 12 + r) (by omega) (by omega)
  have e : keygenRound (12 + r) = roundTies keyCaps r ∧ usedBy (12 + r) = ![493, 577, 617, 637, 645] r ∧
      usedBy (12 + r + 1) = ![577, 617, 637, 645, 649] r := by fin_cases r <;> exact ⟨rfl, rfl, rfl⟩
  rw [e.1] at hp
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_none (by exact (key_params hs).1) (by dsimp only; omega) ?_
  refine of_eq (after_late (by dsimp only; omega) (by dsimp only; omega)) ?_
  have b := a.test.pairs (by omega)
  refine spec_mono (late_spec T hk s r (by dsimp only; omega) a.fixed.cands b (fun x => all_rdy w _) a.fixed.caps back
    (a.test.chosen hn).1 (fun _ => a.test.noTests (by omega)) (fun z => ?_) (e.2.1 ▸ a.masks) hp (by omega)) ?_
  · have hC := (a.test.tests (by omega)).ready w
    rwa [show min (12 + r.val - 12) 5 = r by omega] at hC
  rintro ⟨_, _, p2⟩ ⟨C, m, rfl, rfl, g, hC, hm⟩
  have t := a.test.mono g.later
  exact passed hk (by omega) g.later (e.1 ▸ g.st) (by omega) (e.1 ▸ a.sets.frame (noRows_rounds r.2))
    fun sets => ⟨by dsimp only; omega, { a.fixed.mono g.later with }, { (a.key.mono g.later).up (by omega) with },
      ⟨by omega, fun _ => t.pairs (by omega), by omega, fun _ => by
          have := t.ranges (by omega); rwa [show min (12 + r.val - 5) 5 = min (12 + r.val + 1 - 5) 5 by omega] at this,
        fun _ => t.inRange (by omega), fun _ => t.chosen hn, by omega,
        fun _ => by rwa [show min (12 + r.val + 1 - 12) 5 = r + 1 by omega]⟩, sets, e.2.2 ▸ hm, by omega⟩
theorem step_17 (hn : n = 17) : y.stage p toss ⦃ Passed V R n p ⦄ := by
  have back := masked_back T hk s a (by omega) (by omega)
  subst hn
  have hp := planned hk (n := 17) (by decide) (by decide)
  obtain ⟨size, hs⟩ := a.fixed.params
  have := a.round
  refine stage_later (by omega) (by omega) fun i hi => from_none (by exact (key_params hs).1) (by dsimp only; omega) ?_
  unfold afterKey
  rw [show i.val = 14 by omega]
  obtain ⟨⟨hv, rv⟩, -⟩ := a.key.vector (by decide)
  refine spec_bind (open_shift_spec T hk s a.sets a.masks a.fixed.caps back ((a.test.tests (by decide)).ready w) (fun r _ => ?_) hv rv
    a.fixed.dealt hp (by norm_num)) ?_
  · simp only [List.take_length, mem_before T.valid]
    refine ⟨fun j z => ⟨z, by simp [Lab.round, Mask.round, RowId.at, hk]⟩, fun u l z => ⟨z, ?_⟩⟩
    simp only [Lab.round, Mask.round]; split_ifs <;> decide
  rintro ⟨_, p1⟩ ⟨g, v, o, rfl, sets, ho⟩
  have t := a.test.mono g.later
  exact spec.ret (passed hk (by decide) g.later g.st (by norm_num) sets
    fun sets => ⟨by dsimp only; omega, { a.fixed.mono g.later with }, { (a.key.mono g.later).up (by omega) with },
      ⟨by omega, fun _ => t.pairs (by omega), by omega, fun _ => t.ranges (by omega), fun _ => t.inRange (by omega),
        fun _ => t.chosen (by omega), by omega, fun _ => t.tests (by omega)⟩, sets, a.masks.mono g.later, fun _ => ho⟩)
omit T hk w s a

theorem keygen_staged : ∃ Inv : View → Run → ℕ → keygen.program.KeygenProgram → program.Program → Prop,
    ∀ V R (least : Bool), Told V R → V.k = .keygen → R.σ (oneOf V.k) = least.toNat →
      (∀ pl p params, PlacementIs V.k pl → RowIs params V.r → St V R p [] 0 (2 ^ 27) →
        keygen.program.KeygenProgram.new p pl params ⦃ y => match y.1 with
          | .Err e => e = .OpenedValue ∧ ¬ V.Squares
          | .Ok s => V.Squares ∧ St V R y.2 [] 0 (2 ^ 26 * 4) ∧ Inv V R 4 s y.2 ∧ y.2.layout = p.layout ⦄) ∧
      (∀ s p toss, Inv V R 4 s p → Short toss → keygen.program.KeygenProgram.stage s p toss ⦃ y => y.1 = .Err .Draw ⦄) ∧
      ∀ toss g, Tossed toss g → (V.g = fun l x => g l (spotNo x)) → Staged V R (fun s p => keygen.program.KeygenProgram.stage s p toss)
        (fun n => if n = 10 ∧ ∀ c, V.sh (.good (.key c)) = 0 ∨ V.sh (.good (.key c)) = 1 then .FewCandidates else .OpenedValue)
        (fun s p => keygen.program.KeygenProgram.keep s p ⦃ y =>
          Stores y.conversion least (rowsAt V R 7 1283 fun r => .tie (.ofNat _ r)) ∧
          Stores y.seed least (rowsAt V R 4 3 fun r => .omega (.ofNat _ r)) ∧
          Stores y.test_bits least (rowsAt V R 1 2 fun _ => .bits) ∧
          Stores y.t least (rowsAt V R 512 8 fun r => .tz (.ofNat _ (r / 2), .ofNat _ r)) ∧
          Fps y.shift.val 5895 fun i => V.sh (.Δ (spotAt (.ofNat _ i))) ⦄)
        (Inv V R) := by
  refine ⟨KeyInv, fun V R least T hk hl => ⟨fun pl p params a b s => new_inv T hk a b s, fun y p toss a short => ?_,
    fun toss g ht hg => ⟨fun _ _ _ _ a l => a.mono l, fun n y p h4 hn s w a => ?_, fun y p s a => ?_⟩⟩⟩
  · have := a.round
    rw [stage_eq]
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i hi => ?_
    rw [if_pos (by scalar_tac)]
    refine spec_bind (show _ ⦃ (z : core.result.Result Unit error.Abort × program.Program) => z.1 = .Err .Draw ⦄ from ?_) ?_
    · unfold open_dealing_sums
      rw [(dealingWeights toss).2 short, bind_tc_ok]
      refine spec_bind (branch_err error.Abort.Draw) ?_
      rintro _ rfl
      exact spec_bind (residual_err _) fun _ e => spec.ret e
    rintro ⟨_, _⟩ rfl
    refine spec_bind (branch_err error.Abort.Draw) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
  · replace hn : n ≤ 17 := by rwa [hk] at hn
    have pass (h : n ≠ 11) (h' : n ≠ 6) : Pass V (n - 1) := ⟨by omega, by omega⟩
    by_cases e4 : n = 4
    · subst e4; simp only [if_pos (pass (by decide) (by decide))]; exact step_4 T hk ht hg s a
    replace w := w (by omega)
    by_cases e6 : n = 6
    · subst e6
      simpa only [Pass, Passed, Nat.reduceSub, Nat.reduceEqDiff, false_imp_iff, true_imp_iff, true_and, false_and, if_false]
        using step_6 T hk w s a
    by_cases e11 : n = 11
    · subst e11
      simpa only [Pass, Passed, Nat.reduceSub, Nat.reduceEqDiff, false_imp_iff, true_imp_iff, true_and, and_true]
        using step_11 T hk w s a rfl
    simp only [if_pos (pass e11 e6)]
    rcases (show n = 5 ∨ n = 7 ∨ (n = 8 ∨ n = 9) ∨ n = 10 ∨ (12 ≤ n ∧ n ≤ 16) ∨ n = 17 by omega) with rfl | rfl | e | e | e | e
    exacts [step_5 T hk w s a, step_7 T hk w s a, step_ranges T hk w s a e, step_10 T hk w s a e, step_caps T hk w s a e.1 e.2,
      step_17 T hk w s a e]
  · have e : V.k.last + 1 = 18 := by rw [hk]; rfl
    have := a.round
    obtain ⟨size, hs⟩ := a.fixed.params
    refine stage_later (by omega) (by omega) fun i hi => from_none (by exact (key_params hs).1) (by dsimp only; omega) ?_
    refine of_eq (after_late (by dsimp only; omega) (by dsimp only; omega)) ?_
    rw [late, if_pos (by scalar_tac), if_neg (by scalar_tac)]
    exact spec.ret ⟨rfl, rfl, keep_spec T hk hl s a.sets (a.shift (by omega))⟩
end Refine.MoulinUnaided.Prog
