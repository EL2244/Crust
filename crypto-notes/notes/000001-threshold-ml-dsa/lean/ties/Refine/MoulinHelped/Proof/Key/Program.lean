import Refine.MoulinHelped.Proof.Key.Steps
import Refine.MoulinHelped.Proof.Key.Tests
open Refine.Moulin Moulin MoulinHelped
/-! # The relations of each round from 4 to 16, as a dealer writes them -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Key
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp} {W : engine.Engine → List (Relation S) → List (S × S) → Prop} {np nk : ℕ}
  {kept e : ℕ → S} {p : ℕ → ℕ → S} {pr : key.Program} {g : engine.Engine} {L : ℕ → List (S × S)} {n : ℕ}

/-- The counts of the key's own relations. -/
def keySteps : List ℕ := [5632, 5632, 4480, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def testSteps : List ℕ := [132, 126, 60, 30, 12, 6, 6, 2, 84, 40, 20, 8, 2]
theorem key_steps_at (i : Usize) (hi : i.val < 13) {β : Type} (f : Usize → Result β) (u : Result Usize) (hu : u ⦃ r => r = i ⦄) {post : β → Prop}
    (h : ∀ x : Usize, x.val = keySteps.getD i.val 0 → f x ⦃ post ⦄) :
    (do let a ← key.KEY_STEPS; let j ← u; let x ← Array.index_usize a j; f x) ⦃ post ⦄ := by
  have ks : key.KEY_STEPS ⦃ r => nats r.val = keySteps ⦄ := by
    unfold key.KEY_STEPS
    refine spec_bind tied_spec fun x hx => spec_bind gram_len fun y hy => ?_
    step as ⟨z, hz⟩
    exact spec_bind trits_spec fun u hu => spec_bind trits_spec fun v hv => (spec_ok _).2 (by simp [Array.make, nats, keySteps, *])
  refine spec_bind ks fun k hk => spec_bind hu fun j hj => ?_
  subst hj
  step as ⟨x, hx⟩
  refine h x ?_
  rw [← hk, hx, nats, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
/-- The count of relations that a round opens. -/
theorem count_spec (r : Usize) (h4 : 4 ≤ r.val) (h16 : r.val ≤ 16) :
    key.count r ⦃ c => c.val = keySteps.getD (r.val - 4) 0 + testSteps.getD (r.val - 4) 0 ⦄ := by
  obtain ⟨i, hi, e⟩ := spec_imp_exists (show (r - 4#usize : Result Usize) ⦃ i => i.val = r.val - 4 ⦄ by step*)
  unfold key.count
  refine key_steps_at i (by omega) _ _ (by rw [hi]; exact (spec_ok _).2 rfl) fun x hx => ?_
  rw [hi]
  simp only [bind_tc_ok]
  step as ⟨y, hy⟩
  have ts : nats key.TEST_STEPS.val = testSteps := by unfold key.TEST_STEPS; rfl
  have ey : y.val = testSteps.getD i.val 0 := by rw [← ts, hy, nats, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have : x.val ≤ 5632 ∧ y.val ≤ 132 := by
    rw [hx, ey]; have : i.val < 13 := by omega
    generalize i.val = k at this; interval_cases k <;> decide
  step as ⟨z, hz⟩
  rw [hz, hx, ey, e]

theorem pairClaims_eq (e : ℕ → S) :
    pairClaims e = claimList (some false) 132 [(fun i => after 30720 (bitAt e) (2 * i + 1), fun i => after 30720 (bitAt e) (2 * i))] 0 := by
  have : ∀ n, ((List.range n).flatMap fun c => claimList (some false) 22 [(fun i => cand e c (2 * i + 1), fun i => cand e c (2 * i))] 0) =
      claimList (some false) (22 * n) [(fun i => after 30720 (bitAt e) (2 * i + 1), fun i => after 30720 (bitAt e) (2 * i))] 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, mul_add, mul_one, claimList_add, List.flatMap_singleton]
      refine congrArg _ (List.map_congr_left fun i _ => ?_)
      simp only [cand, after, List.map_cons, List.map_nil, Pi.zero_apply]
      congr 4 <;> omega
  exact this 6
/-- A step of the comparisons on the products that follow the first m outputs. -/
theorem joined (E : Evals a) {k len : ℕ} (h : ComparesIs a pr.tests ((List.range k).map L)) (hL : ∀ c < k, (L c).length = len) (s : Slice U64)
    {r : List (Fp × S)} {m : ℕ} (hs : Fps s.val (k * (len - 1)) fun i => a (heldOf r (m + i))) :
    coins.Comparisons.join pr.tests s ⦃ z => ComparesIs a z.2 ((List.range k).map (cmpNext L ((r.drop m).map (·.2)))) ⦄ :=
  spec_mono (compares_join_spec E h s ((r.drop m).map (·.2)) (hs.congr fun i _ => by rw [getD_snd, heldOf_drop]) (used_range hL).le)
    fun _ q => joinAll_range k L ((r.drop m).map (·.2)) ▸ q.2
theorem opened (E : Evals a) (T : Writer a W np nk) {c : coins.Comparisons} {k len : ℕ} (h : ComparesIs a c ((List.range k).map L))
    (hL : ∀ c < k, (L c).length = len) {base} (hw : W g base []) (h1 : base.length + k * (len - 1) ≤ 2 ^ 13)
    (h2 : masksIn false base + k * (len - 1) ≤ np) : coins.Comparisons.open c g.work ⦃ w => W { g with work := w } (base ++ cmpClaims k L) [] ⦄ := by
  have := open_spec (T.timing E g base h1 h2) h (w := g.work) (l := []) (by simpa using hw) (by rw [← cmpClaims_eq, cmpClaims_length hL]; simp)
  simpa only [List.nil_append, ← cmpClaims_eq] using this
/-- The rounds of the key test that join segments and open the next products. -/
theorem test_joins (E : Evals a) (T : Writer a W np nk) (rd : Usize) (hr : rd.val ∉ [5, 10, 11, 12, 16]) {k len : ℕ}
    (h : ComparesIs a pr.tests ((List.range k).map L)) (hL : ∀ c < k, (L c).length = len) (o : key.Opened) (s : Slice U64)
    {r : List (Fp × S)} {m : ℕ} (hs : Fps s.val (k * (len - 1)) fun i => a (heldOf r (m + i))) {base} (hw : W g base [])
    (h1 : base.length + k * (len - len / 2 - 1) ≤ 2 ^ 13) (h2 : masksIn false base + k * (len - len / 2 - 1) ≤ np) :
    key.Program.test_step pr g rd o s ⦃ z => W z.2 (base ++ cmpClaims k (cmpNext L ((r.drop m).map (·.2)))) [] ∧
      ∃ c, z.1 = { pr with tests := c } ∧ ComparesIs a c ((List.range k).map (cmpNext L ((r.drop m).map (·.2)))) ⦄ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  unfold key.Program.test_step
  rw [if_neg (by scalar_tac), bind_tc_ok, if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac)]
  refine spec_bind (Pₘ := fun z => ∃ c, z = { pr with tests := c } ∧ ComparesIs a c ((List.range k).map (cmpNext L ((r.drop m).map (·.2)))))
    (spec_bind (joined E h hL s hs) fun ⟨_, c⟩ q => (spec_ok _).2 ⟨c, rfl, q⟩) ?_
  rintro _ ⟨c, rfl, q⟩
  split
  · omega
  · omega
  · omega
  exact spec_bind (opened E T q (fun c hc => by rw [cmpNext_length, hL c hc]) hw h1 h2) fun w u => (spec_ok _).2 ⟨u, c, rfl, q⟩
/-- The frame of step from round 5 on. -/
theorem step_from (rd : Usize) (h5 : 5 ≤ rd.val) (h16 : rd.val ≤ 16) (shown out : Slice U64) (o : key.Opened) {f : ℕ → Fp} (ho : Fps out.val n f)
    (hn : keySteps.getD (rd.val - 5) 0 ≤ n) {mid post : key.Program × engine.Engine → Prop} (hk : key.Program.key_step pr g rd shown out ⦃ mid ⦄)
    (ht : ∀ z (s : Slice U64), mid z → Fps s.val (n - keySteps.getD (rd.val - 5) 0) (fun i => f (keySteps.getD (rd.val - 5) 0 + i)) →
      key.Program.test_step z.1 z.2 rd o s ⦃ post ⦄) : key.Program.step pr g rd shown out o ⦃ post ⦄ := by
  obtain ⟨i, hi, e⟩ := spec_imp_exists (show (rd - 5#usize : Result Usize) ⦃ i => i.val = rd.val - 5 ⦄ by step*)
  unfold key.Program.step
  rw [if_neg (by scalar_tac), bind_tc_ok]
  refine spec_bind hk fun ⟨p1, g1⟩ hm => ?_
  simp only [Std.uncurry_apply_pair]
  rw [if_neg (by scalar_tac)]
  refine key_steps_at i (by omega) _ _ (by rw [hi]; exact (spec_ok _).2 rfl) fun x hx => ?_
  rw [e] at hx
  exact spec_bind (slice_from out x (by rw [ho.1]; omega)) fun s hs => ht (p1, g1) s hm (by rw [hs, ← hx]; exact ho.drop _)
variable (E : Evals a) (T : Writer a W np nk) (hw : W g [] []) {nK : ℕ} (hK : 5665 ≤ nK) (hk : Fps g.kept.1.val nK fun i => a (kept i))
include hK hk in
/-- Rounds 9 to 16 have no relation of the key's own. -/
theorem key_idle (rd : Usize) (h9 : 9 ≤ rd.val) (shown out : Slice U64) : key.Program.key_step pr g rd shown out ⦃ z => z = (pr, g) ⦄ := by
  unfold key.Program.key_step
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine base_spec g hK hk _ fun v hv => ?_
  split <;> first | omega | exact (spec_ok _).2 rfl
include E T hw hK hk

theorem step_four (hp : 5764 ≤ np) (shown out : Slice U64) (o : key.Opened) (ho : Fps out.val 30984 fun i => a (e i)) :
    key.Program.step pr g 4#usize shown out o ⦃ z => W z.2 (claimList (some false) 5632 [(base kept, base kept)] 0 ++ pairClaims e) [] ∧
      ∃ b : alloc.vec.Vec U64, z.1 = { pr with bits := b } ∧ Fps b.val 30984 fun i => a (bitAt e i) ⦄ := by
  have := quotient_val
  unfold key.Program.step key.Program.key_step
  rw [if_pos rfl]
  refine spec_bind (Pₘ := fun z => ∃ b : alloc.vec.Vec U64, z = { pr with bits := b } ∧ Fps b.val 30984 fun i => a (bitAt e i))
    (spec_bind (bits_spec out ho (by omega)) fun b hb => (spec_ok _).2 ⟨b, rfl, hb.congr fun i _ => (E.bit _).symm⟩) ?_
  rintro _ ⟨b, rfl, hb⟩
  simp only [secret_deref, secret_new, bind_tc_ok, if_true]
  refine spec_bind (Pₘ := fun z => z.1 = { pr with bits := b } ∧ W z.2 (claimList (some false) 5632 [(base kept, base kept)] 0) [])
    (base_spec g hK hk _ fun v hv => spec_bind trits_spec fun m hm => spec_bind (squares_loop E T (by omega) hw m hm v hv) fun w u =>
      (spec_ok _).2 ⟨rfl, u⟩) ?_
  rintro ⟨_, g1⟩ ⟨rfl, u⟩
  refine spec_bind len_k fun m hm => ?_
  step as ⟨i, hi⟩
  have hi : i.val = 30720 := by scalar_tac
  refine spec_bind (vec_from b i (by rw [hb.1]; omega)) fun s hs => ?_
  have hs' : Fps s.val (2 * 132) fun j => a (after 30720 (bitAt e) j) := by rw [hs, hi]; exact hb.drop _
  refine spec_bind (pairs_spec (T.timing E g1 (claimList (some false) 5632 [(base kept, base kept)] 0) (cap := 132) (by simp) (by rw [masksIn_claimList]; simp; omega)) (l := []) (by simpa using u) s hs' (by simp))
    fun w q => (spec_ok _).2 ⟨?_, b, rfl, hb⟩
  rw [pairClaims_eq]; exact q
theorem step_five (hp : 126 ≤ np) (hb : Fps pr.bits.val 30984 fun i => a (bitAt e i)) (shown out : Slice U64) (o : key.Opened) {r : List (Fp × S)}
    (ho : Fps out.val 5764 fun i => a (heldOf r i)) : key.Program.step pr g 5#usize shown out o ⦃ z =>
      W z.2 (claimList none 5632 [(base kept, heldOf (r.take 5632))] 0 ++ cmpClaims 6 fun c => (num e (pairsOf r) c).segments P) [] ∧
      Holds a z.1 e (pairsOf r) ∧ Fps z.1.squares.val 5632 (fun i => a (heldOf (r.take 5632) i)) ∧ z.1.tested = pr.tested ∧
      ComparesIs a z.1.tests ((List.range 6).map fun c => (num e (pairsOf r) c).segments P) ⦄ := by
  refine step_from 5#usize (by simp) (by simp) shown out o ho (by decide) (mid := fun z =>
    W z.2 (claimList none 5632 [(base kept, heldOf (r.take 5632))] 0) [] ∧ ∃ q : alloc.vec.Vec U64, z.1 = { pr with squares := q } ∧
      Fps q.val 5632 fun i => a (heldOf (r.take 5632) i)) ?_ ?_
  · unfold key.Program.key_step
    simp only [secret_deref, secret_new, bind_tc_ok]
    refine base_spec g hK hk _ fun v hv => spec_bind trits_spec fun m hm => spec_bind (slice_to out m (by rw [ho.1]; omega)) fun s hs =>
      spec_bind (fp_to_vec s) fun q hq => spec_bind trits_spec fun m' hm' =>
      spec_bind (cubes_loop E T hw m' hm' v hv out ho (by omega) fun i hi => by rw [heldOf_take _ _ _ hi]) fun w u => (spec_ok _).2 ⟨u, q, rfl, ?_⟩
    rw [hq, hs, hm]; exact (ho.take (by omega)).congr fun i hi => by rw [heldOf_take _ _ _ hi]
  · rintro ⟨_, g1⟩ s ⟨u, q, rfl, hq⟩ hs
    have hs : Fps s.val 132 fun i => a (pairsOf r (i / 22) (i % 22)) := Fps.congr hs fun i hi => by
      rw [pairsOf, piece_same, heldOf_piece _ _ _ _ (Nat.mod_lt _ (by omega)), heldOf_drop, Nat.div_add_mod]; rfl
    unfold key.Program.test_step
    simp only [if_true, secret_new, bind_tc_ok]
    refine spec_bind (Pₘ := fun z => ∃ v : alloc.vec.Vec U64, z = { pr with squares := q, pairs := v } ∧ v.val = s.val)
      (spec_bind (fp_to_vec s) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩) ?_
    rintro _ ⟨v, rfl, hv⟩
    have H : Holds a { pr with squares := q, pairs := v } e (pairsOf r) := ⟨hb, hv ▸ hs⟩
    refine spec_bind (Pₘ := fun z => ∃ c, z = { pr with squares := q, pairs := v, tests := c } ∧ ComparesIs a c _)
      (spec_bind (comparisons_five E H o) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩) ?_
    rintro _ ⟨c, rfl, hc⟩
    exact spec_bind (opened E T hc (len := 22) (fun c _ => segments_length ..) u (by simp) (by rw [masksIn_claimList]; simp; omega))
      fun w x => (spec_ok _).2 ⟨x, ⟨hb, hv ▸ hs⟩, hq, rfl, hc⟩
theorem step_six (hp : 60 ≤ np) (hn : 4480 ≤ nk) (hb : Fps pr.bits.val 30984 fun i => a (bitAt e i)) {sq : ℕ → S} (hq : Fps pr.squares.val 5632 fun i => a (sq i))
    (h : ComparesIs a pr.tests ((List.range 6).map L)) (hL : ∀ c < 6, (L c).length = 22) (shown out : Slice U64) (o : key.Opened) {r : List (Fp × S)}
    (hy : Fps shown.val 5758 (shownOf r)) (ho : Fps out.val 5758 fun i => a (heldOf r i)) : key.Program.step pr g 6#usize shown out o ⦃ z =>
      let s := keyOf kept sq (shownOf (r.take 5632)); let L' := cmpNext L ((r.drop 5632).map (·.2))
      W z.2 ((claimList true 4352 [] (tiedVal e s) ++ claimList true 128 (gramPairs Class.c32.row s) 0) ++ cmpClaims 6 L') [] ∧
      ∃ c, z.1 = { pr with tests := c } ∧ ComparesIs a c ((List.range 6).map L') ⦄ := by
  have ek : keyOf kept sq (shownOf (r.take 5632)) = keyOf kept sq (shownOf r) := by
    have : trit kept sq (shownOf (r.take 5632)) = trit kept sq (shownOf r) := funext fun i => by
      simp only [trit, below]; split_ifs with c; exacts [by rw [shownOf_take _ _ _ c], rfl]
    unfold keyOf; rw [this]
  rw [ek]
  refine step_from 6#usize (by simp) (by simp) shown out o ho (by decide) (mid := fun z => z.1 = pr ∧
    W z.2 (claimList true 4352 [] (tiedVal e (keyOf kept sq (shownOf r))) ++ claimList true 128 (gramPairs Class.c32.row (keyOf kept sq (shownOf r))) 0) []) ?_ ?_
  · unfold key.Program.key_step
    simp only [secret_deref, secret_new, bind_tc_ok]
    exact base_spec g hK hk _ fun v hv => spec_bind (key_spec E pr _ shown (by simpa using hv) hq hy (by omega)) fun s hs =>
      spec_bind (tie_spec E T hn pr hw s hs hb) fun g1 u => (spec_ok _).2 ⟨rfl, u⟩
  · rintro ⟨_, g1⟩ s ⟨rfl, u⟩ hs
    exact test_joins E T 6#usize (by decide) h hL o s (m := 5632) hs u (by simp) (by simp [masksIn_append, masksIn_claimList]; omega)
theorem step_seven (hp : 31 ≤ np) (ht : pr.tested.val = []) (h : ComparesIs a pr.tests ((List.range 6).map L)) (hL : ∀ c < 6, (L c).length = 11)
    (shown out : Slice U64) (o : key.Opened) {r : List (Fp × S)} (ho : Fps out.val 4540 fun i => a (heldOf r i)) :
    key.Program.step pr g 7#usize shown out o ⦃ z => let gm := gramOf (heldOf ((r.take 4480).drop 4352)); let L' := cmpNext L ((r.drop 4480).map (·.2))
      W z.2 (claimList false 1 (squarePairs Class.c32.row gm) 0 ++ cmpClaims 6 L') [] ∧ ∃ c, ∃ t : alloc.vec.Vec U64,
        z.1 = { pr with tested := t, tests := c } ∧ Fps t.val 1 (fun _ => a (low Class.c32.row gm 0)) ∧ ComparesIs a c ((List.range 6).map L') ⦄ := by
  refine step_from 7#usize (by simp) (by simp) shown out o ho (by decide) (mid := fun z =>
    W z.2 (claimList false 1 (squarePairs Class.c32.row (gramOf (heldOf ((r.take 4480).drop 4352)))) 0) [] ∧ ∃ t : alloc.vec.Vec U64,
      z.1 = { pr with tested := t } ∧ Fps t.val 1 fun _ => a (low Class.c32.row (gramOf (heldOf ((r.take 4480).drop 4352))) 0)) ?_ ?_
  · unfold key.Program.key_step
    simp only [secret_deref, secret_new, bind_tc_ok]
    refine base_spec g hK hk _ fun v hv => spec_bind tied_spec fun i hi => spec_bind gram_len fun j hj => ?_
    step as ⟨k, e1⟩
    refine spec_bind tied_spec fun i' hi' => spec_bind (fps_slice_range ho i' k 128 (by omega) (by omega)) fun s hs =>
      sum_squares_spec E T (by omega) pr ht hw s (hs.congr fun x hx => ?_)
    rw [heldOf_drop, heldOf_take _ _ _ (by omega), hi']
  · rintro ⟨_, g1⟩ s ⟨u, t, rfl, q⟩ hs
    refine spec_mono (test_joins (pr := { pr with tested := t }) E T 7#usize (by decide) h hL o s (m := 4480) hs u (by simp)
      (by simp [masksIn_claimList]; omega)) fun z ⟨x, c, y, w⟩ => ⟨x, c, t, y, q, w⟩
theorem step_eight (hp : 12 ≤ np) {tied gm : ℕ → S} (ht : Fps pr.tested.val 1 fun _ => a (low Class.c32.row gm 0))
    (h : ComparesIs a pr.tests ((List.range 6).map L)) (hL : ∀ c < 6, (L c).length = 6)
    (shown out : Slice U64) (o : key.Opened) {r : List (Fp × S)} (ho : Fps out.val 31 fun i => a (heldOf r i)) :
    key.Program.step pr g 8#usize shown out o ⦃ z => let L' := cmpNext L ((r.drop 1).map (·.2))
      W z.2 (cmpClaims 6 L') [] ∧ ∃ c, ∃ t : alloc.vec.Vec U64, z.1 = { pr with tested := t, tests := c } ∧
        Fps t.val 2 (fun i => a (tested Class.c32.row (tied, gm, heldOf r 0) i)) ∧ ComparesIs a c ((List.range 6).map L') ⦄ := by
  refine step_from 8#usize (by simp) (by simp) shown out o ho (by decide) (mid := fun z => z.2 = g ∧ ∃ t : alloc.vec.Vec U64,
      z.1 = { pr with tested := t } ∧ Fps t.val 2 fun i => a (tested Class.c32.row (tied, gm, heldOf r 0) i)) ?_ ?_
  · unfold key.Program.key_step
    simp only [secret_deref, secret_new, bind_tc_ok]
    exact base_spec g hK hk _ fun v hv => spec_bind (fps_slice ho 0#usize (by simp)) fun f hf =>
      spec_bind (push_p pr.tested f (n := 1) (f := fun i => a (tested Class.c32.row (tied, gm, heldOf r 0) i))
        (ht.congr fun i hi => by rw [tested, if_pos (by omega)]) hf (by omega)) fun t q => (spec_ok _).2 ⟨rfl, t, rfl, q⟩
  · rintro ⟨_, _⟩ s ⟨rfl, t, rfl, q⟩ hs
    refine spec_mono (test_joins (pr := { pr with tested := t }) E T 8#usize (by decide) h hL o s (m := 1) hs hw (by simp)
      (by simp [masksIn]; omega)) fun z ⟨x, c, y, w⟩ => ⟨x, c, t, y, q, w⟩
/-- Rounds 9 and 13 to 15. -/
theorem step_joins (rd : Usize) (hr : rd.val ∈ [9, 13, 14, 15]) {k len : ℕ} (hp : k * (len - len / 2 - 1) ≤ np) (hs : k * (len - len / 2 - 1) ≤ 2 ^ 13)
    (h : ComparesIs a pr.tests ((List.range k).map L)) (hL : ∀ c < k, (L c).length = len)
    (shown out : Slice U64) (o : key.Opened) {r : List (Fp × S)} (ho : Fps out.val (k * (len - 1)) fun i => a (heldOf r i)) :
    key.Program.step pr g rd shown out o ⦃ z => W z.2 (cmpClaims k (cmpNext L (r.map (·.2)))) [] ∧
      ∃ c, z.1 = { pr with tests := c } ∧ ComparesIs a c ((List.range k).map (cmpNext L (r.map (·.2)))) ⦄ := by
  have k0 : keySteps.getD (rd.val - 5) 0 = 0 ∧ rd.val ∉ [5, 10, 11, 12, 16] ∧ 9 ≤ rd.val ∧ rd.val ≤ 16 := by
    generalize rd.val = x at hr; revert x; decide
  refine step_from rd (by omega) k0.2.2.2 shown out o ho (by omega) (key_idle hK hk rd k0.2.2.1 shown out) ?_
  rintro _ s rfl hs'
  rw [k0.1] at hs'
  exact test_joins E T rd k0.2.1 h hL o s (m := 0) hs' hw (by simpa using hs) (by simpa [masksIn] using hp)
theorem step_ten (h : ComparesIs a pr.tests ((List.range 6).map L)) (hL : ∀ c < 6, (L c).length = 2)
    (shown out : Slice U64) (o : key.Opened) {r : List (Fp × S)} (ho : Fps out.val 6 fun i => a (heldOf r i)) :
    key.Program.step pr g 10#usize shown out o ⦃ z => W z.2 (claimList none 6 [] fun c => ((cmpNext L (r.map (·.2)) c).headD 0).1) [] ∧
      ∃ c, z.1 = { pr with tests := c } ⦄ := by
  refine step_from 10#usize (by simp) (by simp) shown out o ho (by decide) (key_idle hK hk _ (by simp) shown out) ?_
  rintro _ s rfl hs
  unfold key.Program.test_step
  rw [if_neg (by decide), bind_tc_ok, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  refine spec_bind (Pₘ := fun z => ∃ c, z = { pr with tests := c } ∧ ComparesIs a c ((List.range 6).map (cmpNext L ((r.drop 0).map (·.2)))))
    (spec_bind (joined E h hL s (m := 0) hs) fun ⟨_, c⟩ q => (spec_ok _).2 ⟨c, rfl, q⟩) ?_
  rintro _ ⟨c, rfl, q⟩
  exact spec_mono (ten_loop (pr := { pr with tests := c }) T q (fun c hc => by rw [cmpNext_length, hL c hc]) hw) fun z u => ⟨u.2, c, u.1⟩
theorem step_eleven (H : Holds a pr e p) {x : Made S} (ht : Fps pr.tested.val 2 fun i => a (tested Class.c32.row x i)) (shown out : Slice U64)
    {o : key.Opened} {good} (hg : GoodIs o good) {f : ℕ → Fp} (ho : Fps out.val n f) :
    key.Program.step pr g 11#usize shown out o ⦃ z => z.1 = pr ∧ W z.2 (claimList none 2 [] fun i => tested Class.c32.row x i + (num e p (good i)).val) [] ⦄ := by
  refine step_from 11#usize (by simp) (by simp) shown out o ho (Nat.zero_le _) (key_idle hK hk _ (by simp) shown out) ?_
  rintro _ s rfl hs
  unfold key.Program.test_step
  rw [if_neg (by decide), bind_tc_ok, if_neg (by decide), if_neg (by decide), if_neg (by decide), bind_tc_ok]
  exact eleven_loop E T H ht hg hw
theorem step_twelve (hp : 84 ≤ np) (H : Holds a pr e p) (shown out : Slice U64) {o : key.Opened} {good} (hg : GoodIs o good) {y : ℕ → Fp}
    (hy : Fps o.masked.val 2 y) {f : ℕ → Fp} (ho : Fps out.val n f) :
    key.Program.step pr g 12#usize shown out o ⦃ z => let L := fun n => (num e p (good (n / 2))).segments (bound Class.c32.row y n)
      W z.2 (cmpClaims 4 L) [] ∧ ∃ c, z.1 = { pr with tests := c } ∧ ComparesIs a c ((List.range 4).map L) ⦄ := by
  refine step_from 12#usize (by simp) (by simp) shown out o ho (Nat.zero_le _) (key_idle hK hk _ (by simp) shown out) ?_
  rintro _ s rfl hs
  unfold key.Program.test_step
  rw [if_neg (by decide), bind_tc_ok, if_neg (by decide), if_pos rfl]
  refine spec_bind (Pₘ := fun z => ∃ c, z = { pr with tests := c } ∧ ComparesIs a c _)
    (spec_bind (comparisons_twelve E H hg hy) fun c hc => (spec_ok _).2 ⟨c, rfl, hc⟩) ?_
  rintro _ ⟨c, rfl, hc⟩
  exact spec_bind (opened E T hc (len := 22) (fun c _ => segments_length ..) hw (by simp) (by simpa [masksIn] using hp))
    fun w x => (spec_ok _).2 ⟨x, c, rfl, hc⟩
theorem step_sixteen (hn : 2 ≤ nk) (h : ComparesIs a pr.tests ((List.range 4).map L)) (hL : ∀ c < 4, (L c).length = 3) (shown out : Slice U64)
    {o : key.Opened} {y : ℕ → Fp} (hy : Fps o.masked.val 2 y) {r : List (Fp × S)} (ho : Fps out.val 8 fun i => a (heldOf r i)) :
    key.Program.step pr g 16#usize shown out o ⦃ z => let L' := cmpNext L (r.map (·.2))
      W z.2 (claimList true 2 (capPairs L') (capVal Class.c32.row L' y)) [] ⦄ := by
  refine step_from 16#usize (by simp) (by simp) shown out o ho (by decide) (key_idle hK hk _ (by simp) shown out) ?_
  rintro _ s rfl hs
  unfold key.Program.test_step
  rw [if_neg (by decide), bind_tc_ok, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  refine spec_bind (Pₘ := fun z => ∃ c, z = { pr with tests := c } ∧ ComparesIs a c ((List.range 4).map (cmpNext L ((r.drop 0).map (·.2)))))
    (spec_bind (joined E h hL s (m := 0) hs) fun ⟨_, c⟩ q => (spec_ok _).2 ⟨c, rfl, q⟩) ?_
  rintro _ ⟨c, rfl, q⟩
  have l2 : ∀ c < 4, (cmpNext L ((r.drop 0).map (·.2)) c).length = 2 := fun c hc => by rw [cmpNext_length, hL c hc]
  exact spec_bind (fps_vec hy 0#usize (by simp)) fun f hf => spec_bind (within_cap_spec (pr := { pr with tests := c }) E T hn q l2 0#usize (by simp) f hf hw)
    fun g1 u => spec_bind (fps_vec hy 1#usize (by simp)) fun f1 hf1 =>
    spec_bind (within_cap_spec (pr := { pr with tests := c }) E T hn q l2 1#usize (by simp) f1 hf1 u) fun g2 u2 => (spec_ok _).2 u2
end Refine.Helped.Key
