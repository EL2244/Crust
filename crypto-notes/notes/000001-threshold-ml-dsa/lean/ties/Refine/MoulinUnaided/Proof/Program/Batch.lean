import Refine.MoulinUnaided.Proof.Program.BatchRounds
/-! # src/batch/program.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext]

/-- The number and the rows of attempt a. -/
def AttemptAt (V : View) (R : Run) (least : Bool) (x : Usize × online.AttemptRows) (a : ℕ) : Prop := x.1.val = a ∧
  Stores x.2.digits least (rowsAt V R 256 3 fun r => .digit (tn a) (.ofNat _ r)) ∧
  Stores x.2.test least (rowsAt V R 1 3201 fun _ => .gate (tn a)) ∧ Stores x.2.cells least (rowsAt V R 1 120 fun _ => .cell (tn a)) ∧
  Stores x.2.cover least (rowsAt V R 429 1 fun r => .cover (tn a) (.ofNat _ r))
namespace Bat
variable {V : View} {R : Run} {p : program.Program} {nb : ℕ} {x : batch.program.BatchProgram} (T : Told V R) (hV : V.k = .batch nb)
include T hV
theorem new_spec {pl params} (hl : PlacementIs V.k pl) (hr : RowIs params V.r) (s : St V R p [] 0 (2 ^ 27)) :
    batch.program.BatchProgram.new p pl params ⦃ y => match y.1 with
      | .Err e => e = .OpenedValue ∧ ¬ V.Squares
      | .Ok x => St V R y.2 [] 0 (2 ^ 26 * 4) ∧ Later R p y.2 ∧ x.round.val = 0 ∧ Core V R nb 4 x y.2 False ⦄ := by
  obtain ⟨h8, eb, -⟩ := eight T hV
  unfold batch.program.BatchProgram.new
  refine spec_bind (attempts_spec hl) fun n en => spec_bind attempts_four fun f ef => ?_
  rw [eb] at en
  step as ⟨m, em⟩
  have em : m.val = nb := by rw [em, en, ef]; omega
  refine spec_bind (Pₘ := fun y => Go V R p y.1 [] [] 0 (2 ^ 27) (nb * 2 ^ 20) ∧ (y.2.1 = true ↔ ∀ b < nb, BlockSq V b) ∧
    All nb y.2.2.val fun b B => V.Squares → BlockIs V R y.1 B b 0 True) ?_ ?_
  · refine index_loop _ (fun i y => Go V R p y.1 [] [] 0 (2 ^ 27) (i * 2 ^ 20) ∧ (y.2.1 = true ↔ ∀ b < i, BlockSq V b) ∧
      All i y.2.2.val fun b B => V.Squares → BlockIs V R y.1 B b 0 True) _ _ m _ (by simp)
      ⟨(Go.refl s).weaken (Nat.zero_le _), by simp, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro i it it' ⟨q, sd, v⟩ hi e ⟨g, hs, all⟩
      simp only [batch.program.BatchProgram.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (block_new T g.st0 hl (i := i) (by omega) sd (by omega)) ?_
      rintro ⟨B, q', sd'⟩ ⟨g', hs', hB⟩
      have len := all.1
      dsimp only at g g' hs hs' hB all len
      step as ⟨v', ev⟩
      refine ⟨_, rfl, (g.ahead g').weaken (by omega), by rw [hs', hs, Nat.forall_lt_succ_right]; rfl, ?_⟩
      rw [ev]; exact (all.imp fun _ _ _ z sq => (z sq).mono g'.later).push hB
    · rintro it it' ⟨q, sd, v⟩ e w
      simp only [batch.program.BatchProgram.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec.ret ⟨_, rfl, em ▸ w⟩
  rintro ⟨q0, sd0, bs⟩ ⟨g0, s0, b0⟩
  dsimp only at g0 s0 b0
  refine spec_bind (Pₘ := fun y => Go V R q0 y.1 [] [] 0 (2 ^ 27 + nb * 2 ^ 20) (4 * nb * 2 ^ 13) ∧
    (y.2.1 = true ↔ sd0 = true ∧ ∀ a < 4 * nb, NoiseSq V a) ∧
    All (4 * nb) y.2.2.val fun a N => V.Squares → NoiseIs V R y.1 N a false [] 0 0 True True []) ?_ ?_
  · refine index_loop _ (fun i y => Go V R q0 y.1 [] [] 0 (2 ^ 27 + nb * 2 ^ 20) (i * 2 ^ 13) ∧
      (y.2.1 = true ↔ sd0 = true ∧ ∀ a < i, NoiseSq V a) ∧
      All i y.2.2.val fun a N => V.Squares → NoiseIs V R y.1 N a false [] 0 0 True True []) _ _ n _ (by simp)
      ⟨(Go.refl g0.st0).weaken (Nat.zero_le _), by simp, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro i it it' ⟨q, sd, v⟩ hi e ⟨g, hs, all⟩
      simp only [batch.program.BatchProgram.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (noise_new T g.st0 hl (i := i) (by omega) sd (by omega)) ?_
      rintro ⟨N, q', sd'⟩ ⟨g', hs', hN⟩
      have len := all.1
      dsimp only at g g' hs hs' hN all len
      step as ⟨v', ev⟩
      refine ⟨_, rfl, (g.ahead g').weaken (by omega), by rw [hs', hs, and_assoc, Nat.forall_lt_succ_right (n := i.val)]; rfl, ?_⟩
      rw [ev]; exact (all.imp fun _ _ _ z sq => (z sq).mono g'.later).push hN
    · rintro it it' ⟨q, sd, v⟩ e w
      simp only [batch.program.BatchProgram.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec.ret ⟨_, rfl, en ▸ w⟩
  rintro ⟨q1, sd1, ns⟩ ⟨g1, s1, n1⟩
  dsimp only at g1 s1 n1
  rw [s0, ← squares_iff hV h8] at s1
  by_cases sq : V.Squares
  swap
  · obtain rfl : sd1 = false := by simpa [sq] using s1
    simp [formed_spec, sq, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain rfl := s1.2 sq
  simp only [Std.uncurry_apply_pair, formed_spec, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, rows_spec hl, load.Loading.new]
  unfold mac.MASKS
  step as ⟨k, ek⟩
  have ek : k.val = 12 * nb := by omega
  let P (i : ℕ) (f : Usize) : Prop := ∀ t, i % 3 + 3 * t < 2816 →
    (copies V.k)[f.val + t]? = some (Tn.slot (tn (i / 3)), .ofNat _ (i % 3 + 3 * t))
  refine spec_bind (Pₘ := fun v => All (12 * nb) v.val P) ?_ fun fc hf => ?_
  · refine index_loop _ (fun i v => All i v.val P) _ _ k _ (by simp) ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · intro i it it' v hi e w
      simp only [batch.program.BatchProgram.new_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      unfold mac.MASKS
      step as ⟨a, ea⟩
      step as ⟨j, ej⟩
      have ea : a.val = i.val / 3 := by omega
      have ej : j.val = i.val % 3 := by omega
      refine spec_bind (first_copy_spec T.valid hl (a := a) (j := j) (by omega) (by omega)) fun u hu => ?_
      have len := w.1
      step as ⟨v', ev⟩
      exact ⟨_, rfl, ev ▸ w.push (by rw [ea, ej] at hu; exact hu)⟩
    · intro it it' v e w
      simp only [batch.program.BatchProgram.new_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec.ret ⟨_, rfl, ek ▸ w⟩
  refine spec_bind (copies_spec T.valid hl) ?_
  rintro ⟨slots, met⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  step as ⟨k1, f1⟩
  step as ⟨k2, f2⟩
  have s1 := g1.st0
  refine spec_bind (mac_masks_spec T.valid hl s1.good s1.oneAt (by rw [hV]; nofun) (s1.room (by omega))) ?_
  rintro ⟨w, q2⟩ ⟨g2, hw⟩
  have g2 := s1.quiet g2.quiet
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun ch hch => ?_
  have le := copies_le V.k
  have len : slots.val.length = (copies V.k).length := by simpa [nats] using congrArg List.length e1
  have at' (i) (hi : i < (copies V.k).length) : slots.val[i]!.val = V.k.address (copyName V.k i) := by
    have hi' : i < slots.val.length := by omega
    have := congrArg (·[i]?) e1
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
      Option.some.injEq] at this
    rw [copyName, bang hi, bang hi', this]
  have len' : slots.deref.val.length = (copies V.k).length := by simpa using len
  refine spec_bind (list_spec g2.st0.good (l := slots.deref) (fun u hu => ?_) (g2.st0.room (by omega))) ?_
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (show u ∈ slots.val by simpa using hu)
    rw [← bang ht]
    exact (named_wire T g2.st0 (copy_uses (by omega)) (at' t (by omega))).1.1
  rintro ⟨cs, q3⟩ ⟨g3, hc⟩
  rw [len'] at g3 hc
  have g3 := g2.st0.quiet g3
  have l13 := g2.later.trans g3.later
  refine spec.ret ⟨g3.st0.weaken (by omega), (g0.later.trans g1.later).trans l13, rfl,
    ⟨hr, ⟨by rw [hV]; nofun, ?_, ?_, hw.mono g3.later⟩, ⟨hc.congr fun i hi => by simpa using at' i hi, fun _ => copy_uses⟩, e2, hf⟩,
    sq, hl.carried .nil, Blocks.relax (b0.imp fun _ _ _ z => (z sq).mono (g1.later.trans l13)),
    Noises.relax (n1.imp fun _ _ _ z => (z sq).mono l13), ⟨by simp [hch.1, en], nofun⟩, nofun⟩
  · rw [hV]; unfold placement.BATCH_KEY keySet; rw [if_neg nofun]; rfl
  · rw [hV]; show k2.val = 1 + 12 * nb; omega
variable {c : ℕ} (s : St V R p (plan V) (plan V).length c) {least : Bool} (hl : R.σ (oneOf V.k) = least.toNat)
  (I : Core V R nb 12 x p False)
omit hV in
theorem settled {n ρ} : Settled V n ρ ((plan V).take (plan V).length) := fun _ _ => by
  rw [List.take_length]; exact ⟨fun _ => (mem_plan T.valid _).2, fun _ _ => (mem_plan T.valid _).2⟩
include s hl I
theorem rows_at {a : Usize} (ha : a.val < 4 * nb) : x.rows p a ⦃ y => AttemptAt V R least (a, y) a ⦄ := by
  obtain ⟨h8, -, -⟩ := eight T hV
  have sets : AllCarried V x.sets.val (plan V) := by rw [plan, hV]; exact I.sets
  have keep {j : Usize} {n w ρ} (hj : (setsOf V.k)[j.val]? = some (n, w, ρ)) {β} {k : mac.Rows → Result β} {Q : β → Prop}
      (h : ∀ y, Stores y least (rowsAt V R n w ρ) → k y ⦃ Q ⦄) :
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x.sets j >>= fun S => S.keep p >>= k) ⦃ Q ⦄ := by
    obtain ⟨lt, row⟩ := sets.get hj
    refine spec_bind (vec_read x.sets lt) ?_
    rintro _ rfl
    exact spec_bind (placed_keep T s row List.prefix_rfl (settled T) hl) h
  have na : (alloc.vec.Vec.len x.noise).val = 4 * nb := by simpa using I.noise.1
  simp only [batch.program.BatchProgram.rows, batch.program.BatchProgram.attempts, bind_tc_ok]
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  refine keep (set_digit hV ha (by scalar_tac)) fun r0 h0 => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine keep (set_gate hV ha (by scalar_tac)) fun r1 h1 => ?_
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine keep (set_cell hV ha (by scalar_tac)) fun r2 h2 => ?_
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  exact keep (set_cover hV ha (by scalar_tac)) fun r3 h3 => spec.ret ⟨rfl, h0, h1, h2, h3⟩
theorem keep_spec : x.keep p ⦃ y => LoadedAt V R least y.loaded ∧
    List.Forall₂ (AttemptAt V R least) y.attempts.val ((List.range (4 * nb)).filter fun a => (V.taken (tn a)).isSome) ⦄ := by
  obtain ⟨h8, -, -⟩ := eight T hV
  have na : (alloc.vec.Vec.len x.noise).val = 4 * nb := by simpa using I.noise.1
  have ch := I.chosen.2 rfl
  simp only [batch.program.BatchProgram.keep, batch.program.BatchProgram.attempts, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => y.1 = x ∧
    List.Forall₂ (AttemptAt V R least) y.2.val ((List.range (4 * nb)).filter fun a => (V.taken (tn a)).isSome)) ?_ ?_
  · refine index_loop _ (fun i v => List.Forall₂ (AttemptAt V R least) v.val ((List.range i).filter fun a => (V.taken (tn a)).isSome))
      _ _ _ _ (by simp) .nil ?_ ?_
    · intro i it it' v hi e w
      have hi : i.val < 4 * nb := na ▸ hi
      simp only [batch.program.BatchProgram.keep_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (vec_read x.chosen (ch.1 ▸ hi)) fun j ej => ?_
      obtain ⟨t1, -⟩ := taken_lt (ej ▸ ch.2 i hi : j.val = _)
      rw [List.range_succ, List.filter_append]
      by_cases tk : (V.taken (tn i)).isSome
      · rw [if_pos (t1.2 tk)]
        refine spec_bind (rows_at T hV s hl I hi) fun r hr => ?_
        have len : v.val.length ≤ i.val := by rw [w.length_eq]; exact (List.length_filter_le _ _).trans (by simp)
        step as ⟨v', ev⟩
        exact ⟨_, rfl, by rw [ev, List.filter_cons_of_pos (by simpa using tk)]; exact List.rel_append w (.cons hr .nil)⟩
      · rw [if_neg fun z => tk (t1.1 z)]
        exact spec.ret ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using tk)]; simpa using w⟩
    · intro it it' v e w
      simp only [batch.program.BatchProgram.keep_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec.ret ⟨_, rfl, rfl, na ▸ w⟩
  rintro ⟨_, v⟩ ⟨rfl, w⟩
  refine spec_bind (loading_keep T s I.fixed.loading (by rw [plan, show V.k.last + 1 = 12 by rw [hV]; rfl]; simpa using I.sets) List.prefix_rfl (settled T) hl) ?_
  exact fun k hk => spec.ret ⟨hk, w⟩
omit s hl I
/-- What a stage gives. -/
def After (V : View) (R : Run) (nb n : ℕ) (p : program.Program)
    (y : core.result.Result Bool error.Abort × batch.program.BatchProgram × program.Program) : Prop :=
  if Pass V (n - 1) then y.1 = .Ok true ∧ St V R y.2.2 (before V (n + 1)) (before V n).length (2 ^ 26 * (n + 1)) ∧
    (y.2.1.round.val + 4 = n + 1 ∧ Core V R nb (n + 1) y.2.1 y.2.2 False) ∧ y.2.2.layout = p.layout
  else y.1 = .Err .OpenedValue
theorem stage_spec {n : ℕ} (h4 : 4 ≤ n) (h11 : n ≤ 11) (s : St V R p (before V n) (before V n).length (2 ^ 26 * n))
    (w : 4 < n → p.waiting.val = []) (hr : x.round.val + 4 = n) (I : Core V R nb n x p False) :
    x.stage p ⦃ After V R nb n p ⦄ := by
  have pass (h : n ≠ 11) : Pass V (n - 1) := ⟨fun e => by omega, fun _ e => by rw [hV] at e; cases e⟩
  have move (r : Usize) {rdy} (I : Core V R nb n x p rdy) : Core V R nb n { x with round := r } p rdy :=
    { I with fixed := I.fixed.set }
  have fin {r : Usize} (e : r.val + 3 = n) {z} (d : Done V R nb n (2 ^ 26 * n) { x with round := r } p z) :
      St V R z.2 (before V (n + 1)) (before V n).length (2 ^ 26 * (n + 1)) ∧
        (z.1.round.val + 4 = n + 1 ∧ Core V R nb (n + 1) z.1 z.2 False) ∧ z.2.layout = p.layout :=
    ⟨d.2.1, ⟨by rw [d.2.2.1]; exact congrArg (· + 1) e, d.2.2.2⟩, d.1.layout⟩
  have ends (h : n ≠ 11) {r : Usize} (e : r.val + 3 = n) {f : Result (batch.program.BatchProgram × program.Program)}
      (d : f ⦃ Done V R nb n (2 ^ 26 * n) { x with round := r } p ⦄)
      {k : _ → Result (core.result.Result Bool error.Abort × batch.program.BatchProgram × program.Program)}
      (hk : ∀ a b, k (a, b) = ok (.Ok true, a, b)) : (f >>= k) ⦃ After V R nb n p ⦄ :=
    spec_bind d fun ⟨a, b⟩ hz => hk a b ▸ spec.ret (by rw [After, if_pos (pass h)]; exact ⟨rfl, fin e hz⟩)
  unfold batch.program.BatchProgram.stage
  step as ⟨i, e⟩
  have e : i.val = n - 3 := by scalar_tac
  rw [e]
  interval_cases n
  · exact ends (by omega) (r := 1#usize) rfl (round_1_spec T hV (by omega) s (move _ I)) (by intro _ _; rfl)
  · exact ends (by omega) (r := 2#usize) rfl (round_2_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) (by intro _ _; rfl)
  · exact ends (by omega) (r := 3#usize) rfl (round_3_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) (by intro _ _; rfl)
  · exact ends (by omega) (r := 4#usize) rfl (round_4_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) (by intro _ _; rfl)
  · exact ends (by omega) (r := 5#usize) rfl (round_5_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) (by intro _ _; rfl)
  · exact ends (by omega) (r := 6#usize) rfl (round_6_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) (by intro _ _; rfl)
  · exact ends (by omega) (r := 7#usize) rfl (ranges_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) (by intro _ _; rfl)
  · refine spec_bind (round_8_spec T hV (by omega) s (move _ (I.ready (w (by omega))))) ?_
    rintro ⟨r, z, q⟩ hz
    have iff : Pass V (11 - 1) ↔ V.Goods := ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
    by_cases good : V.Goods
    · rw [if_pos good] at hz
      obtain ⟨rfl, hz⟩ := hz
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      exact spec.ret (by rw [After, if_pos (iff.2 good)]; exact ⟨rfl, fin (r := 8#usize) rfl hz⟩)
    · rw [if_neg good] at hz
      obtain rfl : r = _ := hz
      simp [After, iff, good, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Bat

theorem batch_staged : ∃ Inv : View → Run → ℕ → batch.program.BatchProgram → program.Program → Prop,
    ∀ V R nb (least : Bool), Told V R → V.k = .batch nb → R.σ (oneOf V.k) = least.toNat →
      (∀ pl p params, PlacementIs V.k pl → RowIs params V.r → St V R p [] 0 (2 ^ 27) →
        batch.program.BatchProgram.new p pl params ⦃ y => match y.1 with
          | .Err e => e = .OpenedValue ∧ ¬ V.Squares
          | .Ok s => V.Squares ∧ St V R y.2 [] 0 (2 ^ 26 * 4) ∧ Inv V R 4 s y.2 ∧ y.2.layout = p.layout ⦄) ∧
      Staged V R batch.program.BatchProgram.stage (fun _ => .OpenedValue)
        (fun s p => batch.program.BatchProgram.keep s p ⦃ y => LoadedAt V R least y.loaded ∧
          List.Forall₂ (AttemptAt V R least) y.attempts.val ((List.range (4 * nb)).filter fun a => (V.taken (tn a)).isSome) ⦄)
        (Inv V R) := by
  refine ⟨fun V R n s p => s.round.val + 4 = n ∧ Bat.Core V R V.k.blocks n s p False, fun V R nb least T hV hl => ?_⟩
  obtain ⟨-, eb, -⟩ := Bat.eight T hV
  have last : V.k.last = 11 := by rw [hV]; rfl
  simp only [eb]
  refine ⟨fun pl p params h1 h2 s => spec_mono (Bat.new_spec T hV h1 h2 s) ?_, fun _ _ _ _ I l => ⟨I.1, I.2.mono l⟩,
    fun n x p h4 h s w I => Bat.stage_spec T hV h4 (last ▸ h) s w I.1 I.2, fun x p s I => ?_⟩
  · rintro ⟨r | e, q⟩ h
    exacts [⟨h.2.2.2.squares, h.1, ⟨by rw [h.2.2.1], h.2.2.2⟩, h.2.1.layout⟩, h]
  · rw [last] at I
    unfold batch.program.BatchProgram.stage
    step as ⟨i, e⟩
    rw [show i.val = 9 by have := I.1; scalar_tac]
    exact spec.ret ⟨rfl, rfl, Bat.keep_spec T hV s hl { I.2 with fixed := I.2.fixed.set }⟩
end Refine.MoulinUnaided.Prog
