import Graupel.Witness.Release.Claims
import Graupel.Witness.Release.Locked
import Graupel.Witness.Tamper.Game
import Graupel.Witness.Tamper.ReleaseSpec
import Graupel.Witness.Tamper.Shift
/-! # Graupel after a tampered key generation: the controls at a true release after a change, proved -/
noncomputable section
namespace Graupel.Tamper.Control.After
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Release (Entry padInputs Reached stays phase_sum nearest fromKeys)
open scoped ENNReal
attribute [local irreducible] Short

/-! ## Fixed ciphertexts -/
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
/-- If the test agrees with that of Release.Game on each attempt that waits for step W3, the entries agree. -/
theorem agree_entries (test : Release.Test E) (κ : Keys) (g : Config (scheme F T N))
    (h : ∀ i run t rid view live, State.run (g.state i) run = .told t rid view live → ∀ a k v,
      test κ (State.secrets (g.state i)) a k v ↔ Graupel.Release.Opens g.state t.signers (State.secrets (g.state i)) a k v) (x r) :
    Release.entries F T N test κ g x r = Graupel.Release.entries F T N g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold Release.entries Graupel.Release.entries
  dsimp only
  cases told : State.run (g.state i) run with
  | told t rid view live =>
    dsimp only
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some l => exact if_congr (h i run t rid view live told b k l) rfl rfl
  | _ => rfl
theorem serve_same (test : Release.Test E) (κ : Keys) (q : Party → Secrets)
    (same : ∀ g : Config (scheme F T N), (∀ i, Reached (q i) (g.state i)) → ∀ x r,
      Release.entries F T N test κ g x r = Graupel.Release.entries F T N g x r) (p : Player F T N α) :
    ∀ g l, (∀ i, Reached (q i) (Config.state g i)) →
    (p.via fun x => call (Sum.inl x)).serve (Release.answer F T N C test) ((true, κ, g), l) =
      (fun r => (r.1, (true, κ, r.2.1), r.2.2)) <$> p.serve (Graupel.Release.answer F T N) (g, l) := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q f ih => exact fun g l h => congrArg _ (funext fun b => ih b g l h)
  | ask x f ih =>
    intro g l h
    refine (bm ..).trans ((bm ..).trans (Eq.trans ?_ ((mb ..).trans (bm ..)).symm))
    refine bind_leaves (stays F T N x g h) fun r u => ?_
    have := ih r.1 r.2 (Release.entries F T N test κ g x r.1 ++ l) u
    rw [same g h] at this ⊢
    exact this
theorem constant_entries {x y} (fixed : Constant E x y) (pos : 0 < T) (κ : Keys) (D : Dealt) (g : Config (scheme F T N))
    (h : ∀ i, Reached (D.state E T N i).secrets (g.state i)) (z r) :
    Release.entries F T N Release.Opens κ g z r = Graupel.Release.entries F T N g z r :=
  agree_entries F T N _ κ g (fun i run t rid view live told b k l => by
    have now := (h i).sound.run run
    rw [told] at now
    refine Iff.trans ?_ (opens_constant fixed (fun j => by rw [(h j).sound.secrets]; rfl)
      (card_pos.1 (lt_of_lt_of_le pos now.1)) ..).symm
    rw [Release.Opens, fixed.1, fixed.2.1]
    simp only [phase, zero_mul, add_zero]) z r
theorem played_sure {x y} (fixed : Constant E x y) (pos : 0 < T) (d : Change) (p : PK → Player F T N α) (win) (P : Prop)
    (h : ∀ g (D : Dealt), (∃ s, Opens D.table.pk s) → Noted g (p D.table.pk) (D.start F C) [] fun r =>
      Sure g (win r.1 r.2.1 r.2.2) (· ↔ P)) : (Env.random Oracle.dist).Pr (played F T N C (fun i => after F T N d (p i.1.pk)) win) =
    (keyGenDist.toOuterMeasure {κ | Short (d.moved κ) ∧ P}).toReal := by
  rw [← measure_keys F T N C]
  refine pr_first _ _ _ _ fun g => ?_
  rw [opening_eq]
  have keys : Sure g keyGen fun κ => ∃ s, Opens κ.table.pk s := fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
  refine keys.bind fun κ opens a _ K _ => ?_
  let D := changed F T N C d κ (dealt F T N κ a K)
  have e := serve_same F T N C Release.Opens (d.moved κ) (fun i => (D.state E T N i).secrets)
    (fun g h => constant_entries F T N fixed pos _ D g h) (p κ.table.pk) (D.start F C) [] fun _ => .start
  have start := config_start F T N C d κ (dealt F T N κ a K)
  show Sure g (((p κ.table.pk).via fun x => call (Sum.inl x)).serve (Release.answer F T N C Release.Opens)
    ((true, d.moved κ, d.config F T N C κ ((dealt F T N κ a K).start F C)), []) >>= _) (· ↔ Short (d.moved κ) ∧ P)
  rw [start, e, bm]
  refine sure_bind.2 (Sure.mono (h g D opens) fun r u => sure_map.2 (u.mono fun _ v => ?_))
  exact (and_iff_right rfl).trans (and_congr_right' v)
theorem counts : Counts := fun E F T N C t I msg few many good any has pass x y fixed v' d => by
  refine ⟨fun shut => (played_sure F T N C fixed (by omega) d
      (fun pk => stopped F T N (fun _ => v') pk t I msg t.signers >>= fun _ => breaker F T N pk msg)
      (fun f g l => Graupel.Release.goal F T N l f g) True fun g D opens => Sure.mono
        (wins_after (K := fun _ => False) D (fun _ => pass ..) few many good any has opens (fun w _ _ u kept e m => ?_)
          (valued_stopped v' _) fun _ all => ?_) fun _ u => u.mono fun _ => (iff_true _).mpr).trans (by simp [passes]),
    fun opens => (played_sure F T N C fixed (by omega) d (fun pk => stopped F T N (fun _ => v') pk t I msg t.signers >>= fun c =>
      (c, ·) <$> breaker F T N pk msg) _ False fun g D _ => ?_).trans (by simp)⟩
  · obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, -⟩ := mem_entries m
    obtain rfl := u Output.refused [] a v value
    have := (kept i).run run
    rw [told] at this
    exact shut ((opens_constant fixed kept.ids (card_pos.1 (lt_of_lt_of_le (show 0 < T by omega) this.1)) ..).1 o)
  · obtain ⟨j, m⟩ := card_pos.1 (show 0 < #t.signers by omega)
    exact (all j m).elim fun _ => id
  refine Noted.bind (Sure.and (Plays.lift ((plays_stopped D (fun _ => pass ..) few many good any has _ (Subset.refl _)).and
    (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) .start)
    (noted_stopped D (fun _ => pass ..) few many good any has fixed opens)) ?_
  rintro ⟨c, w, l⟩ ⟨⟨⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩, kept, -⟩, got⟩
  refine Noted.bind ((plays_breaker _).lift kept) ?_
  rintro ⟨_, w, l'⟩ ⟨⟨rfl, rfl⟩, -, sub⟩
  refine sure_map.2 (sure_map.2 (sure_all _ fun _ => (iff_false _).mpr fun ⟨u, a, pick⟩ => ?_))
  obtain ⟨z, got⟩ := got a pick
  have did (i) (n : i ∈ t.signers) : Graupel.Release.Released F T N l' w.log (view, o, vs) z i (request T N D.table.pk t rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, 1, ⟨_, _, s⟩, sub (got _ n)⟩
  refine u.2 (view, o, vs) z _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
    fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
  rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
  · cases u
  · exact e ▸ m
end

/-! ## Builds that differ -/
section
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {g : (z : Oracle) → z.Ans} {D : Dealt}
/-- The entry holds pad inputs that the build of its party forms. -/
def Padded (F : Primitives E) (e : Entry) : Prop := ∃ p view a k v, p.id = e.1 ∧ e.2.2 = padInputs F p view a k v
theorem entries_padded {test κ} {w : Conf F T N} (kept : Kept' D w) (x r) : ∀ e ∈ Release.entries F T N test κ w x r, Padded F e := by
  intro e m
  unfold Release.entries at m
  split at m
  swap; · cases m
  dsimp only at m
  split at m
  swap; · cases m
  obtain ⟨a, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, -, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, -, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m
  cases m
  exact ⟨_, _, _, _, _, kept.ids _, rfl⟩
theorem noted_any (test : Release.Test E) (κ : Keys) {p : Player F T N α} {P} : ∀ {w l}, Plays g p w P → Kept' D w → (∀ e ∈ l, Padded F e) →
    Sure g ((p.via fun x => call (Sum.inl x)).serve (Release.answer F T N C test) ((true, κ, w), l)) fun r =>
      P (r.1, r.2.1.2.2) ∧ r.2.1.1 = true ∧ r.2.1.2.1 = κ ∧ ∀ e ∈ r.2.2, Padded F e := by
  induction p with
  | ret a => exact fun h _ o => ⟨h, rfl, rfl, o⟩
  | draw q f ih => exact fun h k o b m => ih b (h b m) k o
  | ask x f ih =>
    intro w l h k o
    exact sure_bind.2 (sure_map.2 (sure_map.2 (((sure_bind.1 h).and (k.move x)).mono fun r u => ih r.1 u.1 u.2
      fun e m => (List.mem_append.1 m).elim (entries_padded k x r.1 e) (o e))))
theorem apart : Apart := fun E F T N C t I msg few many good any has pass j m j' m' apart lie d => by
  have keys (g) : Sure g keyGen fun κ => ∃ s, Opens κ.table.pk s := fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
  refine ⟨fun test => ?_, chance_zero _ fun g => sure_bind.2 ?_⟩
  · rw [passes, ← measure_keys F T N C fun κ => Short (d.moved κ)]
    refine pr_first _ _ _ _ fun g => ?_
    rw [opening_eq]
    refine (keys g).bind fun κ opens a _ K _ => ?_
    let D := changed F T N C d κ (dealt F T N κ a K)
    show Sure g (((stopped F T N lie D.table.pk t I msg t.signers >>= fun _ => breaker F T N D.table.pk msg).via
      fun x => call (Sum.inl x)).serve (Release.answer F T N C test)
      ((true, d.moved κ, d.config F T N C κ ((dealt F T N κ a K).start F C)), []) >>= _) (· ↔ Short (d.moved κ))
    rw [config_start]
    refine sure_bind.2 (Sure.mono (noted_any (D := D) test (d.moved κ) (P := fun r => ∃ rid, r.1 = forged T N g D.table.pk msg ∧
      Shape D.table C 1024 (Asked T N D.table.pk t rid I msg t.signers) r.2.log)
      ((plays_stopped D (fun _ => pass ..) few many good any has _ (Subset.refl _)).bind ?_) .start nofun) ?_)
    · rintro ⟨_, w⟩ ⟨rid, -, -, -, sh, -⟩
      exact Sure.mono (plays_breaker _) fun r e => ⟨rid, e.1, e.2 ▸ sh⟩
    rintro ⟨f, ⟨b, κ', w⟩, l⟩ ⟨⟨rid, rfl, sh⟩, rfl, rfl, all⟩
    refine sure_map.2 ((sure_unreleased sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_).mono
      fun _ u => ⟨fun v => v.2.1, fun v => ⟨rfl, v, u⟩⟩)
    rintro _ _ _ y z (⟨-, u⟩ | ⟨-, u⟩) each <;> cases u
    obtain ⟨_, _, _, e⟩ := each j m (good j m).2
    obtain ⟨_, _, _, e'⟩ := each j' m' (good j' m').2
    obtain ⟨p, view, a, k, v, id, e⟩ := all _ e
    obtain ⟨p', view', a', k', v', id', e'⟩ := all _ e'
    have same := congrArg (·.1) (e.symm.trans e')
    obtain rfl : view = view' := congrArg Context.view same
    obtain rfl : a = a' := congrArg Context.attempt same
    exact apart p p' id id' view a k k' v v' same
  rw [opening_eq]
  refine (keys g).bind fun κ _ a _ K _ => ?_
  let D := changed F T N C d κ (dealt F T N κ a K)
  show Sure g (((stopped F T N lie D.table.pk t I msg t.signers >>= fun c => (c, ·) <$> breaker F T N D.table.pk msg).via
    fun x => call (Sum.inl x)).serve (answer F T N C) (true, d.moved κ, d.config F T N C κ ((dealt F T N κ a K).start F C)) >>= _) Not
  rw [config_start, serve_after, bm]
  refine sure_bind.2 (Plays.bind ((plays_stopped (lie := lie) D (fun _ => pass ..) few many good any has _ (Subset.refl _)).and
    (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) ?_)
  rintro ⟨c, w⟩ ⟨⟨rid, view, o, v', sh, picks, h⟩, placed⟩
  refine Plays.map (Sure.mono (plays_breaker _) ?_)
  rintro _ ⟨e, e'⟩
  rw [e, e']
  refine sure_map.2 (sure_map.2 (sure_all _ fun _ ⟨u, a, pick⟩ => ?_))
  have did (i) (n : i ∈ t.signers) : Finished F T N w.log (view, o, v') i (request T N D.table.pk t rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩
  refine u.2 (view, o, v') _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
    fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
  rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
  · cases u
  · exact e ▸ m
end
open Graupel.Control.Inside in
theorem contrast : Contrast := by
  obtain ⟨E, right, alike, all, often⟩ := inside
  refine ⟨E, (marked E).switch, right, alike, le_trans (PMF.toOuterMeasure_mono _ fun κ m => ?_) right, fun msg => ?_⟩
  · obtain ⟨⟨d, p, bad⟩, m⟩ := m
    exact ⟨d, p, fun good => bad (marked_right (κ := d.moved κ)
      (law_sure Oracle.dist (fun _ => Builds.sure_short) κ (Out.law_random Oracle.dist keyGen ▸ m)) good)⟩
  obtain ⟨prf, h, -⟩ := (often (madeUp E) 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by decide) (by decide) (by simp) (by simp [Task.Has]))
  refine ⟨prf, h, sub_le_iff_le_add.2 (le_trans (countsApart (marked E) ⟨madeUp _, prf⟩ 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by decide)
    (by simp) (by simp [Task.Has]) (fun table s => all (E.eval table s)) 0 (by simp) 1 (by simp) (fun p p' id id' view a k k' v v' e => ?_) _root_.id).ge
    ((releases (marked E) ⟨madeUp _, prf⟩ 2 2 ∅ (afterTrue _ 2 2 ⟨{0, 1}, 0⟩ {0} msg)).2 (by decide)).2)⟩
  have := congrFun (congrArg Context.ciphertexts e) 0
  have a0 (x : RQ) : _ % 2 = _ := par_move 0 (by decide) x
  have a1 (x : RQ) : _ % 2 = _ := par_move 1 (by decide) x
  simp only [Graupel.Release.padInputs, marked, madeUp, id, id', Prod.snd_add, if_true, if_neg (show (0 : Party) ≠ 1 by decide), a0, a1] at this
  simp at this

/-! ## A release after a small move -/
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes)
/-- The game with a dealt key, from the keys κ on. -/
def rest (κ : Keys) := fromKeys F T N (reading F T N Release.Opens κ) C (afterTrue F T N t I msg) κ
theorem nudged_le (a b c) : Release.forge F T N C Release.Opens (fun y => after F T N (nudge C y a b c) (afterTrue F T N t I msg y)) ≤
    (Env.random Oracle.dist).Pr (keyGen >>= fun κ => rest F T N C t I msg
      (Shift.moved (Shift.sign a • Shift.g₀) (Shift.sign b • Shift.m₀) (Shift.sign c • Shift.u₀) κ)) := by
  let mv := Shift.moved (Shift.sign a • Shift.g₀) (Shift.sign b • Shift.m₀) (Shift.sign c • Shift.u₀)
  let both := keyGen >>= fun κ => (mv κ, ·) <$> rest F T N C t I msg (mv κ)
  rw [show (keyGen >>= fun κ => rest F T N C t I msg (mv κ)) = Prod.snd <$> both from
    ((mb ..).trans (bind_congr fun a => (mm ..).trans (id_map' _))).symm]
  refine le_of_eq_of_le (b := (Env.random Oracle.dist).Pr ((fun r => Short r.1 ∧ r.2) <$> both)) ?_
    (Env.pr_mono_map _ _ fun _ _ => And.right)
  unfold Release.forge
  rw [opening_eq]
  refine congrArg _ ((Law.bind_assoc ..).trans (Eq.trans (congrArg keyGen.bind (funext fun κ => ?_)) (mb ..).symm))
  refine congrArg (Prog.draw _) (funext fun x => congrArg (Prog.draw _) (funext fun K => ?_))
  let y : Given E := (κ.table, fun i => if i ∈ C then some ((dealt F T N κ x K).state E T N i) else none)
  let run := (afterTrue F T N t I msg y).serve (reading F T N Release.Opens (mv κ)) ((dealt F T N (mv κ) x K).start F C, [])
  refine Eq.trans (b := (Short (mv κ) ∧ ·) <$> (run >>= fun r => Graupel.Release.goal F T N r.2.2 r.1 r.2.1)) ?_
    (mm (fun r : Keys × Prop => Short r.1 ∧ r.2) (mv κ, ·) (run >>= fun r => Graupel.Release.goal F T N r.2.2 r.1 r.2.1)).symm
  refine (congrArg (· >>= _) ((serve_reading F T N C Release.Opens _ (mv κ) _ []).trans (congrArg (fun w => _ <$> Prog.serve _ _ (w, []))
    (config_moved F T N C κ x K (nudge C y a b c) rfl rfl rfl rfl)))).trans ((bm ..).trans (Eq.trans (bind_congr fun r => ?_) (mb ..).symm))
  exact congrArg (· <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1) (funext fun _ => propext (and_iff_right rfl))
end
theorem nudged : Nudged := by
  refine ⟨fun E C y a b c => passes_mild (Premise.mild_of (u := Shift.sign c • Shift.u₀) (v := 0) rfl ?_ (fun k => ?_) ?_ (by simp)), ?_⟩
  · simp only [Proof.Bind.red_zero, Proof.Two.Rows.cut8_zero]; rfl
  · cases b <;> by_cases e : k = 0 <;> simp [nudge, NormLe, e, Pi.single_apply, apply_ite (fun f : Coefficients => ∑ k, f k ^ 2)]
  · cases c <;> simp [Shift.sign, Shift.u₀, Pi.single_apply]
  obtain ⟨E, right, alike, -, often⟩ := inside
  refine ⟨E, right, alike, fun hash T N C t I msg few many most good any has =>
    (often hash T N C t I msg few many most good any has).imp fun prf h => ?_⟩
  obtain ⟨a, b, c, le⟩ := Shift.some_signs (rest ⟨hash, prf⟩ T N C t I msg)
  refine ⟨a, b, c, (nudged_le ..).trans ?_⟩
  have near := (tie ⟨hash, prf⟩ T N C Release.Opens (afterTrue _ T N t I msg)).2.trans (add_le_add h.1 le_rfl)
  have small : (2 : ℝ) ^ (-993 : ℝ) ≤ 1 / 2 ^ 40 := (Builds.two_le (b := -(40 : ℕ)) (by norm_num)).trans_eq (by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  change (Env.random Oracle.dist).Pr (keyGen >>= rest _ T N C t I msg) ≤ _ at near
  generalize (2 : ℝ) ^ (-993 : ℝ) = z at near small
  norm_num at near small le ⊢
  linarith

/-! ## The lock -/
theorem flat_le {E : Evaluator} (F : Primitives E) (T N C t I msg) (pos : 0 < T) : Unlocked.forgeFlat F T N C t I msg ≤
    Unlocked.inVariant (played F T N C (plain F T N C (Unlocked.liar F T N t I msg (· + 1))) fun f g l => Graupel.Release.goal F T N l f g) +
      2 ^ (-993 : ℝ) := by
  unfold Unlocked.forgeFlat Unlocked.inVariant
  generalize Unlocked.liar F T N t I msg (· + 1) = A
  have old : (Graupel.Release.play F T N C A >>= fun r => Graupel.Release.goal F T N r.2.2 r.1 r.2.1) =
      keyGen >>= fromKeys F T N (Graupel.Release.answer F T N) C A :=
    (Law.bind_assoc _ _ _).trans ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc keyGen _ _).trans rfl))
  have same : (opening F T N C).via Unlocked.flat = opening F T N C := rfl
  rw [old, ← funext (opens_form F T N C pos A), dealt_form, show (played F T N C (plain F T N C A) fun f g l =>
    Graupel.Release.goal F T N l f g) = _ from plain_form F T N C Release.Opens A, Hop.via_bind, Hop.via_bind, same]
  simp only [Hop.via_map]
  exact (short_near F T N C _).2
theorem unlocked : After.Unlocked := by
  have all (b) : Search.searching.passes b := trivial
  have right := Search.searching_dealt
  refine ⟨_, Search.searching_wide, Search.searching_alike, fun hash T N C t I msg few many small most good any has =>
    (Luck.some_luck all right hash T N C t I msg few many most good any has).imp fun prf luck => ?_⟩
  have tiny {e : ℝ} (h : e ≤ -40) : (2 : ℝ) ^ e ≤ 1 / 2 ^ 40 := (Real.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have a := tiny (e := -990) (by norm_num); have b := tiny (e := -193) (by norm_num); have c := tiny (e := -993) (by norm_num)
  intro F A
  have one := (Unlocked.forges _ _ T N C t I msg few many good any has _ small most (by positivity) right
    Search.searching_alike all).trans (flat_le F T N C t I msg (by omega))
  refine ⟨?_, fun single => ((releases _ F T N C _).2 (by omega)).1.trans ((Unlocked.refused _ F T N C t I msg few many good any
    has _ single small most (by positivity) right Search.searching_alike all _).trans ?_)⟩
  · generalize (2 : ℝ) ^ (-990 : ℝ) = x, (2 : ℝ) ^ (-993 : ℝ) = y, (2 : ℝ) ^ (-193 : ℝ) = z at a b c one
    linarith
  · rw [show (-25 : ℝ) = 1 + -26 by norm_num, Real.rpow_add two_pos, Real.rpow_one, two_mul]
    exact add_le_add (Builds.two_le (by norm_num)) le_rfl
theorem claims : Claims := ⟨counts, apart, contrast, nudged, unlocked⟩
end Graupel.Tamper.Control.After
