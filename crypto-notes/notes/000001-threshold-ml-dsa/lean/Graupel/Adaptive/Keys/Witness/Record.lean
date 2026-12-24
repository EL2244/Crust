import Graupel.Adaptive.Keys.Witness.Claims
import Graupel.Adaptive.Keys.Witness.MoreSpec
import Graupel.Witness.IdealKeygen.Game
/-! # After influenced keys: the counts after a change, and the record of releases -/
noncomputable section
namespace Graupel.Adaptive.After.Control
export Graupel.Adaptive.Control (keyed down)
export Graupel.Control (Asked)
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Adaptive.Control (Alike prfOf oraOf downLog alike relay' sure_relay noted_down sure_forged sure_valid released_down
  unsigned_down relay_stopped relay_breaker relay_requested fallen mem_fallen can_real sure_falls sure_left)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Control (pr_first law_drop)
open scoped ENNReal
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type} {g : (z : Query) → z.Ans}
attribute [local irreducible] Tamper.Short

/-! ## Logs in another order -/
/-- The same states and the same events, in some order. -/
def Shuffled (w w' : Conf F T N) : Prop := w.state = w'.state ∧ w.log.pub = w'.log.pub ∧ w.log.events.Perm w'.log.events
theorem Shuffled.alike {w w' : Conf F T N} (h : Shuffled w w') : Alike (model F T N) w.log (model F T N) w'.log :=
  ⟨by rw [h.2.1], by rw [h.2.1], rfl, rfl, rfl, by funext i; simp only [Log.Corrupt, h.2.2.mem_iff],
    by funext i r c; simp only [Log.Started, h.2.2.mem_iff], by funext i r c; simp only [Log.Noted, h.2.2.mem_iff]⟩
theorem Shuffled.finished {w w' : Conf F T N} (h : Shuffled w w') : Finished F T N w.log = Finished F T N w'.log := by
  funext y c r; simp only [Finished, h.alike.started, h.alike.noted, h.2.2.mem_iff]
theorem Shuffled.answer {w w' : Conf F T N} (h : Shuffled w w') (x P) (u : Sure g ((model F T N).answer x w) P) :
    Sure g ((model F T N).answer x w') fun r => ∃ v, Shuffled v r.2 ∧ P (r.1, v) := by
  have a := h.alike
  obtain ⟨⟨pub, ev⟩, st, _⟩ := w; obtain ⟨⟨_, ev'⟩, _, _⟩ := w'; obtain ⟨rfl, rfl, p⟩ := h
  have more (e) : (e :: ev).Perm (e :: ev') := p.cons e
  cases x with
  | oracle z => refine ⟨_, ?_, u⟩; exact ⟨rfl, rfl, p⟩
  | ideal _ x => exact x.elim
  | corrupt i =>
    have c : (model F T N).corruptible ⟨pub, ev⟩ i = (model F T N).corruptible ⟨pub, ev'⟩ i := by simp only [model, a.corrupt]
    rw [Model.answer] at u ⊢
    rw [← c, ← a.corrupt]
    split_ifs at u ⊢
    all_goals refine ⟨_, ?_, u⟩
    exacts [⟨rfl, rfl, more _⟩, ⟨rfl, rfl, p⟩]
  | step i run x =>
    have c : (model F T N).allows ⟨pub, ev⟩ i run x = (model F T N).allows ⟨pub, ev'⟩ i run x := by
      have b (e) : blocks F T N ⟨pub, e :: ev⟩ = blocks F T N ⟨pub, e :: ev'⟩ := ((more e).map _).sum_eq
      have s (e) : Log.Started (S := scheme F T N) ⟨pub, e :: ev⟩ = Log.Started ⟨pub, e :: ev'⟩ := by
        funext i r c; simp only [Log.Started, (more e).mem_iff]
      simp only [model, Log.add, b, attempts, s]
    rw [Model.answer] at u ⊢
    rw [← c, ← a.corrupt, ← a.started]
    split_ifs at u ⊢
    swap; · refine ⟨_, ?_, u⟩; exact ⟨rfl, rfl, p⟩
    refine sure_bind.2 ((sure_bind.1 u).mono fun c u => sure_bind.2 ((sure_bind.1 u).mono ?_))
    rintro ⟨⟨y, s⟩, z⟩ u
    refine ⟨_, ?_, u⟩; exact ⟨rfl, rfl, more _⟩
theorem sure_shuffled {test κ P} {p : Adaptive.Control.Player F T N α} : ∀ {w w' l}, Shuffled w w' →
    Sure g (p.serve (reading (model F T N) (entries F T N test) κ) (w, l)) P →
    Sure g (p.serve (reading (model F T N) (entries F T N test) κ) (w', l)) fun r => ∃ v, Shuffled v r.2.1 ∧ P (r.1, v, r.2.2) := by
  induction p with
  | ret a => exact fun h u => ⟨_, h, u⟩
  | draw q k ih => exact fun h u b m => ih b h (u b m)
  | ask x k ih =>
    intro w w' l h u
    have e : entries F T N test κ w x = entries F T N test κ w' x := by unfold entries; rw [h.1]
    refine sure_bind.2 (sure_map.2 ((h.answer x _ (sure_map.1 (sure_bind.1 u))).mono fun r ⟨v, s, u⟩ => ?_))
    rw [← e]; exact ih r.1 s u
theorem Shuffled.forged {w w' : Conf F T N} (h : Shuffled w w') {Q Q' f P} (e : Q w.log f ↔ Q' w'.log f)
    (u : Sure g ((model F T N).forged 4 Q f w) P) : Sure g ((model F T N).forged 4 Q' f w') P :=
  sure_bind.2 (sure_bind.2 ((sure_bind.1 (sure_bind.1 u)).mono fun _ q =>
    (congrArg P (propext (and_congr (and_congr_right fun _ => h.alike.protects) e))).mp q))
/-- The goal at a release, for the record l. -/
abbrev Unreleased (l : List Entry) (w : Log (scheme F T N)) (f : Forgery types) : Prop :=
  ∀ y z, (model F T N).New w (Released F T N l w y z) true 4 f
theorem Shuffled.unreleased {w w' : Conf F T N} (h : Shuffled w w') {l f} : Unreleased l w.log f ↔ Unreleased l w'.log f := by
  have e : Released F T N l w.log = Released F T N l w'.log := by funext y z c r; simp only [Released, h.finished, h.alike.started]
  unfold Unreleased; rw [e]; exact forall₂_congr fun _ _ => h.alike.new
theorem Shuffled.unsigned {w w' : Conf F T N} (h : Shuffled w w') {m f} : Unsigned F T N m w.log f ↔ Unsigned F T N m w'.log f := by
  cases m <;> simp only [Unsigned, h.alike.released, h.finished] <;> exact forall_congr' fun _ => h.alike.new
theorem unreleased_down {prf l f} {w : Log (scheme F T N)} : (∀ y z, (Graupel.model (keyed F prf) T N).New (downLog prf w)
    (Release.Released _ T N l (downLog prf w) y z) true 4 f) ↔ Unreleased l w f := by
  rw [released_down]; exact forall₂_congr fun _ _ => alike.new.symm

/-! ## The game from the change on -/
variable (C : Finset Party) (c : S.Choice) (d : Change)
/-- The draws before the change. -/
abbrev Draws (T : ℕ) := Keys × (Fin (T - 1) → RQ) × (Party × Party → Key) × Bodies × Gamma × (Fin 3 → Parts)
variable (T) in
def draws : Prog Query Query.Ans (Draws T) := dealing >>= fun κ => sample (unif _) >>= fun a => sample (unif _) >>= fun K =>
  (κ, a, K, ·) <$> sample (S.draw c κ)
/-- The keys and the state after the change. -/
def keysOf (y : Draws T) : Keys := d.moved (withParts y.1 y.2.2.2)
variable (F N) in
def stateOf (y : Draws T) : Conf F T N :=
  changed F T N d (withParts y.1 y.2.2.2) (fell (model F T N) C.toList (first F T N y.1 y.2.1 y.2.2.1)).2
theorem draws_law : (((Env.random Query.law).law (draws T c)).toOuterMeasure {y | Short (keysOf d y)}).toReal = passes S c d := by
  have law : ((Env.random Query.law).law (draws T c)).map (fun y => withParts y.1 y.2.2.2) =
      keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [draws, Out.law_random, lazy_bind, ← law_dealing, lazy_eq_map dealing, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  rw [passes, ← law, PMF.toOuterMeasure_map_apply]; rfl
/-- The run of p after the change, and its verdict. -/
def verdict (test : Tamper.Release.Test E) (new : List Entry → Log (scheme F T N) → Forgery types → Prop)
    (p : PK → Adaptive.Control.Player F T N (Forgery types)) (y : Draws T) : Prog Query Query.Ans Prop :=
  (p y.1.table.pk).serve (reading (model F T N) (entries F T N test) (keysOf d y)) (stateOf F N C d y, []) >>= fun u =>
    (model F T N).forged 4 (new u.2.2) u.1 u.2.1
theorem chance_eq (test new p) : chance S F T N test new (around S F T N C c d fun table _ => p table.pk) =
    (Env.random Query.law).Pr (draws T c >>= fun y => (Short (keysOf d y) ∧ ·) <$> verdict C d test new p y) := by
  unfold chance
  simp only [answer_eq, opening_eq, draws, verdict, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm, mb]
  refine congrArg _ (bind_congr fun κ => bind_congr fun a => bind_congr fun K => bind_congr fun z => bind_congr fun u => ?_)
  exact congrArg (· <$> _) (funext fun _ => propext (and_iff_right trivial))
theorem sure_draws : Sure g (draws T c) fun y => Keyed y.1 := sure_dealing.bind fun _ key _ _ _ _ _ _ => key
theorem chance_sure {test new} {p : PK → Adaptive.Control.Player F T N (Forgery types)} (P : Prop)
    (h : ∀ g y, Keyed y.1 → Sure g (verdict C d test new p y) (· ↔ P)) :
    chance S F T N test new (around S F T N C c d fun table _ => p table.pk) = if P then passes S c d else 0 := by
  rw [chance_eq, pr_first _ _ _ (fun y => Short (keysOf d y) ∧ P) fun g =>
    (sure_draws c).mono fun y k => sure_map.2 ((h g y k).mono fun _ => and_congr_right'), ← draws_law (T := T)]
  split_ifs with u <;> simp [u]
theorem pr_lt {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {g : (z : Z) → V z} (full : ∀ z, g z ∈ (ν z).support) (p : Prog Z V β)
    (q : β → Prog Z V Prop) (c : β → Prop) (h : May g (p >>= fun a => (fun v => c a ∧ ¬ v) <$> q a) id) :
    (Env.random ν).Pr (p >>= fun a => (c a ∧ ·) <$> q a) < (((Env.random ν).law p).toOuterMeasure {a | c a}).toReal := by
  let both := p >>= fun a => (a, ·) <$> q a
  have form (f : β → Prop → Prop) : (Env.random ν).law (p >>= fun a => f a <$> q a) True =
      mean ((Env.random ν).law both) fun r => ind (f r.1 r.2) := by
    rw [show (p >>= fun a => f a <$> q a) = (fun r => f r.1 r.2) <$> both from Eq.symm ((mb ..).trans (bind_congr fun a => mm ..)),
      Env.law_map, ← mean_ind_true, mean_map]
  have whole : ((Env.random ν).law p).toOuterMeasure {a | c a} = mean ((Env.random ν).law both) fun r => ind (c r.1) := by
    rw [← law_drop _ p q, ← mean_ind, show (p >>= fun a => (fun _ => a) <$> q a) = Prod.fst <$> both from
      Eq.symm ((mb ..).trans (bind_congr fun a => mm ..)), Env.law_map, mean_map]
  refine (lt_add_of_pos_right _ (chance_pos _ full h)).trans_eq ?_
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), form, form fun a v => c a ∧ ¬ v, whole, ← mean_add]
  refine congrArg _ (congrArg _ (funext fun r => ?_))
  by_cases u : c r.1 <;> by_cases v : r.2 <;> simp [ind, u, v]
theorem may_left {p : Prog Oracle Oracle.Ans α} {P} (h : May (oraOf g) p P) : May g (p.via fun z => call (R := Query.Ans) (.inl z)) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact h.imp fun b u => ⟨u.1, ih b u.2⟩
  | ask z k ih => exact ih _ h
/-- If the forger loses whenever all values of the hash give good challenges, it wins less often than the keys pass. -/
theorem chance_lt {test new} {p : PK → Adaptive.Control.Player F T N (Forgery types)} (some : 0 < passes S c d)
    (h : ∀ g y, (∀ x, GoodChallenge (sampleInBall (oraOf g (.H x)))) → Sure g (verdict C d test new p y) Not) :
    chance S F T N test new (around S F T N C c d fun table _ => p table.pk) < passes S c d := by
  obtain ⟨κ', pass, m⟩ : ∃ κ', Short (d.moved κ') ∧ κ' ∈ (keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ)).support :=
    by_contra fun none => some.ne' (by
      rw [passes, (PMF.toOuterMeasure_apply_eq_zero_iff _ {κ | Short (d.moved κ)}).2 (Set.disjoint_left.2 fun κ m u => none ⟨κ, u, m⟩),
        ENNReal.toReal_zero])
  obtain ⟨κ, key, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨z, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  obtain ⟨g₀, lucky, may⟩ := IdealKeygen.Control.may_keys key
  let g : (z : Query) → z.Ans := fun | .inl z => g₀ z | z => (Query.law z).support_nonempty.some
  have full (z : Query) : g z ∈ z.law.support := by
    rcases z with z | z; exacts [law_full g₀ z, (Query.law (.inr z)).support_nonempty.some_mem]
  rw [chance_eq, ← draws_law (T := T)]
  refine pr_lt _ full _ _ _ (May.next (v := (κ, 0, 0, z)) (May.next (may_left (g := g) may)
    ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, z, drawn, rfl⟩) ?_)
  exact Sure.may (sure_map.2 ((h g _ lucky).mono fun _ u => ⟨pass, u⟩))

/-! ## The same run in the static game -/
variable (F N) in
/-- The values after the change, as a dealer's output. -/
def dealtOf (y : Draws T) : Dealt := ⟨(keysOf d y).table, handle F T N d (keysOf d y).table,
  (Tamper.Control.dealt F T N y.1 y.2.1 y.2.2.1).share + d.shares, fun p => if p.1 ∈ C ↔ p.2 ∈ C then y.2.2.1 p else d.keys p⟩
variable (F N) in
def sorted (D : Dealt) : Conf F T N := ⟨⟨D.table, C.toList.map .corrupt⟩, fun i => (D.state E T N i, []), ()⟩
theorem down_sorted (prf) (D : Dealt) : down prf (sorted F N C D : Conf F T N) = D.start (keyed F prf) C := by
  simp only [down, downLog, sorted, Dealt.start, List.map_map]; rfl
variable {C d}
theorem shuffled_state (few : #C < T) (y : Draws T) : Shuffled (sorted F N C (dealtOf F N C d y)) (stateOf F N C d y) := by
  have u := sure_falls (g := fun z => (Query.law z).support_nonempty.some) (M := model F T N) can_real C.toList
    (first F T N y.1 y.2.1 y.2.2.1) C.nodup_toList (fun _ _ => List.not_mem_nil) (by
      rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => List.not_mem_nil (mem_fallen.1 m), length_toList, card_empty]; omega)
  rw [(falls_pure _ C.toList _).choose_spec.1] at u
  obtain ⟨⟨st, ev, -⟩, -⟩ := u
  unfold stateOf fell
  generalize (falls_pure (model F T N) C.toList (first F T N y.1 y.2.1 y.2.2.1)).choose.2 = w at st ev
  have bad (i) : w.log.Corrupt i ↔ i ∈ C := by simp [Log.Corrupt, ev, start]
  refine ⟨funext fun i => ?_, rfl, ?_⟩
  · simp only [changed, st, bad]
    refine congrArg (fun k => ((⟨⟨_, _, _, _, _, _, k⟩, _, _⟩ : State E), [])) (funext fun j => if_congr ?_ rfl rfl)
    rcases le_total i j with e | e <;> simp [e, iff_comm]
  · show (C.toList.map _).Perm w.log.events
    rw [ev]; simp [start]
section
variable {p : Graupel.Control.Player (keyed F (prfOf g)) T N α} (few : #C < T) (y : Draws T)
include few
theorem sure_plays {test κ P} (h : Plays (oraOf g) p ((dealtOf F N C d y).start _ C) P) :
    Sure g ((p.via relay').serve (reading (model F T N) (entries F T N test) κ) (stateOf F N C d y, []))
      fun r => ∃ v, Shuffled v r.2.1 ∧ P (r.1, down (prfOf g) v) :=
  sure_shuffled (shuffled_state few y) (sure_reading _ _ (sure_relay (abs := down (prfOf g)) Adaptive.Control.move_down
    (by rw [down_sorted]; exact h)))
theorem sure_recorded {κ P x x'} (fixed : Constant E x x') (h : Noted (oraOf g) p ((dealtOf F N C d y).start _ C) [] P) :
    Sure g ((p.via relay').serve (reading (model F T N) (entries F T N Tamper.Release.Opens) κ) (stateOf F N C d y, []))
      fun r => ∃ v, Shuffled v r.2.1 ∧ P (r.1, down (prfOf g) v, r.2.2) := by
  refine sure_shuffled (P := fun r => P (r.1, down (prfOf g) r.2.1, r.2.2)) (shuffled_state few y) ?_
  generalize dealtOf F N C d y = D at h
  have same (w : Conf F T N) (u : ∀ i, Release.Reached (D.state E T N i).secrets (w.state i).1) (z r) :
      entries F T N Tamper.Release.Opens κ w z r = Adaptive.entries F T N w z r := by
    rcases z with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, z⟩
    any_goals rfl
    rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
    any_goals rfl
    unfold entries Adaptive.entries
    dsimp only
    cases told : State.run (w.state i).1 run with
    | told t rid view live =>
      have now := (u i).sound.run run
      rw [told] at now
      refine List.filterMap_congr fun a _ => congrArg _ (funext fun k => congrArg _ (funext fun v => if_congr ?_ rfl rfl))
      rw [opens_constant fixed (fun j => by rw [(u j).sound.secrets]; rfl) (card_pos.1 (lt_of_lt_of_le (show 0 < T by omega) now.1)),
        Tamper.Release.Opens, fixed.1, fixed.2.1]
      simp only [phase, zero_mul, add_zero]
    | _ => rfl
  rw [Release.serve_eq (h := reading (model F T N) (entries F T N Tamper.Release.Opens) κ) (h' := Adaptive.answer F T N)
     (I := fun w => ∀ i, Release.Reached (D.state E T N i).secrets (w.1.state i).1)
    (fun z w u => congrArg (· <$> _) (funext fun r => by rw [same w.1 u])) (fun z w u => Leaves.map _ (stays F T N z w.1 u)) _ _ fun _ => .start]
  exact sure_relay (abs := fun c : Conf F T N × List Entry => (down (prfOf g) c.1, c.2)) noted_down (by
    dsimp only; rw [down_sorted]; exact h)
end

/-! ## The claim -/
section
variable (F T N) (v' : Fin P4) (t : Task) (I : Finset Attempt) (msg : Bytes)
/-- The coordinator's run and the forger's signature, with the challenges of the attempts. -/
def both (pk : PK) : Graupel.Control.Player F T N (ByAttempt Pick × Forgery types) := do
  let p ← stopped F T N (fun _ => v') pk t I msg t.signers; (p, ·) <$> breaker F T N pk msg
/-- The output of the forger, shy or not. -/
def output (shy : Prop) (r : ByAttempt Pick × Forgery types) : Forgery types :=
  if shy ∧ ∀ a, r.1 a = none then { r.2 with sig := Reuse.void } else r.2
theorem relay_both (prf shy pk) : (lifted F T N do
      let p ← stopped F T N (fun _ => v') pk t I msg t.signers; let f ← breaker F T N pk msg
      pure (if shy ∧ ∀ a, p a = none then { f with sig := Reuse.void } else f)) =
    (output shy <$> both (keyed F prf) T N v' t I msg pk).via relay' := by
  simp only [both, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, via_bind, via_pure, relay_stopped, relay_breaker, lifted]
  rfl
variable {F T N v' t I msg} {g : (z : Oracle) → z.Ans} (D : Dealt) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id))))
  (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include passes few many good any has
/-- Once an attempt has a good challenge, each rule that all finished signers meet excuses the message. -/
theorem plays_both : Plays g (both F T N v' t I msg D.table.pk) (D.start F C) fun r => (∃ a, (r.1.1 a).isSome) → ∃ y q,
    (∀ i ∈ t.signers, Graupel.Finished F T N r.2.log y i q ∧ r.2.log.Started i 1 (.sign q)) ∧
    ∀ did : Party → _ → Prop, (∀ i ∈ t.signers, did i q) → ¬ (Graupel.model F T N).New r.2.log did true 4 r.1.2 := by
  refine Plays.bind ((plays_stopped D passes few many good any has _ (Subset.refl _)).and
    (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) ?_
  rintro ⟨c, w⟩ ⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩
  refine Plays.map (Sure.mono (plays_breaker _) ?_)
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩ ⟨a, pick⟩
  refine ⟨(view, o, vs), request T N D.table.pk t rid I msg, fun i n => ?_, fun did all u => u _ .first ⟨_, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (all i n)⟩),
    fun i n _ => all i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩⟩
  · obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, _, _, s⟩
  · rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    · cases u
    · exact e ▸ m
theorem plays_late : Plays g (both F T N v' t I msg D.table.pk) (D.start F C) fun r => (∃ a, (r.1.1 a).isSome) →
    ¬ Graupel.Unsigned F T N .answered r.2.log r.1.2 :=
  Sure.mono (plays_both D passes few many good any has) fun _ h a u => let ⟨y, _, f, n⟩ := h a; n _ (fun i m => (f i m).1) (u y)
theorem noted_both {x y} (fixed : Constant E x y)
    (opens : Release.nearest P4 (coefficients x 0) = v'.val ∧ Release.nearest P (coefficients y 0) = 0) :
    Noted g (both F T N v' t I msg D.table.pk) (D.start F C) [] fun r => (∃ a, (r.1.1 a).isSome) → ¬ ∀ y z,
      (Graupel.model F T N).New r.2.1.log (Release.Released F T N r.2.2 r.2.1.log y z) true 4 r.1.2 := by
  have got : Noted g (both F T N v' t I msg D.table.pk) (D.start F C) [] fun r =>
      ∀ a, (r.1.1 a).isSome → ∃ z, ∀ j ∈ t.signers, (j, 1, z) ∈ r.2.2 := by
    refine Noted.bind (Sure.and (noted_stopped D passes few many good any has fixed opens)
      (Plays.lift (P := fun _ => True) (sure_all _ fun _ => trivial) .start)) fun r u => Noted.map ?_
    exact Sure.mono (Plays.lift (P := fun _ => True) (sure_all _ fun _ => trivial) u.2.2.1) fun _ s a m =>
      (u.1 a m).imp fun _ h j n => s.2.2 (h j n)
  refine Sure.mono (Sure.and got ((plays_both D passes few many good any has).lift .start)) fun r ⟨got, h, _⟩ ⟨a, pick⟩ u => ?_
  obtain ⟨y, q, f, n⟩ := h ⟨a, pick⟩
  obtain ⟨z, e⟩ := got a pick
  exact n _ (fun i m => ⟨(f i m).1, 1, (f i m).2, e i m⟩) (u y z)
theorem picks_both (lucky : ∀ x, GoodChallenge (sampleInBall (g (.H x)))) :
    Plays g (both F T N v' t I msg D.table.pk) (D.start F C) fun r => ∃ a, (r.1.1 a).isSome :=
  (OnRequest.plays_picks D passes few many good any has lucky _).bind fun _ u => Plays.map (sure_all _ fun _ => any.imp u)
/-- The signers of l open on one view, and then the forger signs. -/
theorem plays_opened {l : Finset Party} (sub : l ⊆ t.signers) :
    Plays g (requested F T N D.table.pk t I msg l.toList >>= fun _ => breaker F T N D.table.pk msg) (D.start F C) fun r =>
      r.1 = forged T N g D.table.pk msg ∧ ∃ rid view, Shape D.table C 768 (Asked T N D.table.pk t rid I msg l) r.2.log ∧
        ∀ j ∈ l, r.2.log.Released view j (request T N D.table.pk t rid I msg) := by
  refine Plays.bind (P := fun r => ∃ rid view, Shape D.table C 768 (Asked T N D.table.pk t rid I msg l) r.2.log ∧
    ∀ j ∈ l, r.2.log.Released view j (request T N D.table.pk t rid I msg)) ?_ fun r u => Sure.mono (plays_breaker _) fun _ e => ⟨e.1, e.2 ▸ u⟩
  refine (plays_prepare D passes few many good).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ ⟨sh, view, h⟩
  choose! k h using h
  dsimp only at sh h ⊢
  refine Plays.map (Sure.mono (round_all (cmd' := Asked T N D.table.pk t rid I msg l) sh (by omega) (fun j m => (good j (sub m)).2)
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => let h := h j (sub m); ⟨.sign t.signers rid I msg, by rw [h.secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      h.idle h.batch ⟨any, fun a u => (h.has a).2 (has a u)⟩ (by rw [h.secrets]; rfl) rfl⟩) ?_)
  rintro ⟨r, v⟩ ⟨sh, yes, -, -⟩
  refine ⟨rid, F.hash (.request view I (digestOf g D.table.pk msg)), sh, fun j m => ?_⟩
  obtain ⟨_, -, q, ev⟩ := yes j m
  obtain ⟨rfl, -⟩ := Prod.mk.inj q
  exact ⟨j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
end
theorem counts : Counts := fun E F T N C t I msg few many good any has pass S c d => by
  let p (l : Finset Party) (pk : PK) : Adaptive.Control.Player F T N (Forgery types) := lifted F T N do
    let _ ← requested F T N pk t I msg l.toList; breaker F T N pk msg
  have run (g) (z : Draws T) {l : Finset Party} (sub : l ⊆ t.signers) {P : Prop → Prop}
      (h : ∀ rid view (w : Graupel.Control.Conf (keyed F (prfOf g)) T N), let D := dealtOf F N C d z
        Shape D.table C 768 (Asked T N D.table.pk t rid I msg l) w.log → (∀ j ∈ l, w.log.Released view j (request T N D.table.pk t rid I msg)) →
        Sure (oraOf g) ((Graupel.model _ T N).unreleased 4 (forged T N (oraOf g) D.table.pk msg) w) P) :
      Sure g (verdict C d (fun _ _ _ _ _ => True) (fun _ => Unsigned F T N .opened) (p l) z) P := by
    have same : p l z.1.table.pk = (requested (keyed F (prfOf g)) T N (dealtOf F N C d z).table.pk t I msg l.toList >>=
        fun _ => breaker _ T N (dealtOf F N C d z).table.pk msg).via relay' := by
      simp only [p, via_bind, relay_requested, relay_breaker, lifted]
      rfl
    rw [verdict, same]
    refine sure_bind.2 ((sure_plays few z (plays_opened _ (fun _ => pass ..) few many good any has sub)).mono ?_)
    rintro ⟨_, w⟩ ⟨v, s, rfl, rid, view, sh, did⟩
    exact s.forged s.unsigned (sure_forged unsigned_down (h rid view _ sh did))
  refine ⟨(chance_sure C c d (p := p _) False fun g z _ => run g z Subset.rfl fun rid view w sh did => ?_).trans (if_neg id), fun j m =>
    (chance_sure C c d (p := p _) True fun g z key => run g z (erase_subset ..) fun rid _ w sh _ => ?_).trans (if_pos trivial)⟩
  · refine sure_map.2 (sure_all _ fun _ => iff_false_intro fun u => u.2 view _ .first ⟨request T N _ t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
      fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩)
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    exacts [(nomatch u), e ▸ m]
  refine (sure_wins sh few ⟨_, key.opens⟩ (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_).mono fun _ => (iff_true _).mpr
  rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
  exact ⟨j, m, (good j m).2, fun _ u => u.elim (fun u => by cases u.2) fun u => notMem_erase _ _ u.1⟩
theorem sure_lost {Q shy r} {w : Conf F T N} (some : shy ∨ ∃ a, (r.1 a).isSome) (h : (∃ a, (r.1 a).isSome) → ¬ Q w.log r.2) :
    Sure g ((model F T N).forged 4 Q (output shy r) w) Not := by
  unfold output
  split_ifs with u
  · exact sure_valid (Reuse.void_rejected.mono fun _ v c => v c.1.1)
  · refine sure_valid (sure_all _ fun _ c => h (some.elim (fun s => ?_) id) c.2)
    simpa [s, Option.isSome_iff_ne_none] using u
theorem releases : Releases := fun E F T N C t I msg few many good any has pass x y fixed v' S c d => by
  intro A
  let p (shy : Prop) (pk : PK) : Adaptive.Control.Player F T N (Forgery types) := lifted F T N do
    let p ← stopped F T N (fun _ => v') pk t I msg t.signers; let f ← breaker F T N pk msg
    pure (if shy ∧ ∀ a, p a = none then { f with sig := Reuse.void } else f)
  have e (g shy test new z) : verdict C d test new (p shy) z = ((both (keyed F (prfOf g)) T N v' t I msg (dealtOf F N C d z).table.pk).via
      relay').serve (reading (model F T N) (entries F T N test) (keysOf d z)) (stateOf F N C d z, []) >>= fun u =>
        (model F T N).forged 4 (new u.2.2) (output shy u.1) u.2.1 := by
    rw [verdict, show p shy _ = _ from relay_both F T N v' t I msg (prfOf g) shy _, via_map, map_eq_pure_bind, serve_then,
      LawfulMonad.bind_assoc]
    rfl
  have late (g z shy) (u : shy ∨ ∀ x, GoodChallenge (sampleInBall (oraOf g (.H x)))) :
      Sure g (verdict C d (fun _ _ _ _ _ => True) (fun _ => Unsigned F T N .answered) (p shy) z) Not := by
    have a := plays_late (F := keyed F (prfOf g)) (v' := v') (msg := msg) (g := oraOf g) (dealtOf F N C d z) (fun _ => pass ..) few many good any has
    rw [e g]
    rcases u with u | u
    · exact sure_bind.2 ((sure_plays few z a).mono fun r ⟨v, s, h⟩ => sure_lost (.inl u) fun k n => h k (unsigned_down.2 (s.unsigned.2 n)))
    · exact sure_bind.2 ((sure_plays few z (a.and (picks_both _ (fun _ => pass ..) few many good any has u))).mono fun r ⟨v, s, h, k⟩ =>
        sure_lost (.inr k) fun k n => h k (unsigned_down.2 (s.unsigned.2 n)))
  refine ⟨(chance_sure C c d (p := p True) False fun g z _ => (late g z _ (.inl trivial)).mono fun _ => (iff_false _).mpr).trans (if_neg id),
    fun some => chance_lt C c d (p := p False) some fun g z u => late g z _ (.inr u), ?_⟩
  split_ifs with opens
  · have out (g z shy) (u : shy ∨ ∀ x, GoodChallenge (sampleInBall (oraOf g (.H x)))) :
        Sure g (verdict C d Tamper.Release.Opens Unreleased (p shy) z) Not := by
      have a := noted_both (F := keyed F (prfOf g)) (msg := msg) (g := oraOf g) (dealtOf F N C d z) (fun _ => pass ..) few many good any has
        fixed opens
      rw [e g]
      rcases u with u | u
      · exact sure_bind.2 ((sure_recorded few z fixed a).mono fun r ⟨v, s, h⟩ =>
          sure_lost (.inl u) fun k n => h k (unreleased_down.2 (s.unreleased.2 n)))
      · exact sure_bind.2 ((sure_recorded few z fixed (a.and ((picks_both _ (fun _ => pass ..) few many good any has u).lift .start))).mono
          fun r ⟨v, s, h, k, _⟩ => sure_lost (.inr k) fun k n => h k (unreleased_down.2 (s.unreleased.2 n)))
    exact ⟨(chance_sure C c d (p := p True) False fun g z _ => (out g z _ (.inl trivial)).mono fun _ => (iff_false _).mpr).trans (if_neg id),
      fun some => chance_lt C c d (p := p False) some fun g z u => out g z _ (.inr u)⟩
  refine (chance_sure C c d (p := p False) (new := Unreleased) True fun g z key => ?_).trans (if_pos trivial)
  have a := wins_after (F := keyed F (prfOf g)) (msg := msg) (g := oraOf g) (K := fun _ => False) (dealtOf F N C d z) (fun _ => pass ..)
    few many good any has ⟨_, key.opens⟩ (fun w _ _ u kept e m => ?_) (valued_stopped v' _) fun _ all => ?_
  · have same : p False z.1.table.pk = (stopped (keyed F (prfOf g)) T N (fun _ => v') (dealtOf F N C d z).table.pk t I msg t.signers >>=
        fun _ => breaker _ T N (dealtOf F N C d z).table.pk msg).via relay' := by
      simp only [p, false_and, if_false, via_bind, relay_stopped, relay_breaker, lifted]
      rfl
    rw [verdict, same]
    exact sure_bind.2 ((sure_recorded few z fixed a).mono fun r ⟨v, s, h⟩ =>
      (s.forged s.unreleased (sure_forged unreleased_down h)).mono fun _ => (iff_true _).mpr)
  · obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, -⟩ := mem_entries m
    obtain rfl := u Output.refused [] a v value
    have := (kept i).run run
    rw [told] at this
    exact opens ((opens_constant fixed kept.ids (card_pos.1 (lt_of_lt_of_le (show 0 < T by omega) this.1)) ..).1 o)
  · obtain ⟨j, m⟩ := card_pos.1 (show 0 < #t.signers by omega)
    exact (all j m).elim fun _ => id
end Graupel.Adaptive.After.Control
