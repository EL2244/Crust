import Glaze.Game.Quantum.Witness.Tosses
import Common.Hops.Main
import Common.Hops.Proof.SolverBase
/-! # The ideal host gives a fresh value and extracts by fingerprints, the plain term for secrets is needed, and a quantum caller meets the premises -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.Tossed
open Common Common.Hop Classical Function Finset Tossing _root_.Quantum
open MoulinUnaided.EngineWire
open MoulinUnaided.EngineWire.Tosses (Plan Call Call.Ans Hash State)
open Common.Hop.Moment (rest chance_box rest_ask)
variable {P : Plan}
/-- The honest run, won if the value that the reader gets passes the test `E`. -/
def testRun (s : P.S) (j : P.Id) (view : P.Fp × P.W → P.κ) (E : P.V → Bool) : Caller (Call.Ans P) := fun _ =>
  .ask (.commit s j) fun c => .ask (.reveal s j (view c)) fun r => .ask (.read s (view c) fun _ => r) fun o => .ret (o.elim false fun y => E y.1)
/-- A cheater `i` commits to `x` by its own call of `G`, and the late holder `j` commits and opens. The caller wins if a reader gets the value of `G` at the true total. -/
def cheat (s : P.S) (i j : P.Id) (x : P.M) (view : P.Fp × P.W → P.Fp × P.W → P.κ) : Caller (Call.Ans P) := fun _ =>
  .ask (.G (.commit s i default)) fun y => .ask (.commit s j) fun c => let k := view (y.1, y.2 + P.enc x) c
  .ask (.reveal s j k) fun r => .ask (.G (.commit s j r)) fun y' => .ask (.G (.toss s (x + P.enc.symm (c.2 - y'.2)))) fun v =>
  .ask (.read s k fun a => if a = j then r else default) fun o => .ret (decide (o = some (v, default)))
/-- One step with one holder, one secret and strings of ten bits. -/
@[reducible] def tiny : Plan where
  S := Unit
  Id := Unit
  κ := Unit
  M := ZMod 1024
  W := ZMod 1024
  Rnd := Unit
  Fp := ZMod 1024
  V := Unit
  U := Unit
  enc := Equiv.refl _
  μ := .pure ()
  ν := .pure ()
  who _ := {()}
  late _ := {()}
  seeded _ := False
  list _ _ _ := (0, 0)
  N := 1
  few _ := by simp
  among _ := subset_rfl
/-- One slot over two inputs, with answers in the group of pads. -/
abbrev slot (P : Plan) : Regs := { X := Fin 2, V := P.W, W := Unit, K := 1 }
/-- One step, then one query of `G` at two secrets in equal superposition. -/
def querying (s : P.S) (j : P.Id) (r : Fin 2 → P.Rnd) : Attacker Unit (Call P) (Call.Ans P) Bool :=
  ⟨slot P, fun z => if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0, fun _ => .ask (.commit s j) fun _ =>
    .layer {0} (fun b => .ask (.G (.commit s j (r b))) fun y => .ret y.2) (.ret true)⟩
/-- With one holder, who is late, the value that the reader gets in the ideal game has the distribution of a toss. -/
def Completes : Prop := ∀ (P : Plan) s j (view : P.Fp × P.W → P.κ) (E : P.V → Bool), P.who s = {j} → P.late s = {j} → (∀ c, P.list s (view c) j = c) →
  (idealGame P).chance (testRun s j view E) = ((P.μ.map E) true).toReal
/-- The extraction by fingerprints finds the piece of a cheater: `G` confirms the settled value at the true total for certain. -/
def Extracts : Prop := ∀ (P : Plan) (s : P.S) (i j : P.Id) (x : P.M) (view : P.Fp × P.W → P.Fp × P.W → P.κ), i ≠ j → (P.who s).sort (· ≤ ·) = [i, j] → P.late s = {j} →
  ¬ P.seeded s → (∀ a c, P.list s (view a c) i = a) → (∀ a c, P.list s (view a c) j = c) → (idealGame P).chance (cheat s i j x view) = 1
/-- A control. `Nearby` fails without its plain term for secrets. It shows nothing on the other terms. -/
def Needed : Prop := ¬ ∀ (P : Plan) [Countable P.V] [Countable P.U] (B : Caller (Call.Ans P)) (v : Gains) (n : ℕ), Signed v → v.Bounds Tossing.isG B → Sends Tossing.isG B n →
  Near ((realGame P).chance B) ((idealGame P).chance B) (tossRoot v P.N n (Fintype.card P.Rnd) (Fintype.card P.M))
    (tossPlain v P.N n (Fintype.card P.Rnd) (Fintype.card P.Fp) (Fintype.card P.M) - v.hideE 1 (2 * (P.N + 1) * (n + 2)) (1 / (Fintype.card P.Rnd : ℝ)))
/-- A caller with one step and one query meets the premises of `ForQuantum`. -/
def QueryMet : Prop := ∀ (P : Plan) (s : P.S) (j : P.Id) (r : Fin 2 → P.Rnd), (querying s j r).Caps Tossing.isG 1 1 1 0 ∧ Sends Tossing.isG (querying s j r).shadow 1

theorem fixed_sure {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {β : Type} (p : PMF β) (k : β → Prog Z V Bool) (h : ∀ b, fixed g (k b) = .pure true) :
    fixed g (.draw p k) = .pure true := by simp only [fixed, h]; simp
theorem completes : Completes := by
  intro P s j view E w l e
  have late : j ∈ P.late s := l ▸ mem_singleton_self j
  rw [idealGame, chance_box, testRun, rest_ask, late_commit late]
  refine congrArg ENNReal.toReal (congrArg (fun p : PMF Bool => p true) ?_)
  change (Common.unif _).bind _ = _
  refine Eq.trans (congrArg _ (funext fun c => ?_)) (PMF.bind_const _ _)
  dsimp only [Prog.bind]
  rw [rest_ask, open_late (update_self ..)]
  change P.μ.bind _ = P.μ.bind _
  refine congrArg _ (funext fun v => ?_)
  change P.ν.bind _ = _
  refine Eq.trans (congrArg _ (funext fun u => ?_)) (PMF.bind_const _ _)
  change (Common.unif _).bind _ = _
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const _ _)
  change (Common.unif _).bind _ = _
  refine Eq.trans (congrArg _ (funext fun pad => ?_)) (PMF.bind_const _ _)
  change lazy _ ((if _ then _ else _) >>= _) _ = _
  rw [if_pos (by simp [Settles, Tossing.shown, l, e])]
  simp only [w, sort_singleton, pieces, piece, Tossing.shown, update_self, Option.bind_some, Option.elim_some, map_pure, pure_bind, rest_ask, host, Tossing.total, answer, e,
    if_true, rest_ret]
  rfl
theorem extracts : Extracts := by
  intro P s i j x view ne w l u e₁ e₂
  have late : j ∈ P.late s := l ▸ mem_singleton_self j
  rw [idealGame, chance_box]
  refine (congrArg ENNReal.toReal ((lazy_of_fixed tables _ (p' := .ret true) fun g => ?_).trans (PMF.pure_apply_self _))).trans ENNReal.toReal_one
  have n1 : (s, i) ≠ (s, j) := by simpa using ne
  have n2 (r r' : P.Rnd) : (s, i, r) ≠ (s, j, r') := by simp [ne]
  have e₃ (a c) : @Eq P.W (g (Point.pad (s, i) (P.list s (view a c) i).1)) (g (Point.pad (s, i) a.1)) := by rw [e₁]
  rw [cheat, rest_ask]
  change fixed g (rest (host (points P) false) (fun _ => True) (Prog.ask (R := Call.Ans P) (Call.commit s j) _) (State.init P)) = .pure true
  rw [rest_ask, late_commit late]
  refine fixed_sure g _ _ fun c => ?_
  dsimp only [Prog.bind]
  rw [rest_ask, open_late (update_self ..)]
  refine fixed_sure g _ _ fun v => fixed_sure g _ _ fun u' => fixed_sure g _ _ fun r => fixed_sure g _ _ fun pad => ?_
  change fixed g ((if _ then _ else _) >>= _) = _
  rw [if_pos (by simp [Settles, Tossing.shown, l, e₂])]
  simp [w, pieces, piece, Tossing.shown, update_of_ne n1, update_of_ne (n2 _ _), State.init, e₁, e₂, points, call, fixed, Bind.bind, Prog.bind, Functor.map, Pure.pure,
    Function.comp, rest, Prog.serve, host, answer, Tossing.total, Option.elim, ne, u]
  rw [e₃]
  simp [update_of_ne n1, update_of_ne (n2 _ _), fixed, Prog.bind, Function.comp, ne]
  rw [if_neg ne]
  simp [fixed, Prog.bind, Function.comp]
theorem needed : Needed := fun H => by
  obtain ⟨c, s, r, i⟩ := guessed tiny () () (mem_singleton_self _)
  have sg : Signed (Gains.counted 1) := by
    intro k n m μ hμ
    have : (0 : ℝ) ≤ ((k : ℝ) * (1 : ℕ) + n) * ((k : ℝ) * (1 : ℕ) + n - 1) := by
      have e : ((k : ℝ) * (1 : ℕ) + n) = ((k + n : ℕ) : ℝ) := by push_cast; ring
      rw [e]; rcases k + n with _ | a
      · simp
      · push_cast; have : (0 : ℝ) ≤ a := by positivity
        nlinarith
    simp only [Gains.counted]
    refine ⟨le_rfl, by positivity, by positivity, by positivity, le_rfl, by positivity, by positivity⟩
  have := H tiny _ (Gains.counted 1) 1 sg ((meets _ _ _ _ _).1 _ 1 fun _ => c) s
  rw [r, i] at this
  have cz : ∀ i : Fintype (ZMod 1024), @Fintype.card _ i = 1024 := fun i => by
    rw [show i = ZMod.fintype _ from Subsingleton.elim _ _, ZMod.card]
  have cu : ∀ i : Fintype Unit, @Fintype.card _ i = 1 := fun i => @Fintype.card_unique _ _ i
  simp only [Near, tossRoot, tossPlain, Gains.counted, cz, cu] at this
  norm_num at this
  rw [one_le_div (by positivity), Real.sqrt_le_sqrt_iff (by positivity)] at this
  norm_num at this
theorem queryMet : QueryMet := by
  intro P s j r
  refine ⟨⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩, fun _ => ⟨le_rfl, fun _ => ?_⟩⟩
  · show ∑ z : (slot P).Basis, ‖if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1
    have (x : Fin 1 → Fin 2) : ∑ y : (Fin 1 → P.W) × Unit, ‖if (x, y).2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
      rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
  · have all (m : ℕ) (e : Fin m → Fin 2) {β : Type} (k : (Fin m → P.W) → β) : Law.Calls (!Tossing.isG ·)
        (each m (fun i => (.ask (.G (.commit s j (r (e i)))) fun y => .ret y.2 : Prog (Call P) (Call.Ans P) P.W)) >>= fun v => pure (k v)) 0 := by
      induction m with
      | zero => trivial
      | succ m ih =>
        simp only [each, LawfulMonad.bind_assoc, pure_bind]
        exact ⟨le_rfl, fun _ => ih _ _⟩
    change Law.Calls _ (_root_.Quantum.every (S := slot P) _ >>= fun _ => pure true) 0
    simp only [_root_.Quantum.every, bind_map_left]
    exact all _ _ fun _ => true
end Glaze.Game.Quantum.Witness.Tossed
