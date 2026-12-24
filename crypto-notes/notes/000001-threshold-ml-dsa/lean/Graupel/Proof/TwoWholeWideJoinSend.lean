import Graupel.Proof.TwoWholeWideJoinCommit
import Graupel.Proof.UpJoinSend
open Common Common.Hop Graupel.Proof.Commit
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Draws Moment Pads Ready Stem avg_shift cells halves position seals total val_moment val_yields yields_side)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields raised)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters)
open scoped ENNReal
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {w : World C S} {st : Stem} {c : Dig}
  {h : Handle (seals C E)} {δ β : Type} {a : At S} {x : Input S}

def World.send (w : World C S) (x : Input S) (a : At S) (u v : Pads) : World C S :=
  { w with sent := (w.note x a u).sent, asked := x :: w.asked
           memo := update w.memo x (update (w.memo x) a.party (some (u - v))) }
def World.Due (w : World C S) (R : Rosters S) (x : Input S) (j : Graupel.Party) : Prop :=
  j ∈ x.hon R ∧ w.memo x j = none ∧ ∀ k, (w.memo x k).isSome ↔ (w.sent x k).isSome
def World.last (w : World C S) (R : Rosters S) (x : Input S) (j : Graupel.Party) (v : Pads) : Pads :=
  v + -∑ k ∈ (x.hon R).erase j, (w.memo x k).getD 0
namespace Ground
theorem val_padded (d : w.Due G.R x a.party) (v : Pads) (F) : Hop.val G.PL F (a.padded G.N Middle.pad x v) (w.asked, w.memo) =
    avg (if w.Last G.R x a.party then .pure (w.last G.R x a.party v) else unif Pads) fun u =>
      F (u + a.toward (x.name G.N)) ((w.send x a u v).asked, (w.send x a u v).memo) := by
  rw [At.padded, val_map, val_pad _ _ _ d.1, Up.Pad.next, d.2.1]
  simp only [Option.elim, d.2.2]
  unfold Late.Last; split_ifs
  · simp only [avg_pure, World.send, World.last]; congr 5; abel
  · refine (avg_shift (-v) _).trans ?_
    refine congrArg _ (funext fun u => ?_)
    simp only [World.send]; congr 5 <;> abel
theorem yields_draw (c : Draws) (F : δ → _ → ℝ≥0∞) (s) : Yields (Hop.val G.PL F · s) (Middle.draw c) (G.draws c) := yields_side G.g _ _ F s
theorem yields_noise (k : SmudgeStep) {n} (v : Graupel.Party → Fin n → ZQ) (F : δ → _ → ℝ≥0∞) (s) :
    Yields (Hop.val G.PL F · s) (a.noise Middle.draw k v) (G.noise a k v) := (yields_draw _ F s).map _
theorem val_noise (k : SmudgeStep) {n} (v : Graupel.Party → Fin n → ZQ) (F s) :
    Hop.val G.PL F (a.noise Middle.draw k v) s = F (G.noise a k v) s := val_yields (yields_noise k v F s)
theorem val_dither (sh U F s) : Hop.val G.PL F (a.dither sh Middle.draw U) s = F (G.y a U.set (sh U a.party)) s :=
  (val_map ..).trans (val_noise ..)
theorem val_each {n : ℕ} {f : Fin n → Boxing S β} {v : Fin n → β} {c : Fin n → Draws}
    (h : ∀ b F l, Hop.val G.PH F (f b) l = F (v b) (c b :: l)) (F l) :
    Hop.val G.PH F (each n f) l = F v ((List.ofFn c).reverse ++ l) := by
  induction n generalizing l with
  | zero => exact (val_pure ..).trans (congrArg (F · l) (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each, val_bind, h, val_bind, ih fun b => h b.succ, val_pure, List.ofFn_succ, List.reverse_cons, List.append_assoc]
    exact congrArg (F · _) (Fin.cons_self_tail v)
def summed (G : Ground C S) (r : ℕ) (x : Moment) (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) : Fin n → ℤ :=
  ∑ b, S.noisy k (v ((G.R.at r).hon x.set b)) (G.draws (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n))
theorem val_total (r : ℕ) (x : Moment) (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) (F l) :
    Hop.val G.PH F (total (G.R.at r) pull x k v) l = F (G.summed r x k v) (cells (G.R.at r) x (.noise k n) ++ l) :=
  (val_map ..).trans (val_each (c := fun b => (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n))
    (v := fun b => G.draws (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n))
    (fun b F l => G.val_draw_PH (x.who ((G.R.at r).hon x.set b), x.τ.2, .noise k n) F l) ..)

def moment (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (m : Bytes) (body : Rounded) : Moment :=
  let x := Input.w W.toFixed a.i; let P := W.task.set
  ⟨(W.rid G.N, a.i), w.base W.task W.seals + a.i / 7, position a.i, P,
    fun k => if k = a.party then a.run else ((w.sent x k).getD 0).1,
    if ∀ k ∈ (x.hon G.R).erase a.party, w.content W.toFixed a.i k = some W then some m else none,
    (w.rest G.R x a.party + a.toward (x.name G.N)).1,
    (W.reply a.i).1 - ∑ k ∈ P.erase a.party, (if k ∈ P.erase a.party then
      G.look w.lots (.w (W.rid G.N) a.i k) (((W.reply a.i).2 k).getD 0) else 0).2 - body⟩
def shown (G : Ground C S) (r : ℕ) (f : Graupel.Party → S.Share) (x : Moment) (α : Streams) : Vec 6 Fq × Value S :=
  let y := halves (G.summed r x .nonce (S.ofX x.set f (S.eval G.T α) x.k)); (Common.image G.T.A y, modq y.1, r, f)
def written (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (h : Handle (seals C E)) (u : Pads) : Dig × Rounded :=
  w.body h - (0, roundTo 14 (u + a.toward ((Input.w W.toFixed a.i).name G.N)).1)
def opened (G : Ground C S) (w : World C S) (a : At S) (W : Content S) (h : Handle (seals C E)) (st : Stem) (c : Dig) (u : Pads) (n : Seed)
    (t : Up.Tries (Value S)) (l : List Draws) : World C S :=
  { w.send (.w W.toFixed a.i) a u (G.onW a W.task.set (w.share W.task a.party)) with
    lots := w.lots.openAt h st (c, G.written w a W h u) n, t := t, read := l
    content := update w.content W.toFixed (update (w.content W.toFixed) a.i (update (w.content W.toFixed a.i) a.party (some W))) }
variable {W : Content S} {m : Bytes} (u : a.handle = some h) (k : w.kept h = some (a, W.toFixed, w.body h))
  (e : w.lots.stage h = .sealed st c) (d : w.Due G.R (.w W.toFixed a.i) a.party)
include u k e d
theorem left_opens (F) : Hop.val G.HL F (op (.opens a W m)) (G.left w) =
    avg (if w.Last G.R (.w W.toFixed a.i) a.party then
      .pure (w.last G.R (.w W.toFixed a.i) a.party (G.onW a W.task.set (w.share W.task a.party)))
      else unif Pads) fun y => avg (unif Seed) fun n => F (some n) (G.left (G.opened w a W h st c y n w.t w.read)) := by
  rw [left_op, waiting, u]
  simp only [Option.elim, k, At.digits, val_bind, val_dither, val_pure, opens_sealed e, val_map, val_sample]
  exact val_padded d ..
theorem lost_opens (n : ¬ Up.Pad.Clear (pads G.R G.N) (.w W.toFixed a.i :: w.asked)) : G.Sim w (op (.opens a W m)) fun _ _ => False :=
  fun F F' _ z => by
    rw [left_opens u k e d, show (fun y => avg (unif Seed) fun n => F _ _) = fun _ => 0 from funext fun y =>
      (congrArg _ (funext fun _ => z _ _ (.inr n))).trans (avg_const ..), avg_const]
    exact zero_le
theorem sim_opens (α : Streams) (last : w.Last G.R (.w W.toFixed a.i) a.party → let M := G.moment w a W m (w.body h).2
      Ready C (G.R.at W.task.target) G.T M w.t α ∧ (∀ j ∈ W.hon G.R, ∃ z, w.Has W.task j z) ∧
      ((G.shown W.task.target (w.share W.task) M α).1, 0) + w.rest G.R (.w W.toFixed a.i) a.party =
        w.last G.R (.w W.toFixed a.i) a.party (G.onW a W.task.set (w.share W.task a.party))) :
    G.Sim w (op (.opens a W m)) fun y w' => ∃ v n, y = some n ∧
      let M := G.moment w a W m (w.body h).2; let y := G.shown W.task.target (w.share W.task) M α
      if w.Last G.R (.w W.toFixed a.i) a.party then v = (y.1, 0) + w.rest G.R (.w W.toFixed a.i) a.party ∧
        w' = G.opened w a W h st c v n (w.t.after G.top G.T M α y)
          (cells (G.R.at W.task.target) M (.noise .nonce (5 * 256 + 6 * 256)) ++ w.read)
      else w' = G.opened w a W h st c v n w.t w.read := fun F F' le _ => by
  rw [left_opens u k e d, right_op, imitating, u]
  simp only [Option.elim, val_bind, Late.moment]
  by_cases l : w.Last G.R (.w W.toFixed a.i) a.party <;> simp only [l, if_true, if_false] at le ⊢
  · refine le_of_le_of_eq ?_ (yields_looks _ _ _ _ _ _).symm
    simp only [val_bind, val_pure]
    refine le_of_le_of_eq ?_ ((G.sum_op (.moment _) (by rintro _ ⟨⟩; exact (last l).2.1) ..).trans ((val_moment
      (c := G.code w W.task) G.reads_PH _ (last l).1 _).trans ((val_map ..).trans ((val_map ..).trans (val_total ..))))).symm
    rw [avg_pure, ← (last l).2.2]
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (opens_sealed e _)).trans ((val_map ..).trans (val_sample ..)))).symm
    exact avg_le_avg fun n _ => le _ _ ⟨_, n, rfl, rfl, rfl⟩
  · rw [val_sample]
    refine avg_le_avg fun y _ => ?_
    refine le_of_le_of_eq ?_ ((val_map ..).trans ((congrArg (Hop.val _ _ · _) (opens_sealed e _)).trans ((val_map ..).trans (val_sample ..)))).symm
    exact avg_le_avg fun n _ => le _ _ ⟨y, n, rfl, rfl⟩
end Ground
end Graupel.Proof.Two.Whole.Wide
