import Graupel.Proof.Top.MirBelow
open Common
/-! # Graupel: the calls of the layer, at fixed tables -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Common (Nothing)
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof Graupel.Proof.Two.Up Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Draws Listed Pads Stem Seeds Pick Keys Table seals val_yields handle position halves joined spread fine tauOf streamsOf hashOf steerOf multOf maskOf yields_hash yields_mask yields_mult yields_streams yields_steer)
open Graupel.Proof.Whole (setAt setAt_ne)
open Graupel.Proof.Sign (Top Yields Caps raised)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {C : Caps} {G : Low C S} {w : Floor C S} {r : ℕ} {i : Fin 56} {j : Party} {U : Wide.Task}
  {B : Wide.Fixed S} {c : Wide.Content S} {a : Wide.At S} {h : Commit.Handle (seals C E)}

def Floor.running (w : Floor C S) (r : ℕ) (x : Wide.Run S) : Floor C S :=
  { w with mem := { w.mem with run := update w.mem.run r x } }
/-- The state after W1 on the content c and the message m. -/
def Floor.marked (w : Floor C S) (r : ℕ) (j : Party) (c : Wide.Content S) (m : Bytes) : Floor C S :=
  { w with mem := { w.mem with
      log := (j, c) :: w.mem.log, tries := update w.mem.tries r fun i => match w.mem.tries r i with
        | .fixed a y => if i ∈ c.tries then .marked a c m else .fixed a y
        | y => y } }
namespace Low
theorem table_eq (he : w.mem.e = some G.store.1.e) : added G.keys.table (w.mem.e.getD 0) = G.T := by rw [he]; rfl
theorem val_b1 {t} (he : w.mem.e = some G.store.1.e) (ok : j ∈ U.hon G.R ∧ (G.R.at U.target).Takes U.set ∧
    w.mem.next + U.nb < C.blocks ∧ ∀ r, ∀ U' ∈ (w.mem.run r).task, G.N.hash (.task U') = G.N.hash (.task U) → U' = U)
    (disk : (G.store.2.disk U.target U.name j).isSome) (hh : handle none w.mem.next = some h) (new : w.lots h = .new) (F) :
    G.ask (.b1 j U t) F w = avg (unif Seed) fun seed =>
      let y := (G.lot (.coin (G.N.hash (.task U)) j) seed).1
      F (some (w.mem.next, y)) (G.up { w with
        mem := { w.mem with
          next := w.mem.next + U.nb + 1, run := update w.mem.run w.mem.next (.sealed j U y)
          toward := update w.mem.toward w.mem.next t }
        lots := setAt w.lots h (.sealed seed) }) := by
  rw [val_request, Wide.answer, if_pos ⟨by simp [he], ok⟩, val_map, val_op]
  simp only [Wide.sending, hh, Option.filter, disk, if_true, Option.elim, val_map]
  exact val_lot new (by unfold handle at hh; split_ifs at hh; cases hh; rfl) _ _
theorem val_b2 {y L seed} (run : w.mem.run r = .sealed j U y) (own : L j = some y) (hh : handle none r = some h)
    (lot : w.lots h = .sealed seed) (F) : G.ask (.b2 r L) F w =
      F (some seed) (G.up { w.running r (.listed j U L) with lots := setAt w.lots h .opened }) := by
  rw [val_request, Wide.answer, run]
  simp only [if_pos own, val_map]
  refine (val_op (.reveal r j U L) _).trans ?_
  simp only [Wide.sending, hh, Option.elim, val_map]
  exact val_opens lot _
/-- The coin from the streams of its pieces, and the blocks that it names. -/
def tau (G : Low C S) (d : Dig) (P : Finset Party) (L : Listed Dig) (y : Party → Dig × Rounded) : Dig :=
  tauOf G.top (G.N.head d L ++ joined P.sort fun k => (y k).1)
def blocks (G : Low C S) (tau : Dig) (nb : Fin 8) (k : Fin 8) : Option S.Block :=
  if h : k.val < nb + 1 then some (S.eval G.T (streamsOf G.top tau nb ⟨k, h⟩)) else none
theorem val_b3 {L} (x) (he : w.mem.e = some G.store.1.e) (run : w.mem.run r = .listed j U L) (F) :
    G.ask (.b3 r x) F w = (G.opening U.set (.coin (G.N.hash (.task U))) L x).elim (F none (G.up w)) fun y =>
        let t := G.tau (G.N.hash (.task U)) U.set L y
        F (some t) (G.up (if ∀ k, S.passes (S.eval G.T (streamsOf G.top t U.nb k)) then
          w.running r (.held j U L t (G.blocks t U.nb)) else w)) := by
  rw [val_request, table_eq he, Wide.answer, run]
  refine (gives_tested _ _ _ _ _ _ _).trans ?_
  show Hop.val _ _ (match G.opening U.set (.coin (G.N.hash (.task U))) L x with | none => _ | some y => _) _ = _
  cases G.opening U.set (.coin (G.N.hash (.task U))) L x
  · exact val_pure ..
  refine (gives_asking _ _ _ _).trans ((yields_streams (gives_asking · _ _) _ _ _).trans ((val_pure ..).trans ?_))
  simp only [Option.elim]
  split_ifs with p p' p' <;> first | rfl | exact (p' p).elim | exact (p p').elim
/-- The batch that the binding with the number k and the attempts I fixes on the blocks y. -/
def bound (G : Low C S) (U : Wide.Task) (L : Listed Dig) (tau : Dig) (y : Fin 8 → Option S.Block) (k : Fin 256)
    (I : Finset (Fin 56)) : Wide.Fixed S :=
  ⟨U, L, tau, fun n => (y n).map G.N.part, k, I, fun n => if ∃ i ∈ I, i.val / 7 = n then y n else none⟩
theorem val_binding {L t y k} {I : Finset (Fin 56)} (run : w.mem.run r = .held j U L t y)
    (ok : I.Nonempty ∧ ∀ i ∈ I, i.val < 7 * (U.nb + 1)) (F) :
    G.ask (.bind r k I) F w = F true (G.up (w.running r (.fixed j (G.bound U L t y k I)))) := by
  rw [val_request, Wide.answer, run]
  dsimp only
  rw [if_pos ok]
  exact val_pure ..
/-- The noisy share of the nonce, from the draw d. -/
def dither (G : Low C S) (a : Wide.At S) (U : Wide.Task) (d : Fin (5 * 256 + 6 * 256) → ℤ) : Pair :=
  halves (S.noisy .nonce (S.ofX U.set (G.store.share U) a.b (position a.i) a.party) d)
theorem val_b4 {b} (run : w.mem.run r = .fixed j B) (new : w.mem.tries r i = .new)
    (asked : i ∈ B.asked) (block : B.blocks (.ofNat 8 (i / 7)) = some b) (ha : a = ⟨r, j, i, b, w.mem.toward r⟩) (hh : a.handle = some h)
    (lot : w.lots h = .new) (free : w.drawn (r, i, .noise .nonce (5 * 256 + 6 * 256)) = none) (F) :
    G.ask (.b4 r i) F w =
      avg (Draws.dist (r, i, .noise .nonce (5 * 256 + 6 * 256))) fun d => avg (unif Seed) fun seed =>
        let x := Wide.Input.w B i; let y := G.lot (.w (B.rid G.N) i j) seed
        F (some (y.1, y.2.2 + roundTo 14 (Common.image G.T.A (G.dither a B.task d) + (G.among x j).1 + (a.toward (x.name G.N)).1)))
          (G.up { w with
            mem := w.mem.put r i (.fixed a y.1), inputs := x :: w.inputs, lots := setAt w.lots h (.sealed seed)
            drawn := setAt w.drawn (r, i, .noise .nonce (5 * 256 + 6 * 256)) (some d) }) := by
  subst ha
  rw [val_request, Wide.answer, run, new]
  simp only [if_pos asked, block, val_map]
  refine (val_op (.fix _ B) _).trans ?_
  simp only [Wide.sending, hh, Option.elim, Wide.At.digits, Wide.At.dither, Wide.At.noise, Wide.At.padded, val_bind, val_map]
  refine (val_new free _).trans (congrArg _ (funext fun d => ?_))
  refine (val_yields (gives_among _ _ _ _)).trans ((val_pure ..).trans ?_)
  exact val_lot lot (by unfold Wide.At.handle handle at hh; split_ifs at hh; cases hh; rfl) _ _
theorem val_ready {x} (run : w.mem.run r = .fixed j B)
    (ok : ∀ i ∈ B.asked, ∃ a c, w.mem.tries r i = .fixed a c ∧ (x i).2 j = some c) (F) :
    G.ask (.ready r x) F w = F true (G.up (w.running r (.ready j B x))) := by
  rw [val_request, Wide.answer, run]
  dsimp only
  rw [if_pos ok]
  exact val_pure ..
theorem val_w1 {x I} (m) (he : w.mem.e = some G.store.1.e) (run : w.mem.run r = .ready j B x)
    (ok : I.Nonempty ∧ ∀ i ∈ I, ∃ a c, w.mem.tries r i = .fixed a c) (F) :
    G.ask (.w1 r I m) F w = F (some (B.rid G.N)) (G.up (w.marked r j ⟨B, x, I, muOf (hashOf G.top) G.T.pk m⟩ m)) := by
  rw [val_request, table_eq he, Wide.answer, run]
  simp only [if_pos ok, val_map]
  refine (val_yields (Sign.yields_digest (yields_hash (gives_asking · _ _)) _ _)).trans ?_
  rfl
theorem val_open {m seed} (t : w.mem.tries r i = .marked a c m) (hh : a.handle = some h) (lot : w.lots h = .sealed seed) (F) :
    G.ask (.opens r i) F w = F (some seed) (G.up { w with mem := w.mem.put r i (.opened a c), lots := setAt w.lots h .opened }) := by
  rw [val_request, Wide.answer, t]
  simp only [val_map]
  refine (val_op (.opens a c m) _).trans ?_
  simp only [Wide.sending, hh, Option.elim, val_map]
  exact val_opens lot _
/-- The challenge of attempt i on the content c and the openers s. -/
def pick (G : Low C S) (c : Wide.Content S) (s : Seeds) (i : Fin 56) : Option Pick := steerOf G.top G.T.A c.mu
  ((c.reply i).1 - ∑ k ∈ c.task.set, (G.lot (.w (c.rid G.N) i k) ((s i k).getD 0)).2.2)
theorem val_steer (x) (he : w.mem.e = some G.store.1.e) (t : w.mem.tries r i = .opened a c) (F) :
    G.ask (.steer r i x) F w = (G.opening c.task.set (.w (c.rid G.N) i) (c.reply i).2 (x i)).elim (F none (G.up w)) fun _ =>
        F (some (G.pick c x i)) (G.up { w with mem := w.mem.put r i ((G.pick c x i).elim .over (.steered a c x)) }) := by
  rw [val_request, table_eq he, Wide.answer, t]
  refine (gives_tested _ _ _ _ _ _ _).trans ?_
  unfold opening
  split_ifs
  · refine (val_map ..).trans ((val_yields (yields_steer (gives_asking · _ _) _ _ _)).trans ?_)
    simp only [Option.elim, pick, Option.getD]
    rw [sum_congr rfl fun k m => by rw [if_pos m]]
    rfl
  · exact val_pure ..
theorem val_tell {x o} (t : w.mem.tries r i = .steered a c x o) (free : w.drawn (a.run, a.i, .noise .value 1) = none) (F) :
    G.ask (.tell r i) F w = avg (Draws.dist (a.run, a.i, .noise .value 1)) fun d =>
      let y := a.onL G.T c x o
      F (some (S.noisy .value (S.ofL c.task.set (G.store.share c.task) (a.ctL G.T o) a.party) d 0 + (G.among y a.party).2.1 +
          (a.toward (y.name G.N)).2.1)) (G.up { w with
        mem := w.mem.put r i (.told a c x o), inputs := y :: w.inputs, drawn := setAt w.drawn (a.run, a.i, .noise .value 1) (some d) }) := by
  rw [val_request, Wide.answer, t]
  simp only [val_map]
  refine (val_op (.tell a c x o) _).trans ?_
  simp only [Wide.sending, Wide.At.told, Wide.At.noise, Wide.At.padded, val_bind, val_map]
  exact (val_new free _).trans (congrArg _ (funext fun d => val_yields (gives_among _ _ _ _)))
theorem val_close {x o l l' d₀} (t : w.mem.tries r i = .told a c x o) (hl : l i = some l')
    (old : w.drawn (a.run, a.i, .noise .nonce _) = some d₀) (free : ∀ u, (∀ m, u ≠ .noise .nonce m) → (∀ m, u ≠ .noise .value m) →
      w.drawn (a.run, a.i, u) = none) (F) :
    G.ask (.close r i l) F w =
      let P := c.task.set; let sh := G.store.share c.task; let τ : Sign.Name := (c.rid G.N, a.i); let T := G.T
      avg (unif Key) fun sd => avg (Draws.dist (a.run, a.i, .noise .lock (lockPlaces #P))) fun d =>
      avg (Draws.dist (a.run, a.i, .noise .response (5 * 256))) fun d' =>
      let y := a.onLock T c x o l l'; let y' := a.onZ T c x o l
      F (some ((fun π => spread (S.noisy .lock (S.ofLock P sh (multOf G.top τ o.1 l') (a.switched T o l')
            a.party) d ·) π + encodeString P a.party sd π) + (G.among y a.party).2.2.1 +
            (a.toward (y.name G.N)).2.2.1,
          raised (modq (G.dither a c.task d₀).1) + fine (S.noisy .response (S.ofZ P sh (S.ctZ T o.2) a.party) d') + maskOf G.top τ a.party sd +
            (G.among y' a.party).2.2.2 + (a.toward (y'.name G.N)).2.2.2))
        (G.up { w with
          mem := w.mem.put r i .over, inputs := y :: y' :: w.inputs
          drawn := setAt (setAt (setAt w.drawn (a.run, a.i, .sd) (some sd)) (a.run, a.i, .noise .lock _) (some d))
            (a.run, a.i, .noise .response _) (some d') }) := by
  rw [val_request, Wide.answer, t, hl]
  simp only [val_map]
  refine (val_op (.close a c x o l l') _).trans ?_
  simp only [Wide.sending, Wide.At.closed, Wide.At.noise, Wide.At.dither, Wide.At.padded, val_map]
  refine (yields_mult (gives_top · _ _) _ _ _ _).trans ((val_bind ..).trans ((val_new (free .sd nofun nofun) _).trans
    (congrArg _ (funext fun sd => ?_))))
  refine (val_bind ..).trans ((val_map ..).trans ((val_new ((setAt_ne _ (by simp) _).trans (free (.noise .lock _) nofun nofun)) _).trans
    (congrArg _ (funext fun d => ?_))))
  refine (((gives_old ((setAt_ne _ (by simp) _).trans ((setAt_ne _ (by simp) _).trans old)) _ _).map _).map _ _).trans ((val_bind ..).trans ((val_map ..).trans
    ((val_new ((setAt_ne _ (by simp) _).trans ((setAt_ne _ (by simp) _).trans (free (.noise .response _) nofun nofun))) _).trans
      (congrArg _ (funext fun d' => ?_)))))
  refine (yields_mask (gives_top · _ _) _ _ _ _).trans (((gives_among _ _ _ _).map _ _).trans (((gives_among _ _ _ _).map _ _).trans ?_))
  refine (val_pure ..).trans ?_
  simp only [Prod.fst_add, Prod.snd_add, dither, up, mid]
end Low
end Graupel.Mirror
