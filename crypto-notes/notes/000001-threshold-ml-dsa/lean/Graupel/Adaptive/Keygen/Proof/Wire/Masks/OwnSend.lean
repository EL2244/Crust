import Graupel.Adaptive.Keygen.Proof.Wire.Masks.OwnTail
import Graupel.Adaptive.Keygen.Proof.Plays.Store
/-! # The layer hides the secrets of h: h has passed its tests and sends -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View Draw Reply follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Whole.Mirror (bind_same)
open Graupel.Keygen.Links (Tools Seat Order Part Peer Message)
open Graupel.Keygen.Links.Deal (through_node through_congr)
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}
  {P : Stand} {k : Desk Λ} {z : Solo} {g g' : Config (scheme F T N)} {l l' : List Entry} {t : Answers × Notes Λ}
  {x y y₁ : Party → Point} {L : Party → Option Point} {m : Bool} {K : Party × Party → Key} {w : Vault Λ} {o : Order Λ} {b : Seat Λ}
  {f : Draw} {u v : Point} {early : Option (Option Keygen.Whole.Message)} {b₁ : Lone T N F}

variable (T N h) in
/-- The message and the state of h in the game with one party. -/
def sends (C : Finset Party) (z : Solo) (o : Order Λ) (ι : ℕ) (v : View) (y : Party → Point) (κ : Party → Moulin.F) :
    Keygen.Whole.Message × Solo := (z.note T N h C (told N y κ o)).send T N h C (ι + 1) (valuedAt ι κ v)
variable (T N h P k z x o t) in
/-- The state b of h before its message, with the store w, and u and v for the points in the layer. -/
structure Poised (b : Seat Λ) (w : Vault Λ) (u v : Point) : Prop where
  range : 22 ≤ (k.seats h).round ∧ (k.seats h).round ≤ 30
  takes : Takes (part t.1) (k.seats h).view (k.seats h).round (told N 0 0 o) b.view
  passes : z.Passes T b.view (k.seats h).round
  fixed : b.me = h ∧ b.held = (k.seats h).held ∧ b.vow = (k.seats h).vow ∧ b.opening = (k.seats h).opening
  vows : (k.seats h).round = 30 → ∃ a s t, o = .reply (.vows a) s t ∧ (∀ j : Party, j.val < N → b.vows j = a j) ∧ a h = (k.seats h).vow
  points : (k.seats h).round ≠ 28 → b.points = (k.seats h).points ∧ u = x h
  listing : (k.seats h).round = 28 → v.1 = 0 ∧ b.points = u + (z.given h - v) ∧ b.view.list v = b.view.list (z.given h)
  draw : b.draw = if (k.seats h).round = 22 then Keygen.Links.masks P.masks else (k.seats h).draw
  names : (k.seats h).round ≠ 22 → Same k.vault w .names
  out : ∀ j, w.store.2 j ⊆ k.fallen
  given : Same k.vault w .given
  pad : Same k.vault w .pad
theorem passes_valued {ι κ} {v : View} (p : z.Passes T v ι) : z.Passes T (valuedAt ι κ v) ι := by
  unfold valuedAt; split_ifs with q
  exacts [q ▸ trivial, p]
theorem share_valued (ι κ) (v : View) (a own one) : (valuedAt ι κ v).share a own one (ι + 1) = v.share a own one (ι + 1) := by
  unfold valuedAt; split_ifs with q
  · subst q; rfl
  · rfl
/-- The desk of the layer after h has stopped. -/
theorem noted_stop (w' : Vault Λ) (u) : noted (veiled h k x y L) { veiled h k x y L with
      seats := update (veiled h k x y L).seats h { veil h h (k.seats h) u with round := 0 }, vault := regive y₁ w' } h v =
    veiled h (stopped k h w') (update x h u) y₁ L := by
  rw [veil_stop, veiled_update]
  simp only [noted, veiled, update_self, veil_round, Nat.reduceEqDiff, and_false, if_false]
section
variable (fit : Plays.Fit T N h) (keep : P.keep) (tied : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') t.2)
  (points : Points N h P k z x L) (ready : Poised T N h P k z t x o b w u v)
  (before : early = none ∧ b₁ = (m, K, z, g', l') ∨ (k.seats h).round = 25 ∧ ∃ ω s τ, o = .reply (.coin ω) s τ ∧
    let Z := sends T N h k.fallen z o 25 b.view 0 0; early = some (some Z.1) ∧ b₁ = (m, K, Z.2, g', l'))
include fit tied ready before
theorem reply_law (y') (κ : Party → Moulin.F) (t') (holds : Holds t t') :
    lawWith tables ((early.elim (solo' T N F (.reply (told N y' κ o))) pure : Under T N F Λ _).serve (lifted T N h F c) b₁) t' =
      let Z := sends T N h k.fallen z o (k.seats h).round b.view y' κ; .pure ((some Z.1, m, K, Z.2, g', l'), t') := by
  have r := ready.range
  rcases before with ⟨rfl, rfl⟩ | ⟨q, ω, s, τ, rfl, rfl, rfl⟩
  · have round : z.round = (k.seats h).round := tied.sync.round (by dsimp only; omega) (by dsimp only; omega)
    have view : z.view = (k.seats h).view := tied.sync.view (by dsimp only; omega) r.2
    have q := takes_told (One.takes_mono holds.1 ready.takes) y' κ
    rw [← view, ← round] at q
    have C : fallen T N F g' = k.fallen := (Plays.fallen_eq tied.games.log).trans tied.fallen.symm
    rw [Option.elim_none, law_reply q (by omega), One.after, if_pos (round ▸ passes_valued (round ▸ ready.passes)), C, round]
    rfl
  · rw [q]; rfl
omit before in
/-- What the message of round ι keeps and moves. -/
theorem Poised.sent {b' : Seat Λ} (a : b'.me = b.me ∧ b'.round = (k.seats h).round + 1 ∧ b'.held = b.held ∧ b'.vows = b.vows ∧ b'.view = b.view ∧
    ((k.seats h).round + 1 ≠ 30 → b'.vow = b.vow) ∧ ((k.seats h).round + 1 ≠ 31 → b'.opening = b.opening) ∧
    ((k.seats h).round + 1 ≠ 24 → b'.points = b.points)) : Sent N (k.seats h) o b' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  obtain ⟨f1, f2, f3, f4⟩ := ready.fixed
  refine ⟨ready.range, a1.trans (f1.trans (tied.order.me h).symm), a2, a3.trans f2, fun q => (a6 (by omega)).trans f3,
    fun q => (a7 (by omega)).trans f4, fun q => ?_, fun q q' => (a8 (by omega)).trans (ready.points q').1, fun q => ?_⟩
  · obtain ⟨a, s, τ, e₁, e₂, -⟩ := ready.vows q
    exact ⟨a, s, τ, e₁, a4 ▸ e₂⟩
  · have := ready.takes
    rw [q] at this; rw [a5]
    generalize told N 0 0 o = r, b.view = v' at this
    cases this; rfl
include keep points
/-- The message of round 24. -/
theorem deal_pair (q : (k.seats h).round = 23) : Coupled (Alike T N h F P) 1 0
    (lawWith tables ((b.speak T N 24).serve (guarded N h call k.fallen e P) w >>= fun r =>
      midTail T N h F e k g l h (settle N h k h o ((some r.1.1, none, r.1.2), r.2))) t)
    (lawWith tables (((bare b f u).speak T N 24).serve (guarded N h call k.fallen e (zeros v)) (regive y₁ w) >>= fun r =>
      (simTail T N h F e (veiled h k x y L) h o early v (settle N h (veiled h k x y L) h o ((some r.1.1, none, r.1.2), r.2))).serve
        (lifted T N h F c) b₁) t) := by
  have me := ready.fixed.1
  rw [show w = regive w.given w from rfl, speak_deal me fit.2.2, speak_deal (b := bare b f u) me fit.2.2, bind_map_left, bind_map_left,
    lawWith_seq, lawWith_seq]
  refine bind_same _ fun r hr => ?_
  have holds := holds_law (reads_dealing w b.hist) t r hr
  have draw : ({ b.draw with e := Keygen.Links.errors P.errors } : Draw) = P.draw := by
    rw [ready.draw, if_neg (by omega), tied.sync.masks q]; rfl
  obtain ⟨came, ω, s, τ, rfl⟩ : ∃ came ω s τ, o = .reply (.opened came ω) s τ := by
    have := ready.takes; rw [q] at this
    rcases o with _ | ⟨p, s, τ⟩
    · cases this
    · cases p <;> first | exact ⟨_, _, _, _, rfl⟩ | cases this
  have fresh : z.given = P.streams := points.before (Bool.eq_false_iff.2 fun a => by
    have := tied.order.dealt.1 a; rw [tied.order.unsent (by dsimp only; omega) (by dsimp only; omega)] at this; cases this)
  dsimp only
  rw [draw]
  set X := dealtBy T N h P k.fallen P.draw r.1.1
  set Y : Party → Point := fun j => if Peer N h j ∧ j ∉ follows T N h then dealtBy T N h (zeros v) k.fallen
    { f with e := Keygen.Links.errors 0 } r.1.1 j else if j ∈ follows T N h then streams T N h (zeros v) k.fallen r.1.1 j else y₁ j
  have given (κ) : (sends T N h k.fallen z (.reply (.opened came ω) s τ : Order Λ) (k.seats h).round b.view Y κ).2.given = X := by
    show Keygen.Whole.through T N h z.draw.dealt _ = _
    rw [tied.sync.draw, tied.sync.lift, fresh]
    refine through_congr _ fun j hj => ?_
    simp only [Y, streams, hj, not_true, and_false, if_false, if_true, Pi.zero_apply, sub_zero]
    split_ifs <;> rfl
  have s₀ := ready.sent fit tied (b' := { b with round := 24, draw := P.draw, points := X h })
    ⟨rfl, by rw [q], rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun a => absurd (by rw [q]) a⟩
  refine tail_sound (b := { b with round := 24, draw := P.draw, points := X h }) _ ⟨by omega, by omega⟩ s₀
    (fun κ t' a => reply_law fit tied ready before Y _ t' (holds.trans a)) (fun κ => ?_) (by omega) fun κ n' _ => ?_
  · generalize hZ : sends T N h k.fallen z _ _ b.view Y _ = Z
    have parts : Z.1.rows = P.draw.rows b.view.table ∧ Z.1.shown = 0 ∧
        Z.1.points = fun j => if j ∈ k.fallen ∧ j.val < N ∧ j ∉ follows T N h then X j else 0 := by
      rw [← given (update κ h w.pad), ← hZ, q, ← tied.sync.draw]
      refine ⟨rfl, rfl, funext fun j => ite_congr rfl (fun _ => ?_) fun _ => rfl⟩
      exact (congrArg (_ + · j) tied.sync.lift).trans (add_zero _)
    rw [dressed, parts.1, parts.2.1, parts.2.2, if_pos (.inl rfl), add_zero]
    refine congrArg (fun a => ({ rows := _, sealed := a } : Message)) (funext fun j => ?_)
    have safe : j ∈ k.fallen → j ≠ h := fun a b => tied.safe (b ▸ a)
    by_cases a : j ∈ k.fallen <;> by_cases a' : j.val < N <;> by_cases a'' : j ∈ follows T N h <;>
      simp [Peer, a, a', a'', safe, add_comm, keep]
  · refine tied_sent (z' := (sends T N h k.fallen z (.reply (.opened came ω) s τ : Order Λ) (k.seats h).round b.view Y (update κ h w.pad)).2)
      (w := regive (fun j => if Peer N h j ∧ j ∉ follows T N h then X j else
        if j ∈ follows T N h then streams T N h P k.fallen r.1.1 j else w.given j) w) fit tied points s₀ ready.out (by omega) κ ⟨by simp [sends], by simp [sends], by simp [sends], by simp [sends]⟩
      (by simp [sends, q]) (by simp [sends, q]) (fun _ => ⟨fun j hj => ?_, (congrFun (given _) h).symm, rfl⟩) (absurd q ·) (by omega)
      (by omega) (by omega) (fun _ => ⟨if_neg (by omega), by omega⟩) (by omega) _
    rw [given]
    by_cases a : j ∈ follows T N h
    · exact (if_neg fun p => p.2 a).trans ((if_pos a).trans (through_node _ _ a).symm)
    · exact if_pos ⟨hj, a⟩
/-- The other messages. -/
theorem send_pair (q : (k.seats h).round ≠ 23) : Coupled (Alike T N h F P) 1 0
    (lawWith tables ((b.speak T N ((k.seats h).round + 1)).serve (guarded N h call k.fallen e P) w >>= fun r =>
      midTail T N h F e k g l h (settle N h k h o ((some r.1.1, none, r.1.2), r.2))) t)
    (lawWith tables (((bare b f u).speak T N ((k.seats h).round + 1)).serve (guarded N h call k.fallen e (zeros v)) (regive y₁ w) >>= fun r =>
      (simTail T N h F e (veiled h k x y L) h o early v (settle N h (veiled h k x y L) h o ((some r.1.1, none, r.1.2), r.2))).serve
        (lifted T N h F c) b₁) t) := by
  have me := ready.fixed.1; have r₀ := ready.range
  have range : 23 ≤ (k.seats h).round + 1 ∧ (k.seats h).round + 1 ≤ 31 := by omega
  rw [speak_bare (P' := zeros v) me fit.2.2 keep rfl range (by omega) f u y₁ w, bind_map_left, lawWith_seq, lawWith_seq]
  refine bind_same _ fun ⟨⟨⟨μ, b'⟩, w'⟩, t'⟩ hr => ?_
  have holds := holds_law (reads_serve _ _) t _ hr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := lawWith_leaves (bare_leaves (b := bare b f u) me range (by omega) _) _ _ hr
  dsimp only at holds a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
  obtain ⟨vow, opening, rfl⟩ : ∃ vow opening, b' = { bare b f u with round := (k.seats h).round + 1, vow, opening } := ⟨_, _, a1⟩
  obtain ⟨W, rfl, given⟩ : ∃ W : Vault Λ, w' = regive y₁ W ∧ W.given = w.given :=
    ⟨regive w.given w', by rw [← show w'.given = y₁ from a8], rfl⟩
  rw [show regive w.given (regive y₁ W) = W by rw [← given]]
  set B : Seat Λ := { b with round := (k.seats h).round + 1, vow, opening }
  have s₀ := ready.sent fit tied (b' := B) ⟨rfl, rfl, rfl, rfl, rfl, a2, a3, fun _ => rfl⟩
  have out (j) : W.store.2 j ⊆ k.fallen := (congrFun (congrArg (·.2.2) a7) j).le.trans (ready.out j)
  by_cases sound : k.Sound N h h o B W
  swap
  · have late : (k.seats h).round = 28 ∨ (k.seats h).round = 30 := by
      by_contra a; exact sound ⟨by omega, by omega⟩
    obtain ⟨rfl, rfl⟩ := before.resolve_right (by omega)
    erw [settle_bad sound, settle_bad (mt (sound_veiled (k := k) o B (bare B f u) y₁ rfl).1 sound)]
    refine Coupled.pure ⟨rfl, rfl, ?_⟩
    erw [noted_stop W (x h)]
    exact tied_stop (i := h) (w := W) (tied.holds holds.2) points (by omega) (a7.trans (ready.names (by omega))) (given.trans ready.given)
      ((a9 (by omega)).trans ready.pad) (.inl rfl) _ (.inl rfl)
  have noted (κ) : z.note T N h k.fallen (told N y₁ κ o) = z := One.note_given (takes_told ready.takes y₁ κ) q ..
  have draw : b.draw.own = z.draw.own ∧ (24 ≤ (k.seats h).round → b.draw = z.draw) := by
    rw [ready.draw, tied.sync.draw]
    by_cases a : (k.seats h).round = 22
    · rw [if_pos a]; exact ⟨rfl, by omega⟩
    · rw [if_neg a, tied.sync.errors (by dsimp only; omega)]; exact ⟨rfl, fun _ => rfl⟩
  have held : b.held = z.held := ready.fixed.2.1.trans tied.sync.held.symm
  have padded (κ) : (sends T N h k.fallen z o (k.seats h).round b.view y₁ κ).1.padded = b.share T ((k.seats h).round + 1) := by
    rw [sends, One.send_padded, share_valued, noted, Seat.share, me, if_pos fit.2.2, draw.1, held]
  have view (a : (k.seats h).round = 30) (y) : b.view.check y = (k.seats h).view.check y := by
    have := ready.takes; rw [a] at this
    generalize told N 0 0 o = r, b.view = v' at this
    cases this; rfl
  refine tail_sound (b := B) _ sound s₀ (fun κ t'' a => reply_law fit tied ready before y₁ _ t'' (holds.trans a)) (fun κ => ?_)
    (fun a κ => ?_) fun κ n' cell => ?_
  · have list : (if (k.seats h).round + 1 = 29 then b.view.list b.points else 0) = μ.list := by
      rw [a6]
      refine ite_congr rfl (fun a => ?_) fun _ => rfl
      obtain ⟨-, e₁, e₂⟩ := ready.listing (by omega)
      have := congrArg b.view.list (show b.points + v = u + z.given h by rw [e₁]; abel)
      rw [Plays.list_add, Plays.list_add, e₂] at this
      exact add_right_cancel this
    have rest : let Z := (sends T N h k.fallen z o (k.seats h).round b.view y₁ (update κ h W.pad)).1
        Z.rows = 0 ∧ Z.points = 0 ∧ Z.shown = if (k.seats h).round + 1 = 26 then b.draw.projected b.view.bits else 0 := by
      simp only [sends, Solo.send, noted, if_neg (show ¬ (k.seats h).round + 1 = 24 by omega)]
      by_cases a : (k.seats h).round + 1 = 26
      · rw [if_pos a, if_pos a, draw.2 (by omega), valuedAt, if_neg (show ¬ (k.seats h).round = 30 by omega)]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg a, if_neg a]; exact ⟨rfl, rfl, rfl⟩
    rw [patched, dressed, padded, list, rest.1, rest.2.1, rest.2.2, add_zero, ← a4]
    simp only [B, show (k.seats h).round + 1 ≠ 24 by omega, false_or]
  · rw [padded, Seat.share, a, ← view a, ready.fixed.2.1]; rfl
  · refine tied_sent fit tied points s₀ out (fun a => ?_) κ ⟨by simp [sends], by simp [sends], by simp [sends], by simp [sends]⟩
      (by simp [sends, B]) (by simp [sends, B]) (absurd · q) (fun _ => ⟨given.trans ready.given, by rw [sends, One.send_given, noted]⟩)
      (fun a => ready.draw.trans (if_pos a)) (fun a => ready.draw.trans (if_neg (by omega))) (fun a => ?_) (fun a => ?_) (fun a => ?_) _
    · obtain ⟨y, s, τ, -, e₁, e₂⟩ := ready.vows a
      exact (e₁ h (fit.2.2.trans_le fit.1)).trans e₂
    · rw [if_neg (show ¬ B.round = 24 by dsimp only [B]; omega)]
      exact ⟨v, if_pos a, ready.listing a⟩
    · exact ⟨if_neg a, fun a' => (if_neg (show ¬ B.round = 24 by dsimp only [B]; omega)).trans (ready.points a).2⟩
    · rw [cell a, ← view a, ← ready.fixed.2.1]
end
end Graupel.Adaptive.Keygen.Wire.Hide
