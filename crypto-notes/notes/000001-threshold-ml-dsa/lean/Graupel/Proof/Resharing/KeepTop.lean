import Graupel.Proof.Resharing.KeepSim
import Graupel.Proof.Resharing.KeyXor
import Graupel.Proof.Resharing.NumCosts
import Graupel.Proof.Resharing.NumJoin
import Graupel.Proof.Resharing.OutReal
import Graupel.Proof.WeightsAll
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Reshare.Out
/-! # Graupel across resharing: the bounds on true shares -/
noncomputable section
namespace Graupel.Reshare.Keep
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Real
open Graupel.Reshare.Out
open Graupel.Proof.Two.Weights (eps)
open Graupel.Proof.Weights (Ora mass)
open Common (Layer Game Gains Sends onBelow)
open Graupel.Proof.Whole (costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via costs_serve costs_sample)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment) (A : Adversary F)
attribute [local irreducible] rings

/-! ## The hops above the box -/
set_option exponentiation.threshold 600 in
theorem fork_le (sized : Sized L) {M : ℕ} (sends : Sends Move.isOracle A M) : fork F C A ≤ channels F C A + chances M +
    (Weights.game box).chance ((toBox F C).run A) + (2 ^ (-1248 : ℝ) + 2 ^ (-480000 : ℝ)) := by
  have a := layered_of F C A (fin := split F) (p := fork F C A) (fun _ _ u => by simp only [split, u]; congr!)
    (real_le F C (fun G f c w h => by
      have e : (fun s => (c.state s).1) = w.1.core := funext fun s => by
        by_cases m : s ∈ C
        exacts [h.2.2.2 s m, (h.2.2.1 s m).elim fun _ u => congrArg (·.1) u.1]
      exact pure_true fun u => ⟨h.1 ▸ e ▸ u, trivial⟩) A)
  generalize hB : (players F C (split F (Apart F))).run A = B at a
  obtain ⟨l, l'⟩ := Keys.lasting E L kem F C B
  obtain ⟨b, b'⟩ := Keys.capsules E L kem F C B
  obtain ⟨c, c', c''⟩ := Keys.derived E L kem F C B
  have d := Keys.tagged E L kem F C B _ (hB ▸ tests_of F C A _ M sends)
  have d' : Game.chance (named F C 1 sound) B = Game.chance ((players F C (split F (Apart F))).comp (named F C 1 sound)) A :=
    hB ▸ (chance_comp ..).symm
  have f := coins_of F C (split F (Apart F)) A
  have f' := novel_of (C := C) (fin := split F (Apart F)) (fin' := split F (Both F))
    (fun _ g h => by unfold split; rw [show Both F g.trace = Apart F g.trace from propext (and_iff_left h)]) A
  have w := weighed (C := C) sized A
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B))
  have k2 (level : ℕ) : (prfs F true).chance ((toPrf F C level).run B) - (prfs F false).chance ((toPrf F C level).run B) ≤
      advantage (prfs F) ((toPrf F C level).run B ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  rw [channels, chances, hB, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  linarith

/-! ## The calls of the layer -/
/-- A read of the weights weighs 1, and all other calls are free. -/
def heavy : Oracles ⊕ Spot L kem.CT → ℕ | .inl (.inr _) => 1 | _ => 0
def heavy' : Weights.Call box ⊕ Beside L kem.CT → ℕ | .inl (.ora _) | .inl (.test _) => 1 | _ => 0
theorem costs_down (b) (z : Oracles ⊕ Spot L kem.CT) : Whole.Costs heavy' (down b z) (heavy z) := by
  rcases z with (z | c) | c
  exacts [costs_call _ le_rfl, by
    simp only [down]; cases sorted c; exacts [costs_call _ le_rfl, costs_ite (fun _ => costs_call _ le_rfl) (costs_call _ le_rfl)],
    costs_call _ le_rfl]
theorem costs_served (i x u) : Whole.Costs heavy (Out.served F cell (keeping F C 2) i x u)
    (Ask.rate (Sum.elim (fun _ => 0) fun _ => 1) 0 0 x) := by
  rcases x with (z | z) | x | x
  exacts [costs_map (costs_call _ le_rfl), costs_map (costs_call _ le_rfl), costs_pure, costs_map (costs_map
    (costs_vault (k := 0) (s := 0) (fun _ => costs_map (costs_sample _)) (fun _ _ => costs_pure)
      (fun _ _ _ => costs_hidden (fun c => costs_call (Sum.inr c) le_rfl) ..) le_rfl le_rfl (i, x) _))]
theorem steps_toBox {c : Weights.Call box ⊕ Beside L kem.CT → Bool} (mark : ∀ y, (c y).toNat ≤ heavy' y) :
    (toBox F C).Steps Move.isOracle c (fun _ => True) 1 := by
  have core (c : Core E L) (r) (x : Input' L kem) : Rated (Sum.elim (fun _ => 0) fun _ => 1) 0 0 (c.step r x) 1 := by
    unfold Core.step
    dsimp only
    split
    · exact costs_pure
    · refine costs_elim costs_pure fun _ => costs_then (costs_via ?_ (rated_step (d := 0) (e := 0) ..)) (by omega)
      rintro (_ | _ | _) <;> exact costs_call _ le_rfl
    · exact costs_ite (fun _ => costs_elim costs_pure fun me => costs_then (rated_greet c r _ me) (by omega)) costs_pure
    · exact costs_then (rated_advance (k := 1) (fun _ => le_rfl) c r _) (by omega)
  refine Up.steps_of (fun _ => Whole.Costs.calls (costs_map (costs_via (costs_down true) ?_)) mark)
    (fun x s hx => Whole.Costs.calls ?_ mark) fun _ _ => trivial
  · exact costs_next (n := 0) (costs_map (costs_closed _)) zero_le_one fun _ => costs_then (costs_via (w := fun _ => 0)
      (fun _ => costs_call _ le_rfl) (Whole.costs_of_calls (d := 0) (Out.calls_none _) fun _ => le_rfl)) (by omega)
  rcases x with z | ⟨i, r, x⟩ | _ | ⟨_, x⟩
  · exact (hx rfl).elim
  · obtain ⟨w, key, pts⟩ := s
    show Whole.Costs _ (hosted F C (.step i r x) (w, key, pts)) _
    simp only [hosted]
    split_ifs
    · refine costs_next (n := 255 * 0 + 128 * 0) (costs_via (costs_down true) ?_) (by omega) fun _ =>
        costs_elim costs_pure fun _ => costs_map (costs_ite (fun _ => ?_) (costs_sample _))
      · unfold streams gated
        refine costs_serve (costs_served F C i) (Whole.costs_add (rated_heard ..) fun _ =>
          costs_ite (fun _ => costs_map (rated_whenever fun j => ?_)) costs_pure) _
        exact rated_keys _
      exact costs_next (n := 0) (costs_call _ le_rfl) (by omega) fun _ => costs_elim (costs_sample _) fun _ => costs_pure
    · exact costs_map (costs_via (costs_down true) (costs_ite (fun _ => costs_map (costs_serve (costs_served F C i) (core ..) _))
        costs_pure))
  · exact costs_pure
  · exact x.elim
theorem profile_toBox {o : Weights.Call box → Bool} (h : ∀ z, o (.ora z)) :
    (toBox F C).Profile Move.isOracle o (max · 1) := by
  rintro (z | _ | _ | _) t hx <;> try cases hx
  refine ⟨down false (.inl z), rfl, fun k => ?_⟩
  rcases z with z | c
  · exact weigh_side _ (le_max_right ..)
  · simp only [down]; cases sorted c <;> exact weigh_below (h _) (le_max_left ..)
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem own_toBox {o : Weights.Call box → Bool} (h : ∀ d i b, o (.moment d i b) = false) :
    (toBox F C).Own Move.isOracle (onBelow o) A (1 * (M + 2)) :=
  (tools.owns _ _ _ _ _ _ _ _ _ Move.isOracle _ A M sends).1 _ _ (steps_toBox F C (by
    rintro ((_ | _ | _) | _)
    exacts [Bool.toNat_le _, (congrArg Bool.toNat (h ..)).le, Bool.toNat_le _, le_rfl]))
theorem tests_toBox : Law.Calls Weights.Call.isTest ((toBox F C).run A ()) (1 * (M + 2)) := by
  have := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_toBox F C (o := fun x => !x.isTest) fun _ => rfl)).2.1 A _
    (own_toBox F C sends fun _ _ _ => rfl) ()
  simpa only [Bool.not_not] using this
omit sends

/-! ## The bounds -/
theorem eps_le : 0 ≤ eps ∧ eps ≤ 0.71 / 2 ^ 233 := ⟨rpow_nonneg zero_le_two _,
  (Flood.two_le (x := -233.5) (-234) 1 2 1.42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)⟩
set_option exponentiation.threshold 600 in
theorem rest_le (M : ℕ) : chances M + (2 ^ (-1248 : ℝ) + 2 ^ (-480000 : ℝ)) ≤ (M + 3) / 2 ^ 248 := by
  have a := Flood.two_small (k := 1248) 300 (by norm_num)
  have b := Flood.two_small (k := 480000) 300 (by norm_num)
  unfold chances; push_cast; linarith
set_option exponentiation.threshold 600 in
theorem trueShares : TrueShares := fun E L kem F C A qH M sized b => by
  have main := fork_le F C A sized fun x => (b x).2
  have last := Weights.held.1.2.1 box eps_le.1 _ _ _ (calls_layer (k := 1) (profile_toBox F C (o := Weights.Call.isOra) fun _ => rfl) (by decide)
    (own_toBox F C (fun x => (b x).2) fun _ _ _ => rfl) (fun x => (b x).1) ()) (tests_toBox F C fun x => (b x).2)
  have r := rest_le M
  have q0 : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have e := mul_le_mul_of_nonneg_left eps_le.2 (show (0 : ℝ) ≤ qH + 2 * M + 4 by linarith)
  generalize (Weights.game box).chance _ = a at main last
  simp only [box, mass] at last
  push_cast at last
  linarith
set_option exponentiation.threshold 600 in
theorem quantumTrueShares : QuantumTrueShares := fun E L kem F C B q d h M sized caps sends => by
  have main := fork_le F C B.shadow sized sends
  have ⟨k⟩ := closed_some (rings L kem)
  let t : Table := .above (Classical.arbitrary _)
  have last := Weights.held.1.1 box eps_le.1 _ _ _ ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _
    (profile_toBox F C (o := Weights.Call.isOra) fun _ => rfl)).1 ⟨((⟨⟨(t, k.1), []⟩, cores F k.1 t 0, ⟨[], []⟩⟩, k, .start C 6 k.2), 0, fun _ _ => none)⟩
      B.shadow _ _ (own_toBox F C sends fun _ _ _ => rfl) (Mixed.meets _ _ _ _ _ B q d h caps).1)
    (tests_toBox F C sends)
  have r := rest_le M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have near : √((Weights.game box).chance ((toBox F C).run B.shadow)) ≤
      √(max 0 ((√((2 * M + 4 + h) * eps) + 2 * √(d * q * eps)) ^ 2) + (q + (2 * M + 4 + h)) * 2 ^ 32 * mass) +
        √((q + (2 * M + 4 + h)) * 2 ^ 32 * mass) := by
    refine le_of_le_of_eq last ?_
    simp only [Gains.under, Mixed.mixed, Gains.quantum, box, max_self]
    push_cast
    ring_nf
  generalize (Weights.game box).chance _ = a at main near
  generalize hD : (d * q + q + h + 2 * M + 5 : ℝ) = D
  have D0 : 0 ≤ D / 2 ^ 230 := by linarith
  have e0 := eps_le.1
  have u := sq_sqrt (show 0 ≤ (2 * M + 4 + h) * eps by positivity); have v := sq_sqrt (show 0 ≤ d * q * eps by positivity)
  have five : (√((2 * M + 4 + h) * eps) + 2 * √(d * q * eps)) ^ 2 ≤ 5 * ((2 * M + 4 + h + d * q) * eps) := by
    nlinarith [sq_nonneg (2 * √((2 * M + 4 + h) * eps) - √(d * q * eps))]
  have e := mul_le_mul_of_nonneg_left eps_le.2 (show (0 : ℝ) ≤ 2 * M + 4 + h + d * q by linarith)
  rw [max_eq_right (sq_nonneg _), mass] at near
  have one := near.trans (add_le_add (root_le (c := 0.67) (y := D / 2 ^ 230) (by norm_num) (by linarith))
    (root_le (c := 0.01) (y := D / 2 ^ 230) (by norm_num) (by linarith)))
  have two : a ≤ (0.68 * √(D / 2 ^ 230)) ^ 2 := (sqrt_le_iff.1 (one.trans_eq (by ring))).2
  rw [mul_pow, sq_sqrt D0] at two
  linarith
theorem shareCosts : ShareCosts := fun E L kem F C M => by
  have kem' {d p} := (pays_players F C (fin := split F (Apart F)) (d := d) fun _ _ => by exact trivial).comp
    (pays_toKem F C (p := p))
  have prf' {d p s} (level) (l : p ≤ s) (l' : d ≤ s) := (pays_players F C (fin := split F (Apart F)) (d := d)
    fun _ _ => by exact trivial).comp (L' := toPrf F C level) (pays_stores F C (w := fun _ => p) fun _ _ _ =>
      costs_ite (fun _ => costs_call _ l) (costs_call _ l'))
  have one (A : Adversary F) (sends : Sends Move.isOracle A M) (x) :
      Asks (((players F C (split F (Apart F))).comp (toKem F C)).run A x) (2 ^ 9 * (M + 2)) :=
    Pass.sends_layer (profile_players F C _) ((kem' (d := 0) (p := 1)).own (k := 2 ^ 9) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) x
  have two (A : Adversary F) (sends : Sends Move.isOracle A M) (level) :
      Asks (((players F C (split F (Apart F))).comp (toPrf F C level)).run A ()) (2 ^ 14 * (M + 2)) :=
    Pass.sends_layer (profile_players F C _) ((prf' (d := 0) level le_rfl zero_le_one).own (k := 2 ^ 14) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) ()
  refine ⟨fun A sends => ⟨fun x => (by have := one A sends x; rwa [composes] at this),
    fun level => (by have := two A sends level; rwa [composes] at this)⟩, fun B q d h caps sends a => ⟨?_, fun level => ?_⟩⟩
  · exact Graupel.Solver.Counted.row ⟨⟨_, profile_players F C _, rfl⟩, (kem' (d := 1) (p := 0)).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩ caps le_rfl (one _ sends) a
  · exact Graupel.Solver.Counted.row ⟨⟨_, profile_players F C _, rfl⟩, (prf' (p := 0) level zero_le_one le_rfl).own (k := 2 ^ 15)
      sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩ caps le_rfl (fun _ => two _ sends level) a
end Graupel.Reshare.Keep
