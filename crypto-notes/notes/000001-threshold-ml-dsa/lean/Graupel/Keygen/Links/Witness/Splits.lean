import Graupel.Keygen.Links.Witness.Claims
/-! # Without the echoes, parties go on with different weights and store on different histories -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole Store
open Graupel.Control (Sure sure_map)
open _root_.Graupel.Keygen.Links.Control
open Whole.Relay (moves_pure)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E}

theorem noEcho_eq (mark : Echoed → Prop) : noEcho (Λ := Λ) mark = cutting mark True := funext fun x => by
  cases x <;> first | rfl | exact (if_pos trivial).symm
theorem Store.plays_some {K : Store Λ} {w L A} {u : Stage Λ T K.N F} {o : Party → Order Λ} {Q : Party → Spot Λ → Prop} (h : K.At L A u)
    (does : ∀ i, i.val < K.N → ∃ m a, K.Does T L.pub i (o i) (A i) m a ∧ Q i a) :
    K.Plays F w (each 128 fun i => order Λ T K.N F i (o i)) u fun _ u' => ∃ A', K.At L A' u' ∧ ∀ i, i.val < K.N → Q i (A' i) := by
  have : Nonempty Message := ⟨{}⟩
  have : Nonempty (Spot Λ) := ⟨A 0⟩
  choose! m a does Q using does
  refine (plays_orders (m := fun i => if i.val < K.N then m i else {}) h (fun i l => ?_) fun i l => if_neg l).mono fun _ _ e => ⟨a, e.2, Q⟩
  rw [if_pos l]; exact does i l

/-! ## Two sets of weights -/
/-- The digits of the totals of the claims, and the view after them. -/
def digitsOf (v : View) (d : Digit) : Moulin.Fp :=
  ((d.1.total v.table v.bits v.weights v.shown).elim 0 fun y => Checks.digit y.valMinAbs d.2 : ℤ)
def tuned (v : View) : View := { v with forms := fun | .digit d => digitsOf v d | φ => v.forms φ }
theorem tuned_k4 (pos : 0 < T) (v : View) : (tuned v).K4 T := by
  have small (d : Digit) : |((d.1.total v.table v.bits v.weights v.shown).elim 0 fun y => Checks.digit y.valMinAbs d.2 : ℤ)| ≤ 1 := by
    cases d.1.total v.table v.bits v.weights v.shown
    exacts [zero_le_one, Checks.digit_abs ..]
  have e (d) : ((tuned v).forms (.digit d)).valMinAbs = _ :=
    Whole.Relay.Path.centred_cast ((mul_le_mul_of_nonneg_left (small d) (by decide)).trans_lt (by decide))
  refine ⟨fun d => ?_, fun a y hy => Eq.trans (congrArg Int.cast ?_) (Whole.Relay.Path.join_digit a y)⟩
  · rw [e]
    exact ((sq_le_one_iff_abs_le_one _).2 (small d)).trans (by omega)
  · unfold View.joinedAt Whole.join
    refine sum_congr rfl fun k _ => congrArg (3 ^ k.val * ·) ((e _).trans ?_)
    rw [show a.total v.table v.bits v.weights v.shown = some y from hy]; rfl
theorem Store.does_digits {K : Store Λ} (pos : 0 < T) (mark : K.mark .weights) {t i a sealed tags} (kept : a.kept = none) (me : a.seat.me = i)
    (now : a.seat.round = 28) (five : 5 ≤ a.seat.hist.2.countP (·.isRight)) :
    ∃ m a', K.Does T t i (.reply (.digits (digitsOf a.seat.view)) sealed tags) a m a' ∧
      a'.seat.Listed ∧ a'.seat.view.weights = a.seat.view.weights := by
  obtain ⟨s, c, _⟩ := a
  subst kept
  let s' := (K.full T s).after (.digits (digitsOf s.view)) sealed (tuned s.view)
  exact ⟨_, _, does_speak (m := { padded := K.padded T s' 29, list := s'.view.list s'.points }) (s' := { s' with round := 29 }) (v := tuned s.view)
    me (by omega) rfl (by rw [now]; exact moves_pure rfl) (fun _ _ => .inl mark) (by rw [now]; exact tuned_k4 pos _) (by omega)
    fun w hw _ => by rw [now]; exact speak_list (s := s') hw, (Nat.succ_le_succ five).trans (List.countP_cons_of_pos rfl).ge, rfl⟩
namespace Walk
variable {W : Walk Λ} (h : W.Tied) {w : Held} {u : Stage Λ W.T W.N F}
variable (W) in
/-- The view after the coin ω in round 27. -/
def coined (ω : Coin) : View := { W.view 27 with coin := update (W.view 27).coin 2 ω, weights := W.shown (.inr (.claims ω)) }
theorem moves_coined (ω) : Whole.Relay.Moves W.shown (W.view 27) 27 ((Part.coin ω).reply 0 0 0 0 0) (W.coined ω) := ⟨_, rfl, rfl⟩
theorem grown_count (p k) : k ≤ (W.grown p k).countP (·.isRight) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact (Nat.succ_le_succ ih).trans (List.countP_cons_of_pos rfl).ge
include h
theorem coin_eq : (total (W.said 27)).2.1 = W.P.coin 2 := Part.coin.inj (sums_eq h (ι := 27) (by decide) (by decide))
theorem plays_weights (two : 1 < W.N) (mark : W.mark .weights) (ne : W.shown (.inr (.claims (W.P.coin 2 + 1))) ≠ W.P.weights)
    (run : W.Plays F w (upTo Λ W.T W.N F 4) u fun y u => y = (W.parts 4, W.said 27) ∧ W.At (W.log F) (W.spot 27) u) :
    W.Plays F w (splitWeights Λ W.T W.N F) u fun _ u => Split u.2.1 := by
  refine run.bind ?_
  rintro _ u ⟨rfl, hu⟩
  dsimp only
  rw [coin_eq h]
  let ω (i : Party) := W.P.coin 2 + if i = 0 then 1 else 0
  refine (plays_some (Q := fun i a => a.kept = none ∧ a.seat.me = i ∧ a.seat.round = 28 ∧ 5 ≤ a.seat.hist.2.countP (·.isRight) ∧
      a.seat.view = W.coined (ω i)) hu fun i _ =>
    ⟨_, _, does_speak (s := W.seat 27 i) (x := .coin (ω i)) rfl (by decide : 27 ≠ 22) rfl (moves_coined (ω i)) trivial trivial
      (by decide : 27 ≠ 31) fun _ hw _ => speak_digits (s := (W.full W.T (W.seat 27 i)).after _ _ _) hw, rfl, rfl, rfl,
      (Nat.succ_le_succ (grown_count W.part 4)).trans (List.countP_cons_of_pos rfl).ge, rfl⟩).bind ?_
  rintro m u ⟨A, hu, now⟩
  have view (i) := plays_view (u := u) (w := w) (plays_parts h (k := 4) (by decide)) (moves_coined (ω i))
  refine Plays.bind (Plays.map (P := fun J u' => J = digitsOf (W.coined (ω 0)) ∧ u' = u) ((view 0).mono fun _ _ e => ⟨e.1 ▸ rfl, e.2⟩)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Plays.bind (Plays.map (P := fun J u' => J = digitsOf (W.coined (ω 1)) ∧ u' = _) ((view 1).mono fun _ _ e => ⟨e.1 ▸ rfl, e.2⟩)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (plays_some (Q := fun i a => a.seat.Listed ∧ a.seat.view.weights = (A i).seat.view.weights) hu fun i l => ?_).bind ?_
  · obtain ⟨kept, me, round, five, view⟩ := now i l
    have e : (if i = 0 then digitsOf (W.coined (ω 0)) else digitsOf (W.coined (ω 1))) = digitsOf (A i).seat.view := by
      rw [view]
      split_ifs with c
      · rw [c]
      · simp only [ω, if_neg c, if_neg (one_ne_zero (α := Party))]
    dsimp only
    rw [e]
    exact does_digits h.pos mark kept me round five
  rintro _ u ⟨A', hu, last⟩
  have zero : (0 : Party).val < W.N := h.pos.trans_le h.room
  refine ⟨0, 1, .inl ?_⟩
  rw [(hu.2 0 zero).1, (hu.2 1 two).1, (last 0 zero).2, (last 1 two).2, (now 0 zero).2.2.2.2, (now 1 two).2.2.2.2]
  refine ⟨(last 0 zero).1, (last 1 two).1, fun e => ne (Eq.trans e (Eq.trans ?_ h.gives.weights))⟩
  exact congrArg (fun ω => W.shown (.inr (.claims ω))) (add_zero _)

/-! ## Two lists of commitments -/
omit h in
variable (W) in
/-- Party i after it has opened, on the list c of commitments. -/
def holding (c : Party → Vow) (i : Party) : Spot Λ :=
  ⟨{ W.seat 31 i with hist := (W.name, .inr (.vows c) :: (W.seat 30 i).hist.2), vows := c }, some (W.vowOf i), none⟩
omit h in
theorem cut_same {M : Type} [Zero M] {y : Party → M} (e : ∀ j : Party, ¬ j.val < W.N → y j = 0) :
    (fun j : Party => if j.val < W.N then y j else 0) = y := funext fun j => ite_eq_left_iff.2 fun l => (e j l).symm
omit h
variable (mark : ∀ e, e ≠ .weights → W.mark e) {t : Table} {i : Party}
include mark
theorem does_vows {c} (own : c i = (W.vowOf i).1) (rest : ∀ j : Party, ¬ j.val < W.N → c j = 0) : W.Does W.T t i (.reply (.vows c) 0 0)
    (W.spot 30 i) { opening := (W.vowOf i).2, tags := W.tags (W.holding c i).seat (.opening (W.vowOf i).2) } (W.holding c i) :=
  does_speak (s := W.seat 30 i) (x := .vows c) (x' := .vows c) (v := W.view 31) rfl (by decide : 30 ≠ 22) (congrArg Part.vows (cut_same rest)) (moves_pure rfl)
    ⟨own, fun _ _ => .inl (mark _ nofun)⟩ trivial (by decide : 30 ≠ 31) fun _ hw hv => speak_at rfl
      (speak_opening (s := { (W.holding c i).seat with opening := 0 }) hw hv)
theorem does_opens {c r sealed tags} (own : r i = (W.vowOf i).2) (rest : ∀ j : Party, ¬ j.val < W.N → r j = 0)
    (opens : ∃ x : Party → Moulin.F, ∑ k with k.val < W.N, x k = 0 ∧ ∀ k, k.val < W.N →
      let y := W.hash (Λ.sid W.name, k, r k); c k = (y.1, y.2 + MoulinUnaided.shareBits (x k))) :
    ∃ m a, W.Does W.T (W.view 32).table i (.reply (.openings r) sealed tags) (W.holding c i) m a ∧
      a.seat.round = 32 ∧ a.seat.hist.2.head? = some (.inr (.openings r)) :=
  ⟨_, _, does_store (v := W.view 32) rfl (by decide : 31 ≠ 22) (congrArg Part.openings (cut_same rest)) (moves_pure rfl)
    ⟨own, fun _ _ => .inl (mark _ nofun), opens⟩ trivial rfl rfl, rfl, rfl⟩
omit mark in
variable (W) in
/-- The list in which the commitment of party 0 is made anew for another opening. -/
def remade : Party → Vow := let y := W.hash (Λ.sid W.name, 0, W.openings 0); let y' := W.hash (Λ.sid W.name, 0, W.openings 0 + 1)
  update W.vows 0 (y'.1, y'.2 + (W.vows 0).2 - y.2)
include h
theorem plays_opens (two : (1 : Party).val < W.N) {o : Party → Message} (opened : ∀ j, (o j).opening = W.openings j) {A}
    (hu : W.At (W.log F) A u) (now : ∀ i, A i = W.holding (if i = 1 then W.remade else W.vows) i) :
    W.Plays F w (deliver Λ W.T W.N F (fun i => .openings fun j => (o j).opening + if i = 1 ∧ j = 0 then 1 else 0) o) u
      fun _ u => Split u.2.1 := by
  have zero : (0 : Party).val < W.N := h.pos.trans_le h.room
  simp only [opened]
  let r (i j : Party) := W.openings j + if i = 1 ∧ j = 0 then 1 else 0
  have same {i j : Party} (e : ¬ (i = 1 ∧ j = 0)) : r i j = W.openings j := (congrArg _ (if_neg e)).trans (add_zero _)
  have moved : r 1 0 = W.openings 0 + 1 := congrArg (W.openings 0 + ·) (if_pos ⟨rfl, rfl⟩)
  refine (plays_some (Q := fun i a => a.seat.round = 32 ∧ a.seat.hist.2.head? = some (.inr (.openings (r i)))) hu fun i l => ?_).mono ?_
  · obtain ⟨x, sum, fits⟩ := opens h
    rw [now]
    refine does_opens mark ((same fun e => one_ne_zero (e.1.symm.trans e.2)).trans (if_pos l))
      (fun j l => (same (j := j) fun e => l (e.2 ▸ zero)).trans (if_neg l)) ⟨x, sum, fun k l => ?_⟩
    show _ = ((W.hash (_, k, r i k)).1, (W.hash (_, k, r i k)).2 + _)
    by_cases e : i = 1 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := e
      rw [moved, if_pos rfl, remade, update_self, fits 0 l, add_sub_assoc, add_sub_cancel_left]
    · rw [same e, ← fits k l]
      split_ifs with c
      exacts [update_of_ne (fun a => e ⟨c, a⟩) .., rfl]
  rintro _ u ⟨A, hu, last⟩
  refine ⟨0, 1, .inr ⟨?_, ?_, fun e => ?_⟩⟩
  · rw [(hu.2 0 zero).1, (last 0 zero).1]
  · rw [(hu.2 1 two).1, (last 1 two).1]
  · rw [(hu.2 0 zero).1, (hu.2 1 two).1] at e
    have := congrFun (Part.openings.inj (Sum.inr.inj (Option.some.inj ((last 0 zero).2.symm.trans (e ▸ (last 1 two).2))))) 0
    rw [moved, same fun e => zero_ne_one e.1] at this
    exact absurd (congrFun (left_eq_add.1 this) 0) (by decide)
theorem plays_vows (two : (1 : Party).val < W.N) (name : default = W.name)
    (run : W.Plays F w (upTo Λ W.T W.N F 7) u fun y u => y = (W.parts 7, W.said 30) ∧ W.At (W.log F) (W.spot 30) u) :
    W.Plays F w (splitVows Λ W.T W.N F) u fun _ u => Split u.2.1 := by
  have zero : (0 : Party).val < W.N := h.pos.trans_le h.room
  have vows : (fun j => (W.said 30 j).vow) = W.vows := funext fun j => apply_ite Message.vow ..
  have out (j : Party) (l : ¬ j.val < W.N) : W.vows j = 0 := if_neg l
  unfold splitVows
  rw [name]
  refine run.bind ?_
  rintro _ u ⟨rfl, hu⟩
  dsimp only
  rw [vows, congrFun vows 0]
  let m (c : Party → Vow) (i : Party) : Message :=
    { opening := (W.vowOf i).2, tags := W.tags (W.holding c i).seat (.opening (W.vowOf i).2) }
  refine (plays_round (m := fun i => if i = 1 then {} else if i.val < W.N then m W.vows i else {})
    (A' := fun i => if i = 1 then W.spot 30 i else W.holding W.vows i) hu fun i => ?_).bind ?_
  · by_cases c : i = 1
    · exact .inl ⟨if_pos c, if_pos c, if_pos c⟩
    · refine .inr ⟨_, if_neg c, ?_⟩
      simp only [if_neg c]
      split_ifs with l
      exacts [does_vows mark (if_pos l) out, rfl]
  rintro o u ⟨ho, hu⟩
  have opened (j) (e : j ≠ 1) : (o j).opening = W.openings j := by
    rw [ho]; exact (congrArg Message.opening (if_neg e)).trans (apply_ite Message.opening ..)
  rw [opened 0 zero_ne_one]
  refine (plays_hash _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (plays_hash _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (plays_order (a := W.holding W.remade 1) hu two ((if_pos rfl : _ = W.spot 30 1) ▸ does_vows mark (c := W.remade)
    ((update_of_ne one_ne_zero ..).trans (if_pos two)) fun j l => (update_of_ne (by rintro rfl; exact l zero) ..).trans (out j l))).bind ?_
  rintro _ u ⟨rfl, hu⟩
  refine (plays_opens h mark two (fun j => ?_) hu fun i => ?_).bind fun _ _ => id
  · by_cases e : j = 1
    · rw [e, update_self, openings, if_pos two]
    · rw [update_of_ne e, opened j e]
  · by_cases e : i = 1
    · rw [e, update_self, if_pos rfl]
    · rw [update_of_ne e, if_neg e, if_neg e]
end Walk

/-! ## The chances -/
theorem weights_rare (y : Checks.Weights layout) : mean (Stream.dist (.claims 0)) (fun v => ind (v = y)) ≤ .ofReal (1 / 2 ^ 200) := by
  have pow {a n : ℕ} (ha : 2 ≤ a) (hn : 200 ≤ n) : 2 ^ 200 ≤ a ^ n := (Nat.pow_le_pow_right two_pos hn).trans (Nat.pow_le_pow_left ha n)
  have big : 2 ^ 200 ≤ Nat.card (Checks.Weights layout) := by
    refine le_trans ?_ (Nat.card_le_card_of_surjective (fun v : Checks.Weights layout => v.2.1 0) fun a => ⟨(0, fun _ => a, 0), rfl⟩)
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    exact pow (by decide) (by decide)
  rw [mean_ind_eq, Stream.dist, unif_apply, Fintype.card_eq_nat_card, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.inv_le_inv, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  exact_mod_cast big
theorem noEchoes : NoEchoes := fun Λ T N E F two room most => by
  constructor <;> rw [noEcho_eq]
  · refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (trial_nonneg ..) (by positivity))).1 ?_
    rw [ENNReal.ofReal_add (trial_nonneg ..) (by positivity), rate_eq, seeds_eq, ← overSeeds_add]
    refine overSeeds_mono fun x _ => ?_
    have free : x.table (Λ := Λ) T N (.inl (.inl (.inr (.claims (x.d.coin 2 + 1))))) = none := by
      simp [Seed.table, showing, Seed.pub, Planting.withCoins, update_of_ne, tapes_free]
    rw [worth_early law _ _ free, ← mean_const (Stream.dist (.claims 0)) (ind _)]
    refine (mean_le_add_bad _ (B := (· = x.pub.weights)) (fun _ => ind_le_one _) fun v _ ne => le_worth _ _ fun g e good => sure_map.2 ?_).trans
      (add_le_add le_rfl (weights_rare _))
    have h := x.tied (by omega) room most (e.update free).2 (· = .weights) True
    exact Walk.plays_weights h (show 1 < N by omega) rfl (fun c => ne ((e.update free).1.symm.trans c)) (plays_good x h (by decide) good)
  · refine trial_ge fun x _ g e good => ?_
    have h := x.tied (by omega) room most e (· ≠ .weights) True
    exact Walk.plays_vows h (fun _ => id) (show 1 < N by omega) rfl (plays_good x h (by decide) good)
end Graupel.Keygen.Links.Relay
