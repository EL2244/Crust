import Graupel.Keygen.Links.Witness.Claims
/-! # Without the pads one message shows the second coin, and with them it does not -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole Store
open Graupel.Control (Sure sure_map)
open _root_.Graupel.Keygen.Links.Control
open Tapes (even unif_eq)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E}

theorem noPads_eq : noPads (Λ := Λ) = cutting (fun _ => False) False := funext fun x => by
  cases x <;> first | rfl | exact (if_neg not_false).symm
theorem handed_zero (pos : 0 < N) (w : Held) : handed N ∅ 0 w 0 = w := by
  have m : (0 : Party) ∈ honest N ∅ := mem_all.2 pos
  have e : lead N ∅ = 0 := by rw [lead, dif_pos ⟨0, m⟩]; exact le_antisymm (min'_le _ _ m) (Fin.zero_le _)
  simp only [handed, e, if_true, Pi.zero_apply, sum_const_zero, sub_zero]
namespace Walk
variable {W : Walk Λ} (h : W.Tied) {w : Held} {u : Stage Λ W.T W.N F}
include h
/-- Party 0 sends its share of the coin under its pad, and party 1 waits. -/
theorem plays_early (two : (1 : Party).val < W.N) (held : W.held 0 = W.d.whole)
    (run : W.Plays F w (upTo Λ W.T W.N F 1) u fun y u => y = (W.parts 1, W.said 24) ∧ W.At (W.log F) (W.spot 24) u) :
    W.Plays F w (earlyCoin Λ W.T W.N F) u fun ω u =>
      ω = W.d.coin 1 + (if W.pads then W.zero 0 25 (W.seat 25 0).hist else 0).2.1 ∧ (u.2.1.1 1).round = 24 := by
  refine run.bind ?_
  rintro _ u ⟨rfl, hu⟩
  dsimp only
  rw [sums_eq h (by decide) (by decide), sealed_eq h]
  refine Plays.map ((plays_order (i := 0) (m := W.spoken 25 0) (a := W.spot 25 0) hu (h.pos.trans_le h.room) (does_speak (s := W.seat 24 0) rfl
    (by decide : 24 ≠ 22) (cut_eq (ι := 24) (by decide) (by decide)) (moves h (ι := 24) (by decide) (by decide)) trivial trivial (by decide : 24 ≠ 31)
    fun w hw _ => speak_at rfl (speak_plain (s := W.seat 25 0) hw (.inr (.inl rfl))))).mono ?_)
  rintro _ u ⟨rfl, hu⟩
  refine ⟨?_, by rw [(hu.2 1 two).1, update_of_ne one_ne_zero]; rfl⟩
  have e (x y : Padded) : (used 25 (x + y)).2.1 = x.2.1 + y.2.1 := rfl
  refine (e _ _).trans (congrArg (· + _) ?_)
  rw [share_eq, held]; rfl
/-- If a bit is not 1, all parties stop. -/
theorem plays_stop (two : (1 : Party).val < W.N) (bit : W.d.made.bit ≠ 1) {keys} (hu : W.At (W.log F) W.start u) :
    W.Plays F w (begun W.T W.N F W.name W.past W.names keys 1) u fun _ u => (u.2.1.1 1).round = 0 := by
  refine (plays_orders (m := W.said 23) (A' := W.spot 23) hu (fun i l => by rw [said, if_pos l]; exact does_first h)
    fun _ l => if_neg l).bind ?_
  rintro _ u ⟨rfl, hu⟩
  refine Plays.bind (p := common Λ W.T W.N F (sums 23) ([], W.said 23)) (P := fun _ u => (u.2.1.1 1).round = 0) ?_ fun _ _ => id
  rw [common, sums_eq h (by decide) (by decide)]
  refine Plays.map ((plays_orders (m := fun _ => {}) (A' := fun i => ⟨{ W.seat 23 i with round := 0 }, none, none⟩) hu (fun i l =>
    does_stop (s := W.seat 23 i) rfl (by decide : 23 ≠ 22) (cut_eq (ι := 23) (by decide) (by decide))
      (moves h (ι := 23) (by decide) (by decide)) trivial fun c => bit (funext fun b => (bit_eq b).symm.trans (c b))) fun _ _ => rfl).mono fun _ _ e => ?_)
  rw [(e.2.2 1 two).1]
omit h in
theorem plays_stopped (run : W.Plays F w (upTo Λ W.T W.N F 1) u fun _ u => (u.2.1.1 1).round = 0) :
    W.Plays F w (earlyCoin Λ W.T W.N F) u fun _ u => (u.2.1.1 1).round = 0 :=
  run.bind fun _ _ hu => Plays.map ((plays_other 0 _).mono fun _ _ e => e 1 one_ne_zero ▸ hu)
end Walk

/-! ## The pads of party 0 in round 25 -/
local instance : Finite Lines := inferInstance
def padAt (h : Λ.Hist) (j : Party) : Spots Λ := .inr (.inl ((default, min 0 j, max 0 j), min 0 j, max 0 j, .pad 25 h))
theorem padAt_inj (h : Λ.Hist) : Injective (padAt h) := fun i j e => by
  have := congrArg (·.1.2.2) (Sum.inl.inj (Sum.inr.inj e))
  simpa using this
variable (T N) in
/-- The history of round 25. -/
def Seed.hist (x : Seed) : Λ.Hist := let ρ := Whole.Relay.plain x.d x.draws 0 0 x.pub 0 fun _ J => J
  (default, [.inr (.sums (ρ.rows T N ∅).1 ((ρ.rows T N ∅).2 + 0)), .inr (.opened (ρ.came T N ∅) (x.pub.coin 0))])
theorem even_apply (α : Type) [Finite α] [Nonempty α] (a : α) : even α a = (Nat.card α : ℝ≥0∞)⁻¹ :=
  (@unif_apply α (Fintype.ofFinite α) _ a).trans (by rw [Fintype.card_eq_nat_card])
/-- The part of the zero-share of party 0 that pads a coin, for the pads y. -/
def spread (N : ℕ) (y : Party → Padded) : Coin := (∑ j, signed 0 j (pick (Peer N 0) y j)).2.1
theorem spread_eq (K : Store Λ) (ι h) : (K.zero 0 ι h).2.1 = spread K.N fun j => (K.str 0 j (min 0 j, max 0 j, .pad ι h)).1 := by
  unfold spread; exact congrArg (fun y : Padded => y.2.1) (show K.zero 0 ι h = _ from rfl)
theorem pads_rare (two : (1 : Party).val < N) :
    mean (each 128 fun _ => even Lines) (fun a => ind (spread N (fun j => (a j).1) = 0)) ≤ .ofReal (1 / Checks.P' ^ 12) := by
  rw [mean_each_update _ 1, mean_comm]
  refine mean_le _ fun a _ => ?_
  have e (y : Lines) : ∑ j, signed 0 j (pick (Peer N 0) (fun j => (update a 1 y j).1) j) =
      y.1 + ∑ j ∈ univ.erase 1, signed 0 j (pick (Peer N 0) (fun j => (a j).1) j) := by
    rw [← add_sum_erase _ _ (mem_univ 1), signed, if_pos zero_lt_one, pick_pos (c := Peer N 0) ⟨two, one_ne_zero⟩, update_self]
    exact congrArg _ (sum_congr rfl fun j m => by simp only [pick, update_of_ne (ne_of_mem_erase m)])
  simp only [spread, e]
  generalize ∑ j ∈ univ.erase 1, signed 0 j (pick (Peer N 0) (fun j => (a j).1) j) = c
  refine ((Tapes.Even.fst.comp (Tapes.Even.snd.comp Tapes.Even.fst) : Tapes.Even fun y : Lines => y.1.2.1)
    fun ω => ind (ω + c.2.1 = 0)).trans_le (le_of_eq ?_)
  simp only [add_eq_zero_iff_eq_neg]
  rw [mean_ind_eq, even_apply, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul,
    one_div, ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.2 (by decide)) _), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  rfl
theorem noPads : NoPads := fun Λ T N E F two room most => by
  have one : (1 : Party).val < N := show 1 < N by omega
  constructor
  · rw [noPads_eq]
    refine trial_ge fun x _ g e good => ?_
    have h := x.tied (by omega) room most e (fun _ => False) False
    exact (Walk.plays_early h one (handed_zero (by omega) _) (plays_good x h (by decide) good)).mono fun _ _ e =>
      ⟨e.1.trans ((congrArg (fun y : Padded => _ + y.2.1) (if_neg not_false)).trans (add_zero _)), e.2⟩
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [← cutting_none, seeds_eq, ← overSeeds_const (.ofReal _)]
  refine overSeeds_mono fun x _ => ?_
  have free (j) : x.table (Λ := Λ) T N (padAt (x.hist T N) j) = none := by simp [Seed.table, showing, padAt, tapes_free]
  rw [worth_each law _ (even Lines) (padAt_inj (x.hist T N)) (fun _ => id) (fun _ _ => congrArg (mean · _) (unif_eq _)) free]
  refine le_trans (mean_mono _ fun a _ => worth_le _ _ fun g e => sure_map.2 ?_) (pads_rare one)
  obtain ⟨pads, e⟩ := e.plant (padAt_inj _) free
  have h := x.tied (by omega) room most e (fun _ => False) True
  by_cases bit : x.d.made.bit = 1
  · have := Walk.plays_early (F := F) h one (handed_zero (by omega) _) (plays_upTo x h (by decide) fun ι a b => by
      obtain rfl : ι = 23 := by omega
      exact Walk.fine_bits bit)
    refine Sure.mono this fun r e seen => ?_
    have zero := left_eq_add.1 (seen.1.symm.trans e.1)
    have hist : ((x.walk T N g (fun _ => False) True).seat 25 0).hist = x.hist T N := rfl
    have same : (fun j => ((x.walk T N g (fun _ => False) True).str 0 j (min 0 j, max 0 j, .pad 25 (x.hist T N))).1) = fun j => (a j).1 :=
      funext fun j => congrArg (fun y : Lines => y.1) (pads j)
    rw [if_pos (c := (x.walk T N g (fun _ => False) True).pads) trivial, hist] at zero
    rwa [spread_eq, same] at zero
  · have := Walk.plays_stopped (F := F) (w := x.d.whole) (plays_name (Walk.plays_stop (keys := 0) h one bit (Walk.waits true)))
    exact Sure.mono this fun r e seen => absurd (e.symm.trans seen.2) (by decide)
end Graupel.Keygen.Links.Relay
