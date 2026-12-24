import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.Table
/-! # The ideal ring on coins that are drawn at the start -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Loose
open Classical Common Function Shared.Games Moulin.Proof Common.Hop
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
open MoulinHelped.Adaptive.OnBytes.Linking (RingCaller RingFair)
open Common.Hop.Key (lv lv_ret lv_draw lv_now lv_coin lv_cell lv_le_one avg_cell avg_redraw avg_comm avg_mono avg_add lazy_end)
open scoped ENNReal
variable {G : Setup} {k : Kit G}

abbrev Caller' (G : Setup) := Prog (RingCall G) RingCall.Reply Bool
abbrev flat {Z : Type} : (z : Z) → PMF Stream := fun _ => unif Stream
abbrev won {σ : Type} : Bool → σ → ℝ≥0∞ := fun a _ => indB a
def cap (sd : Party G → Dig) (e : Spot k) (m : MoulinMajority.Coins) : Capsule G := let y := k.K.enc (k.K.gen (sd e.1.1.2)).1 m
  ⟨e.1.1.1, e.1.1.2, y.1, List.ofFn y.2, List.ofFn m⟩
def uses (s : Ring G) (p : Party G × Party G) : ℕ := s.made.countP fun c => c.sender = p.1 ∧ c.host = p.2
def spot {s : Ring G} {g h : Party G} (c : s.May k g h) : Spot k := (⟨(g, h), c.1⟩, ⟨uses s (g, h), c.2.2.2.2⟩)
def grown (s : Ring G) (e : Spot k) (m : MoulinMajority.Coins) : Ring G := { s with made := s.made ++ [cap s.seeds e m] }
/-- The ideal ring, where Encaps reads the coins of the next place. -/
def mid (z : Spot k → MoulinMajority.Coins) : (x : RingCall G) → Ring G → Prog PairPoint (fun _ => Stream) (x.Reply × Ring G)
  | .enc g h _, s => if c : s.May k g h then .ret (some ((cap s.seeds (spot c) (z (spot c))).ct, s.made.length), grown s (spot c) (z (spot c)))
      else .ret (none, s)
  | x, s => Ring.answer k true x s
def Used (s : Ring G) (e : Spot k) : Prop := e.2.val < uses s e.1.1
def theirsAt (k : Kit G) (s : Ring G) (h : Party G) (ct y : Bytes) : PairPoint :=
  (s.made.findIdx? fun c => true ∧ c.host = h ∧ c.ct = ct).elim (s.point true (s.decaps k h ct) y) (s.under true · y)
theorem theirs_eq (s : Ring G) (h : Party G) (ct y : Bytes) : ∃ t, Ring.answer k true (.theirs h ct y) s =
    .ask (theirsAt k s h ct y) fun u => .ret (u, { s with tried := t }) := by
  unfold Ring.answer Ring.step theirsAt
  dsimp only
  cases s.made.findIdx? fun c => true ∧ c.host = h ∧ c.ct = ct <;> exact ⟨_, rfl⟩
theorem uses_grown (s : Ring G) (e : Spot k) (m p) : uses (grown s e m) p = uses s p + if e.1.1 = p then 1 else 0 := by
  simp only [uses, grown, List.countP_append, List.countP_cons, List.countP_nil, cap, Prod.ext_iff, decide_eq_true_eq, zero_add]
theorem cell_congr {Z : Type} {c : Z} {T} {F F' : Stream → Tab (fun _ : Z => Stream) → ℝ≥0∞} (h : ∀ u T, F u T = F' u T) :
    Key.cell flat c T F = Key.cell flat c T F' := by rw [show F = F' from funext₂ h]
theorem mid_congr {z z' : Spot k → MoulinMajority.Coins} (p : Caller' G) : ∀ s T, (∀ e, ¬ Used s e → z e = z' e) →
    lv flat (mid z) won p s T = lv flat (mid z') won p s T := by
  induction p with
  | ret a => exact fun s T _ => (lv_ret a).trans (lv_ret a).symm
  | draw q f ih => intro s T h; rw [lv_draw, lv_draw]; exact congrArg _ (funext fun b => ih b s T h)
  | ask x f ih =>
    intro s T h
    cases x with
    | ask key y => rw [lv_cell f rfl, lv_cell f rfl]; exact cell_congr fun u T => ih u s T h
    | mine n y => rw [lv_cell f rfl, lv_cell f rfl]; exact cell_congr fun u T => ih u s T h
    | theirs g ct y =>
      obtain ⟨t, e⟩ := theirs_eq (k := k) s g ct y
      rw [lv_cell (h := mid z) f e, lv_cell (h := mid z') f e]; exact cell_congr fun u T => ih u _ T h
    | fall g => rw [lv_now f rfl, lv_now f rfl]; exact ih _ _ T h
    | enc g g' c =>
      by_cases m : s.May k g g'
      · rw [lv_now (h := mid z) f (dif_pos m), lv_now (h := mid z') f (dif_pos m), h (spot m) (lt_irrefl _)]
        exact ih _ _ T fun e u => h e fun v => u (by unfold Used at *; rw [uses_grown]; omega)
      · rw [lv_now (h := mid z) f (dif_neg m), lv_now (h := mid z') f (dif_neg m)]; exact ih _ s T h
theorem redraw (e : Spot k) (F : (Spot k → MoulinMajority.Coins) → ℝ≥0∞) : avg (unif (Spot k → MoulinMajority.Coins)) F =
    avg (unif MoulinMajority.Coins) fun n => avg (unif (Spot k → MoulinMajority.Coins)) fun f => F (update f e n) := by
  convert avg_redraw e F
/-- Coins may be drawn at their use. -/
theorem late (len : ∀ y m, (k.K.enc y m).1.length = 1568) (p : Caller' G) : ∀ l s T, RingFair l p →
    avg (unif (Spot k → MoulinMajority.Coins)) (fun z => lv flat (mid z) won p s T) = lv flat (Ring.answer k true) won p s T := by
  induction p with
  | ret a => intro l s T _; simp only [lv_ret]; exact Key.avg_const ..
  | draw q f ih =>
    intro l s T h; simp only [lv_draw]; rw [avg_comm]
    exact le_antisymm (avg_le_avg fun b m => (ih b l s T (h b m)).le) (avg_le_avg fun b m => (ih b l s T (h b m)).ge)
  | ask x f ih =>
    intro l s T h
    have read {c : PairPoint} {s' : Ring G} (f : Stream → Caller' G) (ih : ∀ u T, avg (unif (Spot k → MoulinMajority.Coins))
        (fun z => lv flat (mid z) won (f u) s' T) = lv flat (Ring.answer k true) won (f u) s' T) :
        avg (unif (Spot k → MoulinMajority.Coins)) (fun z => Key.cell flat c T fun u T => lv flat (mid z) won (f u) s' T) =
          Key.cell flat c T fun u T => lv flat (Ring.answer k true) won (f u) s' T := (avg_cell ..).trans (cell_congr ih)
    cases x with
    | ask key y => refine (congrArg _ (funext fun z => lv_cell (h := mid z) f rfl)).trans ?_; rw [lv_cell f rfl]
                   exact read f fun u T => ih u _ s T (h.2 u trivial)
    | mine n y => refine (congrArg _ (funext fun z => lv_cell (h := mid z) f rfl)).trans ?_; rw [lv_cell f rfl]
                  exact read f fun u T => ih u _ s T (h.2 u trivial)
    | theirs g ct y =>
      obtain ⟨t, e⟩ := theirs_eq (k := k) s g ct y
      refine (congrArg _ (funext fun z => lv_cell (h := mid z) f e)).trans ?_; rw [lv_cell f e]
      exact read f fun u T => ih u _ _ T (h.2 u trivial)
    | fall g => refine (congrArg _ (funext fun z => lv_now (h := mid z) f rfl)).trans ?_; rw [lv_now f rfl]
                exact ih _ _ _ T (h.2 _ trivial)
    | enc g g' c =>
      obtain rfl : c = none := h.1
      by_cases m : s.May k g g'
      · have e : Ring.answer k true (.enc g g' none) s = .draw (unif MoulinMajority.Coins) fun b =>
            .ret (some ((cap s.seeds (spot m) b).ct, s.made.length), grown s (spot m) b) := by
          simp only [Ring.answer, Ring.step, if_pos m]; rfl
        refine (congrArg _ (funext fun z => lv_now (h := mid z) f (dif_pos m))).trans ?_
        rw [lv_coin f e, redraw (spot m)]
        refine congrArg _ (funext fun b => ?_)
        simp only [update_self]
        rw [← ih _ _ (grown s (spot m) b) T (h.2 _ fun y u => by cases u; exact len ..)]
        refine congrArg _ (funext fun z => mid_congr _ _ _ fun e u => update_of_ne (fun v => u ?_) ..)
        subst v; unfold Used; rw [uses_grown, if_pos rfl]; exact Nat.lt_succ_self _
      · have e : Ring.answer k true (.enc g g' none) s = .ret (none, s) := by simp only [Ring.answer, Ring.step, if_neg m]; rfl
        refine (congrArg _ (funext fun z => lv_now (h := mid z) f (dif_neg m))).trans ?_
        rw [lv_now f e]; exact ih _ _ s T (h.2 _ nofun)
end MoulinHelped.Adaptive.OnBytes.Superposed.Loose
