import Graupel.Proof.Release.SignSet
import Graupel.Turns.Whole.Proof.Opening.SignSet
import Graupel.Turns.Whole.Proof.Pass.Counts
open Common.Hop
/-! # Graupel with tokens, the count at a pass: new values at the ranked points -/
noncomputable section
namespace Graupel.Turns.Whole.Pass.Ranked
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Sign.SetAt
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
open Graupel.Release (Freed noting read listed running noting_eq recorded_profile recorded_own)
open Graupel.Proof.Sign.Tokens.Listed (wins calls_wins)
open Graupel.Proof.Two.Sign.Blind.SetAt.Listed (wins_eq)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Two.Sign.Engine)

/-- The chance that the caller wins against the holder k, with no stop. -/
def worth (m : Mode) (B : Sign.Given → Prog (Sign.Call Inner (Fin 8)) InReply Sign.Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (running (code C E m k) C k.pk (fun o s => wins (code C E m k) k.pk o (listed s)) (B k.given)
    (.start, fun _ => none)) (fun _ => none) true
theorem tried_mean (m ok B) : (tried C E m ok).chance B =
    (avg (Two.Sign.holders E) fun k => if ok k.pk.A then worth C E m B k else 0).toReal := by
  rw [tried, Release.chance_mean]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  refine (congrArg (lazy Inner.dist · (fun _ => none) true) (_root_.map_bind (· && decide (ok k.pk.A))
    (Prog.serve _ (B k.given) _) fun r => wins (code C E m k) k.pk r.1 (listed r.2)).symm).trans ((lazy_stop ..).trans ?_)
  simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m B) (ok : Mat → Prop) :
    (avg (Two.Sign.holders E) fun k => if ok k.pk.A then worth C E m B k else 0) ≠ ⊤ :=
  top_of fun k => by split_ifs; exacts [PMF.coe_le_one .., zero_le]
/-- A stop only lowers the chance. -/
theorem tried_drop (m ok B) : (tried C E m ok).chance B ≤ (tried C E m).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top C E m B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem _root_.Graupel.Turns.Whole.Pass.hop7_holds : Hop7 := fun C E B => by
  have pos : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  have fin := mean_ne_top C E .real B Good
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos]
  refine le_of_le_of_eq (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_)
    (ENNReal.toReal_add fin ENNReal.ofReal_ne_top)
  refine le_trans ?_ (add_le_add le_rfl good_few)
  rw [chance_avg, ← Two.Sign.SetAt.avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : Good k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact PMF.coe_le_one ..

/-- The layer over the game that redraws values, with the record. -/
def toRedraw := Release.noted (Two.Sign.Blind.SetAt.Listed.toRedraw C E) id id
theorem redraw_eq (new : Bool) (T : Tools) (B) : (Redraw.game Out new C.tries eCell).chance ((toRedraw C E).run B) =
    (tried C E (mode new) Good).chance B := by
  rw [Core.Anew.game_eq, comp_on, tried, ← on_via (ν := Inner.dist) (ν' := laws Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => T.tables.1 _ _ _ _ Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toRedraw C E).host (Hop.under Inner.Ans (box C new)) x s) =
      (SetAt.down C g new s.2 ((setting C E s.1.1.1).serve C s.1.1.1.pk x s.1.1.2)).map fun r =>
        (r.1.1, ((s.1.1.1, r.1.2), s.1.2.next s.1.1.2.1 r.1.2.1 x), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans ((congrArg (SetAt.down C g new s.2) (noting_eq C (setting C E) (·.pk) x s.1)).trans
      (with_map ..)))).trans (PMF.map_comp ..))
  have host' (g : SetAt.Table) (x s) : fixed g ((noting C (code C E (mode new)) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((code C E (mode new) s.1.1).serve C s.1.1.pk x s.1.2)).map fun r =>
        (r.1, (s.1.1, r.2), s.2.next s.1.2.1 r.2.1 x) := by rw [fixed_route, noting_eq, fixed_map]
  have last (g : SetAt.Table) (o) (s : (toRedraw C E).σ × ℕ × Cover) :
      fixed g (((toRedraw C E).last o s.1).serve (Hop.under Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (wins (setting C E s.1.1.1) s.1.1.1.pk o (read s.1))).map fun r => r.1 && decide (Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := Both) (V := Both.Ans) _ (fun s => (((proj E new s.1).1, s.2), (proj E new s.1).2))
    (fun s => Good s.1.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E new g good x t.1.2.1 t.1.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (wins_eq C E new g t.1.1 o (read t).1 t.1.2.2 _)).trans ?_)
    rw [fixed_route, fixed_map, PMF.map_comp]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem redraw_own (B) : (toRedraw C E).Own Sign.Call.isOra SetAt.asks B (Sign.own C) := by
  refine recorded_own (L := Two.Sign.Blind.SetAt.Listed.toRedraw C E) (fun s => SetAt.left C E s.2.1) (fun _ k _ => ?_)
    (fun x s n hx h => Law.spends_map.2 (serve_spends C E s.1 x s.2.1 n hx h))
    (fun o s _ => Law.calls_map.2 (calls_wins (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..)))) B
  show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
  unfold Sign.own; omega
theorem _root_.Graupel.Turns.Whole.Pass.hop8_holds : Hop8 := fun C E B v bounds => by
  have pass := (tools.passes _ _ _ _ _ _ _ _ (toRedraw C E) Sign.Call.isOra isAsk _
    (recorded_profile (Two.Sign.Blind.SetAt.Listed.profile C E) fun _ _ _ _ => Freed.next_ora _ _ _)).1
    ⟨(((Two.Sign.holders E).support_nonempty.some, .start, ()), .start)⟩ B v (Sign.own C) (redraw_own C E B) bounds
  have := tools.redraws Bytes Pair Out ((toRedraw C E).run B) (v.under (max · 1) (Sign.own C)) C.tries eCell false
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [redraw_eq C E false tools, redraw_eq C E (!false) tools] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this
  exact chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (tried_drop C E .set _ B) _) le_rfl this
end Graupel.Turns.Whole.Pass.Ranked
