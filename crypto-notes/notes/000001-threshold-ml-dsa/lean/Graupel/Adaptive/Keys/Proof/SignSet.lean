import Graupel.Adaptive.Keys.Proof.SignPlan
import Graupel.Adaptive.Whole.Proof.SignSet
import Graupel.Proof.IdealKeygen.Draws
import Graupel.Proof.Tamper.Counts
open Common.Hop
/-! # After influenced keys: a good matrix, and new values at the ranked points -/
noncomputable section
namespace Graupel.Falls.Signer.Moved
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Sign.SetAt
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
open Graupel.Tamper (Named any lastL mm mb own_late profile_late)
open Graupel.IdealKeygen (sampled drawOn hostD box_late late_live late_on chance_map drawOn_via)
open Common (Game Layer Gains)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {Δ : Type} (gm : Δ → Holder → PMF Gamma) (C : Caps) (E : Engine) (rel : Bool)

/-- The holder with a new Γ. -/
def withGamma (k : Holder) (γ : Gamma) : Holder := { k with γ }
/-- The law of Γ at the change, and the state with the new Γ. -/
abbrev law {β σ : Type} (d : Δ) (s : State Holder β σ) : PMF Gamma := gm d s.1
abbrev turning {β σ : Type} (_ : Δ) (γ : Gamma) (s : State Holder β σ) : State Holder β σ := (withGamma s.1 γ, s.2)
/-- The law of Γ that a drift gives for a holder. -/
abbrev gammaOf {S} (D : Adaptive.After.Drift S) (d : D.Δ) (k : Holder) : PMF Gamma := D.gamma d k.s k.γ
/-- The games on fresh blocks, as games on their oracles. -/
def triedAt (m : Mode) (i : Bool) (ok : Mat → Prop := fun _ => True) : Game Given (Named (InReply C) Δ) Output :=
  drawOn Sign.Inner.dist ((fun k => (k.given, k, (.start, fun _ => none), .start)) <$> sample (holders E))
    (hosting C (Sign.code C E m) (closer C E i) (·.pk))
    (fun o s => (· && decide (ok s.1.pk.A)) <$> forges (Sign.code C E m s.1) s.1.pk rel o s.2) Call.isOra any (law gm) turning
theorem tried_drawn {S} (D : Adaptive.After.Drift S) (m i ok B) : Game.chance (Adaptive.After.tried rel D m i ok) B =
    Game.chance (sampled (tried caps engine rel m i ok) Call.isOra any false (law (gammaOf D)) turning) B :=
  chance_map (tried caps engine rel m i ok) _ _ (law (gammaOf D)) (fun _ s => withGamma s.1) (fun k s => (k, s.2)) B
theorem tried_at {S} (D : Adaptive.After.Drift S) (m i ok B) :
    Game.chance (Adaptive.After.tried rel D m i ok) B = (triedAt (gammaOf D) caps engine rel m i ok).chance B :=
  (tried_drawn ..).trans late_on
/-- The chance of a win for the holder k. -/
def worthAt (m : Mode) (i : Bool) (B : Given → Prog _ (Named (InReply C) Δ) Output) (k : Holder) : ℝ≥0∞ := lazy Sign.Inner.dist
  ((B k.given).serve (hostD (hosting C (Sign.code C E m) (closer C E i) (·.pk)) Call.isOra any (law gm) turning)
    (none, k, (.start, fun _ => none), .start) >>= fun r => lastL (fun o s => forges (Sign.code C E m s.1) s.1.pk rel o s.2) r.1 r.2)
  (fun _ => none) true
theorem tried_mean (m i ok B) : (triedAt gm C E rel m i ok).chance B =
    (avg (holders E) fun k => if ok k.pk.A then worthAt gm C E rel m i B k else 0).toReal := by
  rw [triedAt, drawOn, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))
  refine (congrArg (lazy Sign.Inner.dist · (fun _ => none) true) ((Boxed.serve_proj id (J := fun s => s.2.1.pk = k.pk)
    (f' := fun r => (· && decide (ok k.pk.A)) <$> lastL (fun o s => forges (Sign.code C E m s.1) s.1.pk rel o s.2) r.1 r.2)
    (fun x t j => ⟨id_map _, ?_⟩) (fun a t j => ?_) (B k.given) (none, k, (.start, fun _ => none), .start) rfl).trans
      (mb ..).symm)).trans ((lazy_stop ..).trans ?_)
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    exacts [Hops.Keygen.leaves_fmap (leaves_map _ fun _ => j), j, j, fun _ => j]
  · obtain ⟨_ | b, t⟩ := t
    · rfl
    refine (mm ..).trans (Eq.symm ((mm ..).trans (congrArg (· <$> _) (funext fun y => ?_))))
    rw [← j]; cases b <;> rfl
  · simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m i B) (ok : Mat → Prop) :
    (avg (holders E) fun k => if ok k.pk.A then worthAt gm C E rel m i B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [PMF.coe_le_one .., zero_le]
/-- A stop only lowers the chance. -/
theorem tried_drop (m i ok B) : (triedAt gm C E rel m i ok).chance B ≤ (triedAt gm C E rel m i).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top gm C E rel m i B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem tried_good (m i B) : (triedAt gm C E rel m i).chance B ≤ (triedAt gm C E rel m i Good).chance B + (eSmooth + eApart) := by
  have pos : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  have fin := mean_ne_top gm C E rel m i B Good
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos]
  refine le_of_le_of_eq (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_)
    (ENNReal.toReal_add fin ENNReal.ofReal_ne_top)
  refine le_trans ?_ (add_le_add le_rfl good_few)
  rw [chance_avg, ← Two.Sign.SetAt.avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : Good k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact PMF.coe_le_one ..

/-- The layer over the game that redraws values, with the draw of Γ. -/
def redrawing := sampled (toRedraw C E rel) Call.isOra any false (law gm) turning
theorem redraw_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((redrawing gm C E rel).run B) =
    (triedAt gm C E rel (mode new) false Good).chance B := by
  rw [Core.Anew.game_eq, redrawing, box_late (toRedraw C E rel) (law gm) turning, triedAt, ← drawOn_via (ν := Sign.Inner.dist)
    (ν' := laws Sign.Inner.dist fun _ : Bytes => unif Out) (fun z => back z <$> call (place z))
    fun p => tools.tables.1 _ _ _ _ Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toRedraw C E rel).host (Hop.under Sign.Inner.Ans (box C new)) x s) =
      (SetAt.down C g new s.2 (redrawHost C E x s.1)).map fun r => (r.1.1, r.1.2, r.2) :=
    (fixed_map ..).trans (congrArg _ (fixed_under ..))
  have last (g : SetAt.Table) (o) (s : (toRedraw C E rel).σ × ℕ × Cover) :
      fixed g (((toRedraw C E rel).last o s.1).serve (Hop.under Sign.Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (forges (setting C E s.1.1) s.1.1.pk rel o s.1.2)).map fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine late_live (Z := Both) (V := Both.Ans)
    (fun s : State Holder E.Block Cover => ((s.1, (s.2.1.1, ()), s.2.2), s.2.1.1.used.length, boxed new s.2.1.2))
    (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_) (fun g o t => ?_) (fun g x s bad r hr => ?_)
    (fun g x t bad r hr => ?_) (fun g o s bad => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · refine (host g x _).trans ?_
    rw [fixed_route]
    have old (y : Sign.Call Inner (Fin 8)) : (SetAt.down C g new (t.2.1.1.used.length, boxed new t.2.1.2)
        (noting C (setting C E) (·.pk) y (t.1, (t.2.1.1, ()), t.2.2))).map (fun r => (r.1.1, r.1.2, r.2)) =
        (fixed (merged g) (noting C (code C E (mode new)) (·.pk) y t)).map fun r =>
          (r.1, (r.2.1, (r.2.2.1.1, ()), r.2.2.2), r.2.2.1.1.used.length, boxed new r.2.2.1.2) := by
      refine (congrArg _ ((with_map ..).trans (congrArg _ (serve_eq C E new g good y t.2.1.1 t.2.1.2)))).trans ?_
      rw [noting, fixed_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    rcases x with z | x | x | x
    · rw [redrawHost, hosting_ora, hosting_ora]; exact old (.ora z)
    · rw [redrawHost, hosting_more, hosting_more]; exact old (.more x)
    · rw [redrawHost, hosting_moment, hosting_moment]; exact old (.use (.moment x))
    · rw [redrawHost, hosting_round, hosting_round, fixed_map]
      refine (congrArg _ ((with_map ..).trans (congrArg _ (down_round ..)))).trans ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (SetAt.forges_eq C E new g t.1 o (listed rel t.2) t.2.1.2 _)).trans ?_)
    rw [fixed_route, fixed_map, PMF.map_comp]; rfl
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :)
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (Eq.mp (congrArg (a ∈ PMF.support ·) (with_map ..)) ha)
    exact bad
  · rw [fixed_route] at hr; unfold hosting at hr; rw [fixed_map] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem redraw_calls (B) (n : ℕ) (b : ∀ i, Law.Calls (onBelow Call.isOra) (B i) n) (i) :
    Law.Calls isAsk ((redrawing gm C E rel).run B i) (n + Sign.own C) := by
  have prof : (toRedraw C E rel).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
    rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _ | _
    · exact ⟨SetAt.asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · exact ⟨SetAt.asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨SetAt.asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    all_goals cases hx
  have round (D stage x s) : Law.Calls asks ((real C E (R := Below.Ans) (fun z => call (Sum.inr z)) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine calls_layer (k := 1) (profile_late prof) (by decide) (own_late (L := toRedraw C E rel)
    (move := fun d s => (fun γ => (true, turning d γ s)) <$> sample (law gm d s)) (fun s => SetAt.left C E s.2.1.1) (fun _ k _ => ?_)
    (fun x s n hx h => ?_) (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_map.2 (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..))) B) b i
  · show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
    unfold Sign.own; omega
  rcases x with _ | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.more x) s.2.1.1 n nofun h))
  · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.use (.moment x)) s.2.1.1 n nofun h))
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) n.zero_le fun _ _ i => h.trans i))
theorem set_le (B) (n : ℕ) (b : ∀ i, Law.Calls (onBelow Call.isOra) (B i) n) : (triedAt gm C E rel .real false).chance B ≤
    (triedAt gm C E rel .set false).chance B + (eSmooth + eApart + (n + Sign.own C) * C.tries * eCell) := by
  have e : 0 ≤ eCell := by unfold eCell; positivity
  have := tools.redraws Bytes Pair Out ((redrawing gm C E rel).run B) (Gains.counted (n + Sign.own C)) C.tries eCell false e
    (by convert (Pass.meets _ _ _ _ _).1 _ _ (redraw_calls gm C E rel B n b) using 2 with x; cases x <;> rfl)
  rw [redraw_eq gm C E rel false, redraw_eq gm C E rel (!false)] at this
  simp only [Gains.counted, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Nat.cast_add] at this
  have a := near_le this (Sign.chance_nonneg ..) (add_nonneg (Sign.chance_nonneg ..) (by generalize eCell = a at *; positivity))
  have c := tried_good gm C E rel .real false B
  have d := tried_drop gm C E rel .set false Good B
  simp only [mode, Bool.not_false] at a
  linarith
omit gm C E rel in
theorem _root_.Graupel.Adaptive.After.hop8 : Adaptive.After.Hop8 := fun _ D rel B n b => by
  rw [tried_at, tried_at]; exact set_le (gammaOf D) caps engine rel B n b
end Graupel.Falls.Signer.Moved
