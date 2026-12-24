import Graupel.Turns.Whole.Proof.Opening.SignWins
open Common.Hop Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Proof.Signer
/-! # Graupel with tokens, the count at the opening: new values at the ranked points -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind.SetAt.Listed
export Graupel.Proof.Sign.Tokens.Listed (wins tried Hop7 Hop8 calls_wins)
section
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Game)
open Graupel (chance)
open Graupel.Proof.Hops.Core (avg_add avg_bind')
open scoped ENNReal
variable (C : Caps) (E : Engine)
/-- The chance that the caller wins against the holder k, with no stop. -/
def worth (m : Mode) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (run (code C E m k) C k.pk (wins (code C E m k) k.pk) (B k.given) (.start, fun _ => none)) (fun _ => none) true
theorem worth_le (m B k) : worth C E m B k ≤ 1 := PMF.coe_le_one ..
theorem tried_mean (m ok B) :
    (tried C E m ok).chance B = (avg (holders E) fun k => if ok k.pk.A then worth C E m B k else 0).toReal := by
  rw [tried, chance_mean]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  refine (congrArg (lazy Inner.dist · (fun _ => none) true) (_root_.map_bind (· && decide (ok k.pk.A))
    (Prog.serve _ (B k.given) _) fun r => wins (code C E m k) k.pk r.1 r.2).symm).trans ((lazy_stop ..).trans ?_)
  simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m B) (ok : Mat → Prop) : (avg (holders E) fun k => if ok k.pk.A then worth C E m B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [worth_le .., zero_le]
/-- A stop only lowers the chance. -/
theorem tried_drop (m ok B) : (tried C E m ok).chance B ≤ (tried C E m).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top C E m B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
/-- A stop costs at most its chance. -/
theorem tried_add (m B) {ok : Mat → Prop} {e : ℝ} (pos : 0 ≤ e) (few : chance (unif Mat) (¬ ok ·) ≤ .ofReal e) :
    (tried C E m).chance B ≤ (tried C E m ok).chance B + e := by
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos, ← ENNReal.toReal_add (mean_ne_top C E m B ok) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ne_top C E m B ok, ENNReal.ofReal_ne_top⟩) ?_
  refine le_trans ?_ (add_le_add le_rfl few)
  rw [chance_avg, ← avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : ok k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact worth_le ..
theorem hop7 : Hop7 := fun C E B =>
  tried_add C E .real B (by unfold eSmooth eApart; positivity) good_few
end
section
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Layer)
variable (C : Caps) (E : Engine)
attribute [local irreducible] least offsetPoint firstGood
def toRedraw : Layer Given InReply Output Unit (Redraw.Call.Reply (X := Bytes) (S := Pair) Out) Bool where
  σ := Holder × Tries E.Block × Unit
  Z := Inner
  V := Sign.Inner.Ans
  ν := Inner.dist
  first _ := (fun k => (k.given, k, .start, ())) <$> sample (holders E)
  host := hosting C (setting C E) (·.pk)
  last o s := (· && decide (Good s.1.pk.A)) <$> wins (setting C E s.1) s.1.pk o s.2
end
section
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_bind with_map with_pure)
variable (C : Caps) (E : Engine) (new : Bool)
attribute [local irreducible] least offsetPoint firstGood
variable (g : Table)
theorem wins_eq (k : Holder) (o) (t : Tries E.Block) (T : Cover) (n) :
    down C g new (n, Sign.SetAt.boxed new T) (wins (setting C E k) k.pk o (t, ())) =
      (fixed (merged g) (wins (code C E (mode new) k) k.pk o (t, T))).map (·, n, Sign.SetAt.boxed new T) :=
  Sign.Tokens.Listed.wins_eq (down C g new (n, Sign.SetAt.boxed new T)) (fun p => (fixed (merged g) p).map (·, n, Sign.SetAt.boxed new T))
    ((with_pure ..).trans (PMF.pure_map (·, n, Sign.SetAt.boxed new T) true).symm) (forges_eq C E new g k o t T n)
theorem chance_eq (T : Tools) (B) : (Redraw.game Out new C.tries eCell).chance ((toRedraw C E).run B) =
    (tried C E (mode new) Good).chance B := by
  rw [Core.Anew.game_eq, comp_on, tried, ← on_via (ν := Inner.dist) (ν' := laws Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => T.tables.1 _ _ _ _ Sign.SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : Table) (x s) : fixed g (Law.nest (toRedraw C E).host (Hop.under Sign.Inner.Ans (box C new)) x s) =
      (down C g new s.2 ((setting C E s.1.1).serve C s.1.1.pk x s.1.2)).map fun r => (r.1.1, (s.1.1, r.1.2), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans (PMF.map_comp ..))
  have host' (g : Table) (x s) : fixed g ((hosting C (code C E (mode new)) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((code C E (mode new) s.1).serve C s.1.pk x s.2)).map fun r => (r.1, s.1, r.2) :=
    (fixed_route ..).trans (fixed_map ..)
  have last (g : Table) (o) (s : (toRedraw C E).σ × ℕ × Cover) :
      fixed g (((toRedraw C E).last o s.1).serve (Hop.under Sign.Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (down C g new s.2 (wins (setting C E s.1.1) s.1.1.pk o s.1.2)).map fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := Both) (V := Sign.SetAt.Both.Ans) _ (proj E new) (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E new g good x t.2.1 t.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (wins_eq C E new g t.1 o t.2.1 t.2.2 _)).trans ?_)
    rw [fixed_route, fixed_map, PMF.map_comp]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
end
section
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Layer Gains onBelow)
variable (C : Caps) (E : Engine)
attribute [local irreducible] least offsetPoint firstGood
theorem profile : (toRedraw C E).Profile Sign.Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _
  · exact ⟨asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  · exact ⟨asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  all_goals cases hx
theorem owned (B) : (toRedraw C E).Own Sign.Call.isOra asks B (own C) := by
  refine own_of (toRedraw C E) _ _ (fun s => left C E s.2.1) _ (fun _ k _ => ?_)
    (fun x s n hx h => Law.spends_map.2 (serve_spends C E s.1 x s.2.1 n hx h))
    (fun o s => Law.calls_map.2 (calls_wins (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..)))) B
  show (C.tries - 0) * 35 + 6 ≤ own C - 0
  unfold own; omega
theorem near (T : Tools) (B) (v : Gains) (bounds : v.Bounds Sign.Call.isOra B) :
    Near ((tried C E .real Good).chance B) ((tried C E .set Good).chance B)
      (v.freshX 1 (own C) C.tries eCell) (v.freshE 1 (own C) C.tries eCell) := by
  have pass := (T.passes _ _ _ _ _ _ _ _ (toRedraw C E) Sign.Call.isOra isAsk _ (profile C E)).1
    ⟨((holders E).support_nonempty.some, .start, ())⟩ B v (own C) (owned C E B) bounds
  have := T.redraws Bytes Pair Out ((toRedraw C E).run B) (v.under (max · 1) (own C)) C.tries eCell false
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [chance_eq C E false T, chance_eq C E (!false) T] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
theorem hop8 : Hop8 := fun C E B v bounds =>
  chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (tried_drop C E .set _ B) _) le_rfl (near C E tools B v bounds)
end
end Graupel.Proof.Two.Sign.Blind.SetAt.Listed
namespace Graupel.Proof.Sign.Tokens.Listed
theorem hop7 : Hop7 := Two.Sign.Blind.SetAt.Listed.hop7
theorem hop8 : Hop8 := Two.Sign.Blind.SetAt.Listed.hop8
end Graupel.Proof.Sign.Tokens.Listed
