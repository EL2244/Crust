import Graupel.Adaptive.Whole.Proof.SignLabel
import Graupel.Proof.TwoSignSetCount
open Common.Hop
/-! # Graupel under adaptive corruption: new values at the ranked points -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Sign.SetAt
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_map)
open Common (Layer Gains)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (rel : Bool)

/-- The chance of a win for the holder k. -/
def worth (m : Mode) (i : Bool) (B : Given → Prog (Call Inner (Fin 8)) (InReply C) Output) (k : Holder) : ℝ≥0∞ :=
  lazy Sign.Inner.dist ((B k.given).serve (serve C (code C E m k) (closer C E i k) k.pk) ((.start, fun _ => none), .start) >>= fun r =>
    forges (code C E m k) k.pk rel r.1 r.2) (fun _ => none) true
theorem serve_hosting {Q Z α β γ ρ σ κ : Type} {R : Q → Type} {V : Z → Type} (code : κ → Code R V β γ ρ σ) (last : κ → Last C R)
    (key : κ → PK) (k : κ) (p : Prog (Call Z γ) (Call.Reply C V ρ) α) (s) :
    p.serve (hosting C code last key) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve (serve C (code k) (last k) (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q R) ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem tried_mean (m i ok B) : (tried C E rel m i ok).chance B =
    (avg (holders E) fun k => if ok k.pk.A then worth C E rel m i B k else 0).toReal := by
  rw [tried, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))
  refine (congrArg (lazy Sign.Inner.dist · (fun _ => none) true) (((congrArg (· >>= _) (serve_hosting ..)).trans
    (bind_map_left ..)).trans (_root_.map_bind (· && decide (ok k.pk.A))
    (Prog.serve _ (B k.given) _) fun r => forges (code C E m k) k.pk rel r.1 r.2).symm)).trans ((lazy_stop ..).trans ?_)
  simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m i B) (ok : Mat → Prop) :
    (avg (holders E) fun k => if ok k.pk.A then worth C E rel m i B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [PMF.coe_le_one .., zero_le]
/-- A stop only lowers the chance. -/
theorem tried_drop (m i ok B) : (tried C E rel m i ok).chance B ≤ (tried C E rel m i).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top C E rel m i B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem tried_good (m i B) : (tried C E rel m i).chance B ≤ (tried C E rel m i Good).chance B + (eSmooth + eApart) := by
  have pos : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  have fin := mean_ne_top C E rel m i B Good
  rw [tried_mean, tried_mean, ← ENNReal.toReal_ofReal pos]
  refine le_of_le_of_eq (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) ?_)
    (ENNReal.toReal_add fin ENNReal.ofReal_ne_top)
  refine le_trans ?_ (add_le_add le_rfl good_few)
  rw [chance_avg, ← Two.Sign.SetAt.avg_holders E, ← avg_add]
  refine avg_le_avg fun k _ => ?_
  by_cases h : Good k.pk.A
  · simp only [h, if_true]; exact le_self_add
  · simp only [h, if_true, if_false, not_false_eq_true, zero_add]; exact PMF.coe_le_one ..

/-- The layer over the game that redraws values. -/
def toRedraw : Layer Given (InReply C) Output Unit (Hop.Redraw.Call.Reply (X := Bytes) (S := Pair) Out) Bool where
  σ := State Holder E.Block Unit
  Z := Inner
  V := Sign.Inner.Ans
  ν := Sign.Inner.dist
  first _ := (fun k => (k.given, k, (.start, ()), .start)) <$> sample (holders E)
  host := hosting C (setting C E) (fun k => real C E (fun z => call (Sum.inr z)) k.D) (·.pk)
  last o s := (· && decide (Good s.1.pk.A)) <$> forges (setting C E s.1) s.1.pk rel o s.2
/-- The last round reads no value of H. -/
theorem round_plain (D stage x s) (G G' : (z : Inner) → z.Ans) (h : ∀ z, (∀ y, z ≠ .inl (.h y)) → G z = G' z) :
    fixed G ((real C E call D).serve stage x s) = fixed G' ((real C E call D).serve stage x s) := by
  refine fixed_round (fun τ j sd => ?_) (fun τ a l' => ?_) ..
  · exact congrArg PMF.pure (h (.inl (.hide τ j sd)) nofun)
  simp only [real, fixed_bind, Labels.fixed_each, Labels.fixed_sample, Labels.fixed_call]
  exact congrArg₂ _ (congrArg _ (funext fun j => congrArg PMF.pure (h _ nofun))) rfl
/-- The rules over the game that redraws values. -/
abbrev redrawHost := hosting C (setting C E) (fun k => real C E (R := Below.Ans) (fun z => call (Sum.inr z)) k.D) (·.pk)
theorem down_round (g : SetAt.Table) (new u D stage x s) :
    SetAt.down C g new u ((real C E (fun z => call (Sum.inr z)) D).serve stage x s) =
      (fixed (merged g) ((real C E call D).serve stage x s)).map (·, u) := by
  rw [real_round, round_plain C E D stage x s (merged g) (fun z => g (.inl z)), Lock.fixed_told]
  · exact Lock.with_via _ (g := fun z => g (.inl z)) (fun _ => Lock.with_call ..) _
  · rintro ((y | _) | _) h
    exacts [(h y rfl).elim, rfl, rfl]
theorem redraw_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((toRedraw C E rel).run B) =
    (tried C E rel (mode new) false Good).chance B := by
  rw [Core.Anew.game_eq, comp_on, tried, ← on_via (ν := Sign.Inner.dist) (ν' := laws Sign.Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => tools.tables.1 _ _ _ _ Both.Ans _ _ place back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toRedraw C E rel).host (Hop.under Sign.Inner.Ans (box C new)) x s) =
      (SetAt.down C g new s.2 (redrawHost C E x s.1)).map fun r => (r.1.1, r.1.2, r.2) :=
    (fixed_map ..).trans (congrArg _ (fixed_under ..))
  have last (g : SetAt.Table) (o) (s : (toRedraw C E rel).σ × ℕ × Cover) :
      fixed g (((toRedraw C E rel).last o s.1).serve (Hop.under Sign.Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (forges (setting C E s.1.1) s.1.1.pk rel o s.1.2)).map fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := Both) (V := Both.Ans) _
    (fun s : State Holder E.Block Cover => ((s.1, (s.2.1.1, ()), s.2.2), s.2.1.1.used.length, boxed new s.2.1.2))
    (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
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
    rw [redrawHost, hosting, SetAt.down, with_map] at ha
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact bad
  · rw [fixed_route, hosting, fixed_map] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem redraw_calls (B) (n : ℕ) (b : ∀ i, Law.Calls Call.isOra (B i) n) (i) :
    Law.Calls isAsk ((toRedraw C E rel).run B i) (n + Sign.own C) := by
  have prof : (toRedraw C E rel).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
    rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _ | _
    · exact ⟨SetAt.asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · exact ⟨SetAt.asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨SetAt.asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    all_goals cases hx
  have round (D stage x s) : Law.Calls asks ((real C E (R := Below.Ans) (fun z => call (Sum.inr z)) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine calls_layer (k := 1) prof (by decide) (own_of (toRedraw C E rel) _ _ (fun s => SetAt.left C E s.2.1.1) _ (fun _ k _ => ?_)
    (fun x s n hx h => ?_) (fun o s => Law.calls_map.2 (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..))) B) b i
  · show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
    unfold Sign.own; omega
  rcases x with _ | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.more x) s.2.1.1 n nofun h))
  · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.use (.moment x)) s.2.1.1 n nofun h))
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) n.zero_le fun _ _ i => h.trans i))
omit C E rel in
theorem hop8 : Hop8 := fun C E rel B n b => by
  have e : 0 ≤ eCell := by unfold eCell; positivity
  have := tools.redraws Bytes Pair Out ((toRedraw C E rel).run B) (Gains.counted (n + Sign.own C)) C.tries eCell false e
    (by convert (Pass.meets _ _ _ _ _).1 _ _ (redraw_calls C E rel B n b) using 2 with x; cases x <;> rfl)
  rw [redraw_eq C E rel false, redraw_eq C E rel (!false)] at this
  simp only [Gains.counted, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Nat.cast_add] at this
  have a := near_le this (Sign.chance_nonneg ..) (add_nonneg (Sign.chance_nonneg ..) (by generalize eCell = a at *; positivity))
  have c := tried_good C E rel .real false B
  have d := tried_drop C E rel .set false Good B
  simp only [mode, Bool.not_false] at a
  linarith
end Graupel.Falls.Signer
