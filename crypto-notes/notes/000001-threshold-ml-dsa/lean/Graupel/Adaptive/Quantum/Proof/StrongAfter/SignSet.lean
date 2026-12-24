import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignBase
open Common.Hop
/-! # After influenced keys, with the record of picked points: new values at the ranked points, and the lock hides its centre -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed.Shifted
open Classical Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Adaptive.Strong (next pointed)
open Graupel.Falls.Signer.Steady (past past_layer someHolder own_steps)
open Graupel.Release (recorded_own)
open Graupel.Release.Marks (Points yields_beaten calls_beaten beaten_call)
open Graupel.Lock (with_map)
open Common (Layer Gains Game Sends onBelow)
open Graupel.Falls.Signer.Moved (withGamma gammaOf)
open Graupel.Tamper (any lastL mm mb own_late)
open Graupel.IdealKeygen (sampled drawOn hostD box_late late_live late_on drawOn_via bare_late late_drop alike_late chance_alike)
open scoped ENNReal
variable {Δ : Type} (gm : Δ → Holder → PMF Gamma) (C : Caps) (E : Engine) {v : Gains} {m : ℕ}

section
open Graupel.Proof.Sign.SetAt
open Graupel.Proof.Hops.Core (avg_add)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
/-- The chance of a win for the holder k. -/
def worthAt (m : Mode) (i : Bool) (B : Given → Prog _ (Tamper.Named (InReply C) Δ) Output) (k : Holder) : ℝ≥0∞ := lazy Sign.Inner.dist
  ((B k.given).serve (hostD (keeping C (code C E m) (closer C E i) (·.pk)) Call.isOra any (law gm) turning)
    (none, (k, (.start, fun _ => none), .start), .start) >>= fun r => lastL (ending (code C E m) (·.pk)) r.1 r.2) (fun _ => none) true
theorem tried_mean (m i ok B) : (triedAt gm C E m i ok).chance B =
    (avg (holders E) fun k => if ok k.pk.A then worthAt gm C E m i B k else 0).toReal := by
  rw [triedAt, drawOn, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_)))
  refine (congrArg (lazy Sign.Inner.dist · (fun _ => none) true) ((Boxed.serve_proj id (J := fun s => s.2.1.1.pk = k.pk)
    (f' := fun r => (· && decide (ok k.pk.A)) <$> lastL (ending (code C E m) (·.pk)) r.1 r.2)
    (fun x t j => ⟨id_map _, ?_⟩) (fun a t j => ?_) (B k.given) (none, (k, (.start, fun _ => none), .start), .start) rfl).trans
      (mb ..).symm)).trans ((lazy_stop ..).trans ?_)
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    exacts [Keygen.leaves_fmap (Keygen.leaves_fmap (leaves_map _ fun _ => j)), j, j, fun _ => j]
  · obtain ⟨_ | b, t⟩ := t
    · rfl
    refine (mm ..).trans (Eq.symm ((mm ..).trans (congrArg (· <$> _) (funext fun y => ?_))))
    rw [← j]; cases b <;> rfl
  · simp only [decide_eq_true_eq]; rfl
theorem mean_ne_top (m i B) (ok : Mat → Prop) : (avg (holders E) fun k => if ok k.pk.A then worthAt gm C E m i B k else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun k _ => ?_).trans (avg_const _ 1).le)
  split_ifs; exacts [PMF.coe_le_one .., zero_le]
theorem tried_drop (m i ok B) : (triedAt gm C E m i ok).chance B ≤ (triedAt gm C E m i).chance B := by
  rw [tried_mean, tried_mean]
  refine ENNReal.toReal_mono (mean_ne_top gm C E m i B fun _ => True) (avg_le_avg fun k _ => ?_)
  rw [if_pos trivial]; split_ifs; exacts [le_rfl, zero_le]
theorem tried_good (m i B) : (triedAt gm C E m i).chance B ≤ (triedAt gm C E m i Good).chance B + (eSmooth + eApart) := by
  have pos : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  have fin := mean_ne_top gm C E m i B Good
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
def redrawing := sampled (toRedraw C E) Call.isOra any false (law gm) turning
theorem redraw_eq (new : Bool) (B) : (Redraw.game Out new C.tries eCell).chance ((redrawing gm C E).run B) =
    (triedAt gm C E (mode new) false Good).chance B := by
  rw [Core.Anew.game_eq, redrawing, box_late (toRedraw C E) (law gm) turning, triedAt, ← drawOn_via (ν := Sign.Inner.dist)
    (ν' := laws Sign.Inner.dist fun _ : Bytes => unif Out) (fun z => SetAt.back z <$> call (SetAt.place z))
    fun p => tools.tables.1 _ _ _ _ Both.Ans _ _ SetAt.place SetAt.back p place_injective back_law]
  have host (g : SetAt.Table) (x s) : fixed g (Law.nest (toRedraw C E).host (Hop.under Sign.Inner.Ans (SetAt.box C new)) x s) =
      ((SetAt.down C g new s.2 (redrawHost C E x s.1.1)).map fun r => (r.1.1, r.1.2, r.2)).map fun r =>
        (r.1, (r.2.1, next s.1.2 s.1.1.1.pk.A s.1.1.2.1.1 r.2.1.2.1.1 x r.1), r.2.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))))
  have last (g : SetAt.Table) (o) (s : (toRedraw C E).σ × ℕ × Cover) :
      fixed g (((toRedraw C E).last o s.1).serve (Hop.under Sign.Inner.Ans (SetAt.box C new)) s.2 >>= fun r => second (pure r.1)) =
        (SetAt.down C g new s.2 (s.1.2.beaten ((setting C E s.1.1.1).hash ()) s.1.1.1.pk o)).map fun r => r.1 && decide (Good s.1.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine late_live (Z := Both) (V := Both.Ans)
    (fun s : State Holder E.Block Cover × Points => (((s.1.1, (s.1.2.1.1, ()), s.1.2.2), s.2), s.1.2.1.1.used.length, SetAt.boxed new s.1.2.1.2))
    (fun s => Good s.1.1.1.pk.A) (fun g => ?_) ?_
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => id
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · rintro g x ⟨t, p⟩ good
    refine (host g x _).trans ?_
    rw [fixed_route, keeping, fixed_map, PMF.map_comp (p := fixed _ _)]
    have step : (SetAt.down C g new (t.2.1.1.used.length, SetAt.boxed new t.2.1.2) (redrawHost C E x (t.1, (t.2.1.1, ()), t.2.2))).map
        (fun r => (r.1.1, r.1.2, r.2)) = (fixed (merged g) (hosting C (code C E (mode new)) (closer C E false) (·.pk) x t)).map fun r =>
          (r.1, (r.2.1, (r.2.2.1.1, ()), r.2.2.2), r.2.2.1.1.used.length, SetAt.boxed new r.2.2.1.2) := by
      have old (y : Sign.Call Inner (Fin 8)) : (SetAt.down C g new (t.2.1.1.used.length, SetAt.boxed new t.2.1.2)
          (noting C (setting C E) (·.pk) y (t.1, (t.2.1.1, ()), t.2.2))).map (fun r => (r.1.1, r.1.2, r.2)) =
          (fixed (merged g) (noting C (code C E (mode new)) (·.pk) y t)).map fun r =>
            (r.1, (r.2.1, (r.2.2.1.1, ()), r.2.2.2), r.2.2.1.1.used.length, SetAt.boxed new r.2.2.1.2) := by
        refine (congrArg _ ((with_map ..).trans (congrArg _ (serve_eq C E new g good y t.2.1.1 t.2.1.2)))).trans ?_
        rw [noting, fixed_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
      rcases x with z | x | x | x
      · rw [redrawHost, hosting_ora, hosting_ora]; exact old (.ora z)
      · rw [redrawHost, hosting_more, hosting_more]; exact old (.more x)
      · rw [redrawHost, hosting_moment, hosting_moment]; exact old (.use (.moment x))
      · rw [redrawHost, hosting_round, hosting_round, fixed_map]
        refine (congrArg _ ((with_map ..).trans (congrArg _ (down_round ..)))).trans ?_
        rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    exact (congrArg _ step).trans (PMF.map_comp ..)
  · refine (last g o _).trans ((congrArg _ (down_of C g new (yields_beaten _ _ (yields_hash C g new _) o))).trans ?_)
    rw [fixed_route, fixed_map, (yields_beaten _ _ (code_hash C E new _ t.1.1 t.1.2.1.2) o).fixed, PMF.pure_map, PMF.pure_map]
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :)
    obtain ⟨a, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (fun p : PMF _ => a ∈ p.support) (with_map ..)).mp hb)
    exact bad
  · rw [fixed_route, keeping, hosting, fixed_map, fixed_map] at hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha; exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
theorem hop8 {B} (p : Positive v) (g : (past v 0).Bounds (onBelow Call.isOra) B) (n : ℕ) : let w := past v n
    Common.Near ((triedAt gm C E .real false).chance B) ((triedAt gm C E .set false).chance B) (w.freshX 1 (Sign.own C) C.tries eCell)
      (w.freshE 1 (Sign.own C) C.tries eCell + (eSmooth + eApart)) := by
  have e : 0 ≤ eCell := by unfold eCell; positivity
  have prof : (Signer.toRedraw C E true).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
    rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _ | _
    · exact ⟨SetAt.asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · exact ⟨SetAt.asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨SetAt.asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    all_goals cases hx
  have round (D stage x s) : Law.Calls asks ((real C E (R := Below.Ans) (fun z => call (Sum.inr z)) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  have mine : (redrawing gm C E).Own (onBelow Call.isOra) (onBelow isAsk) B (Sign.own C) := by
    refine own_late (L := toRedraw C E) (move := fun d s => (fun γ => (true, turning d γ s)) <$> sample (law gm d s))
      (fun s => SetAt.left C E s.1.2.1.1) (fun _ k _ => ?_) (fun x s n hx h => Law.spends_map.2 ?_) (fun _ _ _ l _ _ => l)
      (fun o s => Law.calls_map.2 (Law.calls_mono (calls_beaten (d := 1) _ _ calls_hash o) (Nat.le_add_left ..))) B
    · show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
      unfold Sign.own; omega
    rcases x with _ | x | x | x
    · exact (hx rfl).elim
    · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1.1 (.more x) s.1.2.1.1 n nofun h))
    · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1.1 (.use (.moment x)) s.1.2.1.1 n nofun h))
    · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) n.zero_le fun _ _ i => h.trans i))
  have := tools.redraws Bytes Pair Out ((redrawing gm C E).run B) (past v (Sign.own C + n)) C.tries eCell false e
    (by convert past_layer (L := redrawing gm C E) (Tamper.profile_late (pointed_profile prof)) (none, (someHolder E, (.start, ()), .start), .start) mine g
          (Nat.le_add_right _ n) using 2 with x
        cases x <;> rfl)
  rw [redraw_eq gm C E false, redraw_eq gm C E (!false)] at this
  have c := tried_good gm C E .real false B
  have d := tried_drop gm C E .set false Good B
  have s : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  obtain ⟨x0, e0, -⟩ := p 1 (Sign.own C + n) C.tries eCell e
  simp only [mode, Bool.not_false, Gains.under, max_self, one_mul, zero_add] at this ⊢
  have near := join (chains.1 _ _ _ c) this (Sign.chance_nonneg ..) (Sign.chance_nonneg ..) s e0 x0
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) (by linarith) near
end

section
open Graupel.Lock Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Graupel.Proof.Two.Sign.Boxed (holders_anew)
/-- The layer over the games on the centre, with the draw of Γ. -/
def onBox := sampled (locking C E) Call.isOra any false (law gm) turning
variable {C E} {σ : Type}
/-- A game on the centre under the layer is a game on attempts. -/
theorem boxed_eq (start : PMF σ) (answer : Signer.Answer C E σ) (fix : Holder → σ → Holder) (i : Bool)
    (key : ∀ k s, (fix k s).pk = k.pk) (giv : ∀ k s, (fix k s).given = k.given)
    (same : ∀ k s, closer C E i (fix k s) = Signer.answered answer s) (alike : ∀ k s, quiet C E (fix k s) = quiet C E k)
    (anew : (start.bind fun s => (holders E).map (fix · s)) = holders E)
    (kept : ∀ d k s, gm d (fix k s) = gm d k) (turns : ∀ k γ s, fix (withGamma k γ) s = withGamma (fix k s) γ) (B) :
    (Centre.game (Sign.setup C E) start answer).chance ((onBox gm C E).run B) = (triedAt gm C E .set i).chance B := by
  have last : triedAt gm C E .set i = drawOn Sign.Inner.dist
      ((fun k => (k.given, (k, (.start, fun _ => none), .start), .start)) <$> sample (holders E))
      (keeping C (code C E .set) (closer C E i) (·.pk)) (ending (code C E .set) (·.pk)) Call.isOra any (law gm) turning := by
    simp only [triedAt, decide_true, Bool.and_true, id_map']
  have game : Centre.game (Sign.setup C E) start answer = .on Sign.Inner.dist ((fun s => ((), .start, s)) <$> sample start)
      (Signer.box answer).serve fun b _ => pure b := rfl
  rw [last, game]
  refine (bare_late (μ := law gm) (put := turning) _ _ (keeping C (picking C E) (fun _ => requesting C E) (·.pk))
    (ending (picking C E) (·.pk)) _ _).trans ?_
  refine late_drop (fun s => ((fix s.1.1.1 s.2.2, s.1.1.2), s.1.2))
    (fun s => Signer.Holds s.1.1.2.2.locked s.1.1.2.1.1.used.length s.1.1.2.1.1.stage s.2) ?_ ?_ ?_ (fun o s _ => ?_)
    fun d s j => ⟨(kept ..).symm, fun γ => ⟨congrArg (fun k => ((k, s.1.1.2), s.1.2)) (turns ..), j⟩⟩
  · have := (Alike.draw start fun s _ => Alike.map (holders E) (fix · s) fun k _ => .refl _).trans (Alike.split start _
      fun k => (.ret (k.given, (k, (Sign.Tries.start, fun _ => none), Strings.start), Points.start) :
        Prog Inner Sign.Inner.Ans (_ × State Holder E.Block Cover × Points))).symm
    simp only [anew, giv] at this
    exact this
  · exact fun _ _ => ⟨le_rfl, fun _ => ⟨fun _ => rfl, nofun⟩⟩
  · rintro x ⟨⟨s, p⟩, u⟩ j
    have step : (fun r => (r.1.1, fix r.1.2.1 r.2.2, r.1.2.2)) <$> (hosting C (picking C E) (fun _ => requesting C E) (·.pk) x s).serve
          (Boxed.down (Signer.box answer).serve) u = hosting C (code C E .set) (closer C E i) (·.pk) x (fix s.1 u.2, s.2) ∧
        Leaves (fun r => Signer.Holds r.1.2.2.2.locked r.1.2.2.1.1.used.length r.1.2.2.1.1.stage r.2)
          ((hosting C (picking C E) (fun _ => requesting C E) (·.pk) x s).serve (Boxed.down (Signer.box answer).serve) u) := by
      have old (y : Sign.Call Inner (Fin 8)) (eq : (code C E .set (fix s.1 u.2)).serve C s.1.pk y s.2.1 =
          (quiet C E (fix s.1 u.2)).serve C s.1.pk y s.2.1) :
          (fun r => (r.1.1, fix r.1.2.1 r.2.2, r.1.2.2)) <$> (noting C (picking C E) (·.pk) y s).serve (Boxed.down (Signer.box answer).serve) u =
            noting C (code C E .set) (·.pk) y (fix s.1 u.2, s.2) ∧
          Leaves (fun r => Signer.Holds r.1.2.2.2.locked r.1.2.2.1.1.used.length r.1.2.2.1.1.stage r.2)
            ((noting C (picking C E) (·.pk) y s).serve (Boxed.down (Signer.box answer).serve) u) := by
        obtain ⟨a, b⟩ := (picking_follows answer s.1 u.2 s.2.2.locked).serve (pk := s.1.pk) y s.2.1 u ⟨j, rfl⟩
        simp only [noting, Boxed.serve_map, Functor.map_map, key]
        refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
        rw [eq, alike, quiet, ← a, Functor.map_map]
        exact bind_congr_leaves b fun r e => congrArg (fun v => Prog.ret (r.1.1, fix s.1 v, r.1.2, s.2.2.note s.2.1.1 r.1.2.1 y)) e.2
      rcases x with z | x | x | x
      · rw [hosting_ora, hosting_ora]; exact old (.ora z) (set_ora ..)
      · rw [hosting_more, hosting_more]; exact old (.more x) (set_more ..)
      · rw [hosting_moment, hosting_moment]; exact old (.use (.moment x)) (set_moment ..)
      · obtain ⟨a, b⟩ := round_follows answer _ _ u x s.2.2 j
        simp only [hosting_round, Boxed.serve_map, Functor.map_map, same]
        refine ⟨?_, leaves_fmap (leaves_mono b fun r e => e.1)⟩
        rw [← a, Functor.map_map]
        exact bind_congr_leaves b fun r e => congrArg (fun v => Prog.ret (r.1.1, fix s.1 v, s.2.1, r.1.2)) e.2
    simp only [keeping, Boxed.serve_map, ← step.1, Functor.map_map, key]
    exact ⟨trivial, leaves_fmap step.2⟩
  · rw [ending, ending, beaten_call, beaten_call _ _ (hash := (code C E .set _).hash _),
      Boxed.serve_kept fun y => (picking_follows answer s.1.1.1 s.2.2 s.1.1.2.2.locked).hash _ y s.2, key, bind_map_left]
    exact bind_pure _
variable (C E)
theorem hop9 {B} (kept : ∀ d k s, gm d (withD k s) = gm d k) (h : 11 ≤ C.bits) (p : Positive v) (g : (past v 0).Bounds (onBelow Call.isOra) B)
    (s : Sends (onBelow Call.isOra) B m) : let w := past v (128 * m)
    Common.Near ((triedAt gm C E .set false).chance B) ((triedAt gm C E .set true).chance B) (2 * w.freshX 1 (Sign.own C) C.tries Lock.mass)
      (2 * w.freshE 1 (Sign.own C) C.tries Lock.mass + Centre.advantages (Sign.setup C E) ((onBox gm C E).run B)) := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (Signer.below C E z) 1 := calls_one _
  have mine : (onBox gm C E).Own (onBelow Call.isOra) (onBelow Centre.Call.isOracle) B (0 + 128 * m + 6) := by
    unfold onBox
    refine After.Steady.Low.own_moved (locking C E) (fun _ _ _ => trivial) (fun x s hx => Law.calls_map.2 (Law.calls_map.2 ?_))
      (fun o s => calls_beaten (d := 1) _ _ (fun y => calls_read s.1.2.1.2 u y) o) (fun _ _ => Law.calls_map.2 (calls_sample _)) s
    rcases x with z | x | x | x <;> refine Law.calls_map.2 ?_
    · exact (hx rfl).elim
    · exact Law.calls_mono (Law.calls_map.2 (calls_fresh ..)) (Nat.zero_le _)
    · exact Law.calls_mono (use_calls (c := picking C E s.1.1) (d := 1) (a := 1) (w := 3) (fun s y => calls_read s u y)
        (fun _ _ _ _ => trivial) (fun x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u _ x mu b _ _⟩) (fun _ _ => trivial)
        le_rfl _ (.moment x) _) (by omega)
    · exact calls_round (d := 1) (w := 0) (e := requesting C E) (fun _ _ _ => u _)
        (fun _ _ _ => Law.calls_map.2 (calls_call _ le_rfl)) ..
  have m0 : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have sum : C.tries + (35 * C.tries + C.blocks + 6 + 128 * m) = Sign.own C + 128 * m := by unfold Sign.own; omega
  obtain ⟨x0, e0, -⟩ := p 1 (Sign.own C + 128 * m) C.tries Lock.mass m0
  have := centre_hides_within (Sign.setup C E) (fits h) ((onBox gm C E).run B) (past v (35 * C.tries + C.blocks + 6 + 128 * m))
    (past_layer (L := onBox gm C E) (Tamper.profile_late (locking_profile C E)) (none, (someHolder E, (.start, fun _ => none), .start), .start) mine g
      (by omega))
  simp only [Gains.under, max_self, one_mul, sum] at this ⊢
  have := this x0 e0
  rwa [Centre.real, Centre.ideal, boxed_eq gm _ _ withD false (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) holders_anew kept (fun _ _ _ => rfl), boxed_eq gm _ _ (fun k _ => k) true (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => congrArg (Last.mk _) (funext₃ fun τ a l' => congrArg sample (by
      by_cases r : Opens a l'
      exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]))) (fun _ _ => rfl)
    (show ((pure () : PMF Unit).bind fun _ => _) = _ from (PMF.pure_bind ..).trans (PMF.map_id _)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)] at this
end
end Graupel.Falls.Signer.Pointed.Shifted
