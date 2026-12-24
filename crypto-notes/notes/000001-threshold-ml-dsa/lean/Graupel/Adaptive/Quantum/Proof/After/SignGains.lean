import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.SignChain
open Common.Hop
/-! # After influenced keys, below the ideal signer, with gains: blocks, ranked points and the lock's centre -/
noncomputable section
namespace Graupel.Adaptive.After.Steady.Low
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Common (Gains Layer Sends onBelow)
open Graupel.Proof.Hops (tools)
open Graupel.Falls.Signer.Steady (past past_layer past_positive own_steps someHolder rate_message)
open Graupel.Tamper (any profile_late profile_passing own_late weigh_widen)
open Graupel.IdealKeygen (alike_late chance_alike chance_map late_on)
variable {S : Source} (D : Drift S) (rel : Bool) {v : Gains} {m : ℕ}

/-- A layer that takes a change, whose answers to messages make at most k marked calls each. -/
theorem own_moved {I Q α I' Q' α' Δ : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {o no lost}
    {move : Δ → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)} {d : Q' ⊕ L.Z → Bool} {A} {a k b n : ℕ}
    (first : ∀ i, Law.Calls d (L.first i) a) (host : ∀ x s, ¬ o x → Law.Calls d (L.host x s) k)
    (last : ∀ y s, Law.Calls d (L.last y s) b) (moved : ∀ x s, Law.Calls d (move x s) k) (h : Sends (onBelow o) A n) :
    (Tamper.late L o no lost move).Own (onBelow o) d A (a + k * n + b) := by
  refine own_steps _ (fun i => Law.calls_map.2 (first i)) (fun x s hx => ?_) (fun y s => Tamper.calls_lastLate y s (last ..)) h
  rcases x with x | x <;> simp only [Tamper.late] <;> split_ifs
  exacts [Law.calls_map.2 (host _ _ hx), trivial, trivial, Law.calls_map.2 (moved ..)]

/-! ## The layers toCore, toInner and toStatic -/
theorem profile_core : (toCore D).Profile (onBelow (onBelow Signer.Call.isOra)) (onBelow Signer.Call.isOra) (max · 1) := by
  rintro ((x | _) | _) s hx <;> try cases hx
  have hx : x.isOra := hx
  rcases s with ⟨b, h, t⟩ | ⟨b, t⟩
  all_goals
    obtain ⟨f, e, u⟩ := Signer.Steady.profile_core caps engine x t hx
    refine ⟨f.via Tamper.widen, ?_, fun j => weigh_widen (u j)⟩
    have e' : (Tamper.wider (Signer.toCore caps engine) D.Δ).host x t = (·, t) <$> f.via Tamper.widen :=
      (congrArg (Prog.via Tamper.widen) e).trans (Common.via_map ..)
  · show _ <$> oracles _ x (h, t) = _
    rw [oracles, if_pos hx]
    exact (Functor.map_map ..).trans ((congrArg _ e').trans (Functor.map_map ..))
  · exact (congrArg _ e').trans (Functor.map_map ..)
theorem staged_message {C Δ Z γ : Type} (d s g : ℕ) (x : (Signer.Call Z γ ⊕ Δ) ⊕ C) (h : ¬ onBelow (onBelow Signer.Call.isOra) x) :
    rate (Signer.Call.rate d s g) g x ≤ max s g := by
  rcases x with (x | _) | _; exacts [rate_message d s g x h, le_max_right .., le_max_right ..]
theorem named_message {Δ Z γ : Type} (d s g k : ℕ) (l : k ≤ g) (x : Signer.Call Z γ ⊕ Δ) (h : ¬ onBelow Signer.Call.isOra x) :
    Sum.elim (Signer.Call.rate d s g) (fun _ => k) x ≤ max s g := by
  rcases x with x | _; exacts [rate_message d s g x h, l.trans (le_max_right ..)]
theorem marks_ora {Δ Z γ Y : Type} (y : (Signer.Call Z γ ⊕ Δ) ⊕ Y) :
    (onBelow (onBelow Signer.Call.isOra) y).toNat ≤ Whole.sided (Sum.elim (Signer.Call.rate 1 0 0) fun _ => 0) 0 y := by
  rcases y with ((_ | _ | _ | _ | _ | _) | _) | _ <;> exact le_rfl
theorem marks_message {Δ Z γ Y : Type} (y : (Signer.Call Z γ ⊕ Δ) ⊕ Y) :
    (onBelow (!onBelow Signer.Call.isOra ·) y).toNat ≤ Whole.sided (Sum.elim (Signer.Call.rate 0 1 1) fun _ => 1) 0 y := by
  rcases y with ((_ | _ | _ | _ | _ | _) | _) | _ <;> exact le_rfl
theorem through_core {B} (g : (past v 0).Bounds (onBelow (onBelow Signer.Call.isOra)) B) (s : Sends (onBelow (onBelow Signer.Call.isOra)) B m) :
    (past v 0).Bounds (onBelow Signer.Call.isOra) (tableless D B) ∧ Sends (onBelow Signer.Call.isOra) (tableless D B) m :=
  ⟨past_layer (profile_core D) (.inr (false, ⟨0, 0, 0, Classical.arbitrary _, Classical.arbitrary _⟩))
      ((pays_toCore D 1 0 0 0 zero_le_one).own (k := 0) s (staged_message 1 0 0) marks_ora le_rfl) g (by omega),
    (passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_core D)).2.1 B m
      ((pays_toCore D 0 1 1 0 le_rfl).own (k := 1) s (staged_message 0 1 1) marks_message (by omega))⟩
theorem profile_inner : (toInner D).Profile (onBelow Signer.Call.isOra) (onBelow Signer.Call.isOra) (max · 1) :=
  profile_passing (Signer.Steady.profile_inner caps)
theorem through_inner {B} (g : (past v 0).Bounds (onBelow Signer.Call.isOra) B) (s : Sends (onBelow Signer.Call.isOra) B m) :
    (past v 0).Bounds (onBelow Signer.Call.isOra) ((toInner D).run B) ∧ Sends (onBelow Signer.Call.isOra) ((toInner D).run B) m :=
  ⟨past_layer (profile_inner D) (none, fun _ => none)
      ((pays_toInner D 1 0 0 0 zero_le_one).own (k := 0) s (named_message 1 0 0 0 le_rfl) marks_ora le_rfl) g (by omega),
    (passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_inner D)).2.1 B m
      ((pays_toInner D 0 1 1 0 le_rfl).own (k := 1) s (named_message 0 1 1 1 le_rfl) marks_message (by omega))⟩
theorem profile_static : (toStatic D).Profile (onBelow Signer.Call.isOra) (onBelow Sign.Call.isOra) (max · 1) :=
  profile_passing (Signer.Steady.profile_late caps engine)
theorem through_static {B} (g : (past v 0).Bounds (onBelow Signer.Call.isOra) B) (s : Sends (onBelow Signer.Call.isOra) B m) :
    (past v (128 * m)).Bounds (onBelow Sign.Call.isOra) ((toStatic D).run B) :=
  past_layer (profile_static D) (none, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩)
    ((pays_toStatic D 1 0 0 0 0).own (k := 1) s (named_message 1 0 1 0 zero_le_one) (by
      rintro ((x | _) | e)
      · show x.isOra.toNat ≤ Whole.byMark _ 1 0 x
        unfold Whole.byMark; cases x.isOra <;> rfl
      · exact le_rfl
      · exact e.elim) le_rfl) g (by omega)

/-! ## The blocks become fresh -/
section
open Graupel.Proof.Sign.Labels Graupel.Falls.Signer Graupel.Falls.Signer.Moved
theorem hop12 {B} (p : Positive v) (g : (past v 0).Bounds (onBelow Signer.Call.isOra) B) (n : ℕ) : let w := past v n
    Common.Near (Game.chance (After.core rel D) B) (Game.chance (After.tried rel D .real false) ((After.toInner D).run B))
      (2 * w.freshX 1 (Sign.own caps) caps.blocks eTau + w.freshX 1 (Sign.own caps) caps.blocks eName)
      (2 * w.freshE 1 (Sign.own caps) caps.blocks eTau + w.freshE 1 (Sign.own caps) caps.blocks eName +
        Sign.gap (Sign.blocks engine.toEngine) ((After.toBlocks rel D).run B ())) := by
  have prof : (outside caps engine rel).Profile Signer.Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _ | _
    · exact ⟨inward z, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨call (Sum.inl (Sum.inl z)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  have mine : (outsideAt (gammaOf D) caps engine rel).Own (onBelow Signer.Call.isOra) (onBelow Sum.isLeft) B 0 := by
    refine own_late (L := outside caps engine rel)
      (move := fun d s => (fun γ => (true, Moved.seeded d γ s.1, s.2)) <$> sample (seededLaw (gammaOf D) d s.1)) (fun _ => 0)
      (fun _ _ _ _ _ => le_rfl) (fun x s n hx _ => ?_) (fun _ _ _ l _ _ => l) (fun _ _ => none ..) B
    rcases x with _ | x | u | u
    · exact (hx rfl).elim
    · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
    · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _))
    · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  have near := redraws_near caps.blocks tools (n := Sign.own caps) (by unfold Sign.own; omega)
    ((outsideAt (gammaOf D) caps engine rel).run B) (past v n) (past_positive p n)
    (past_layer (L := outsideAt (gammaOf D) caps engine rel) (profile_late prof) (.none, ((someHolder engine, Classical.arbitrary _), .start), .start) mine g n.zero_le)
  rw [← Moved.core_out, ← Moved.out_hybrid] at near
  have step : Sign.gap (Sign.blocks engine.toEngine) ((After.toBlocks rel D).run B ()) =
      |(hybridAt (gammaOf D) caps engine rel true).chance B - (hybridAt (gammaOf D) caps engine rel false).chance B| :=
    have a := alike_late (Signer.toBlocks caps engine rel) Signer.Call.isOra any false (seededLaw (gammaOf D)) (fun _ s => withGamma s.1.1)
      (fun k s => ((k, s.1.2), s.2)) B
    congrArg₂ (fun a b => |a - b|) ((chance_alike _ a).trans (Moved.blocks_eq (gammaOf D) caps engine rel true B).symm)
      ((chance_alike _ a).trans (Moved.blocks_eq (gammaOf D) caps engine rel false B).symm)
  have le := le_abs_self ((hybridAt (gammaOf D) caps engine rel true).chance B - (hybridAt (gammaOf D) caps engine rel false).chance B)
  have top : (hybridAt (gammaOf D) caps engine rel false).chance B =
      Game.chance (After.tried rel D .real false) ((After.toInner D).run B) :=
    (Moved.top_eq (gammaOf D) caps engine rel B).trans (tried_drawn ..).symm
  have free : Game.chance (After.core rel D) B = _ := (chance_map (Signer.core caps engine rel) _ _ (seededLaw (gammaOf D))
    (fun _ s => withGamma s.1.1) (fun k s => ((k, s.1.2), s.2)) B).trans (late_on (μ := seededLaw (gammaOf D)) (put := Moved.seeded))
  rw [← step, top] at le
  rw [free]
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl near
end

/-! ## New values at the ranked points -/
section
open Graupel.Proof.Sign.SetAt Graupel.Falls.Signer Graupel.Falls.Signer.Moved
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
theorem hop8 {B} (p : Positive v) (g : (past v 0).Bounds (onBelow Signer.Call.isOra) B) (n : ℕ) : let w := past v n
    Common.Near (Game.chance (After.tried rel D .real false) B) (Game.chance (After.tried rel D .set false) B)
      (w.freshX 1 (Sign.own caps) caps.tries eCell) (w.freshE 1 (Sign.own caps) caps.tries eCell + (eSmooth + eApart)) := by
  rw [tried_at, tried_at]
  generalize caps = C, engine = E, gammaOf D = gm at B g ⊢
  have e : 0 ≤ eCell := by unfold eCell; positivity
  have prof : (toRedraw C E rel).Profile Signer.Call.isOra isAsk (max · 1) := fun x s hx => by
    rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _ | _
    · exact ⟨SetAt.asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · exact ⟨SetAt.asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨SetAt.asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    all_goals cases hx
  have round (D stage x s) : Law.Calls asks ((Signer.real C E (R := Below.Ans) (fun z => call (Sum.inr z)) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  have mine : (redrawing gm C E rel).Own (onBelow Signer.Call.isOra) (onBelow isAsk) B (Sign.own C) := by
    refine own_late (L := toRedraw C E rel) (move := fun d s => (fun γ => (true, turning d γ s)) <$> sample (law gm d s))
      (fun s => SetAt.left C E s.2.1.1) (fun _ k _ => ?_) (fun x s n hx h => ?_) (fun _ _ _ l _ _ => l)
      (fun o s => Law.calls_map.2 (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..))) B
    · show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
      unfold Sign.own; omega
    rcases x with _ | x | x | x
    · exact (hx rfl).elim
    · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.more x) s.2.1.1 n nofun h))
    · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.use (.moment x)) s.2.1.1 n nofun h))
    · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) n.zero_le fun _ _ i => h.trans i))
  have := tools.redraws Bytes Pair Out ((redrawing gm C E rel).run B) (past v (Sign.own C + n)) C.tries eCell false e
    (by
      convert past_layer (L := redrawing gm C E rel) (profile_late prof) (none, someHolder E, (.start, ()), .start) mine g (Nat.le_add_right _ n) using 2 with x
      cases x <;> rfl)
  rw [Moved.redraw_eq gm C E rel false, Moved.redraw_eq gm C E rel (!false)] at this
  have c := Moved.tried_good gm C E rel .real false B
  have d := Moved.tried_drop gm C E rel .set false Good B
  have s : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  obtain ⟨x0, e0, -⟩ := p 1 (Sign.own C + n) C.tries eCell e
  simp only [mode, Bool.not_false, Gains.under, max_self, one_mul, zero_add] at this ⊢
  have near := join (chains.1 _ _ _ c) this (Sign.chance_nonneg ..) (Sign.chance_nonneg ..) s e0 x0
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) (by linarith) near
end

/-! ## The lock hides its centre -/
section
open Graupel.Lock Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen Graupel.Adaptive.After.Locks
open Graupel.Proof.Two.Sign.Boxed (holders_anew)
theorem lock_near {Δ : Type} {C : Sign.Caps} {E : Two.Sign.Engine} (gamma : Δ → Pair → Gamma → PMF Gamma) {B} (h : 11 ≤ C.bits) (p : Positive v)
    (g : (past v 0).Bounds (onBelow Signer.Call.isOra) B) (s : Sends (onBelow Signer.Call.isOra) B m) : let w := past v (128 * m)
    Common.Near (Game.chance (setAt C E rel gamma false) B) (Game.chance (setAt C E rel gamma true) B)
      (2 * w.freshX 1 (Sign.own C) C.tries Lock.mass)
      (2 * w.freshE 1 (Sign.own C) C.tries Lock.mass + Centre.advantages (Sign.setup C E) ((onBox C E rel gamma).run B)) := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (Signer.below C E z) 1 := calls_one _
  have prof : (Signer.toLock C E rel).Profile Signer.Call.isOra Centre.Call.isOracle (max · 1) := fun x s hx => by
    rcases x with z | _ | _ | _
    · exact ⟨Sign.reading (Signer.below C E) s.2.1.2 z, (Functor.map_map ..).trans (Functor.map_map ..), fun _ =>
        weigh_reading _ (fun _ => weigh_below rfl (le_max_left ..)) z⟩
    all_goals cases hx
  have mine : (onBox C E rel gamma).Own (onBelow Signer.Call.isOra) (onBelow Centre.Call.isOracle) B (0 + 128 * m + 6) := by
    unfold onBox
    refine own_moved (Signer.toLock C E rel) (fun _ _ _ => trivial) (fun x s hx => Law.calls_map.2 ?_)
      (fun o s => Boxed.calls_forges (d := 1) (c := Signer.picking C E s.1) (fun s y => calls_read s u y) ..)
      (fun _ _ => Law.calls_map.2 (calls_sample _)) s
    rcases x with z | x | x | x <;> refine Law.calls_map.2 ?_
    · exact (hx rfl).elim
    · exact Law.calls_mono (Law.calls_map.2 (calls_fresh ..)) (Nat.zero_le _)
    · exact Law.calls_mono (use_calls (c := Signer.picking C E s.1) (d := 1) (a := 1) (w := 3) (fun s y => calls_read s u y)
        (fun _ _ _ _ => trivial) (fun x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u _ x mu b _ _⟩) (fun _ _ => trivial)
        le_rfl _ (.moment x) _) (by omega)
    · exact calls_round (d := 1) (w := 0) (e := Signer.requesting C E) (fun _ _ _ => u _)
        (fun _ _ _ => Law.calls_map.2 (calls_call _ le_rfl)) ..
  have m0 : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have sum : C.tries + (35 * C.tries + C.blocks + 6 + 128 * m) = Sign.own C + 128 * m := by unfold Sign.own; omega
  obtain ⟨x0, e0, -⟩ := p 1 (Sign.own C + 128 * m) C.tries Lock.mass m0
  have := centre_hides_within (Sign.setup C E) (fits h) ((onBox C E rel gamma).run B) (past v (35 * C.tries + C.blocks + 6 + 128 * m))
    (past_layer (L := onBox C E rel gamma) (profile_late prof) (none, someHolder E, (.start, fun _ => none), .start) mine g (by omega))
  simp only [Gains.under, max_self, one_mul, sum] at this ⊢
  have := this x0 e0
  rwa [Centre.real, Centre.ideal, Locks.boxed_eq rel gamma _ _ withD false (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) holders_anew (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl), Locks.boxed_eq rel gamma _ _ (fun k _ => k) true
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => congrArg (Signer.Last.mk _) (funext₃ fun τ a l' => congrArg sample (by
      by_cases r : Signer.Opens a l'
      exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]))) (fun _ _ => rfl)
    (show ((pure () : PMF Unit).bind fun _ => _) = _ from (PMF.pure_bind ..).trans (PMF.map_id _)) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl)] at this
end
end Graupel.Adaptive.After.Steady.Low
