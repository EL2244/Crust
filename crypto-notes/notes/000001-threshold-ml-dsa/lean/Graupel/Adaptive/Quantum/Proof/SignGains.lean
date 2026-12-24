import Graupel.Adaptive.Quantum.Proof.Plan
open Common.Hop
/-! # Below the ideal signer, with gains: blocks, ranked points and the lock's centre -/
noncomputable section
namespace Graupel.Falls.Signer.Steady
open Classical Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Common (Gains Layer Sends onBelow)
open Graupel.Proof.Hops (tools)

/-! ## Gains through layers that forward a call or make one private call -/
/-- The gains behind such layers with n calls of their own. -/
abbrev past (v : Gains) (n : ℕ) : Gains := v.under (max · 1) n
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {A : I → Prog Q R α} {v : Gains}
  {a b : ℕ}
theorem past_more (h : (past v a).Bounds o A) (l : a ≤ b) : (past v b).Bounds o A := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
  have := under_mono (c' := id) (n₀' := c) h fun _ => le_rfl
  simp only [Gains.under, id] at this ⊢
  simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
theorem past_layer {L : Layer I R α I' R' α'} (p : L.Profile o o' (max · 1)) (s : L.σ) (own : L.Own o (onBelow o') A a)
    (h : (past v 0).Bounds o A) (l : a ≤ b) : (past v b).Bounds o' (L.run A) := by
  have := (passes _ _ _ _ _ _ _ _ L o o' _ p).1 ⟨s⟩ A _ a own h
  simp only [Gains.under, mul_zero, add_zero, max_eq_left (le_max_right _ 1)] at this
  exact past_more (a := a) this l
theorem past_positive (p : Positive v) (n) : Positive (past v n) := fun _ _ _ _ u => p _ _ _ _ u
/-- A layer whose first step, answers to messages and last step make at most a, k and b marked calls. -/
theorem own_steps (L : Layer I R α I' R' α') {d : Q' ⊕ L.Z → Bool} {k n : ℕ} (first : ∀ i, Law.Calls d (L.first i) a)
    (host : ∀ x s, ¬ o x → Law.Calls d (L.host x s) k) (last : ∀ y s, Law.Calls d (L.last y s) b) (h : Sends o A n) :
    L.Own o d A (a + k * n + b) :=
  (Pass.owns _ _ _ _ _ _ _ _ L o _ A n h).2.1 (fun _ j => k * j + b) _
    ⟨fun i => Law.spends_of_calls (first i) (by omega) fun _ _ u => by omega,
      fun x t j e => Law.spends_of_calls (host x t e) (by rw [Nat.mul_succ]; omega) fun _ _ u => by rw [Nat.mul_succ] at u; omega,
      fun y t j => Law.calls_mono (last y t) (by omega)⟩
end
variable (C : Caps) (E : Engine) (rel : Bool) {v : Gains} {m : ℕ}
/-- Some holder of the keys. -/
def someHolder : Holder := (holders E).support_nonempty.some

/-! ## The layers toCore, toInner and late -/
theorem profile_core : (toCore C E).Profile Call.isOra Call.isOra (max · 1) := fun x s hx => by
  rcases x with (z | z) | _ | _ | _
  · exact ⟨call (Sum.inl (Call.ora z)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨_, rfl, fun _ => weigh_plant s (fun z => weigh_side z (le_max_right ..)) z⟩
  all_goals cases hx
theorem profile_inner : (toInner C).Profile Call.isOra Call.isOra (max · 1) := fun x s hx => by
  rcases x with (z | z) | _ | _ | _
  · exact ⟨call (Sum.inl (Call.ora z)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨_, rfl, fun _ => weigh_marks s (fun z => weigh_side z (le_max_right ..)) z⟩
  all_goals cases hx
theorem profile_late : (late C E).Profile Call.isOra Sign.Call.isOra (max · 1) := fun x s hx => by
  have pass (z : Inner) (k) : Weigh Sign.Call.isOra k (call (Sum.inl (Sign.Call.ora z)) :
    Prog (Sign.Call Inner (Fin 8) ⊕ Empty) (Two Sign.InReply Nothing) _) (max k 1) := weigh_below rfl (le_max_left ..)
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _ | _
  · exact ⟨_, rfl, pass _⟩
  · simp only [late]
    split
    · split
      exacts [⟨.ret _, rfl, fun _ => trivial⟩, ⟨_, rfl, pass _⟩]
    · exact ⟨_, rfl, pass _⟩
  · exact ⟨_, rfl, pass _⟩
  all_goals cases hx
theorem rate_message {Z γ : Type} (d s g : ℕ) (x : Call Z γ) (h : ¬ x.isOra) : x.rate d s g ≤ max s g := by
  rcases x with _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl h | simp [Call.rate]
theorem marks_ora {Z γ Y : Type} (y : Call Z γ ⊕ Y) : (onBelow Call.isOra y).toNat ≤ Whole.sided (Call.rate 1 0 0) 0 y := by
  rcases y with (_ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
theorem marks_message {Z γ Y : Type} (y : Call Z γ ⊕ Y) : (onBelow (!Call.isOra ·) y).toNat ≤ Whole.sided (Call.rate 0 1 1) 0 y := by
  rcases y with (_ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
theorem through_core {B} (g : (past v 0).Bounds Call.isOra B) (s : Sends Call.isOra B m) :
    (past v 0).Bounds Call.isOra ((toCore C E).run B) ∧ Sends Call.isOra ((toCore C E).run B) m :=
  ⟨past_layer (profile_core C E) ⟨0, 0, 0, Classical.arbitrary _, Classical.arbitrary _⟩
      ((pays_core C E 1 0 0 0 zero_le_one).own (k := 0) s (rate_message 1 0 0) marks_ora le_rfl) g (by omega),
    (passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_core C E)).2.1 B m
      ((pays_core C E 0 1 1 0 le_rfl).own (k := 1) s (rate_message 0 1 1) marks_message (by omega))⟩
theorem through_inner {B} (g : (past v 0).Bounds Call.isOra B) (s : Sends Call.isOra B m) :
    (past v 0).Bounds Call.isOra ((toInner C).run B) ∧ Sends Call.isOra ((toInner C).run B) m :=
  ⟨past_layer (profile_inner C) (fun _ => none)
      ((pays_inner C 1 0 0 0 zero_le_one).own (k := 0) s (rate_message 1 0 0) marks_ora le_rfl) g (by omega),
    (passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_inner C)).2.1 B m
      ((pays_inner C 0 1 1 0 le_rfl).own (k := 1) s (rate_message 0 1 1) marks_message (by omega))⟩
theorem through_late {B} (g : (past v 0).Bounds Call.isOra B) (s : Sends Call.isOra B m) :
    (past v (128 * m)).Bounds Sign.Call.isOra ((late C E).run B) :=
  past_layer (profile_late C E) ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩
    ((pays_late C E 1 0 0 0).own (k := 1) s (rate_message 1 0 1)
      (by rintro (x | e); exacts [by unfold Whole.sided Whole.byMark; cases h : x.isOra <;> simp [h], e.elim]) le_rfl) g (by omega)

/-! ## The blocks become fresh -/
section
open Graupel.Proof.Sign.Labels
theorem hop12 {B} (p : Positive v) (g : (past v 0).Bounds Call.isOra B) (n : ℕ) : let w := past v n
    Common.Near ((core C E rel).chance B) ((tried C E rel .real false).chance ((toInner C).run B))
      (2 * w.freshX 1 (Sign.own C) C.blocks eTau + w.freshX 1 (Sign.own C) C.blocks eName)
      (2 * w.freshE 1 (Sign.own C) C.blocks eTau + w.freshE 1 (Sign.own C) C.blocks eName + gap (Sign.blocks E) ((toBlocks C E rel).run B ())) := by
  have prof : (outside C E rel).Profile Call.isOra Sum.isLeft (max · 1) := fun x s hx => by
    rcases x with (z | z) | _ | _ | _
    · exact ⟨inward z, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨call (Sum.inl (Sum.inl z)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    all_goals cases hx
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (n) : Law.Calls (onBelow Sum.isLeft) (p.via inward) n :=
    Law.calls_mono (Lock.calls_none (r := inward) (fun _ => ⟨le_rfl, fun _ => trivial⟩) p) (Nat.zero_le _)
  have mine : (outside C E rel).Own Call.isOra (onBelow Sum.isLeft) B 0 := by
    refine Lock.own_of (outside C E rel) _ _ (fun _ => 0) 0 (fun _ _ _ _ _ => le_rfl) (fun x s n hx _ => ?_) (fun _ _ _ => none ..) B
    rcases x with _ | x | u | u
    · exact (hx rfl).elim
    · exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
    · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _))
    · exact Law.spends_map.2 (Law.spends_of_calls (none _ 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  have near := redraws_near C.blocks tools (n := Sign.own C) (by unfold Sign.own; omega) ((outside C E rel).run B) (past v n) (past_positive p n)
    (past_layer prof (((someHolder E, Classical.arbitrary _), .start), .start) mine g n.zero_le)
  rw [← core_out, ← out_hybrid] at near
  have step : gap (Sign.blocks E) ((toBlocks C E rel).run B ()) =
      |(hybrid C E rel true).chance B - (hybrid C E rel false).chance B| :=
    congrArg₂ (fun a b => |a - b|) (blocks_eq C E rel true B).symm (blocks_eq C E rel false B).symm
  have le := le_abs_self ((hybrid C E rel true).chance B - (hybrid C E rel false).chance B)
  rw [← step, top_eq] at le
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl near
end

/-! ## New values at the ranked points -/
section
open Graupel.Proof.Sign.SetAt
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
theorem hop8 {B} (p : Positive v) (g : (past v 0).Bounds Call.isOra B) (n : ℕ) : let w := past v n
    Common.Near ((tried C E rel .real false).chance B) ((tried C E rel .set false).chance B) (w.freshX 1 (Sign.own C) C.tries eCell)
      (w.freshE 1 (Sign.own C) C.tries eCell + (eSmooth + eApart)) := by
  have e : 0 ≤ eCell := by unfold eCell; positivity
  have prof : (toRedraw C E rel).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
    rcases x with ((y | ⟨τ, j, sd⟩) | z) | _ | _ | _
    · exact ⟨SetAt.asking (.inl (.h y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · exact ⟨SetAt.asking (.inl (.hide τ j sd)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    · exact ⟨SetAt.asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
    all_goals cases hx
  have round (D stage x s) : Law.Calls asks ((real C E (R := Below.Ans) (fun z => call (Sum.inr z)) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  have mine : (toRedraw C E rel).Own Call.isOra (onBelow isAsk) B (Sign.own C) := by
    refine own_of (toRedraw C E rel) _ _ (fun s => SetAt.left C E s.2.1.1) _ (fun _ k _ => ?_)
      (fun x s n hx h => ?_) (fun o s => Law.calls_map.2 (Law.calls_mono (calls_forges C E ..) (Nat.le_add_left ..))) B
    · show (C.tries - 0) * 35 + 6 ≤ Sign.own C - 0
      unfold Sign.own; omega
    rcases x with _ | x | x | x
    · exact (hx rfl).elim
    · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.more x) s.2.1.1 n nofun h))
    · exact Law.spends_map.2 (Law.spends_map.2 (serve_spends C E s.1 (.use (.moment x)) s.2.1.1 n nofun h))
    · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) n.zero_le fun _ _ i => h.trans i))
  have := tools.redraws Bytes Pair Out ((toRedraw C E rel).run B) (past v (Sign.own C + n)) C.tries eCell false e
    (by convert past_layer prof (someHolder E, (.start, ()), .start) mine g (Nat.le_add_right _ n) using 2 with x; cases x <;> rfl)
  rw [redraw_eq C E rel false, redraw_eq C E rel (!false)] at this
  have c := tried_good C E rel .real false B
  have d := tried_drop C E rel .set false Good B
  have s : 0 ≤ eSmooth + eApart := by unfold eSmooth eApart; positivity
  obtain ⟨x0, e0, -⟩ := p 1 (Sign.own C + n) C.tries eCell e
  simp only [mode, Bool.not_false, Gains.under, max_self, one_mul, zero_add] at this ⊢
  have near := join (chains.1 _ _ _ c) this (Sign.chance_nonneg ..) (Sign.chance_nonneg ..) s e0 x0
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) (by linarith) near
end

/-! ## The lock hides its centre -/
section
open Graupel.Lock Graupel.Proof.Sign.Boxed Graupel.Proof.Hops.Keygen
open Graupel.Proof.Two.Sign.Boxed (holders_anew)
theorem hop9 {B} (h : 11 ≤ C.bits) (p : Positive v) (g : (past v 0).Bounds Call.isOra B) (s : Sends Call.isOra B m) :
    let w := past v (128 * m)
    Common.Near ((tried C E rel .set false).chance B) ((tried C E rel .set true).chance B) (2 * w.freshX 1 (Sign.own C) C.tries Lock.mass)
      (2 * w.freshE 1 (Sign.own C) C.tries Lock.mass + Centre.advantages (Sign.setup C E) ((toLock C E rel).run B)) := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (Signer.below C E z) 1 := calls_one _
  have prof : (toLock C E rel).Profile Call.isOra Centre.Call.isOracle (max · 1) := fun x s hx => by
    rcases x with z | _ | _ | _
    · exact ⟨reading (Signer.below C E) s.2.1.2 z, (Functor.map_map ..).trans (Functor.map_map ..), fun _ =>
        weigh_reading _ (fun _ => weigh_below rfl (le_max_left ..)) z⟩
    all_goals cases hx
  have mine : (toLock C E rel).Own Call.isOra (onBelow Centre.Call.isOracle) B (0 + 128 * m + 6) := by
    refine own_steps (toLock C E rel) (fun _ _ _ => trivial) (fun x s hx => Law.calls_map.2 ?_)
      (fun o s => Boxed.calls_forges (d := 1) (c := picking C E s.1) (fun s y => calls_read s u y) ..) s
    rcases x with z | x | x | x <;> refine Law.calls_map.2 ?_
    · exact (hx rfl).elim
    · exact Law.calls_mono (Law.calls_map.2 (calls_fresh ..)) (Nat.zero_le _)
    · exact Law.calls_mono (use_calls (c := picking C E s.1) (d := 1) (a := 1) (w := 3) (fun s y => calls_read s u y)
        (fun _ _ _ _ => trivial) (fun x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u _ x mu b _ _⟩) (fun _ _ => trivial)
        le_rfl _ (.moment x) _) (by omega)
    · exact calls_round (d := 1) (w := 0) (e := requesting C E) (fun _ _ _ => u _)
        (fun _ _ _ => Law.calls_map.2 (calls_call _ le_rfl)) ..
  have m0 : 0 ≤ Lock.mass := by unfold Lock.mass; positivity
  have sum : C.tries + (35 * C.tries + C.blocks + 6 + 128 * m) = Sign.own C + 128 * m := by unfold Sign.own; omega
  obtain ⟨x0, e0, -⟩ := p 1 (Sign.own C + 128 * m) C.tries Lock.mass m0
  have := centre_hides_within (Sign.setup C E) (fits h) ((toLock C E rel).run B) (past v (35 * C.tries + C.blocks + 6 + 128 * m))
    (past_layer prof (someHolder E, (.start, fun _ => none), .start) mine g (by omega))
  simp only [Gains.under, max_self, one_mul, sum] at this ⊢
  have := this x0 e0
  rwa [Centre.real, Centre.ideal, boxed_eq rel _ _ withD false (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) holders_anew, boxed_eq rel _ _ (fun k _ => k) true (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => congrArg (Last.mk _) (funext₃ fun τ a l' => congrArg sample (by
      by_cases r : Opens a l'
      exacts [(if_pos r).trans (if_pos r).symm, (if_neg r).trans (if_neg r).symm]))) (fun _ _ => rfl)
    (show ((pure () : PMF Unit).bind fun _ => _) = _ from (PMF.pure_bind ..).trans (PMF.map_id _))] at this
end
end Graupel.Falls.Signer.Steady
