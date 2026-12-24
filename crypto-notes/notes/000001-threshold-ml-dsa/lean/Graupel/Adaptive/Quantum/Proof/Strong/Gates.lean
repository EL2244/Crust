import Graupel.Adaptive.Quantum.Proof.Strong.Keys
/-! # The gate's keys are drawn late, for any verdict -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Ended
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Common (onBelow)
open Graupel.Adaptive.Strong (Verdict Asker)
open SealHop (goes_pure)
open Graupel.Proof.Whole (sided costs_map costs_call)
open Entry
variable {α : Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (fin : Verdict E α) (B : Asker E α)
theorem gated_own (c : Gate.Call → Bool) (b : ℕ) (edge : ∀ e, c (.edge e) = false) (free : ∀ d i a o, c (.free d i a o) = false)
    (send : ∀ d i P I r, (c (.send d i P I r)).toNat ≤ b) 
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {m : ℕ} (h : Sends Call.isOra B m) :
    (Strong.gated F n N fin).Own Call.isOra (onBelow c) B (b * m) := by
  refine (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m h).2.2 (11 * 0 + b * m) _ (by omega) ?_
  exact vault_own F n N fin (w := sided (fun x => (c x).toNat) 0) (c := onBelow c) (by rintro (_ | _) <;> exact le_rfl)
    ⟨0, 1, 0, 0, b, 0, 0⟩ (fun k _ _ _ n => k ≤ n) (fun _ _ _ _ => still_of (costs_table _))
    (fun P κ => follows P κ (Wide.plain P κ tools).gate (fun _ _ _ _ _ => costs_map (costs_map (costs_call _ (Bool.toNat_le _))))
      (fun e => by simp [edge]) (fun _ _ _ _ => by simp [free]) send)
    (fun _ _ _ e => moves_of (costs_map (costs_call _ (by simp [edge])))) (a := 0) (b := 0) (p := b)
    (fun _ _ _ => goes_of (by exact trivial)) (fun _ _ _ => goes_of (by exact trivial)) (by simp) (fun _ => le_rfl) plain h

theorem gate_entry (h : 1 ≤ n) :
    Gate.late.chance ((Strong.gated F n N fin).run B) ≤ (Commit.real _).chance ((Strong.committed F n N fin).run B) := by
  have e1 := chance_joint (fun _ : Gate.Cell => unif Opener) (Strong.gated F n N fin) (Gate.lateHost call) .start
    (fun b _ => b && @decide True (propDecidable _)) B
  have e2 := chance_joint (laws S.νO fun _ => unif (Commit.Value S)) (Strong.committed F n N fin) (Commit.realHost S) (fun _ => .new) (fun b _ => b) B
  rw [Gate.late, Hop.box, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let Both (a : Dealt × Memory E × Unit × Cache) (b : Dealt × Memory E × Gate.State × Cache) (w : WL × WR) : Prop :=
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2 = b.2.2.2 ∧ Link (setting F n N a.1) a.2.1 b.2.2.1 w
  have first : j.J ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((Strong.gated F n N fin).first ())
      ((Strong.committed F n N fin).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j) (T := fun _ w => ∀ T : Table, Link ⟨F, n, N, T⟩ .start .start w) (fun _ _ _ _ r => r)
      (fun z => still_family ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩ (readL _ (by nofun)) (readTop z) (fun _ => open_plain (by nofun)) _) 0 _
      fun _ => link_start h
    refine j.map (mid := fun a b w => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ Link (setting F n N a.2.1) a.2.2.1 b.2.2.2 w)
      (j.bind s ?_) fun _ _ _ r => ⟨r.1, r.2.1, r.2.2.1, rfl, r.2.2.2⟩
    rintro κ _ w ⟨rfl, r⟩
    exact j.draw _ fun a _ => j.ret ⟨rfl, rfl, rfl, r _⟩
  have host (x a b w) (r : Both a b w) :
      j.J w ((Strong.gated F n N fin).host x a) ((Strong.committed F n N fin).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨κ, m, s, v⟩ := a; obtain ⟨_, _, s', _⟩ := b; obtain ⟨rfl, rfl, rfl, r⟩ := r
    exact j.map (j_step κ x v r rfl rfl) fun _ _ _ r => ⟨r.1, rfl, r.2⟩
  have last (o a b w) (r : Both a b w) : j.J w ((Strong.gated F n N fin).last o a) ((Strong.committed F n N fin).last o b) fun b b' _ => b = b' := by
    obtain ⟨κ, m, s, v⟩ := a; obtain ⟨_, _, s', _⟩ := b; obtain ⟨rfl, rfl, rfl, r⟩ := r
    exact j.map (Judge.Still.via less st_up (fin (setting F n N κ) κ m o) 0 w r) fun _ _ _ r => r.1 ▸ rfl
  refine j.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · simp only [show a.1 = b.1 from e, decide_true, Bool.and_true, le_refl]
end Graupel.Falls.Wide.Steady.Ended
namespace Graupel.Adaptive.Strong
open Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Falls.Wide.Steady.Ended (gated_own)
theorem gates : Gates := fun _ F n N _ fin B h _ _ plain v m _ gains sends => by
  have g := (Pass.passes _ _ _ _ _ _ _ _ (gated F n N fin) _ _ _
    (Wide.Steady.gated_profile F n N true (o := Falls.Gate.Call.isAsk) fun _ _ _ _ => rfl)).1
    ⟨(((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0), .start, (), 0)⟩ B v _
    (gated_own F n N fin B _ 0 (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl) plain sends) gains
  have own := gated_own F n N fin B (fun x => !!Falls.Gate.Call.isSend x) 1 (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
    plain sends
  have c := Pass.sends_layer (L := gated F n N fin)
    (Wide.Steady.gated_profile F n N true (o := fun x => !Falls.Gate.Call.isSend x) fun _ _ _ _ => rfl) own ()
  simp only [Bool.not_not, one_mul] at c
  have near := Falls.Gate.near _ _ m g c
  simp only [Gains.under, max_self, zero_mul, mul_zero, add_zero] at near
  exact (Real.sqrt_le_sqrt (Wide.Steady.Ended.entry F n N fin B)).trans
    (near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (Wide.Steady.Ended.gate_entry F n N fin B h) _)) _))
end Graupel.Adaptive.Strong
