import Moulin.Proof.Chain.LawAll
import Moulin.Proof.Majority.Roster.FirmAll
import Moulin.Proof.Majority.Sure.Top
import Moulin.Proof.Majority.Sure.TopPass
import Moulin.Proof.Majority.Sure.TopScribe
import MoulinUnaided.Proof.Shared.FirmStringLow
import MoulinUnaided.Proof.Whole.Committees.WorldTop
import MoulinUnaided.Proof.Whole.Flat.SureCore
import MoulinUnaided.Whole.Strong
open Moulin.Proof MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Lines.Listed MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.StrongWin
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Finset Shared.Games Shared.GamesMoulinUnaided Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open _root_.Common (Gains Sends)
open Common.Hop (tools)
open Moulin.Proof.FirmUp (Plea)
open Moulin.Proof.Taken.Firm (firms)
open MoulinUnaided.Whole.StrongWin (defer Deferred)
open MoulinUnaided.Whole.StrongWin.Flat (onPlea)
open MoulinUnaided.Whole.Parts.Sizes (inLine)
open Moulin.Proof.Chain (law21)
variable {G : Box.Setup} {l : Places} {k : Kit G} {idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)} {b : Bool} {v : Gains} {M : ℕ} (H : Deferred)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing Game.chance Layer.run soundnessError

section
variable {D : Finset (Fin 256)} {B : Caller G (Names G) (Store D (eng G)) Plea} (hv : v.Bounds (Join.Ask.isOra ·.1) B)
  (hs : Sends (Join.Ask.isOra ·.1) B (120 * M + 754)) (hc : Half.Covered Hides B) (ok : G.Ok) {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 2 ^ 16)
  (cap : G.N ≤ 2 ^ 200)
include hv hs in
theorem defers : v.Bounds (Join.Ask.isOra ·.1) ((defer G _ _ _).run B) ∧
    Sends (Join.Ask.isOra ·.1) ((defer G _ _ _).run B) (360 * M + 2268) := by
  obtain ⟨a1, a2, a3, -⟩ := StrongWin.passing G (Names G) (Store D (eng G)) Plea
  obtain ⟨v1, s1⟩ := step tools (defer G _ _ _) ([], fun _ => none) a1 a2 a3 hv hs
  refine ⟨(congrArg (Gains.Bounds · _ _) ?_).mp v1, fun i => Law.calls_mono (s1 i) (by omega)⟩
  simp only [Gains.under, id, zero_mul, mul_zero, add_zero]
include H hv hs hc ok h1 h2 cap
theorem boxed_le :
    let y := checks G + 2 * Parts.hides G + Firm.bound G.caps law21 a (v.under id (131 * 1024 * (360 * M + 2270)))
        (131 * 32 * (360 * M + 2270)) ((Taken.Firm.own Store.ring (withTrapdoors D)).run ((defer G _ _ _).run B))
    Firm.chance D (StrongWin.verdict false) B ≤ y ∧ Firm.chance D (StrongWin.verdict true) B ≤
      y + (v.under id (2 * (360 * M + 2270))).collide 1 (1024 * (93600 * M + 590464)) (1 / 2 ^ 512) := by
  obtain ⟨v1, s1⟩ := defers hv hs
  obtain ⟨e, a1, a2, a3⟩ := firms.backed G _ _ Store.ring (withTrapdoors D)
  obtain ⟨v2, s2⟩ := step tools (Taken.Firm.own Store.ring (withTrapdoors D))
    (Parts.blank D, [], CheckLayer.start (([], fun _ => (∅, 0)), .init)) a1 a2 a3 v1 s1
  have box := firms.box G.caps law21 a Chain.met.1 Chain.met.2 h1 h2 cap _ _ _ v2 s2
  rw [show 360 * M + 2268 + 2 = 360 * M + 2270 from rfl] at box
  obtain ⟨a1, a2, a3⟩ := Parts.low.halves G Plea _ _ Store.ring (withTrapdoors D)
  obtain ⟨v2, s2⟩ := step tools (Parts.late D) (Parts.blank D, [], [], ⟨[], 0, fun _ _ => .idle, 0⟩) a1 a2 a3 v1 s1
  obtain ⟨b1, b2, b3, -⟩ := Parts.low.pads G Plea
  obtain ⟨v3, s3⟩ := step tools PadLayer.plain ([], fun _ => (∅, 0)) b1 b2 b3 v2 s2
  obtain ⟨-, -, -, c1, c2, c3⟩ := Layouts.profiles G 0 Plea
  obtain ⟨v4, s4⟩ := step tools (relay G) () c1 c2 c3 v3 s3
  have v5 : (v.under id (2 * (360 * M + 2270))).Bounds Call.isOra
      (Taken.Firm.ideal Store.ring (withTrapdoors D) ((defer G _ _ _).run B)) := by
    refine (congrArg (Gains.Bounds · _ _) ?_).mp v4
    simp only [Gains.under, id, zero_mul, mul_zero, add_zero, add_assoc]
  have c := firms.clash G _ _ (93600 * M + 590462) v5 fun i => Law.calls_mono (s4 i) (by omega)
  rw [show 93600 * M + 590462 + 2 = 93600 * M + 590464 from rfl] at c
  have g := good D Parts.low ok
  have p (b) := (StrongWin.boxed G _ _ _ _ _ _ b _ g hc).trans (add_le_add (H G _ _ Store.ring (withTrapdoors D) b B) le_rfl)
  have := firms.sim G (Taken.Firm.ideal Store.ring (withTrapdoors D) ((defer G _ _ _).run B)) ok
  have := e _ _ _ g ((StrongWin.passing G _ _ _).2.2.2 _ _ hc)
  have : Parts.hides G = CheckKeys.hides G ((G.coins + 2) * 256 / 2 ^ 257) := rfl
  exact ⟨(p false).trans (by linarith), (p true).trans (by linarith)⟩
end
attribute [local irreducible] lined in
theorem surely (S : Listed.Splits) {A : Player l k (StrongWin.verdict b)} (ok : G.Ok) (hk : k.Ok) (hi : ∀ x ∈ lines l, Idle x (idle x))
    (hv : v.Bounds (mark l k _) A) (hs : Sends (mark l k _) A M) {y : Fin 128 → ℝ}
    (h : ∀ x, (split v M k).Bounds (inLine G) (lined idle onPlea A x) → Sends (inLine G) (lined idle onPlea A x) (24 * M + 148) →
      Firm.chance (but x) (StrongWin.verdict b) (boxedOf (but x) k.nb (lined idle onPlea A x)) ≤ y x) :
    Within idle onPlea A v M y :=
  within ok hk hv hs (S G l k.nb idle ok hi b) (fun a t _ => Real.Firm.Wide.verdict_once b a t _) fun x f1 f2 => by
    have u := Firm.near_of Parts.low firms f1 f2 ok (unmarked b) (StrongWin.carried G b) (h x f1 f2)
    rw [show 24 * M + 148 + 2 = 24 * M + 150 by ring, show 2 * (24 * M + 148) + 4 = 48 * M + 300 by ring] at u
    exact Committees.le_of_near u
include H in
theorem bound_of (S : Listed.Splits) : Bound := fun G l k idle ok hk hi cap _ h1 h2 =>
  ⟨against fun _ _ M b n => surely S ok hk hi b n fun x y z => let w := backs tools Parts.low y z (D := but x) (nb := k.nb)
      (boxed_le H w.1 (fun i => Law.calls_mono (w.2 i) (by omega)) (Parts.low.covers.out G _ _ _ _) ok h1 h2 cap).1,
    against fun _ _ M b n => surely S ok hk hi b n fun x y z => let w := backs tools Parts.low y z (D := but x) (nb := k.nb)
      (boxed_le H w.1 (fun i => Law.calls_mono (w.2 i) (by omega)) (Parts.low.covers.out G _ _ _ _) ok h1 h2 cap).2⟩
end MoulinUnaided.Whole.Real.Listed
