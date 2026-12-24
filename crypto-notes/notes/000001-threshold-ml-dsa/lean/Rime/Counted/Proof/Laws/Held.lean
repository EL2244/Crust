import Rime.Counted.Proof.Kem.Same
import Rime.Counted.Proof.Laws.Front
import Rime.Counted.Proof.Laws.Plan
import Rime.Counted.Proof.Plan
import Rime.Proof.Bound.Fit
import Rime.Proof.Box.BuiltPass
import Rime.Proof.KeyGeneration.EndShapeTop
import Rime.Proof.Sessions.CountShape
open Common.Hop Rime.Bound Rime.Counted.Library
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call)
open Quantum (Same)
section
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem run_same (L : Layer I R α I' R' α') {B B' : I → Prog Q R α} (h : ∀ i, Same (B i) (B' i)) (i : I') : Same (L.run B i) (L.run B' i) :=
  step_same h (fun _ => Library.Same.refl _) i
theorem cap_same (L : Layer I R α I' R' α') {o N} (d) {B B' : I → Prog Q R α} (c : Sends o B N) (h : ∀ i, Same (B i) (B' i)) (i : I') :
    Same (L.run B i) ((_root_.Cost.limited L o N d).run B' i) := step_same h (limit_same c) i
theorem sends_of {L : Layer I R α I' R' α'} {o o' c Inv w A N} (p : L.Profile o o' c) (s : L.Steps o (onBelow (!o' ·)) Inv w)
    (h : Sends o A N) : Sends o' (L.run A) (w * (N + 2)) :=
  (tools.passes _ _ _ _ _ _ _ _ L o o' c p).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ L o _ A N h).1 Inv w s)
theorem side_none {G : Setting} {T : Signer G} {c : Q → Bool} (p : Keygen.Low T β) : Law.Calls (onBelow c) (kemSide (R := R) p) 0 := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
end
section
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
theorem kem_once (z : Keygen.Op T) (s : Box' T) : Law.Calls (onBelow fun _ => true) (kemAnswer C' ld z s) (!z.isOra).toNat := by
  have r {z : Keygen.Op T} (h : Law.Calls (onBelow fun _ => true) (kemAct C' ld s z).run 1) :
      Law.Calls (onBelow fun _ => true) (kemRefuse C' ld s z) 1 := calls_ite trivial (Law.calls_map.2 h)
  have m {β γ : Type} {p : OptionT (KemLow T) β} (f : β → γ) (h : Law.Calls (onBelow fun _ => true) p.run 1) :
      Law.Calls (onBelow fun _ => true) (f <$> p).run 1 := calls_optionBind (m := 0) h fun _ => trivial
  cases z
  case ek => refine r ?_; simp only [kemAct]; split; exacts [m _ (calls_one _), trivial]
  case dec => refine r ?_; simp only [kemAct]; split; exacts [m _ (calls_one _), trivial]
  case send =>
    refine r ?_; simp only [kemAct]
    split
    · split
      exacts [calls_optionBind (m := 0) (calls_one _) fun _ => side_none _, trivial]
    · trivial
  case take =>
    refine r ?_; simp only [kemAct]
    split
    · split
      · refine m _ ?_
        split
        · exact Law.calls_mono (side_none _) (Nat.zero_le _)
        · exact calls_optionBind (m := 0) (calls_one _) fun _ => calls_add (m := 0) (side_none _) fun _ => trivial
      · trivial
    · trivial
  all_goals exact Law.calls_mono (side_none _) (Nat.zero_le _)
theorem pairing_once (y) : Law.Calls (onBelow fun _ => true) (toPairing (T := T) y) (1 * (onBelow (fun _ => true) y).toNat) := by
  rcases y with (_ | _ | _) | _ <;> simp only [toPairing]
  · split; exacts [Law.calls_map.2 (calls_one _), Law.calls_map.2 (Law.calls_mono (side_none _) (Nat.zero_le _))]
  · split; exacts [calls_one _, Law.calls_map.2 (Law.calls_mono (side_none _) (Nat.zero_le _))]
  · split; exacts [calls_one _, trivial]
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem kem_sends {c B N} (h : Sends Keygen.Op.isOra B N) : Sends (fun _ => false) ((toKem T c C' ld).run B) N := fun i => by
  rw [← one_mul N]
  exact Model.Small.calls_run (toKem T c C' ld) _ (fun _ => true) 1 (fun _ => side_none _)
    (fun z s => calls_via (kem_once z s) pairing_once) (fun _ _ => side_none _) h i
end
variable (x : Caps) {I' Q' α' : Type} {R' : Q' → Type}
variable (row : x.ρ ∈ Rime.rows) (fit : Bound.Fit (G := x.G) x.U x.dl) {D} (h : Sends Sum.isLeft D x.N) (r : ℕ)
abbrev caller (D) (r : ℕ) := (upper (G := x.G) x.U x.dl x.T r).run ((send x).run ((front x).run D))
theorem above_same (i) : Same (above x D r i) (caller x D r i) := run_same _ (front_same x D) i
include h in
theorem up_same (i) : Same (caller x D r i) ((upChain x r).run ((front x).run D) i) := by
  rw [tools.composes]
  exact cap_same _ _ (send_sends x (front_sends x h)) (limit_same (front_sends x h)) i
include row fit h
theorem up_sends : Sends Keygen.Op.isOra (caller x D r) (ops x) :=
  have c := Keygen.counts _ _ _ _ _ r (fitMasked row fit)
  sends_of c.1 (Shape.steps_less c.2 _) (send_sends x (front_sends x h))
theorem held_kem (j m i) : Same (heldKem x D r j m i) ((kem₁ x r j m).run ((front x).run D) i) := by
  rw [tools.composes, tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (upChain x r)]
  refine Library.Same.trans (run_same _ (run_same _ (above_same x r)) i) (Library.Same.trans (Kem.pair_same x j m _ i) ?_)
  exact cap_same _ _ (kem_sends (up_sends x row fit h r)) (cap_same _ _ (up_sends x row fit h r) (up_same x h r)) i
theorem held_prf (j i) : Same (heldPrf x D r j i) ((prf₁ x r j).run ((front x).run D) i) := by
  rw [tools.composes, tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (upChain x r)]
  exact Library.Same.trans (run_same _ (run_same _ (above_same x r)) i)
    (run_same _ (cap_same _ _ (up_sends x row fit h r) (up_same x h r)) i)
theorem dealt_sends : Sends Dealt.Call.isOra ((bottom x.T x.U x.dl).run (caller x D r)) (2 * x.N + 2) := by
  obtain ⟨a, Inv, -, -, -, b⟩ := Shape.profiled tools x.G x.T x.U x.dl _ r (fitMasked (W := x.W) row fit)
  have c₁ := sends_of (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a).1 b (send_sends x (front_sends x h))
  rwa [tools.composes, one_mul] at c₁
theorem sums_sends : Sends Sums.Call.isOra ((Share.toSums (W := x.W) x.U).run ((bottom x.T x.U x.dl).run (caller x D r))) (4 * x.N + 8) := by
  obtain ⟨a, Inv, -, -, -, b⟩ := Share.shape x.ρ x.W x.U
  rw [show 4 * x.N + 8 = 2 * (2 * x.N + 2 + 2) by omega]
  exact sends_of (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a).1 b (dealt_sends x row fit h r)
omit fit h in
theorem ideal_of {B N} (c : Sends Sums.Call.isOra B N) :
    Sends Core.Call.isOra ((Core.Many.toIdeal (W := x.W) x.U).run B) (x.ρ.K * (N + 2)) := by
  obtain ⟨a, -, b⟩ := Core.passing.2 x.ρ x.W x.U
  have := sends_of (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a).1 b c
  rwa [max_eq_right (row_sizes _ row).2.2] at this
omit row fit h in
theorem end_same (M : Solve x I' R' α') {A B B' n} (e : n = x.ρ.K * (4 * x.N + 10)) (c : Sends Core.Call.isOra B n)
    (u : ∀ j, Same (A j) (B' j) ∧ Same (A j) (B j)) (i) : Same (M.run A i) ((endP x M).run B' i) :=
  Library.Same.trans (run_same M (fun j => (u j).2) i)
    (cap_same M _ (e ▸ c) (fun j => Library.Same.trans (Library.Same.symm (u j).2) (u j).1) i)
theorem lat_same (i) : Same (heldBox x D r i) ((lat₁ x r).run ((front x).run D) i) ∧
    Same (heldBox x D r i) ((Core.Many.toIdeal (W := x.W) x.U).run ((Share.toSums (W := x.W) x.U).run
      ((bottom x.T x.U x.dl).run (caller x D r))) i) := by
  have a := run_same (Core.Many.toIdeal (W := x.W) x.U) (run_same (Share.toSums (W := x.W) x.U)
    (run_same (bottom x.T x.U x.dl) (above_same x (D := D) r))) i
  refine ⟨Library.Same.trans a ?_, a⟩
  rw [tools.composes, tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ (sumsP x), tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (upChain x r)]
  exact cap_same _ _ (sums_sends x row fit h r) (cap_same _ _ (dealt_sends x row fit h r)
    (cap_same _ _ (up_sends x row fit h r) (up_same x h r))) i
attribute [local irreducible] Sends in
theorem ideal_sends : Sends Core.Call.isOra ((Core.Many.toIdeal (W := x.W) x.U).run ((Share.toSums (W := x.W) x.U).run
    ((bottom x.T x.U x.dl).run (caller x D r)))) (x.ρ.K * (4 * x.N + 8 + 2)) := ideal_of x row (sums_sends x row fit h r)
attribute [local irreducible] Sends in
theorem end_held (M : Solve x I' R' α') (i) : Same (M.run (heldBox x D r) i) ((endP x M).run ((lat₁ x r).run ((front x).run D)) i) :=
  end_same x M (congrArg (x.ρ.K * ·) (by omega : 4 * x.N + 8 + 2 = 4 * x.N + 10)) (ideal_sends x row fit h r) (lat_same x row fit h r) i
theorem held_lat (M : Solve x I' R' α') (i) : Same (M.run (heldBox x D r) i) (((lat₁ x r).comp (endP x M)).run ((front x).run D) i) :=
  Library.Same.trans (end_held x row fit h r M i)
    (Library.Same.of_eq (congrFun (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ (lat₁ x r) (endP x M) ((front x).run D)) i).symm)
end Rime.Counted.Laws
