import Graupel.LockHides.Proof.Count
import Graupel.Proof.Layer.All
import Graupel.Proof.SignPlan
import Graupel.Proof.SignTopCount
open Common.Hop Common.Law Graupel.Reductions
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops (tools)
open Common (onBelow Sends Layer)
open Common.Hop (Weigh)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Common.Law (Calls Spends)
open Graupel.Proof.Sign.Boxed (calls_read calls_written calls_fresh)
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Z β γ ρ σ κ : Type} {R : Q → Type} {V : Z → Type} (C : Caps) (E : Engine)

def answering {Q' : Type} {R' : Q' → Type} (f : (z : Z) → Prog Q' R' (V z)) : (x : Call Z γ) → Prog Q' R' (x.Reply V ρ)
  | .ora z => f z
  | .more _ | .use _ => pure none
variable {o' : Q → Bool} {k n : ℕ}
theorem weigh_plant {E : Engine} (P : Plant E) {up : (z : Fixed) → Prog (Q ⊕ Z) (Two R V) (z.Ans E)}
    (h : ∀ z, Weigh o' k (up z) n) (z) : Weigh o' k (P.read up z) n := by
  cases z <;> unfold Plant.read <;> dsimp only <;> split_ifs <;> first | trivial | exact h _
theorem weigh_marks (T : Marks) {up : (z : Label) → Prog (Q ⊕ Z) (Two R V) z.Ans} (h : ∀ z, Weigh o' k (up z) n) (z) :
    Weigh o' k (T.read up z) n := by unfold Marks.read; cases T z; exacts [h _, trivial]
theorem weigh_reading (set : Cover) {up : (z : Inner) → Prog (Q ⊕ Z) (Two R V) z.Ans} (h : ∀ z, Weigh o' k (up z) n) (z) :
    Weigh o' k (reading up set z) n := by
  rcases z with (y | _) | z
  · show Weigh o' k (read up set y) n
    unfold read; cases set y; exacts [h _, trivial]
  all_goals exact h _

theorem core_shaped : Shaped (toCore E) Call.isOra Call.isOra id (max · 1) (fun _ => True) 0 ∧
    (toCore E).Steps Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) 1 := by
  refine ⟨⟨⟨fun P => answering fun | .inl z => .ask (.inl (.ora z)) .ret | .inr z => P.read (fun z => call (Sum.inr z)) z,
    fun s x h => ?_, fun P x k h => ?_⟩, fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩,
    fun _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩ <;> rcases x with (z | z) | x | x <;>
    first | rfl | cases h | exact (h rfl).elim | exact ⟨le_rfl, fun _ => trivial⟩
  exacts [⟨rfl, le_max_left .., fun _ => trivial⟩,
    weigh_plant P (fun z => weigh_side (V := Fixed.Ans E) z (le_max_right ..)) z]
theorem inner_shaped : Shaped toInner Call.isOra Call.isOra id (max · 1) (fun _ => True) 0 ∧
    toInner.Steps Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) 1 := by
  have more (c : Call Inner (Fin 8) ⊕ Label → Bool) (x : Batch) (T : Marks) (n) :
      Law.Spends c ((fun r => (some r.1, r.2.2)) <$> rewrite ((·, ()) <$> sample (unif Streams)) x T :
        Prog _ (Two InReply Label.Ans) (Option Dig × Marks)) n fun _ _ => True :=
    Law.spends_map.2 (Law.spends_of_calls (calls_rewrite (mark := c) (d := 0)
      (make := (·, ()) <$> sample (unif Streams)) (fun _ _ => trivial) x T) (by simp) fun _ _ _ => trivial)
  refine ⟨⟨⟨fun T => answering fun | .inl z => .ask (.inl (.ora z)) .ret | .inr z => T.read (fun z => call (Sum.inr z)) z,
    fun s x h => ?_, fun T x k h => ?_⟩, fun _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩,
    fun _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩ <;> rcases x with (z | z) | x | x <;>
    first | rfl | cases h | exact (h rfl).elim | exact ⟨le_rfl, fun _ => trivial⟩ |
      exact ⟨le_rfl, fun r => by cases r; exacts [trivial, more _ x s _]⟩
  exacts [⟨rfl, le_max_left .., fun _ => trivial⟩,
    weigh_marks T (fun z => weigh_side (V := Label.Ans) z (le_max_right ..)) z]
theorem passing {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o'} {data : L.σ → T} {c}
    (h : Shaped L o o' data c (fun _ => True) 0) (s : L.σ) (B) (v : Gains) (b : v.Bounds o B) :
    (v.under c 0).Bounds o' (L.run B) := by
  obtain ⟨⟨ans, r⟩, st⟩ := h
  have none {α : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) α} (h : Calls (Sum.elim o' fun _ => true) p 0) (k) :
      Calls (onBelow o') p k := by
    induction p with
    | ret => trivial
    | draw q f ih => exact fun b hb => ih b (h b hb)
    | ask x f ih =>
      have z : onBelow o' x = false := by rcases x with x | x; exacts [by simpa using h.1, rfl]
      exact ⟨by simp [z], fun r => by simpa [z] using ih r (by simpa using h.2 r)⟩
  have calls {α : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) α} {P} (h : Law.Spends (Sum.elim o' fun _ => true) p 0 P) :
      Calls (Sum.elim o' fun _ => true) p 0 := by
    induction p with
    | ret => trivial
    | draw q f ih => exact fun b hb => ih b (h b hb)
    | ask x f ih => exact ⟨h.1, fun r => by simpa using ih r (by simpa using h.2 r)⟩
  refine (tools.passes _ _ _ _ _ _ _ _ L o o' c (tools.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).1).1 ⟨s⟩ B v 0 ?_ b
  exact Lock.own_of L o _ (fun _ => 0) 0
    (fun i => Law.spends_of_calls (none (calls (st.first i)) 0) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (none (calls (st.host x s hx trivial)) 0) (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
    (fun a s k => none (st.last a s trivial) k) B
theorem through : Through := fun v =>
  ⟨fun E B => passing (core_shaped E).1 ⟨0, 0, 0, 0, 0⟩ B v, fun B => passing inner_shaped.1 (fun _ => none) B v⟩

theorem planted_counts (mark : Q ⊕ Top → Bool) (d) (h : ∀ z, (mark (.inr z)).toNat ≤ d) (k) :
    Counts (planted (R := R) C E k) mark d (33 * d) (35 * d) := by
  have side (z : Top) : Calls mark (call (Sum.inr z) : Prog _ (Two R (Top.Ans E)) _) d := ⟨h z, fun _ => trivial⟩
  exact real_counts (fun z => side (.inl (.inl z))) (fun _ _ _ => Law.calls_mono
    (calls_batch (fun z => side (.inl (.inr z))) ..) (by omega)) le_rfl _
end Graupel.Proof.Sign
