import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.FirmScribeSideGate
import Moulin.Proof.Majority.Link.FirmScribeTurn
import MoulinUnaided.Proof.Box.BaseRows
open MoulinUnaided MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof
namespace Real
namespace Firm
namespace Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Top draws)
open Moulin.Proof.FirmUp (Book Plea verdict)
open MoulinUnaided.Whole.CheckLayer (Low)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {s : Box.State G} {n : Notes G} {F : ℕ → Run G → Prop} {l : Book}

theorem stepped_w (z : Whole.PadLayer.State G) (x r) : Yields (fun o => o.2.w = r.2) (z.stepped x r) := by
  unfold State.stepped
  cases trip x r.1 r.2.1 with
  | none => rfl
  | some y => exact .map (.all fun _ => rfl)
theorem pad_up {P : Box.State G → Prop} {x : Call G} (hx : Outer x) (z : Whole.PadLayer.State G) (h : Yields (fun r => P r.2) (MoulinUnaided.Box.answer x z.w.1))
    (h0 : ∀ c, x = .unpad c → P z.w.1) : Yields (fun r => P r.2.w.1) (Whole.PadLayer.answer (.up ⟨x, hx⟩) z) := by
  have j : Yields (fun r => P r.2.1) (Join.answer (.up ⟨x, hx⟩) z.w) := .map h
  cases x with
  | unpad c => exact h0 c rfl
  | net r i y => exact j.bind fun r p => (stepped_w ..).mono fun o e => e ▸ p
  | turn c y => exact j.bind fun r p => (stepped_w ..).mono fun o e => e ▸ p
  | toss | keygen | batch | reshare => exact hx.elim
  | _ => exact .map j
theorem Kept.shared (K : Kept s n F l) (π) : Kept (Whole.PadLayer.shared s π) n F l := by
  unfold Whole.PadLayer.shared
  split
  · refine K.members rfl rfl fun r j => ?_
    have := K.pools r j
    dsimp only
    by_cases e : r = s.runs.length - 1
    · subst e
      rw [update_self]
      split
      · next e => rw [e] at this; exact fun p e => by cases e; exact fun i => this _ rfl i
      · exact this
    · rwa [update_of_ne e]
  · exact K
theorem gated_kept (z : Whole.PadLayer.State G) (text t) {r : Firsts G × Box.State G × _} {N : Bool → Notes G} (K : Kept r.2.1 (N r.1.isSome) F l) :
    Yields (fun o => Kept o.2.w.1 (N o.1.isSome) F l) (z.final text t r) := by
  obtain ⟨_ | f, w⟩ := r
  · exact K
  · refine .map (.all fun π => ?_)
    cases text
    exacts [K, K.shared _]
theorem pad_calm {x : Ask G} (hx : Calm x) (z : Whole.PadLayer.State G) (K : Kept z.w.1 n F l) :
    Yields (fun r => Kept r.2.w.1 n F l) (Whole.PadLayer.answer x z) := by
  rcases x with ⟨x, h⟩ | _ | _
  · exact pad_up (P := (Kept · n F l)) h z (K.quiet hx) fun _ _ => K
  · refine .map ?_
    simp only [Join.answer]
    split_ifs
    exacts [.map (.all fun _ => K), K]
  · exact hx.elim
theorem pad_gate (rid a u out) (z : Whole.PadLayer.State G) (K : Kept z.w.1 n F l) : Sure (fun r => Kept r.2.w.1
    (if r.1.isSome then n.began (gateTies a u out) else n) F l) (Whole.PadLayer.answer (.gate rid a u out) z) := by
  refine Sure.bind (P := fun r => Kept r.2.1 (if r.1.isSome then n.began (gateTies a u out) else n) F l) (.map ?_) fun r k =>
    .of (gated_kept (N := fun b => if b then n.began (gateTies a u out) else n) _ _ _ k)
  exact (gate_began rid a u out _).mono fun r h => ((K.same (s' := synced z.w) rfl rfl rfl).began h).same rfl rfl rfl
theorem pad_enter (text rid e) (z : Whole.PadLayer.State G) (K : Kept z.w.1 n F l) : Yields (fun r => Kept r.2.w.1
    (if r.1.isSome then n.began (enterTies e) else n) F l) (Whole.PadLayer.enter text rid e z) := by
  refine (enter_began rid e _).bind fun r h => gated_kept (N := fun b => if b then n.began (enterTies e) else n) _ _ _ ?_
  have := K.began h
  cases text
  · exact this
  · simpa only [if_true, Option.isSome_map] using this

theorem counts_began (b : Bool) (τ) : (if b then n.began τ else n).counts = n.counts := by cases b <;> rfl

instance (z : Ora) : Countable z.Ans := by cases z <;> infer_instance
theorem drop_list {A σ : Type} (g : A × σ → Book) (p : X (A × σ)) :
    p = (fun r : A × σ × Book => (r.1, r.2.1)) <$> (fun r => (r.1, r.2, g r)) <$> p := by
  rw [Functor.map_map]; exact (id_map p).symm
theorem bind_onto {A B C : Type} (p : X A) {f : A → X C} {g : A → X B} {π : B → C} (e : ∀ a, f a = π <$> g a) :
    p >>= f = π <$> (p >>= g) := by rw [_root_.map_bind]; exact bind_congr e
end Scribe
end Firm
end Real
end Moulin.Proof
