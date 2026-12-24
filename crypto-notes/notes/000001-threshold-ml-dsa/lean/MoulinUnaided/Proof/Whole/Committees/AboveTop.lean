import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.TopJoin
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Parts.Register
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.OnHosts (Up given)
open Moulin.Engine
open _root_.Common (Layer Game Gains Nothing Sends onBelow)
open Common.Hop (Tools)
variable {G : Box.Setup} {α β σ₀ Q : Type} {R : Q → Type} {n : ℕ} (k : Kit G) (Φ : Family G n R α σ₀)

def forward : (x : Call k Φ) → Prog (Up (net k Φ) k.N ⊕ Empty) (Two (Up.Reply (net k Φ) k.N) Nothing) (Call.Reply k Φ x)
  | .take _ => pure none
  | .act x => call (Sum.inl x)
theorem taking_reads : (taking (β := β) k Φ).Reads (isOra k Φ) Up.isOra (fun _ => ()) (fun _ => forward k Φ) id where
  host s x hx := by
    rcases x with b | x
    · cases hx
    · cases x <;> first | rfl | cases hx
  weigh t x n hx := by
    rcases x with b | x
    · cases hx
    · cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx
theorem taking_steps (c : Up (net k Φ) k.N ⊕ Empty → Bool) (w : ℕ) (hc : ∀ y, Up.isOra y = false → (c (.inl y)).toNat ≤ w) :
    (taking (β := β) k Φ).Steps (isOra k Φ) c (fun _ => True) w where
  first _ := trivial
  host x s hx _ := by
    rcases x with b | x
    · simp only [taking]
      split
      · exact ⟨hc _ rfl, fun _ => trivial⟩
      · trivial
    · cases x with
      | go y e =>
        rcases y with ⟨l, _ | y⟩
        · exact ⟨hc _ rfl, fun _ => trivial⟩
        · cases y <;> simp only [taking] <;> (try split) <;> first | trivial | exact ⟨hc _ rfl, fun _ => trivial⟩
      | _ => first | exact (hx rfl).elim | exact ⟨hc _ rfl, fun _ => trivial⟩ | trivial
  last _ _ _ := trivial
theorem taking_calls : (taking (β := β) k Φ).Steps (isOra k Φ) (Sum.elim Up.isOra fun _ => true) (fun _ => True) 0 :=
  taking_steps k Φ _ 0 fun _ h => (congrArg Bool.toNat h).le
theorem taking_sends : (taking (β := β) k Φ).Steps (isOra k Φ) (onBelow (!Up.isOra ·)) (fun _ => True) 1 :=
  taking_steps k Φ _ 1 fun _ _ => Bool.toNat_le _

theorem unreused {k : Kit G} (hk : k.Fine) (p) (l) : ¬ (k.A p).Reused l := fun ⟨_, _, c, _, y, _, _, e⟩ =>
  (hk.2.1 p).2.2 y c (by rw [e])

attribute [local irreducible] Game.chance Layer.run
theorem step (T : Tools) {I I' Q Q' β β' D : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R β I' R' β') (s : L.σ) {o o' c w m}
    {data : L.σ → D} (r : ∃ ans, L.Reads o o' data ans c) (a : L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w)
    (b : L.Steps o (onBelow (!o' ·)) (fun _ => True) m) {B v N} (hv : Gains.Bounds v o B) (hs : Sends o B N) :
    (v.under c (w * (N + 2))).Bounds o' (L.run B) ∧ Sends o' (L.run B) (m * (N + 2)) := by
  obtain ⟨ans, r⟩ := r
  have p := T.passes _ _ _ _ _ _ _ _ L _ _ c (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  exact ⟨p.1 ⟨s⟩ B v _ ((T.owns _ _ _ _ _ _ _ _ L _ _ B N hs).1 _ _ (Moulin.Proof.Chain.steps_below a)) hv,
    p.2.1 B _ ((T.owns _ _ _ _ _ _ _ _ L _ _ B N hs).1 _ _ b)⟩
end MoulinUnaided.Whole.Committees
