import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.StringLaw
import Moulin.Proof.Majority.Link.TopWideAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Whole.Channels.KeyPadBase
import MoulinUnaided.Proof.Whole.Channels.LateFullBase
import MoulinUnaided.Proof.Whole.Channels.LateMarkCountKeyed
import MoulinUnaided.Proof.Whole.Channels.LateMarkTop
import MoulinUnaided.Proof.Whole.Kem.MeanBase
open Common Common.Coin Common.ExpandA Common.Hop Moulin.Proof MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode.Shut
open Classical Function
open Common (ofCoins lazyT Tab)
open Common (Layer Game Nothing)
open Common.Hop (via_bind via_map)
variable {I Q Q' Q₀ Z α β ι σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def shut (g : (x : Q) → R x) (p : Common.Prog Q R β) : Common.Prog Empty Nothing β := p.via fun x => pure (g x)
theorem fixed_shut (g : (x : Q) → R x) (p : Common.Prog Q R β) : fixed g p = fixed (fun _ => ()) (shut g p) :=
  (Real.Wide.fixed_via (τ := fun x => (pure (g x) : Common.Prog Empty Nothing _)) (fun _ => trivial) _ p).symm
theorem shut_via {g : (x : Q') → R' x} {g' : (x : Q) → R x} {e : (x : Q) → Common.Prog Q' R' (R x)}
    (h : ∀ x, shut g (e x) = pure (g' x)) (p : Common.Prog Q R β) : shut g (p.via e) = shut g' p :=
  (via_via ..).trans (congrArg (Prog.via · p) (funext h))
variable {ν : (z : Z) → PMF (V z)}
theorem can_fixed {p : Common.Prog Z V β} {a} (h : Can ν p a) : ∃ g, a ∈ (fixed g p).support :=
  let ⟨F, F', h⟩ := h
  ⟨fun z => (F' z).getD (ν z).support_nonempty.some, (Real.Wide.fixed_of_lazy _ F _ h).2 _ fun z v e => by
    rw [show F' z = _ from e]; rfl⟩
theorem fixed_can {g : (z : Z) → V z} {p : Common.Prog Z V β} {a} (h : a ∈ (fixed g p).support) : Can ν p a :=
  ⟨_, _, by rw [Real.Wide.lazyT_full]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨a, h, rfl⟩⟩

theorem serve_congr {ok : Q → Prop} {h h' : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} (e : ∀ x s, ok x → h x s = h' x s)
    {p : Coin.Prog Q R β} (hp : Pads.Makes ok p) (s : σ) : (ofCoins p).serve h s = (ofCoins p).serve h' s := by
  induction p generalizing s with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext fun i => ih i (hp i) s)
  | ask x k ih => exact congrArg₂ Common.Prog.bind (e x s hp.1) (funext fun r => ih _ (hp.2 _) _)
theorem makes_less {ok ok' : Q → Prop} (e : ∀ x, ok x → ok' x) {p : Coin.Prog Q R β} (hp : Pads.Makes ok p) : Pads.Makes ok' p := by
  induction p with
  | ret b => trivial
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact ⟨e x hp.1, fun r => ih r (hp.2 r)⟩

end MoulinUnaided.Whole.Pairwise.KemCode.Shut

namespace MoulinUnaided.Whole.Parts.Called.Carry
open Classical Shared.Games Common MoulinUnaided.Whole.Draws
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Hash Ans)
open MoulinUnaided.Whole.Pairwise.KemCode.Shut (shut fixed_shut)
open Moulin.Engine.Pace
open Moulin.Proof.Mark (Tw Left marks_via spends_via)
variable {β Z : Type} {V : Z → Type}
theorem leaves_still {Q β σ : Type} {R : Q → Type} (p : Common.Prog Q R β) (s : σ) : Leaves (·.2 = s) ((·, s) <$> p) :=
  leaves_bind (leaves_true _) fun _ _ => rfl
theorem same_law {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q) → R x} {g' : (x : Q') → R' x} {p : Common.Prog Q R β}
    {p' : Common.Prog Q' R' β} (e : Shut.shut g p = Shut.shut g' p') {a} (h : a ∈ (fixed g p).support) :
    a ∈ (fixed g' p').support := by rwa [fixed_shut, e, ← fixed_shut] at h
theorem expand_marks {ι Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {eL : (x : Q) → Left V (R x)} {eK : (x : Q') → Keyed ι Unit V (R' x)}
    {p : ExpandA.Spot → Common.Prog Q R ExpandA.Stream} {p' : ExpandA.Spot → Common.Prog Q' R' ExpandA.Stream}
    (h : ∀ y, Tw eL eK (p y) (p' y)) (rho) : Tw eL eK (expandA p rho) (expandA p' rho) := by
  have e {γ : Type} {n : ℕ} {q : Fin n → Common.Prog Q R γ} {q' : Fin n → Common.Prog Q' R' γ} (h : ∀ i, Tw eL eK (q i) (q' i)) :
      Tw eL eK (each n q) (each n q') := by
    induction n with
    | zero => exact .ret _
    | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _
  exact e fun _ => e fun _ => (h _).map _
theorem run_marks {ι Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {eL : (x : Q) → Left V (R x)} {eK : (x : Q') → Keyed ι Unit V (R' x)}
    {h : (z : Hash) → Common.Prog Q R (Ans z)} {h' : (z : Hash) → Common.Prog Q' R' (Ans z)} (e : ∀ z, Tw eL eK (h z) (h' z))
    (p : Pairwise.KemCode.Code β) : Tw eL eK (run h p) (run h' p) :=
  Tw.via (marks_via (fun | .inl _ => e _ | .inr _ => e _) p)
theorem thrice {ι γ : Type} {p : Left V γ} {p' : Keyed ι Unit V γ} (h : Marks p p') :
    Marks (((p >>= pure) >>= pure) >>= pure) (((p' >>= pure) >>= pure) >>= pure) := by simpa only [bind_pure] using h
theorem run_none {Q : Type} {R : Q → Type} {c : Q → Bool} {h : (z : Hash) → Common.Prog Q R (Ans z)} (e : ∀ z, Law.Calls c (h z) 0)
    (p : Pairwise.KemCode.Code β) : Law.Spends c (run h p) 0 fun _ _ => True :=
  spends_via (c := fun _ => false) (fun | .inl _ => e _ | .inr _ => e _) (Law.calls_iff.1 (calls_none p))
end MoulinUnaided.Whole.Parts.Called.Carry
