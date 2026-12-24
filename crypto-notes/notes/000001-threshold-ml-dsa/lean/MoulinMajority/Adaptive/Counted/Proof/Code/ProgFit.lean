-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgFit`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgAll
import MoulinMajority.Counted.Proof.Programs.AlgTwin
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
variable {α β : Type} {E : Library} {v : Val} {c : Code} {a b m M N : ℕ} {P P' : Prop} {r r' : _root_.Cost.Rep α} {s s' : _root_.Cost.Rep β}

class Fit (r r' : _root_.Cost.Rep α) (P : outParam Prop) : Prop where out : P → ∀ x w, r x w → r' x w
scoped instance (priority := 100) [h : _root_.Cost.Sub r r'] : Fit r r' True := ⟨fun _ => h.out⟩
scoped instance [Data α] : Fit (sized a : _root_.Cost.Rep α) (sized b) (a ≤ b) := ⟨fun e _ _ => sized_le e⟩
scoped instance (priority := 1100) : Fit (sized a) fp True := ⟨fun _ => Sub.out⟩
scoped instance : Fit (upto N) (sized b) (wd N ≤ b) := ⟨fun e _ _ u => sized_le e (upto_sized u)⟩
scoped instance : Fit (upto M) (upto N) (M ≤ N) := ⟨fun e _ _ u => ⟨u.1, u.2.trans e⟩⟩
scoped instance [h : Fit r r' P] [h' : Fit s s' P'] : Fit (_root_.Cost.both r s) (_root_.Cost.both r' s') (P ∧ P') :=
  ⟨fun e _ _ u => ⟨h.out e.1 _ _ u.1, h'.out e.2 _ _ u.2⟩⟩
scoped instance {_ : Data β} [h : Fit r r' P] : Fit (table r : _root_.Cost.Rep (β → α)) (table r') P := ⟨fun e _ _ u i => h.out e _ _ (u i)⟩
scoped instance [h : Fit r r' P] : Fit (table r) (lower N r') P := ⟨fun e _ _ u i _ => h.out e _ _ (u i)⟩
scoped instance [Zero α] [h : Fit r r' P] : Fit (capped M r) (table r') P := ⟨fun e _ _ u i => h.out e _ _ (u.1 i)⟩
scoped instance [Zero α] [h : Fit r r' P] : Fit (capped M r) (lower N r') P := ⟨fun e _ _ u i _ => h.out e _ _ (u.1 i)⟩
scoped instance [Zero α] [h : Fit r r' P] : Fit (capped M r) (capped N r') (P ∧ M ≤ N) :=
  ⟨fun e _ _ u => ⟨fun i => h.out e.1 _ _ (u.1 i), fun i l => u.2 i (e.2.trans l)⟩⟩
scoped instance [h : Fit r r' P] : Fit (many r M) (many r' N) (P ∧ M ≤ N) := ⟨fun e _ _ u => many_mono (h.out e.1) u (u.1.trans e.2)⟩
scoped instance : Fit (many never M) (many r' N) (M ≤ N) := ⟨fun e _ _ u => many_mono (fun _ _ g => g.elim) u (u.1.trans e)⟩
class Gets (E : Library) (v : Val) (x : α) (r : _root_.Cost.Rep α) (c : outParam Code) (m : outParam ℕ) (P : outParam Prop) : Prop where
  out : P → Ev E v x r c m
scoped instance {x : α} [h : Ev E v x r c m] [f : Fit r r' P] : Gets E v x r' c m P := ⟨fun e => h.as (f.out e x)⟩
theorem gets {x : α} [h : Gets E v x r c m P] (e : P := by decide +kernel) : Ev E v x r c m := h.out e
end MoulinMajority.Adaptive.Code.Replay
