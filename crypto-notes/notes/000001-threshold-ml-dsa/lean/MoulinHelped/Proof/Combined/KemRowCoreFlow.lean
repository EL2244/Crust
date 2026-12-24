import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinHelped.Proof.Packed.Base
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes.KemSolverCalls
open Classical Shared.Games Moulin.Proof MoulinHelped
variable {G : Setup} {α β : Type}

def added : Ask → ℕ | .report _ => 1 | _ => 0
def Few : PostCommit G α → ℕ → (α → ℕ → Prop) → Prop
  | .done a, n, P => P a n
  | .fail, _, _ => True
  | .send _ k, _, P => ∀ r l, Few (k r l) 1 P
  | .ask x k, n, P => added x ≤ n ∧ ∀ y, Few (k y) (n - added x) P

theorem few_bind {p : PostCommit G α} {f : α → PostCommit G β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Few p n fun a m => Few (f a) m P) : Few (p >>= f) n P := by
  induction p generalizing n with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem few_map {p : PostCommit G α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} (h : Few p n fun a m => P (f a) m) :
    Few (f <$> p) n P := few_bind h
theorem few_flight (m : Outgoing G OutputShares) {n : ℕ} {P : Broadcast G × (Party G → Vals) → ℕ → Prop} (h : ∀ r l, P (r, l) 1) :
    Few (exchange m : PostCommit G _) n P := fun r l => h r l
theorem few_ask (x : Ask) {n : ℕ} {P : x.Ans → ℕ → Prop} (c : added x ≤ n) (h : ∀ y, P y (n - added x)) :
    Few (ask x : PostCommit G _) n P := ⟨c, h⟩
theorem few_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) {n : ℕ} {P : (ℕ → Vals) → ℕ → Prop}
    (h : ∀ v, P v n) : Few (fitted s f l : PostCommit G _) n P := by
  unfold fitted; cases fit G.point s f l <;> simp only [Option.elim] <;> first | trivial | exact h _
theorem few_require (q : Prop) {n : ℕ} {P : Unit → ℕ → Prop} (h : P () n) : Few (require q : PostCommit G _) n P := by
  unfold require; split
  exacts [h, trivial]
theorem few_listing (i : Party G) (s e : Finset (Party G)) (x : OutputShares → Vals) (st : Step) {n : ℕ}
    {P : (Party G → Vals) → ℕ → Prop} (h : ∀ l, P l 1) : Few (listing i s e x st : PostCommit G _) n P :=
  few_map (few_flight _ fun _ l => h l)
theorem few_opened (t : Task G) (i : Party G) (x : OutputShares → Vals) (st : Step) {n : ℕ} {P : Vals → ℕ → Prop}
    (h : ∀ v, P v 1) : Few (openChecked t i x st) n P :=
  few_bind (few_listing _ _ _ _ _ fun _ => few_bind (few_fitted _ _ _ fun _ => h _))
theorem few_spread (t : Task G) (i : Party G) (c : ℕ × ℕ) (x more : OutputShares → Vals) (st : Step) {n : ℕ}
    {P : Vals × Vals → ℕ → Prop} (h : ∀ v, P v 1) : Few (openBatched t i c x more st) n P := by
  unfold openBatched
  refine few_bind (few_flight _ fun r l => ?_)
  exact few_bind (few_fitted _ _ _ fun _ => few_bind (few_listing _ _ _ _ _ fun _ =>
    few_bind (few_fitted _ _ _ fun _ => h _)))
theorem few_storing (s : Finset (Party G)) (key : KeyInfo) (share : OutputShares → Vals) {n : ℕ} :
    Few (storing s key share : PostCommit G Unit) n fun _ _ => True :=
  few_bind (few_ask _ (Nat.zero_le _) fun _ => few_bind (few_flight _ fun _ _ => few_ask _ le_rfl fun _ => trivial))
theorem few_tagTest (t : Task G) (i : Party G) {of n : ℕ} {x s more} {c : ℕ} {P : Unit → ℕ → Prop} (h : ∀ m, P () m) :
    Few (tagTest t i of n x s more) c P := by
  unfold tagTest
  refine few_bind (few_bind (few_listing _ _ _ _ _ fun _ => few_bind (few_fitted _ _ _ fun _ => ?_)))
  refine few_bind (few_bind (few_listing _ _ _ _ _ fun _ => few_bind (few_fitted _ _ _ fun _ => ?_)))
  refine few_bind (few_bind (few_listing _ _ _ _ _ fun _ => few_bind (few_fitted _ _ _ fun _ => ?_)))
  refine few_bind (few_bind (few_listing _ _ _ _ _ fun _ => few_bind (few_fitted _ _ _ fun _ => ?_)))
  exact few_require _ (h _)
theorem few_keying (t : Task G) (i : Party G) (rid : Dig) (no of : ℕ) : Few (keygenFinish t i rid no of) 0 fun _ _ => True := by
  unfold keygenFinish
  refine few_bind (few_flight _ fun r l => ?_)
  refine few_bind (few_opened _ _ _ _ fun v => ?_)
  refine few_bind (few_ask _ (Nat.zero_le _) fun A => ?_)
  refine few_bind (few_ask _ (Nat.zero_le _) fun g => ?_)
  refine few_bind (few_spread _ _ _ _ _ _ fun y => ?_)
  exact few_bind (few_require _ (few_bind (few_require _ (few_bind (few_tagTest _ _ fun _ => few_storing _ _ _)))))
theorem few_loading (t : Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    Few (openMaskedKey t i key word told) 0 fun _ _ => True := by
  unfold openMaskedKey
  exact few_bind (few_spread _ _ _ _ _ _ fun _ => few_bind (few_ask _ (Nat.zero_le _) fun _ => trivial))
theorem few_handing (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : Few (resharing t i key ρ no) 0 fun _ _ => True := by
  unfold resharing
  refine few_bind (few_flight _ fun r l => ?_)
  exact few_bind (few_require _ (few_bind (few_tagTest _ _ fun _ => few_storing _ _ _)))
theorem few_signing (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    Few (signing t i p ts m) 0 fun _ _ => True := by
  unfold signing
  refine few_bind (few_ask _ (Nat.zero_le _) fun mu => ?_)
  refine few_bind (few_flight _ fun r l => ?_)
  refine few_bind (few_spread _ _ _ _ _ _ fun w => ?_)
  refine few_bind (few_ask _ (Nat.zero_le _) fun pick => ?_)
  refine few_bind (few_require _ ?_)
  refine few_bind (few_opened _ _ _ _ fun v => ?_)
  refine few_bind (few_opened _ _ _ _ fun acc => ?_)
  exact few_bind (few_require _ fun _ _ => trivial)
theorem few_summed (l : List ℕ) (n : ℕ × ℕ) (x : OutputShares → ℕ → Vals) (step : Step) (own : ℕ → Prop) (holds : Vals → Prop) {c : ℕ}
    {P : Vals → ℕ → Prop} (h : ∀ v, P v 1) : Few (summed (G := G) l n x step own holds) c P :=
  few_map (few_flight _ fun _ _ => h _)
theorem few_short (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : Few (fastSigning t i p ts m) 0 fun _ _ => True := by
  unfold fastSigning
  refine few_bind (few_ask _ (Nat.zero_le _) fun mu => ?_)
  refine few_bind (few_summed _ _ _ _ _ _ fun w => ?_)
  refine few_bind (few_ask _ (Nat.zero_le _) fun pick => ?_)
  refine few_bind (few_require _ ?_)
  refine few_bind (few_summed _ _ _ _ _ _ fun x => ?_)
  refine few_bind (few_summed _ _ _ _ _ _ fun y => ?_)
  exact few_bind (few_summed _ _ _ _ _ _ fun _ => trivial)
end MoulinHelped.OnBytes.KemSolverCalls
