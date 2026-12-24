-- Counterpart under static corruption: `MoulinHelped.Proof.TopCallsFlow`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open Common MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

def Ask.cost : Ask → ℕ
  | .matrix _ => 1 | .weights .. => 1 | .spend .. => 2 | .offsets .. => 1024 | .store .. => 0 | .report _ => 0
def Fine : PostCommit G α → ℕ → (α → ℕ → Prop) → Prop
  | .done a, n, P => P a n
  | .fail, _, _ => True
  | .send _ k, _, P => ∀ r l, Fine (k r l) 1024 P
  | .ask x k, n, P => x.cost ≤ n ∧ ∀ y, Fine (k y) (n - x.cost) P
def Tame (p : PostCommit G α) : Prop := Fine p 1024 fun _ _ => True

theorem fine_bind {p : PostCommit G α} {f : α → PostCommit G β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Fine p n fun a m => Fine (f a) m P) : Fine (p >>= f) n P := by
  induction p generalizing n with
  | done a => exact h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem fine_map {p : PostCommit G α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} (h : Fine p n fun a m => P (f a) m) :
    Fine (f <$> p) n P := fine_bind h
theorem fine_flight (m : Outgoing G OutputShares) {n : ℕ} {P : Broadcast G × (Party G → Vals) → ℕ → Prop} (h : ∀ r l, P (r, l) 1024) :
    Fine (exchange m : PostCommit G _) n P := fun r l => h r l
theorem fine_ask (x : Ask) {n : ℕ} {P : x.Ans → ℕ → Prop} (c : x.cost ≤ n) (h : ∀ y, P y (n - x.cost)) :
    Fine (ask x : PostCommit G _) n P := ⟨c, h⟩
theorem fine_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) {n : ℕ} {P : (ℕ → Vals) → ℕ → Prop}
    (h : ∀ v, P v n) : Fine (fitted s f l : PostCommit G _) n P := by
  unfold fitted; cases fit G.point s f l <;> simp only [Option.elim] <;> first | trivial | exact h _
theorem fine_require (q : Prop) {n : ℕ} {P : Unit → ℕ → Prop} (h : P () n) : Fine (require q : PostCommit G _) n P := by
  unfold require; split
  exacts [h, trivial]
theorem fine_listing (i : Party G) (s e : Finset (Party G)) (x : OutputShares → Vals) (st : Step) {n : ℕ}
    {P : (Party G → Vals) → ℕ → Prop} (h : ∀ l, P l 1024) : Fine (listing i s e x st : PostCommit G _) n P :=
  fine_map (fine_flight _ fun _ l => h l)
theorem fine_opened (t : Task G) (i : Party G) (x : OutputShares → Vals) (st : Step) {n : ℕ} {P : Vals → ℕ → Prop}
    (h : ∀ v, P v 1024) : Fine (openChecked t i x st) n P :=
  fine_bind (fine_listing _ _ _ _ _ fun _ => fine_bind (fine_fitted _ _ _ fun _ => h _))
theorem fine_spread (t : Task G) (i : Party G) (c : ℕ × ℕ) (x more : OutputShares → Vals) (st : Step) {n : ℕ}
    {P : Vals × Vals → ℕ → Prop} (h : ∀ v, P v 1024) : Fine (openBatched t i c x more st) n P := by
  unfold openBatched
  refine fine_bind (fine_flight _ fun r l => ?_)
  exact fine_bind (fine_fitted _ _ _ fun _ => fine_bind (fine_listing _ _ _ _ _ fun _ =>
    fine_bind (fine_fitted _ _ _ fun _ => h _)))
theorem fine_storing (s : Finset (Party G)) (key : KeyInfo) (share : OutputShares → Vals) {n : ℕ} {P : Unit → ℕ → Prop}
    (h : P () 1024) : Fine (storing s key share : PostCommit G Unit) n P :=
  fine_bind (fine_ask _ (Nat.zero_le _) fun _ => fine_bind (fine_flight _ fun _ _ => fine_ask _ (Nat.zero_le _) fun _ => h))
theorem Fast.Top.fine_listed (i : Party G) {s e s' : Finset (Party G)} {f : ℕ} {x : OutputShares → Vals} {st : Step} {g : Vals → PostCommit G β}
    {n : ℕ} {P : β → ℕ → Prop} (h : ∀ v, Fine (g v) 1024 P) :
    Fine ((do let l ← listing i s e x st; let c ← fitted s' f l; pure (c 0)) >>= g) n P :=
  fine_bind (fine_bind (fine_listing _ _ _ _ _ fun _ => fine_bind (fine_fitted _ _ _ fun _ => h _)))
open MoulinHelped.Adaptive.Fast.Top
theorem Fast.Top.fine_tagTest (t : Task G) (i : Party G) (of k : ℕ) (x : OutputShares → Vals) (s : Vals) (more) {n : ℕ}
    {P : Unit → ℕ → Prop} (h : P () 1024) : Fine (tagTest t i of k x s more) n P := by
  unfold tagTest
  dsimp only
  exact fine_listed i fun _ => fine_listed i fun _ => fine_listed i fun _ => fine_listed i fun _ => fine_require _ h
theorem Fast.Top.fine_summed {l : List ℕ} {c : ℕ × ℕ} {x : OutputShares → ℕ → Vals} {st : Step} {own : ℕ → Prop} {holds : Vals → Prop}
    {n : ℕ} {P : Vals → ℕ → Prop} (h : ∀ v, P v 1024) : Fine (summed l c x st own holds : PostCommit G Vals) n P :=
  fine_map (fine_flight _ fun _ _ => h _)
theorem calm_keying (t : Task G) (i : Party G) (rid : Dig) (no of : ℕ) : Tame (keygenFinish t i rid no of) := by
  unfold keygenFinish Tame
  refine fine_bind (fine_flight _ fun r l => ?_)
  refine fine_bind (fine_opened _ _ _ _ fun v => ?_)
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun A => ?_)
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun g => ?_)
  refine fine_bind (fine_spread _ _ _ _ _ _ fun y => ?_)
  exact fine_bind (fine_require _ (fine_bind (fine_require _ (fine_bind (fine_tagTest _ _ _ _ _ _ _
    (fine_storing _ _ _ trivial))))))
theorem calm_loading (t : Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    Tame (openMaskedKey t i key word told) := by
  unfold openMaskedKey Tame
  exact fine_bind (fine_spread _ _ _ _ _ _ fun _ => fine_bind (fine_ask _ (by simp [Ask.cost]) fun _ => trivial))
theorem calm_handing (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : Tame (resharing t i key ρ no) := by
  unfold resharing Tame
  refine fine_bind (fine_flight _ fun r l => ?_)
  exact fine_bind (fine_require _ (fine_bind (fine_tagTest _ _ _ _ _ _ _ (fine_storing _ _ _ trivial))))
theorem calm_signing (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : Tame (signing t i p ts m) := by
  unfold signing Tame
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun mu => ?_)
  refine fine_bind (fine_flight _ fun r l => ?_)
  refine fine_bind (fine_spread _ _ _ _ _ _ fun w => ?_)
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun pick => ?_)
  refine fine_bind (fine_require _ ?_)
  refine fine_bind (fine_opened _ _ _ _ fun v => ?_)
  refine fine_bind (fine_opened _ _ _ _ fun acc => ?_)
  exact fine_bind (fine_require _ fun _ _ => trivial)
theorem Fast.Top.calm_short (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : Tame (fastSigning t i p ts m) := by
  unfold fastSigning Tame
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun mu => ?_)
  refine fine_bind (fine_summed fun w => ?_)
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun pick => ?_)
  refine fine_bind (fine_require _ ?_)
  refine fine_bind (fine_summed fun x => ?_)
  refine fine_bind (fine_summed fun y => ?_)
  exact fine_bind (fine_summed fun _ => trivial)
end MoulinHelped.Adaptive
