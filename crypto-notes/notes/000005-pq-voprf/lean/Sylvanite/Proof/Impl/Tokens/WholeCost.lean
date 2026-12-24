import Sylvanite.Proof.Impl.Tokens.Whole
import Sylvanite.Proof.Math.Tokens.MacRom
/-!
Queries of the reductions of Proof/Impl/Tokens/Whole.lean: hash queries and weighted calls of the keeper, the MAC
layer and `armed`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Wh
open Sylvanite.Tok Sylvanite.Tok.Whole Final Final.Model Final.Scheme Un
variable {Q : Type} {R : Q → Type} {Leak α ι G : Type} {RG : G → Type} (S : Scheme Q R Leak) {M : Model Q R}
  {mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes} (own : ℕ → ι) (k : Kind) (b : Bool) (l : Gate.Limits)
  {n m c d : ℕ}

/-- A weight that does not look at the event of a step. -/
def Blind (v : UQ → ℕ) : Prop := ∀ n e e' f, v (.step n e f) = v (.step n e' f)

theorem cost_fill {w : (M.E ⊕ Q) ⊕ G → ℕ} (v : Shown) {ask : ∀ q : MacQ, M.Adv G RG q.Ans} (h : ∀ q, (ask q).Cost w d) (q) :
    (v.fill ask q).Cost w (d * wStep q) := by
  cases q <;> simp only [Shown.fill] <;> try exact .pure ..
  split
  exacts [((h _).map _).mono (by simp [wStep]), ((h _).map _).mono (by simp [wStep]), .pure ..]

theorem keyed_hashes (h : ∀ k m, (mac k m).QBound d) (key q) : Hashes (keyed (M := M) (G := G) (RG := RG) mac key q) d := by
  cases q; exacts [.hon (h ..), (Hashes.hon (h ..)).map _]

theorem keyed_calls (w key q) : Calls (keyed (M := M) (G := G) (RG := RG) mac key q) w 0 := by
  cases q; exacts [.alone .., (Calls.alone ..).map _]

theorem cost_keeper {w : (M.E ⊕ Q) ⊕ UQ → ℕ} {v : UQ → ℕ} (hv : Blind v) (h : ∀ q, w (.inr q) ≤ v q) (i q s) :
    (Gate.keeper (M := M) (Leak := Leak) l i q s).Cost w (v q) := by
  cases q <;> simp only [Gate.keeper]
  case step =>
    split
    · split
      · exact ((Comp.Cost.ask ..).mono ((h _).trans_eq (hv ..))).map _
      · exact .pure ..
    · exact .pure ..
  case reveal | pair => exact ((Comp.Cost.ask ..).mono (h _)).map _
  all_goals split; exacts [((Comp.Cost.ask ..).mono (h _)).map _, .pure ..]

variable {A : M.Adv UQ (UQ.Ans Leak) α}

theorem kept_hashes (i) (h : Hashes A n) : Hashes (Gate.kept l i A) n :=
  (Hashes.wrap (w := fun _ => 0) (cost_keeper l (fun _ _ _ _ => rfl) (fun _ => le_rfl) i) h (Calls.zero A) _).map _

theorem kept_calls (i) {v} (hv : Blind v) (h : Calls A v n) : Calls (Gate.kept l i A) v n :=
  (Calls.wrap (cost_keeper l hv (fun _ => le_rfl) i) h _).map _

theorem put_weight {v} (hv : Blind v) (q : UQ) (e) : v (q.put (Leak := Leak) e).1 = v q := by
  cases q <;> first | rfl | exact hv ..

variable [Fintype ι] [DecidableEq ι]

/-- The adversary against the gated game makes at most `d` more hash queries for each step. -/
theorem armed_hashes (hm : ∀ k m, (mac k m).QBound d) (h : Hashes A n) (h' : Calls A wStep m) :
    Hashes (armed mac own l A) (n + d * m) :=
  kept_hashes l _ <| ((Hashes.coin _ 0).bind fun _ => (Hashes.wrap (fun q v =>
    Comp.Cost.bind (m := 0) (cost_fill _ (keyed_hashes hm _) q) fun _ => (Hashes.call _).bind (m := 0) fun _ => .pure ..)
    h (h'.smul d) _).map _).mono (by simp)

/-- In a `Blind` weight its calls weigh no more than those of `A`. -/
theorem armed_calls {v} (hv : Blind v) (h : Calls A v n) : Calls (armed mac own l A) v n :=
  kept_calls l _ hv <| ((Calls.coin _ _ 0).bind fun _ => (Calls.wrap (fun q s =>
    (Comp.Cost.bind (cost_fill _ (keyed_calls v _) q) fun e => ((Calls.call v _).mono (put_weight hv q e).le).bind (m := 0)
      fun _ => .pure ..).mono (by simp)) h _).map _).mono (by simp)

theorem blind_step : Blind wStep := fun _ _ _ _ => rfl
end Sylvanite.Impl.Tok.Wh
