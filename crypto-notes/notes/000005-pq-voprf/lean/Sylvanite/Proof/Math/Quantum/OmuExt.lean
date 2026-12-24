import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Proof.Math.Quantum.OmuAt
import Sylvanite.Proof.Math.Protocol.Omu.Rom
/-!
The whole game as a program that has proofs verified, the decrypting server, and the costs of the forger
`QOmuAdv.extract` that hands over its witnesses, which asks one more hash per request.
-/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q}

/-- A verdict read as a witness that nobody uses. -/
noncomputable def accB (b : Bool) : Option S.P.ClWit := if b then some ⟨0, 0⟩ else none

open Classical in
/-- The final test, by calls. -/
noncomputable def finalC {β} (o : S.Forgery × (S.H.Tag → ℕ)) : Comp S.VerQ (S.VerR β) Bool :=
  if S.OneMore o.2 o.1 then allC (o.1.2.map fun io => callW (.check o.1.1 io.1 io.2))
  else pure false

/-- The whole game as a program that has proofs verified. -/
noncomputable def QOmuAdv.whole (A : S.QOmuAdv M) (k : S.Pub) : VProg M Bool Bool :=
  (A k.pk k.π).sim (trans accB k.kid) (fun _ => 0) >>= fun o => liftR (finalC o)

/-- The server after verification: it decrypts. -/
noncomputable def decServer (sk : S.ServerKey) : ∀ q : S.WitQ, Unit → S.M (S.WitR q × Unit)
  | .eval tag ct _, u => (fun r => (some r, u)) <$> S.respond sk.kid tag ct (decrypt sk.coins.S ct)
  | .check tag input out, u => (fun o => (decide (o = some out), u)) <$> S.direct sk tag input

/-! ### Costs -/

theorem cost_trans {β} (acc : β → Option S.P.ClWit) (kid) {a : ℕ} {w : S.VerQ → ℕ} {v : S.OQ → ℕ}
    (h : ∀ q n, (transC acc kid q n).Cost w (v q)) {α} {c : Prog S.R M S.OQ S.OR α} {T : ℕ}
    (hc : c.Cost (weight a v) T) (n) : (c.sim (trans acc kid) n).Cost (weight a w) T := by
  refine Cost.sim (fun x n => ?_) hc n
  rcases x with (I | q) | q
  · exact (Cost.ask (w := weight a w) (R := SumR OpR (S.VerR β)) _).map _
  · exact (Cost.ask (w := weight a w) (R := SumR OpR (S.VerR β)) _).map _
  · exact (h q n).liftR

theorem cost_transC {β} (acc : β → Option S.P.ClWit) (kid) (w : S.VerQ → ℕ) (v : S.OQ → ℕ)
    (hh : ∀ q, w (.inl (toV q)) ≤ v (.hash q))
    (he : ∀ tag req st π w', w (.inl (.inr (.inl (.ht kid tag)))) + (w (.inr (.inl (st, π))) +
      w (.inr (.inr (.eval tag req.ct w')))) ≤ v (.eval tag req))
    (hc : ∀ tag i o, w (.inr (.inr (.check tag i o))) ≤ v (.check tag i o)) (q n) :
    (transC acc kid q n).Cost w (v q) := by
  rcases q with q | ⟨tag, req⟩ | ⟨tag, i, o⟩
  · refine (Cost.map ?_ _).mono (hh q)
    rcases q with q | q | q <;> exact Cost.ask (w := w) (R := S.VerR β) _
  · have h0 := he tag req
    refine Cost.query' (n := v (.eval tag req) - w (.inl (.inr (.inl (.ht kid tag))))) (fun r => ?_)
      (by have := h0 ⟨kid, tag, 0, req.ct⟩ req.π ⟨0, 0⟩; omega)
    dsimp only [Comp.bind, Comp.subst]
    split
    · rename_i h _
      refine Cost.query' (n := v (.eval tag req) - w (.inl (.inr (.inl (.ht kid tag)))) -
        w (.inr (.inl (⟨kid, tag, h, req.ct⟩, req.π)))) (fun b => ?_)
        (by have := h0 ⟨kid, tag, h, req.ct⟩ req.π ⟨0, 0⟩; omega)
      dsimp only [Comp.bind]
      split
      · rename_i w' _
        exact Cost.query' (n := 0) (fun _ => .pure _ _)
          (by have := h0 ⟨kid, tag, h, req.ct⟩ req.π w'; omega)
      · exact .pure _ _
    · exact .pure _ _
  · exact ((Cost.ask (w := w) (R := S.VerR β) _).map _).mono (hc tag i o)

theorem cost_finalC {β} {w : S.VerQ → ℕ} (hw : ∀ q, w (.inr (.inr q)) = 0) (o) :
    (finalC (β := β) o).Cost w 0 := by
  unfold finalC
  split
  · refine cost_allC _ fun c hc => ?_
    obtain ⟨io, -, rfl⟩ := List.mem_map.1 hc
    exact hw _ ▸ Cost.ask (w := w) (R := S.VerR β) _
  · exact .pure _ _

variable {A : S.QOmuAdv M} {qH qE qV : ℕ}

theorem QOmuAdv.whole_hash (hA : A.Bounded qH qE qV) (k) :
    (A.whole k).Cost (weight 1 ProofSys.wH) qH :=
  (cost_trans _ _ (cost_transC _ _ _ OQ.wH (by rintro (q | q | q) <;> simp [ProofSys.wH, toV, OQ.wH])
    (fun _ _ _ _ _ => le_rfl) fun _ _ _ => le_rfl) (hA _ _).1 _).bind (m := 0)
    fun o => (cost_finalC (fun _ => rfl) o).liftR

theorem QOmuAdv.whole_ver (hA : A.Bounded qH qE qV) (k) :
    (A.whole k).Cost (weight 0 ProofSys.wVer) qE :=
  (cost_trans _ _ (cost_transC _ _ _ OQ.wE (fun _ => le_rfl)
    (fun _ _ _ _ _ => le_rfl) fun _ _ _ => le_rfl) (hA _ _).2.1 _).bind (m := 0)
    fun o => (cost_finalC (fun _ => rfl) o).liftR

variable {X : S.QExtractor} {dl cm : ℕ → ℕ → ℝ≥0∞}

/-- A program without classical calls and with at most one query weighs nothing when queries do
not count. -/
theorem cost_silent {Q Y α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}
    {c : Prog R M Y RY α} (w : Y → ℕ) {n : ℕ} (h : c.Cost (weight 1 fun _ => 2) n) (hn : n ≤ 1) :
    c.Cost (weight 0 w) 0 := by
  induction h with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b hn
  | query x k n _ ih =>
    rcases x with (I | q) | y
    · exact Cost.query' (fun r => ih r (by omega)) le_rfl
    · exact Cost.query' (fun r => ih r (by omega)) le_rfl
    · simp only [weight] at hn; omega

/-- The weight that the extractor's steps pass on. -/
def wOut (w : S.Q ⊕ S.WitQ → ℕ) : S.VerQ → ℕ
  | .inl (.inr q) => w (.inl q)
  | .inr (.inr y) => w (.inr y)
  | _ => 0

theorem cost_step (hX : X.Sound S.RelCl dl cm) (ctx) {M : Reg (S.cl.Q ⊕ S.Q)} (a : ℕ) (ha : a ≤ 1)
    (w : S.Q ⊕ S.WitQ → ℕ) (x) (t) :
    (X.step ctx (M := M) x t).Cost (weight a w) (weight a (wOut w) x) := by
  have le : ∀ {α} {c : Prog S.R (X.reg M) _ (SumR S.R S.WitR) α}, c.Cost (weight 1 w) 0 →
      c.Cost (weight a w) 0 := fun h =>
    h.mono_weight (by rintro ((I | q) | y) <;> simp [weight, ha])
  rcases x with o | (q | q) | v | y
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · refine (cost_silent w (hX.op ctx M o t fun _ => 2) ?_).mono (Nat.zero_le _)
      cases o <;> simp [weight]
    · have := hX.op ctx M o t w
      cases o <;> exact this
  · exact le (hX.own ctx M q t w)
  · rw [hX.hash]; exact (Cost.ask (w := weight a w) (R := SumR OpR (SumR S.R S.WitR)) _).map _
  · exact le (hX.ver ctx M v t w)
  · rw [hX.pass]; exact (Cost.ask (w := weight a w) (R := SumR OpR (SumR S.R S.WitR)) _).map _

/-- The new forger asks one more hash per request. -/
theorem QOmuAdv.extract_bounded (hX : X.Sound S.RelCl dl cm) (hA : A.Bounded qH qE qV) :
    (A.extract X).Bounded (qH + qE) qE qV := fun k => by
  have h := hA k.pk k.π
  refine ⟨(Cost.sim (cost_step hX _ 1 le_rfl _) (cost_trans _ _
      (cost_transC _ _ _ (fun q => q.wH + q.wE) ?_ ?_ ?_) ?_ _) _).map _,
    (Cost.sim (cost_step hX _ 0 zero_le_one _) (cost_trans _ _
      (cost_transC _ _ _ OQ.wE ?_ ?_ ?_) h.2.1 _) _).map _,
    (Cost.sim (cost_step hX _ 0 zero_le_one _) (cost_trans _ _
      (cost_transC _ _ _ OQ.wV ?_ ?_ ?_) h.2.2 _) _).map _⟩
  · rintro (q | q | q) <;> simp [wOut, toV, OQ.wH]
  · intros; simp [wOut, OQ.wH, OQ.wE]
  · intros; simp [wOut]
  · convert h.1.add h.2.1 using 1
    funext x; rcases x with (I | q) | y <;> rfl
  all_goals first
    | (rintro (q | q | q) <;> simp [wOut, toV])
    | (intros; simp [wOut, OQ.wE, OQ.wV, WitQ.wE, WitQ.wV])

end Sylvanite.Suite
