import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Quantum.OmuExt
/-! Query counts of the translated adversary. -/
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Bridge Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (at' : ℕ → Option (Fin u)) (pub : Fin u → (C.suite N).Pub) (sec : Fin u → Bytes)

/-- Weights on the calls after translation, bounded call by call. -/
theorem cost_transC {β} (acc : β → Option (C.suite N).P.ClWit) (w : VQ C N u → ℕ) (v : Srv → ℕ)
    (hc : ∀ i j, w (.inr (.inr (.corrupt j))) ≤ v (.corrupt i))
    (hv : ∀ i t x j t' x', w (.inr (.inr (.value j t' x'))) ≤ v (.value i t x))
    (he : ∀ i t r j kid t' st π ct w', w (.inl (.inr (.inl (.ht kid t')))) + (w (.inr (.inl (st, π))) +
      w (.inr (.inr (.eval j t' ct w')))) ≤ v (.eval i t r)) (q) :
    (transC T at' pub sec acc q).Cost w (v q) := by
  cases q with
  | corrupt i =>
    cases e : at' i <;> simp only [transC, e, Option.elim]
    · exact .pure _ _
    · exact ((Cost.ask (w := w) (R := VR C N u β) _).map _).mono (hc _ _)
  | value i t x =>
    cases e : at' i <;> simp only [transC, e, Option.elim]
    · exact .pure _ _
    split
    · exact ((Cost.ask (w := w) (R := VR C N u β) _).map _).mono (hv ..)
    · exact .pure _ _
  | eval i t r =>
    rcases e : at' i with _ | j <;> simp only [transC, e, Option.elim]
    · exact .pure _ _
    split
    swap; · exact .pure _ _
    rename_i t' r' _ _
    have h0 := he i t r j (pub j).kid t'
    refine Cost.query' (n := v (.eval i t r) - w (.inl (.inr (.inl (.ht (pub j).kid t')))))
      (fun a => ?_) (by have := h0 ⟨(pub j).kid, t', 0, r'.ct⟩ r'.π r'.ct ⟨0, 0⟩; omega)
    change Cost w (match (C.suite N).H.toH a with | some h => _ | _ => _) _
    split
    swap; · exact .pure _ _
    rename_i h _
    refine Cost.query' (n := v (.eval i t r) - w (.inl (.inr (.inl (.ht (pub j).kid t')))) -
      w (.inr (.inl (⟨(pub j).kid, t', h, r'.ct⟩, r'.π)))) (fun b => ?_)
      (by have := h0 ⟨(pub j).kid, t', h, r'.ct⟩ r'.π r'.ct ⟨0, 0⟩; omega)
    change Cost w (match acc b with | some h => _ | _ => _) _
    split
    swap; · exact .pure _ _
    rename_i w' _
    exact ((Cost.ask (w := w) (R := VR C N u β) _).map _).mono
      (by have := h0 ⟨(pub j).kid, t', h, r'.ct⟩ r'.π r'.ct w'; omega)
  | _ => exact .pure _ _

theorem cost_trans {β} (acc : β → Option (C.suite N).P.ClWit) {M : Reg (QV C N)} {a b : ℕ}
    {w : VQ C N u → ℕ} {v : Srv → ℕ} (h : ∀ q, (transC T at' pub sec acc q).Cost w (v q))
    (hq : ∀ q, w (.inl q) ≤ b) {α}
    {A : Comp ((Op (RV C N) M ⊕ QV C N) ⊕ Srv) (SumR (SumR OpR (RV C N)) (Srv.Ans ℕ)) α} {n}
    (hA : A.Cost (Sum.elim (weight a fun _ => b) v) n) :
    (A.subst (trans T at' pub sec acc)).Cost (weight a w) n := by
  refine Cost.subst (fun x => ?_) hA
  rcases x with (o | q) | q
  · cases o <;> exact Cost.ask (w := weight a w) (R := SumR OpR (VR C N u β)) _
  · exact (Cost.ask (w := weight a w) (R := SumR OpR (VR C N u β)) _).mono (hq q)
  · exact (h q).liftR

variable {M : Reg (TQ C N)} {α : Type} {A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α}

theorem advV_hashes {n} (h : Model.Hashes A n) :
    Comp.Cost (Sum.elim (weight 1 fun _ => 1) fun _ => 0) (advV T A) n :=
  Cost.mono_weight (by rintro (((I | q) | q) | g) <;> exact le_rfl)
    ((toV C N).keep.hashes ((lay C N).hashes h _) _)

theorem advV_calls {w n} (h : Calls A w n) :
    Comp.Cost (Sum.elim (weight 0 fun _ => 0) w) (advV T A) n :=
  Cost.mono_weight (by rintro (((I | q) | q) | g) <;> exact le_rfl)
    ((toV C N).keep.calls ((lay C N).calls h _) _)

variable {X : QExtractor C N u} {dl cm} (hX : X.Sound (C.suite N).RelCl dl cm)
include hX

omit hX in
/-- The weight that the extractor's steps pass on. -/
def wOut (w : Q₂ C N ⊕ PQ (C.suite N) u → ℕ) : VQ C N u → ℕ
  | .inl (.inr q) => w (.inl q)
  | .inr (.inr y) => w (.inr y)
  | _ => 0

theorem cost_step {M : Reg (QV C N)} (ctx) (a : ℕ) (ha : a ≤ 1) (w : Q₂ C N ⊕ PQ (C.suite N) u → ℕ)
    (x) (t) : (X.step ctx (M := M) x t).Cost (weight a w) (weight a (wOut w) x) := by
  have le : ∀ {α} {c : Prog (R₂ C N) (X.reg M) _ (SumR (R₂ C N) (PR (C.suite N) u)) α},
      c.Cost (weight 1 w) 0 → c.Cost (weight a w) 0 := fun h =>
    h.mono_weight (by rintro ((I | q) | y) <;> simp [weight, ha])
  rcases x with o | (q | q) | v | y
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · refine (cost_silent w (hX.op ctx M o t fun _ => 2) ?_).mono (Nat.zero_le _)
      cases o <;> simp [weight]
    · have := hX.op ctx M o t w
      cases o <;> exact this
  · exact le (hX.own ctx M q t w)
  · rw [hX.hash]
    exact (Cost.ask (w := weight a w) (R := SumR OpR (SumR (R₂ C N) (PR (C.suite N) u))) _).map _
  · exact le (hX.ver ctx M v t w)
  · rw [hX.pass]
    exact (Cost.ask (w := weight a w) (R := SumR OpR (SumR (R₂ C N) (PR (C.suite N) u))) _).map _

omit hX in
theorem cost_corruptAll {M : Reg (Q₂ C N)} {a} {w : Q₂ C N ⊕ PQ (C.suite N) u → ℕ}
    (hw : ∀ j, w (.inr (.corrupt j)) = 0) (l) : (corruptAll (M := M) l).Cost (weight a w) 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons j l ih => exact Cost.query' (n := 0) (fun _ => ih) (by simp [weight, hw])

variable {d : (C.suite N).ServerKey} {ks sec} {qH qE n : ℕ}
  {A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α}

/-- Calls of the servers. -/
theorem advB_calls {w : PQ (C.suite N) u → ℕ} {v : Srv → ℕ} (hc : ∀ j, w (.corrupt j) = 0)
    (hv : ∀ i t x j t' x', w (.value j t' x') ≤ v (.value i t x))
    (he : ∀ i t r j t' ct w', w (.eval j t' ct w') ≤ v (.eval i t r))
    (h : Calls (A₁ (shown ks)) v n) :
    (advB T X d A₁ ks sec).Cost (weight 0 (Sum.elim (fun _ => 0) w)) n := by
  refine (cost_corruptAll (fun _ => hc _) _).bind' (fun _ =>
    Cost.sim (cost_step hX _ 0 zero_le_one _)
    (cost_trans T _ _ _ _ (b := 0) (cost_transC T _ _ _ _ _ v ?_ ?_ ?_) ?_ (advV_calls T h)) _)
    (Nat.zero_add _).le
  · intros; simp [wOut, hc]
  · intros; simpa [wOut] using hv ..
  · intros; simpa [wOut] using he ..
  · rintro (q | q) <;> simp [wOut]

theorem advB_eval (h : Calls (A₁ (shown ks)) Srv.wEval n) : (advB T X d A₁ ks sec).Cost
    (weight 0 (Sum.elim (fun _ => 0) fun | .eval .. => 1 | _ => 0)) n :=
  advB_calls T hX (fun _ => rfl) (by intros; exact Nat.zero_le _) (by intros; exact le_rfl) h

theorem advB_value (h : Calls (A₁ (shown ks)) Srv.wValue n) : (advB T X d A₁ ks sec).Cost
    (weight 0 (Sum.elim (fun _ => 0) fun | .value .. => 1 | _ => 0)) n :=
  advB_calls T hX (fun _ => rfl) (by intros; exact le_rfl) (by intros; exact Nat.zero_le _) h

end Sylvanite.Final.QPrf
