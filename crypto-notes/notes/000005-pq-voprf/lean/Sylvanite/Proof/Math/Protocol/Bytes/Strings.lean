import Sylvanite.Spec.Math.Protocol.Bytes.Strings
import Sylvanite.Spec.Bytes
import Sylvanite.Proof.Math.Oracle.Bridge
import Sylvanite.Proof.Math.Oracle.Split
/-! The games over strings are the typed games, for an adversary that simulates the strings. -/
open ENNReal
namespace Sylvanite.Seeding
open Suite Bridge _root_.Sylvanite.Comp
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq]
  (β : Bridge Bq A Z.Q Z.R)

theorem run_rom {α} (c : Z.M α) :
    (c.run (ro (unif Z.R)) []).map Prod.fst = (c.run Z.rom Z.noLogs).map Prod.fst := by
  refine run_fst_eq (fun L L' => L' = ((L.left.left, L.left.right.left, L.left.right.right), L.right))
    ?_ c rfl
  rintro q L _ rfl
  have h := run_ro_split (unif Z.R) (ask q) L
  have h3 := fun q => run_ro_split₃ (unif S.R) (ask q) L.left
  simp only [run_ask] at h h3
  refine Lift.mono (Lift.of_map_eq (u := fun o => (o.1,
    ((o.2.left.left, o.2.left.right.left, o.2.left.right.right), o.2.right))) ?_)
    (fun a b e => by subst e; exact ⟨rfl, rfl⟩) le_rfl
  have := congrArg (PMF.map fun o : Z.R q × Log S.Q S.R × Log Z.XQ Z.XR =>
    (o.1, ((o.2.1.left, o.2.1.right.left, o.2.1.right.right), o.2.2))) h
  rw [PMF.map_comp] at this
  refine Eq.trans this ?_
  rcases q with q | q
  · have h4 := congrArg (PMF.map fun o : S.R q × S.Logs => (o.1, (o.2, L.right))) (h3 q)
    rw [PMF.map_comp] at h4
    simp only [prodH, PMF.map_comp]
    refine Eq.trans h4 ?_
    rcases q with q | q | q <;> rfl
  · simp only [prodH, PMF.map_comp]; rfl

section
variable {X σ : Type} {RX : X → Type} (g : ∀ q, σ → Z.M (RX q × σ))
  (toX : ∀ q : Z.Q, Comp X RX (Z.R q))

noncomputable def strBoth : ∀ q : Bq ⊕ X, σ →
    Comp (Bq ⊕ Z.Q) (SumR (RB Bq A) Z.R) (SumR (RB Bq A) RX q × σ)
  | .inl b, s => (·, s) <$> ask (Q := Bq ⊕ Z.Q) (R := SumR (RB Bq A) Z.R) (.inl b)
  | .inr q, s => liftR (g q s)

omit [Fintype A] [DecidableEq Bq] in
theorem liftR_lower {α} (c : Z.M α) : (liftR c).subst β.lower = c.subst β.read := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

theorem liftR_raise {α} (c : Z.M α) (t : β.Tab) : (liftR c).sim β.raise t = (·, t) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

omit [Fintype A] [DecidableEq Bq] in
theorem strBoth_lower {α} (c : Comp (Bq ⊕ X) (SumR (RB Bq A) RX) α) (s : σ) :
    (c.sim (strBoth g) s).subst β.lower = c.sim (onStrings β g) s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih =>
    simp only [sim_query, subst_bind, ih]
    rcases q with b | q
    · rfl
    · simp only [strBoth, onStrings, liftR_lower]
  | sample p k ih => exact congrArg _ (funext fun b => ih b s)

theorem subst_toX (h : ∀ q s, (toX q).sim g s = (·, s) <$> ask q) {α} (c : Z.M α) (s : σ) :
    (c.subst toX).sim g s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => simp only [subst_query, sim_bind, h]; exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

theorem strBoth_raise (h : ∀ q s, (toX q).sim g s = (·, s) <$> ask q) {α}
    (c : Comp (Bq ⊕ X) (SumR (RB Bq A) RX) α) (s : σ) (t : β.Tab) :
    (c.sim (strBoth g) s).sim β.raise t =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> (c.sim (raiseStr β toX) t).sim g s := by
  induction c generalizing s t with
  | pure a => rfl
  | query q k ih =>
    simp only [sim_query, sim_bind, ih, map_bind]
    rcases q with b | q
    · simp only [strBoth, raiseStr, subst_toX g toX h, sim_map, sim_ask, bind_map_left]
    · simp only [strBoth, raiseStr, liftR_raise, sim_map, sim_ask, bind_map_left]
  | sample p k ih => exact congrArg _ (funext fun b => ih b s t)

theorem cost_raiseStr {w : X → ℕ} (hw : ∀ q, (toX q).Cost w 1) {w' : Bq ⊕ X → ℕ}
    (h1 : ∀ b, w' (.inl b) = 1) (h2 : ∀ q, w' (.inr q) = w q) {α}
    {c : Comp (Bq ⊕ X) (SumR (RB Bq A) RX) α} {n} (hc : c.Cost w' n) (t : β.Tab) :
    (c.sim (raiseStr β toX) t).Cost w n := by
  refine hc.sim ?_ t
  rintro (b | q) t
  · rw [h1]
    simp only [raiseStr, raise]
    split
    · exact (hw _).bind (m := 0) fun _ => .sample _ _ _ fun _ => .pure _ _
    · exact .sample _ _ _ fun _ => .pure _ _
  · rw [h2]; exact (Cost.ask q).map _

theorem cost_raiseStr_zero {w : X → ℕ} (hw : ∀ q, (toX q).Cost w 0) {w' : Bq ⊕ X → ℕ}
    (h2 : ∀ q, w' (.inr q) = w q) {α}
    {c : Comp (Bq ⊕ X) (SumR (RB Bq A) RX) α} {n} (hc : c.Cost w' n) (t : β.Tab) :
    (c.sim (raiseStr β toX) t).Cost w n := by
  refine hc.sim ?_ t
  rintro (b | q) t
  · refine Cost.mono (n := 0) ?_ (Nat.zero_le _)
    simp only [raiseStr, raise]
    split
    · exact (hw _).bind (m := 0) fun _ => .sample _ _ _ fun _ => .pure _ _
    · exact .sample _ _ _ fun _ => .pure _ _
  · rw [h2]; exact (Cost.ask q).map _
end

theorem byteOmuAdv_eq (Adv : ByteOmuAdv Z Bq A) :
    byteOmuAdv β Adv = Z.omuAdv (raiseOmu β Adv) := by
  classical
  let c : Comp (Bq ⊕ Z.Q) (SumR (RB Bq A) Z.R) Bool := do
    let seed ← Comp.coin (PMF.uniformOfFintype Z.Sd)
    let some (_, sk) ← liftR (Z.keyGen seed) | Pure.pure false
    let (fg, n) ← (Adv sk.pk sk.π).sim (strBoth (Z.omuOracle sk)) fun _ => 0
    if S.OneMore n fg then
      liftR (Z.lift (allC (fg.2.map fun io =>
        (fun o => decide (o = some io.2)) <$> S.direct sk fg.1 io.1)))
    else Pure.pure false
  have h1 : c.subst β.lower = byteOmuGame β Adv := by
    simp only [c, byteOmuGame, subst_bind, subst_coin, liftR_lower]
    congr 1; funext seed; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩
    · rfl
    · simp only [subst_bind, strBoth_lower]
      congr 1; funext o
      split_ifs
      · exact liftR_lower ..
      · rfl
  have h2 : Prod.fst <$> c.sim β.raise ([], []) = Z.omuGame (raiseOmu β Adv) := by
    simp only [c, omuGame, sim_bind, sim_coin, liftR_raise, map_bind, bind_map_left]
    congr 1; funext seed; congr 1; funext o
    rcases o with _ | ⟨a, sk⟩
    · rfl
    · simp only [sim_bind, strBoth_raise β (Z.omuOracle sk) toOmu (by rintro (q | q) s <;> rfl), raiseOmu, sim_map,
        map_bind, bind_map_left]
      congr 1; funext o
      split_ifs
      · simp [liftR_raise]
      · rfl
  have h := β.law c
  have h' := run_rom (Z.omuGame (raiseOmu β Adv))
  rw [h1] at h
  rw [byteOmuAdv, omuAdv, ← Privacy.Pr_map _ Prod.fst (· = true),
    ← Privacy.Pr_map _ Prod.fst (· = true), h, ← h', ← h2, run_map, PMF.map_comp]
  rfl

end Sylvanite.Seeding
