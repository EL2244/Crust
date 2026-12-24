import Sylvanite.Proof.Math.Uc.RareCost
/-! The hybrid as an adversary in the world of keys. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}
  {cKey cLoad cBlind cEval cFin cVal cExt : ℕ} {qH u qU qE qV qL qS qF : ℕ}

variable (P) in
/-- Named queries become hash queries. -/
noncomputable def toKeys : ∀ x : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point), (Rom Q A).Adv KQ (KQ.Ans P)
    (SumR (SumR (Rom Q A).RE fun _ => A) (SumR (KQ.Ans P) fun _ => A) x)
  | .inl q => alone (Comp.ask q)
  | .inr (.inl q) => call q
  | .inr (.inr (q, _)) => alone (hon (Comp.ask q))

variable (U H) in
/-- Both readings of the program agree under `H`. -/
def Same (c : HProg P β) : Prop := ∀ k : Low P, ((low U c k).eval H).map (fun o => (o.1, o.2.1)) =
  ((c.subst (toKeys P)).sim (keyStep U) k.1).eval H

theorem Same.pure (a : β) : Same U H (.pure a) := fun k => by simp [PMF.pure_map]

theorem Same.bind' {c : HProg P α} {f : α → HProg P β} (h : Same U H c)
    (hf : ∀ k o, May H (low U c k) o → Same U H (f o.1)) : Same U H (c >>= f) := fun k => by
  rw [low_bind, subst_bind, sim_bind, eval_bind, eval_bind, ← h k, PMF.map_bind, PMF.bind_map]
  exact bind_congr_support _ fun o ho => hf k o ho o.2

theorem Same.bind {c : HProg P α} {f : α → HProg P β} (h : Same U H c) (hf : ∀ a, Same U H (f a)) :
    Same U H (c >>= f) := h.bind' fun _ _ _ => hf _

theorem Same.map {c : HProg P α} (h : Same U H c) (f : α → β) : Same U H (f <$> c) :=
  h.bind fun _ => .pure _

theorem Same.coin (p : PMF β) : Same U H (coin p) := fun k => by
  simp [low, PMF.map_comp, Function.comp_def]

theorem Same.kq (q : KQ) : Same U H (kq P q) := fun k => by
  rw [low_kq, eval_map, PMF.map_comp]
  exact (eval_tr _ k.2).trans (congrArg _ (sim_ask (h := keyStep U) (.inr q) k.1).symm)

theorem Same.hash (q : (Rom Q A).E ⊕ Q) : Same U H (alone (Comp.ask q)) := fun k => by
  rw [alone_ask, low, sim_ask, lowStep, eval_map, PMF.map_comp]
  exact (eval_tr _ k.2).trans (congrArg _ (sim_ask (h := keyStep U) (.inl q) k.1).symm)

theorem Same.plain (c : Comp Q (fun _ => A) β) : Same U H (plain P c) := by
  induction c with
  | pure a => exact .pure a
  | query q k ih => exact (Same.hash (.inr q)).bind ih
  | sample p k ih => exact (Same.coin p).bind ih

theorem Same.named {q : Q} (h : P.keep q = false) (n) : Same U H (named P q n) := fun k => by
  have : ((Uc.named P q n).subst (toKeys P)).sim (keyStep U) k.1 = keyStep U (.inl (.inr q)) k.1 :=
    sim_ask (h := keyStep U) (.inl (.inr q)) k.1
  rw [this, low_named]
  simp [keyStep, Shape.logged, h, PMF.pure_map]

theorem Same.mapM {f : α → HProg P β} (h : ∀ a, Same U H (f a)) (l : List α) : Same U H (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _

theorem Same.sim {X σ : Type} {RX : X → Type} {g : ∀ q, σ → HProg P (RX q × σ)}
    (h : ∀ q s, Same U H (g q s)) (Z : Comp X RX α) (s) : Same U H (Z.sim g s) := by
  induction Z generalizing s with
  | pure a => exact .pure _
  | query q k ih => exact (h q s).bind fun _ => ih _ _
  | sample p k ih => exact (Same.coin p).bind fun _ => ih _ _

variable (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
include h

theorem not_keep {q a} (e : P.read q = some a) : P.keep q = false := by
  by_contra hk
  rw [h.static.keep q (by simpa using hk)] at e; cases e

theorem same_output (k : P.Key) (r t x δ n) : Same U H (output bytes k r t x δ n) := by
  refine (Same.plain _).bind' fun k' ⟨c, _⟩ ho => ?_
  cases c with
  | none => exact .pure _
  | some c =>
    obtain ⟨o, g, ho'⟩ := (h.laws H).symbol k r t x
    exact (Same.named (not_keep h ((ho' c (Gives.eq g (may_plain (Avoids.false _) ho).1).symm).2 _)) _).map _

theorem same_hyb (q : EQ Q A free) (s : Hyb C) : Same U H (hybStep U bytes v lim q s) := by
  have val : ∀ sk i t x, Same U H (hybValue bytes (P := P) sk i t x s) := fun sk i t x =>
    (Same.plain _).bind fun _ => (same_output h _ _ _ _ _ _).bind fun _ => .pure _
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [hybStep, hybHash]
    split
    · rename_i e
      refine (Same.kq _).bind fun ⟨i, k⟩ => ?_
      dsimp only; split
      · refine (Same.plain _).bind fun c => ?_
        split
        · split <;> exact (Same.named (not_keep h e) _).map _
        · exact (Same.plain _).map _
      · exact (Same.plain _).map _
    · exact (Same.plain _).map _
  rcases q with ⟨q, hq⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | l | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (Same.plain _).map _
  iterate 4 exact (Same.kq _).map _
  · refine (Same.kq _).bind fun ks => ?_
    split
    exacts [(val _ _ _ _).map _, .pure _]
  · refine (Same.kq _).bind fun ks => ?_
    split
    exacts [(val _ _ _ _).bind fun _ => (Same.plain _).map _, .pure _]
  · exact (Same.kq _).map _
  · simp only [hybStep, hybCall]
    split
    exacts [.pure _, (Same.plain _).map _]
  · simp only [hybStep, hybCall]
    split
    · split_ifs
      · exact .pure _
      refine (Same.plain _).bind fun ⟨⟨l, d⟩, st⟩ => ?_
      cases d with
      | none => exact .pure _
      | some d => exact (Same.mapM (fun _ => same_output h _ _ _ _ _ _) _).bind fun _ => .pure _
    · exact .pure _

theorem same_guard (q : EQ Q A free) (s : Hyb C) : Same U H (guardStep U bytes v lim q s) := by
  unfold guardStep; split
  · split_ifs
    exacts [same_hyb h (.inr _) s, .pure _]
  · exact same_hyb h _ _

variable [Fintype O] [Nonempty O]

theorem bad_le {Z : Env (Rom Q A) free Leak α} {ε} (hb : BindCore U ε)
    (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (hybA U bytes v lim Z) (fun x => x.1.2.1.Bad) ≤
      ε (tHyb S.nOut cBlind cFin cVal qH qV qS qF) u qU qE qL qH := by
  have cost : ∀ (p : Price) (w : ((Rom Q A).E ⊕ Q) ⊕ KQ → ℕ), (∀ q, w (.inl (.inr q)) ≤ p.hash) →
      (∀ q, w (.inr q) ≤ p.k q) → ∀ n, p.hash * tHyb S.nOut cBlind cFin cVal qH qV qS qF +
        (u * p.key + qU * p.upkeep + qE * p.eval + qL * p.load + qH * p.probe) ≤ n →
      ((Z.sim (guardStep U bytes v lim) {}).subst (toKeys P)).Cost w n := fun p w a b n e =>
    (Cost.subst (w := p.h) (fun
      | .inl (.inl e) => e.elim
      | .inl (.inr q) => (Cost.ask _).mono (a q)
      | .inr (.inl q) => (Cost.ask _).mono (b q)
      | .inr (.inr (q, _)) => (Cost.ask _).mono (a q))
      (Cost.sim (guard_cost h p) (hZ.env p _) _)).mono e
  refine le_trans (rom_le fun H => ?_) (hb ((Z.sim (guardStep U bytes v lim) {}).subst (toKeys P))
    _ _ _ _ _ _ (cost ⟨1, 0, 0, 0, 0, 0, 0⟩ _ (by simp) (by simp) _ (by simp))
    (cost ⟨0, 1, 0, 0, 0, 0, 0⟩ _ (by simp) (by simp [Price.k]) _ (by simp))
    (cost ⟨0, 0, 1, 0, 0, 0, 0⟩ _ (by simp) (by simp [Price.k]) _ (by simp))
    (cost ⟨0, 0, 0, 1, 0, 0, 0⟩ _ (by simp) (by simp [Price.k]) _ (by simp))
    (cost ⟨0, 0, 0, 0, 1, 0, 0⟩ _ (by simp) (by simp [Price.k]) _ (by simp))
    (cost ⟨0, 0, 0, 0, 0, 1, 0⟩ _ (by simp) (by simp [Price.k]) _ (by simp))
    (cost ⟨0, 0, 0, 0, 0, 0, 1⟩ _ (by simp) (by simp [Price.k]) _ (by simp)))
  rw [eval_closed, ← guard_eq (h.laws H), ← Same.sim (same_guard h) Z {} (({}, []), []), eval_low_sim,
    Pr_map, Pr_map, Pr_map]

end Sylvanite.Final.Uc
