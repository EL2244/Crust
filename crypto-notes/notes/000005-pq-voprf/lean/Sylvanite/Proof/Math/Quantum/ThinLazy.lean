import Sylvanite.Proof.Math.Quantum.Via
import Sylvanite.Spec.Math.Quantum.AlgDefs
import Sylvanite.Proof.Math.Quantum.Block
/-! A table that a program samples lazily is a random function drawn in advance, under any handler
into Kraus programs. -/
open ENNReal Filter Topology
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Final
variable {B : Type} [Fintype B] {X Y Q₂ α β σ τ : Type} {RX : X → Type} {RY : Y → Type}
  {R₂ : Q₂ → Type}

theorem tendsto_wp {ι : Type*} {l : Filter ι} {m : KProg B α} (hm : Sub m)
    {f : ι → α → Vec B → ℝ≥0∞} {g : α → Vec B → ℝ≥0∞} (hf : ∀ i a φ, f i a φ ≤ nsq φ)
    (h : ∀ a φ, Tendsto (f · a φ) l (𝓝 (g a φ))) (ψ) :
    Tendsto (fun i => wp m (f i) ψ) l (𝓝 (wp m g ψ)) := by
  induction hm generalizing ψ with
  | pure a => exact h a ψ
  | query i k _ _ ih => exact tendsto_finsetSum _ fun j _ => ih j _
  | sample p k hk ih =>
    have top : nsq ψ + 1 ≠ ∞ := add_ne_top.2 ⟨Eff.nsq.ne_top ψ, one_ne_top⟩
    have nz : nsq ψ + 1 ≠ 0 := by simp
    have e : ∀ F : _ → ℝ≥0∞, Ex p F = (nsq ψ + 1) * Ex p fun b => (nsq ψ + 1)⁻¹ * F b := fun F => by
      rw [ex_const_mul, ← mul_assoc, ENNReal.mul_inv_cancel nz top, one_mul]
    simp only [wp_sample]
    rw [e]; simp only [e fun b => wp (k b) (f _) ψ]
    refine ENNReal.Tendsto.const_mul (tendsto_ex p (fun i b => ?_) fun b =>
      ENNReal.Tendsto.const_mul (ih b ψ) (.inr (ENNReal.inv_ne_top.2 nz))) (.inr top)
    exact (mul_le_mul_right (((wp_mono _ (hf i) _).trans (wp_nsq_le (hk b) ψ)).trans le_self_add)
      _).trans_eq (ENNReal.inv_mul_cancel nz top)

/-- The program that has no branch. -/
def dead : KProg B α := .query ⟨0, Fin.elim0⟩ Fin.elim0

theorem wp_dead (f ψ) : wp (dead : KProg B α) f ψ = 0 := by simp [dead, wp_query]
theorem sub_dead : Sub (dead : KProg B α) := .query _ _ (by simp) fun j => j.elim0

/-- A handler that may abort, on top of `κ`; an abort has weight zero. -/
def killed (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) (κ : ∀ y, τ → KProg B (RY y × τ))
    (x : X) (s : σ × τ) : KProg B (RX x × σ × τ) :=
  (h x s.1).sim κ s.2 >>= fun o => o.1.elim dead fun a => .pure (a.1, a.2, o.2)

theorem sub_killed (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) {κ : ∀ y, τ → KProg B (RY y × τ)}
    (hκ : ∀ y t, Sub (κ y t)) (x s) : Sub (killed h κ x s) :=
  (Sub.sim hκ _ _).bind fun o => by
    rcases o with ⟨_ | a, t⟩
    exacts [sub_dead, .pure _]

theorem wp_killed_step (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) (κ : ∀ y, τ → KProg B (RY y × τ))
    (x s t f ψ) : wp (killed h κ x (s, t)) f ψ = wp ((h x s).sim κ t)
      (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ := by
  rw [killed, wp_bind]
  refine congrArg (wp _ · ψ) (funext fun o => funext fun φ => ?_)
  rcases o with ⟨_ | a, t⟩
  exacts [wp_dead .., rfl]

theorem wp_killed (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) (κ : ∀ y, τ → KProg B (RY y × τ))
    (c : Comp X RX α) (s t f ψ) :
    wp ((c.simE h s).sim κ t) (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ =
      wp (c.sim (killed h κ) (s, t)) f ψ := by
  induction c generalizing s t ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b s t ψ
  | query x k ih =>
    rw [wp_sim_query, wp_killed_step]
    refine (wp_sim_bind ..).trans (congrArg (wp _ · ψ) (funext fun o => funext fun φ => ?_))
    rcases o with ⟨_ | a, t⟩
    exacts [rfl, ih ..]

/-- Answers the right queries from `H`. -/
def atR (H : ∀ q, R₂ q) : ∀ x : X ⊕ Q₂, Comp X RX (SumR RX R₂ x)
  | .inl x => ask x
  | .inr q => .pure (H q)

variable [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  {κ : ∀ x, σ → KProg B (RX x × σ)} {f : α × σ → Vec B → ℝ≥0∞}

theorem mean_wp (hκ : ∀ x s, Sub (κ x s)) (hf : ∀ a φ, f a φ ≤ nsq φ)
    (c : Comp (X ⊕ Q₂) (SumR RX R₂) α) (L : Log Q₂ R₂) (s ψ) :
    Mean (fun H => wp ((c.subst (atR (L.overlay H))).sim κ s) f ψ)
      (wp ((c.sim (keepL (ro (unif R₂))) L).sim κ s) (fun o => f (o.1.1, o.2)) ψ) := by
  have le : ∀ {γ} (c : Comp X RX γ) (g : γ → α) s φ,
      wp (c.sim κ s) (fun o => f (g o.1, o.2)) φ ≤ nsq φ := fun c g s φ =>
    (wp_mono _ (fun _ _ => hf ..) _).trans (wp_nsq_le (Sub.sim hκ _ _) _)
  have exl : ∀ {γ} (p : PMF γ) (φ : Vec B) {F : Finset Q₂ → γ → ℝ≥0∞} {G : γ → ℝ≥0∞},
      (∀ i b, F i b ≤ nsq φ) → (∀ b, Tendsto (F · b) atTop (𝓝 (G b))) →
      Tendsto (fun i => Ex p (F i)) atTop (𝓝 (Ex p G)) := fun p φ F G h h' =>
    tendsto_wp (m := coin p) (.coin p)
      (f := fun i b φ' => if φ' = φ then F i b else 0) (g := fun b φ' => if φ' = φ then G b else 0)
      (fun i b φ' => by split_ifs with e; exacts [e ▸ h i b, zero_le])
      (fun b φ' => by split_ifs; exacts [h' b, tendsto_const_nhds]) φ |>.congr
      (fun i => by simp [wp_coin]) |>.trans_eq (by simp [wp_coin])
  induction c generalizing L s ψ with
  | pure a => simp [Mean, ex_const]
  | sample p k ih =>
    simp only [Mean, subst, sim, wp_sample]
    simp only [Hidden.ex_comm (window R₂ _) p]
    exact exl p ψ (fun _ _ => ex_le_of_le _ fun _ _ => le _ id _ _) fun b => ih b L s ψ
  | query x k ih =>
    rcases x with x | q
    · simp only [Mean, subst_query, sim_query, atR, keepL, wp_sim_bind, wp_sim_map, sim_ask,
        ← wp_Ex]
      exact tendsto_wp (hκ x s) (fun _ _ _ => ex_le_of_le _ fun _ _ => le _ id _ _)
        (fun o φ => ih o.1 L o.2 φ) ψ
    · simp only [Mean, subst_query, sim_query, atR, keepL, wp_sim_bind, sim_coin, wp_map, wp_coin,
        sim_pure, wp_pure]
      cases e : L.get q with
      | some r =>
        rw [ro_of_some _ e, ex_pure]
        simpa [Log.overlay, e, Mean] using ih r L s ψ
      | none =>
        rw [ro_of_none _ e, ex_map]
        refine Tendsto.congr' ?_ (exl (unif R₂ q) ψ
          (fun _ _ => ex_le_of_le _ fun _ _ => le _ id _ _) fun r => ih r (⟨q, r⟩ :: L) s ψ)
        filter_upwards [eventually_ge_atTop {q}] with D hD
        rw [ex_window_update (Finset.singleton_subset_iff.1 hD)]
        refine ex_congr _ fun r _ => ex_congr _ fun H _ => ?_
        rw [Log.overlay_cons e]
        simp [Log.overlay, e]

/-- The same for a translation `h` that keeps the table, when `o` is the translation with the
table as an oracle and `h'` the translation under a fixed function. -/
theorem mean_wp_sim {Z : Type} {RZ : Z → Type} (hκ : ∀ x s, Sub (κ x s))
    (hf : ∀ a φ, f a φ ≤ nsq φ) (o : ∀ z, Comp (X ⊕ Q₂) (SumR RX R₂) (RZ z))
    {h : ∀ z, Log Q₂ R₂ → Comp X RX (RZ z × Log Q₂ R₂)} {h' : (∀ q, R₂ q) → ∀ z, Comp X RX (RZ z)}
    (e : ∀ z L s F ψ, wp ((h z L).sim κ s) F ψ =
      wp (((o z).sim (keepL (ro (unif R₂))) L).sim κ s) F ψ)
    (e' : ∀ H z, (o z).subst (atR H) = h' H z) (A : Comp Z RZ α) (L s ψ) :
    Mean (fun H => wp ((A.subst (h' (L.overlay H))).sim κ s) f ψ)
      (wp ((Prod.fst <$> A.sim h L).sim κ s) f ψ) := by
  have := mean_wp hκ hf (A.subst o) L s ψ
  simp only [subst_subst, e'] at this
  convert this using 1
  rw [wp_sim_map, sim_subst]
  clear this
  induction A generalizing L s ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b L s ψ
  | query x k ih => simp only [sim_query, wp_sim_bind, e, ih]

theorem wp_keepL_liftR (c : Comp Q₂ R₂ β) (L s F) (ψ : Vec B) :
    wp (((liftR c).sim (keepL (ro (unif R₂))) L).sim κ s) F ψ =
      Ex (c.run (ro (unif R₂)) L) fun o => F (o, s) ψ := by
  induction c generalizing L with
  | pure a => simp [liftR, ex_pure]
  | sample p k ih => exact (ex_congr _ fun b _ => ih b L).trans (ex_bind ..).symm
  | query q k ih =>
    simp only [liftR] at ih
    simp only [liftR, subst_query, sim_bind, sim_ask, keepL, wp_bind, sim_coin, wp_map, wp_coin,
      ih, run_query, ex_bind]

theorem subst_atR_liftR (H : ∀ q, R₂ q) (l : List Q₂) : ∃ H', (∀ x ∈ l, H' x = H x) ∧
    (liftR (readAll ask l)).subst (atR (RX := RX) H) = .pure H' := by
  induction l with
  | nil => exact ⟨_, by simp, rfl⟩
  | cons q l ih =>
    obtain ⟨H', h, e⟩ := ih
    refine ⟨Function.update H' q (H q), fun x hx => ?_, ?_⟩
    · by_cases e' : x = q
      · subst e'; simp
      · rw [Function.update_of_ne e', h x (by simpa [e'] using hx)]
    · simp only [liftR] at e
      simp only [liftR, readAll, subst_bind, subst_ask, atR, e]; rfl

namespace Local
variable {Q Q₁ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {RG : G → Type} [DecidableEq Q₁]
  (S : Local R R₁ R₂) {M : Reg Q}

theorem query_congr (q : Query R M) {H H' : ∀ q, R₂ q}
    (h : ∀ x ∈ (M.D.biUnion S.side).toList, H' x = H x) : S.query q H' = S.query q H := by
  unfold query
  congr 1
  funext H₁
  exact Equiv.ext fun w => q.reads _ _ w fun c e => S.dep c _ _ _ _ (fun _ _ => rfl) fun y hy =>
    h y (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨c, q.dom w c e, hy⟩))

/-- An operation when the side oracle is `H`. -/
def opFix (H : ∀ q, R₂ q) : ∀ o : Op R M, Prog R₁ (S.reg M) Q₁ R₁ (OpR o)
  | .act I => ask (Q := Op R₁ (S.reg M) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.act I))
  | .query q => ask (Q := Op R₁ (S.reg M) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.query (S.query q H)))

def stepFix (H : ∀ q, R₂ q) : ∀ x : Op R M ⊕ Q, Prog R₁ (S.reg M) Q₁ R₁ (SumR OpR R x)
  | .inl o => S.opFix H o
  | .inr q => liftR ((S.link q).subst (atR H))

/-- `advStep` when the side oracle is `H`. -/
def advAt (H : ∀ q, R₂ q) : ∀ x : (Op R M ⊕ Q) ⊕ G,
    Comp ((Op R₁ (S.reg M) ⊕ Q₁) ⊕ G) (SumR (SumR OpR R₁) RG) (SumR (SumR OpR R) RG x)
  | .inl x => liftL (S.stepFix H x)
  | .inr g => ask (Q := (Op R₁ (S.reg M) ⊕ Q₁) ⊕ G) (R := SumR (SumR OpR R₁) RG) (.inr g)

/-- A step with the side oracle as an oracle. -/
noncomputable def stepO : ∀ x : Op R M ⊕ Q,
    Comp (((Op R₁ (S.reg M) ⊕ Q₁) ⊕ G) ⊕ Q₂) (SumR (SumR (SumR OpR R₁) RG) R₂) (SumR OpR R x)
  | .inl (.act I) => liftL (liftL (S.opFix (fun _ => Classical.arbitrary _) (.act I)))
  | .inl (.query q) => liftR (readAll ask (M.D.biUnion S.side).toList) >>= fun H =>
      liftL (liftL (S.opFix H (.query q)))
  | .inr q => (S.link q).subst fun
      | .inl x => liftL (liftL (liftR (ask x)))
      | .inr y => liftR (ask y)

theorem stepO_at (H) (x : Op R M ⊕ Q) :
    (S.stepO (G := G) (RG := RG) x).subst (atR H) = liftL (S.stepFix H x) := by
  rcases x with (I | q) | q
  · rfl
  · obtain ⟨H', h, e⟩ := subst_atR_liftR (RX := SumR (SumR OpR R₁) RG) H
      (M.D.biUnion S.side).toList
    rw [stepO, subst_bind, e]
    show Comp.subst _ (liftL (liftL (S.opFix H' (.query q)))) = liftL (S.opFix H (.query q))
    rw [opFix, opFix, ← S.query_congr q h]; rfl
  · simp only [stepO, stepFix, liftL, liftR, subst_subst]
    congr 1; funext x; cases x <;> rfl

theorem wp_stepO {κ : ∀ x : (Op R₁ (S.reg M) ⊕ Q₁) ⊕ G, σ → KProg B (SumR (SumR OpR R₁) RG x × σ)}
    (x : Op R M ⊕ Q) (L s F ψ) : wp ((liftL (S.step x L)).sim κ s) F ψ =
      wp (((S.stepO x).sim (keepL (ro (unif R₂))) L).sim κ s) F ψ := by
  rcases x with (I | q) | q
  · rfl
  · rw [stepO, sim_bind, wp_sim_bind, wp_keepL_liftR]; rfl
  · congr 2
    simp only [step, stepO, cl, liftL, liftR, sim_subst, subst_sim, subst_subst]
    congr 1; funext x L; cases x <;> rfl

theorem mean_adv {κ : ∀ x : (Op R₁ (S.reg M) ⊕ Q₁) ⊕ G, σ → KProg B (SumR (SumR OpR R₁) RG x × σ)}
    (hκ : ∀ x s, Sub (κ x s)) (hf : ∀ a φ, f a φ ≤ nsq φ)
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (L s ψ) :
    Mean (fun H => wp ((A.subst (S.advAt (L.overlay H))).sim κ s) f ψ)
      (wp ((S.adv A L).sim κ s) f ψ) :=
  mean_wp_sim hκ hf (fun | .inl x => S.stepO x | .inr g => liftL (liftR (ask g)))
    (by rintro (x | g) L s F ψ; exacts [S.wp_stepO x L s F ψ, rfl])
    (by rintro H (x | g); exacts [S.stepO_at H x, rfl]) A L s ψ

end Local

section Via
variable {Q Q₁ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {RG : G → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq (Q ⊕ Q₁)]
  [∀ q, Fintype (SumR R R₁ q)] [∀ q, Nonempty (SumR R R₁ q)]
  (S : Local R (SumR R R₁) R₂) (ι : ∀ q : Q ⊕ Q₁, Comp Q R (SumR R R₁ q)) {M : Reg Q}

/-- `viaStep` when the side oracle is `H`. -/
def viaAt (H : ∀ q, R₂ q) : ∀ x : (Op R M ⊕ (Q ⊕ Q₁)) ⊕ G,
    Comp ((Op (SumR R R₁) (S.reg M) ⊕ (Q ⊕ Q₁)) ⊕ G) (SumR (SumR OpR (SumR R R₁)) RG)
      (SumR (SumR OpR (SumR R R₁)) RG x)
  | .inl (.inl o) => liftL (S.opFix H o)
  | .inl (.inr (.inl q)) => liftL (S.stepFix (M := M) H (.inr q))
  | .inl (.inr (.inr q)) => liftL (liftR (ask (R := SumR R R₁) (.inr q)))
  | .inr g => liftR (ask g)

theorem mean_via_from {κ : ∀ x : (Op (SumR R R₁) (S.reg M) ⊕ (Q ⊕ Q₁)) ⊕ G, σ →
      KProg B (SumR (SumR OpR (SumR R R₁)) RG x × σ)}
    (hκ : ∀ x s, Sub (κ x s)) (hf : ∀ a φ, f a φ ≤ nsq φ)
    (A : ((qrom R M).via ι).Adv G RG α) (L s ψ) :
    Mean (fun H => wp ((Comp.subst (viaAt S (Log.overlay L H)) A).sim κ s) f ψ)
      (wp (Comp.sim κ (Prod.fst <$> Comp.sim (viaStep S) A L) s) f ψ) :=
  mean_wp_sim hκ hf (h := viaStep S) (h' := viaAt S) (fun
      | .inl (.inl o) => S.stepO (.inl o)
      | .inl (.inr (.inl q)) => S.stepO (M := M) (.inr q)
      | .inl (.inr (.inr q)) => liftL (liftL (liftR (ask (R := SumR R R₁) (.inr q))))
      | .inr g => liftL (liftR (ask g)))
    (by
      rintro ((o | q | q) | g) L s F ψ
      exacts [S.wp_stepO (.inl o) L s F ψ, S.wp_stepO (.inr q) L s F ψ, rfl, rfl])
    (by
      rintro H ((o | q | q) | g)
      exacts [S.stepO_at H (.inl o), S.stepO_at H (.inr q), rfl, rfl]) A L s ψ

end Via
end Sylvanite.Quantum
