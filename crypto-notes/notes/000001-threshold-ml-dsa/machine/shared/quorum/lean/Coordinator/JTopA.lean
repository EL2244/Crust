import Coordinator.JColl
import Moulin.PtTop
/-! The play and the stage over the oracle on Pt. -/
namespace Threshold.Moulin.Out
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {α β δ : Type} {W : Num → Com} {E : Env} {pad : Orc.Pad} {L : Lim}
  {A : Prog (Cmd XQ) Threshold.Ans α}

theorem to_stage (hW : ∀ d, (W d).Fit) (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) {q n x : Nat} (hq : A.Budget Cmd.isXof q)
    (hn : A.Budget Cmd.isCall n) (F : α × World Lang.Store → Orc Bool) (hF : ∀ r, (F r).Budget (fun _ => 1) x) :
    (((A.via (step (codeMachine code) W) (start _)).bind F).run (lazy (MM.univ Y)) []).Pr (·.1) ≤ fac (q + C * n + x) *
      (envLaw.E fun E => Orc.goodPads.E fun pad => runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) (F r)) ind) +
        1 / 2 ^ 278 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have hT : Budget (fun _ => 1) ((A.via (step (codeMachine code) W) (start _)).bind F) (q + C * n + x) :=
    (Budget.via (Blk.step_budget _ W C hK) (hq.add (hn.scale C)) _).bind hF
  unfold Dist.Pr
  refine env_pt _ hT ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via]
  unfold runP
  exact Blk.coins_le hW E pad A F _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
theorem askE_budget (p : XQ) : (askE E pad p).Budget (fun _ => 1) 1 := by
  unfold askE
  cases Orc.answer id E pad p with
  | inl y => trivial
  | inr z => exact ⟨Nat.le_refl _, fun _ => trivial⟩
theorem onto_budget {γ : Type} {T : Orc γ} {n : Nat} (h : T.Budget (fun _ => 1) n) : (onto (askE E pad) T).Budget (fun _ => 1) n :=
  (budget_onto askE_budget h).mono (by omega)
theorem stepP_budget (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (w : World Lang.Store) (c : Cmd XQ) :
    (stepP code W E pad w c).Budget (fun _ => 1) (c.isXof + (C + 2) * c.isCall) := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  have k := (onto_budget (E := E) (pad := pad) (Blk.step_budget _ W C hK w c)).mono (m := c.isXof + (C + 2) * c.isCall)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
  cases c with
  | make p =>
    obtain ⟨_, h1, h2⟩ := hC .make
    simp only [stepP]
    split
    · exact ⟨by show 1 ≤ 0 + (C + 2) * 1; omega, fun _ => ⟨by show 1 ≤ 0 + (C + 2) * 1 - 1; omega, fun _ =>
        budget_map ((onto_budget (Lang.events_budget _ _ h2)).mono (by show _ ≤ 0 + (C + 2) * 1 - 1 - 1; omega)) _⟩⟩
    · trivial
  | _ => exact k
/-- The play and the stage, with what they end in. -/
noncomputable def whole (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) (A : Prog (Cmd XQ) Threshold.Ans α)
    (F : α × World Lang.Store → Orc δ) : PP ((α × World Lang.Store) × δ) :=
  (A.via (stepP code W E pad) (start _)).bind fun r => (onto (askE E pad) (F r)).map (r, ·)
theorem split_le {γ : Type} (T : PP γ) (f : γ → Bool) (G : γ → PP Unit) : runP T (fun x => ind (f x)) ≤
    runP (T.bind fun x => (probe (G x) []).map fun c => f x && !c) ind + runP (T.bind fun x => probe (G x) []) ind := by
  have a : runP T (fun x => ind (f x)) ≤ runP (T.bind fun x => (probe (G x) []).map (x, ·)) fun r => ind (f r.1 && !r.2) + ind r.2 := by
    refine runP_le _ _ _ _ fun Ω => ?_
    rw [under_bind]
    refine E_mono _ fun x => ?_
    rw [gives_under ((probe_gives Ω _).map _)]
    dsimp only
    generalize decide (Clash Ω _) = c
    cases f x <;> cases c <;> simp [ind]
  refine Rat.le_trans a (le_of_eq' ?_)
  unfold runP
  rw [E_add]
  simp only [E_run_bind, E_run_map]
noncomputable def redT (tail : (Num → Com) → Setup → α × Shadow → RC β) (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop)
    (W : Num → Com) (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans α) (pad : Orc.Pad) : RAdv K β := fun E =>
  ((A.via (red code room W U E pad) .init).map id).bind (tail W U)
theorem rprog_eq (U : Setup) (T : RAdv K β) (f) : (rprog U L.cap L.n false (Borne U) T f E).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E (T E) {} ({}, {})).bind fun r => (if Borne U r.1.2 then f E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  unfold rprog playR; rw [via_bind]
theorem whole_budget (hR : Refines code room Rep) {q n x : Nat} (h0 : A.Budget Cmd.isXof q) (h1 : A.Budget Cmd.isCall n)
    {F : α × World Lang.Store → Orc δ} (hx : ∀ r, (F r).Budget (fun _ => 1) x) :
    (whole code W E pad A F).Budget (fun _ => 1) (q + (2 ^ 31 + 2) * n + x) :=
  (Budget.via (stepP_budget _ hR.cost_le) (h0.add (h1.scale _)) _).bind fun r => budget_map (onto_budget (hx r)) _
theorem whole_eq (F : α × World Lang.Store → Orc δ) (f : α × World Lang.Store → δ → Bool) :
    runP ((A.via (stepP code W E pad) (start _)).bind fun r => onto (askE E pad) ((F r).map (f r))) ind =
      runP (whole code W E pad A F) fun x => ind (f x.1 x.2) := by
  unfold runP whole
  simp only [Blk.onto_map, E_run_bind, E_run_map]
end Threshold.Moulin.Out
