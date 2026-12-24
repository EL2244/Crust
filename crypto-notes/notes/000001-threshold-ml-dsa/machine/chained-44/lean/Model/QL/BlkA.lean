import Model.QL.Defs
import Model.PF2.BlkEnd
/-! The functionality with phases as a program over H. -/
namespace E2E.QM.Bq
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2 E2E.PF2.Bk
open Lighter (CallS AnsS StS Vq)
attribute [local irreducible] unifT draws keyLaw

theorem fullY : Full (univ Y) := ⟨nodup_univ, mem_univ⟩
section
variable (sb : Lighter.Ball) (A : Mat) (k : Lighter.Key)
theorem via_upR {α : Type} (P : Prog Bytes Y α) : (upR P).via (reOf A).real () = P.map fun x => (x, ()) := by
  induction P with
  | ret x => rfl
  | ask x c ih => rw [upR]; exact congrArg (Prog.ask x) (funext fun y => ih y)
  | coin d c ih => exact congrArg (Prog.coin d) (funext fun b => ih b)
theorem via_choose (μ : Y) (ws : List Vq) : (chooseR sb A μ ws).via (reOf A).real () = (KL.choose sb A μ ws).map fun x => (x, ()) := by
  induction ws with
  | nil => rfl
  | cons w l ih =>
    refine congrArg (Prog.coin _) (funext fun d => ?_)
    show ((upR (Lighter.Layer.hashAll (KL.pointsAt A μ w d))).bind fun ys => (chooseR sb A μ l).map
      ((d, if (KL.pointsAt A μ w d).Nodup then KL.select sb ys else none) :: ·)).via (reOf A).real () =
      ((Lighter.Layer.hashAll (KL.pointsAt A μ w d)).bind fun ys => (KL.choose sb A μ l).map
      ((d, if (KL.pointsAt A μ w d).Nodup then KL.select sb ys else none) :: ·)).bind fun x => .ret (x, ())
    rw [prog_via_bind, via_upR, Prog.map, prog_bind_assoc, prog_bind_assoc]
    refine congrArg _ (funext fun ys => ?_)
    show ((chooseR sb A μ l).bind _).via (reOf A).real () = _
    rw [prog_via_bind, ih, Prog.map, Prog.map, prog_bind_assoc, prog_bind_assoc]
    rfl
noncomputable def implH (σ : StS) (q : CallS) : Prog Bytes Y (AnsS × StS) := ((implF sb A k σ q).via (reOf A).real ()).map Prod.fst
theorem implH_hash (σ : StS) (x : Bytes) : implH sb A k σ (.base (.hash x)) = .ask x fun y => .ret (.base (.y y), σ) := by
  unfold implH
  simp only [implF, askH]
  rw [Prog.map, Prog.map, prog_via_bind, via_upR]; rfl
def put (σ : StS) (τ : Tb) : StS := { σ with low := { σ.low with tbl := τ } }
def Plain : CallS → Prop | .base (.hash _) => False | .phase .. => False | _ => True
theorem implH_plain (σ : StS) {q : CallS} (h : Plain q) : implH sb A k σ q = .coin (KL.stepS sb A k σ q) .ret := by
  cases q with
  | base c => cases c <;> first | exact h.elim | rfl
  | phase μ l => exact h.elim
  | test p => rfl
  | release p => rfl
theorem stepS_put (σ : StS) (hb : σ.low.blocks = []) (τ : Tb) {q : CallS} (h : Plain q) (G : AnsS × StS → Rat) :
    (KL.stepS sb A k (put σ τ) q).E G = (KL.stepS sb A k σ q).E fun r => G (r.1, put r.2 τ) := by
  have g : ∀ i a, Lighter.Layer.St.get σ.low i a = .done := fun i a => by unfold Lighter.Layer.St.get; rw [hb]; split <;> rfl
  have g' : ∀ i a, Lighter.Layer.St.get (put σ τ).low i a = .done := g
  cases q with
  | base c =>
    cases c with
    | hash x => exact h.elim
    | key =>
      simp only [Lighter.Layer.stepS, Lighter.Layer.step, E_map, E_pure]
      by_cases c : σ.low.stage = 0
      · rw [if_pos c, if_pos (show (put σ τ).low.stage = 0 from c)]; rfl
      · rw [if_neg c, if_neg (show ¬ (put σ τ).low.stage = 0 from c)]
    | convert V =>
      simp only [Lighter.Layer.stepS, Lighter.Layer.step, E_map, E_pure]
      by_cases c : σ.low.stage = 1
      · rw [if_pos c, if_pos (show (put σ τ).low.stage = 1 from c)]; rfl
      · rw [if_neg c, if_neg (show ¬ (put σ τ).low.stage = 1 from c)]
    | sample row f xa void =>
      simp only [Lighter.Layer.stepS]
      split
      · split
        · simp only [E_bind, E_map]; rfl
        · simp only [E_pure]
      · simp only [E_pure]
    | opn i a μ wa => simp only [Lighter.Layer.stepS, Lighter.Layer.step, g, g', E_map, E_pure]
    | test i a c => simp only [Lighter.Layer.stepS, Lighter.Layer.step, g, g', E_map, E_pure]
    | release i a => simp only [Lighter.Layer.stepS, Lighter.Layer.step, g, g', E_map, E_pure]
  | phase μ l => exact h.elim
  | test p =>
    simp only [Lighter.Layer.stepS, show (put σ τ).phases = σ.phases from rfl]
    split
    · simp only [E_map]; rfl
    · simp only [E_pure]
  | release p =>
    simp only [Lighter.Layer.stepS, show (put σ τ).phases = σ.phases from rfl]
    split
    · simp only [E_pure]; rfl
    · simp only [E_pure]
def Rel2 (σ : StS) (s : StS × Tb) : Prop := σ = put s.1 s.2 ∧ s.1.low.blocks = []
theorem step_H (σ : StS) (s : StS × Tb) (q : CallS) (h : Rel2 σ s) (f : AnsS × StS → Rat) (f' : AnsS × (StS × Tb) → Rat)
    (hf : ∀ a t t', Rel2 t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (KL.stepS sb A k σ q).E f ≤ (wrap (implH sb A k) (lazy (univ Y)) s q).E f' := by
  obtain ⟨σ', τ⟩ := s
  obtain ⟨rfl, hb⟩ := h
  dsimp only at hb
  rw [wrap, E_map]
  by_cases p : Plain q
  · rw [implH_plain sb A k σ' p, stepS_put sb A k σ' hb τ p]
    simp only [run, E_bind, E_pure]
    exact E_mono_supp fun r hr => hf _ _ _ ⟨rfl, (Lighter.Layer.Sc.step_ext hb q hr).1⟩
  · cases q with
    | base c =>
      cases c with
      | hash x =>
        rw [implH_hash]
        simp only [Lighter.Layer.stepS, Lighter.Layer.step, E_map, run, E_bind, E_pure]
        exact E_mono _ fun r => hf _ _ _ ⟨rfl, hb⟩
      | _ => exact (p trivial).elim
    | phase μ l =>
      simp only [implH, implF, Lighter.Layer.stepS, show (put σ' τ).nonce = σ'.nonce from rfl]
      cases (l.map fun p => (p.1, p.2.1)).mapM σ'.nonce with
      | none => simp only [E_pure, Prog.via, Prog.map, Prog.bind, run]; exact hf _ _ _ ⟨rfl, hb⟩
      | some ns =>
        dsimp only
        split
        · rw [E_run_map, Prog.map, prog_via_bind, via_choose, E_run_bind, E_run_map, E_map]
          simp only [Prog.via, run, E_pure]
          exact E_mono _ fun r => hf _ _ _ ⟨rfl, hb⟩
        · simp only [E_pure, Prog.via, Prog.map, Prog.bind, run]; exact hf _ _ _ ⟨rfl, hb⟩
    | test _ => exact (p trivial).elim
    | release _ => exact (p trivial).elim
theorem run_H {α : Type} (P : FS α) (G : α → StS → Rat) (h0 : ∀ a σ, 0 ≤ G a σ) :
    (P.run (KL.stepS sb A k) stS0).E (fun r => G r.1 r.2) ≤
      ((P.via (implH sb A k) stS0).run (lazy (univ Y)) []).E fun r => G r.1.1 (put r.1.2 r.2) :=
  Rat.le_trans (run_sim Rel2 (step_H sb A k) P stS0 (stS0, []) ⟨rfl, rfl⟩ (fun r => G r.1 r.2) (fun r => G r.1 (put r.2.1 r.2.2))
    (fun _ _ _ h => by rw [h.1]; exact Rat.le_refl) fun _ => h0 _ _)
    (le_of_eq' (E_run_via (implH sb A k) (lazy (univ Y)) P stS0 [] fun r => G r.1 (put r.2.1 r.2.2)).symm)
theorem pv_upH {α : Type} (O : Bytes → Y) (P : Prog Bytes Y α) (σ : StS) (G : α × StS → Rat) :
    Q.pv O G ((upH P).via (implH sb A k) σ) = Q.pv O (fun a => G (a, σ)) P := by
  induction P with
  | ret x => rfl
  | ask x c ih => rw [upH]; simp only [Prog.via, implH_hash, Prog.bind, Q.pv]; exact ih (O x)
  | coin d c ih => exact E_congr _ ih
noncomputable def payH (t : Vq) (r : Lighter.Sol × StS) : Prog Bytes Y Bool := ((payF sb A t r.1 r.2.low.used).via (reOf A).real ()).map Prod.fst
theorem run_pay (x : Lighter.Sol) (σ : StS) (τ : Tb) :
    ((payH sb A (KL.abar A k.s) (x, σ)).run (lazy (univ Y)) τ).E (fun r => ind r.1) = KL.finS sb A k 350209 x (put σ τ).low := by
  unfold payH payF Lighter.Layer.finS Lighter.Layer.fin
  rw [E_run_map]
  by_cases c : x.μ ∈ σ.low.used
  · rw [if_pos c, if_pos (show x.μ ∈ (put σ τ).low.used from c)]; simp only [Prog.via, run, E_pure, ind_false]
  · rw [if_neg c, if_neg (show ¬ x.μ ∈ (put σ τ).low.used from c), via_upR, E_run_map]; rfl
theorem via_via {R : HReg} {α : Type} (Z : QP R CallS AnsS α) (σ : StS) :
    (Z.via (implF sb A k) (fun _ => []) σ).via (reOf A).real (fun _ => []) () =
      (Z.via (implH sb A k) (fun _ => []) σ).bind fun r => .ret (r, ()) := by
  induction Z generalizing σ with
  | ret x => rfl
  | ask q c ih =>
    simp only [QP.via, QP.via_bind, QP.via_ofProg, QP.bind_assoc, implH, Prog.map, QP.ofProg_bind]
    exact congrArg _ (funext fun r => ih _ _)
  | coin d c ih => exact congrArg (QP.coin d) (funext fun b => ih b σ)
  | meas I c ih => exact congrArg (QP.meas I) (funext fun o => ih o σ)
  | qry u c ih => simp only [QP.via, QP.bind, List.append_nil]; rw [ih]
end
end E2E.QM.Bq
