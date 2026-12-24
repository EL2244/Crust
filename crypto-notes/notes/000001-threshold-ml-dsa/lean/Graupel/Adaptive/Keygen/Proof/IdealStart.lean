import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.IdealStart
/-! # Key generation under adaptive corruption: the ideal game up to the choice of the reduction -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Halves Coin Made Others Public Prepared prepare standIn phi chosenKeys chosenKit seeds Valid)
open Graupel.Keygen.Whole.Start (Later shown mean_public Deal deal_le coin_le mean_draw merge merge_left merge_none mean_aside
  law_left mean_tied)
open IdealKeygen (Choice tiedKeys)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group indep Tamper.Short phi standIn prepare
namespace Start
variable (T N : ℕ) (h : Party) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## The choice -/
/-- The chance of a win if the ideal game answers p from the state u and the table t. -/
def chance (p : Below T N F (Forgery types)) (u : After.Play F T N) (t : Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) (p.serve (below T N F) u >>= fun r => onQuery (verdict T N F c r.1 r.2)) t) fun r => ind r.1
theorem chance_sample {β : Type} (l : PMF β) (k : β → Below T N F (Forgery types)) (u t) :
    chance T N F c (sample l >>= k) u t = mean l fun b => chance T N F c (k b) u t := mean_bind ..
theorem chance_choice (x : Choice) (k : Option Halves → Below T N F (Forgery types)) (κ g t) :
    chance T N F c (call (Sum.inl (Sum.inr x)) >>= k) ⟨false, false, κ, g, []⟩ t = mean (x.draw κ) fun κ' =>
      chance T N F c (k (some (After.parts κ').1)) ⟨true, false, After.withParts κ (After.parts κ'), g, []⟩ t :=
  (mean_bind ..).trans (mean_map ..)
variable (B : (solo T N h F c).Adversary)
/-- The run of the adversary after the first part of the reduction. -/
def running (y : Unit × Bench) : Below T N F (Forgery types) := (B y.1).serve (answering T N h F) y.2 >>= fun r => pure (r.2.kept r.1)
theorem afterChoice_eq (P κ I R t d x K) : afterChoice T N h F c B P κ I R t d x K =
    chance T N F c (running T N h F c B ((), ⟨chosenKit P κ I R, false, .start (chosenKit P κ I R).lead.draw (R.streams h) 0, ∅, 0⟩))
      ⟨true, false, chosenKeys P κ I, dealt T N F t d x K, []⟩ (opened P) := by
  refine congrArg (fun p => mean (lawWith (ro dist) p (opened P)) fun r => ind r.1) (Eq.symm ?_)
  exact (congrArg (· >>= _) (serve_seq ..)).trans (LawfulMonad.bind_assoc ..)
/-- What the reduction does with the reply to its choice. -/
def received (P : Public) (x : Prepared) (t : Vec 6 Fq) (b : Option Halves) : Below T N F (Unit × Bench) :=
  let b : Halves := b.getD 0
  let L := standIn P x.toSeen (b + x.rests.rows + phi 0 P.table x.move 0) t
  sample Others.law >>= fun R => pure ((), ⟨⟨P, x, b, R, L⟩, false, .start L.draw (R.streams h) 0, ∅, 0⟩)
/-- The reduction from its public values on. -/
def chosen (P : Public) (t : Vec 6 Fq) : Below T N F (Forgery types) := sample (prepare P) >>= fun x =>
  (if e : (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
    call (Sum.inl (Sum.inr ⟨⟨x.centre, e.1⟩, x.seeds, e.2⟩)) >>= received T N h F P x t
  else pure none >>= received T N h F P x t) >>= running T N h F c B
theorem chance_chosen (valid : Valid) (P κ Γ w b t d x K) :
    chance T N F c (chosen T N h F c B P (image P.A κ.s)) ⟨false, false, Keygen.Whole.Start.dealt P κ Γ w b, dealt T N F t d x K, []⟩
      (opened P) =
    mean (Keygen.Whole.ideal P κ.value) fun I => mean Others.law fun R => afterChoice T N h F c B P κ I R t d x K := by
  rw [chosen, chance_sample, Keygen.Whole.ideal, mean_bind']
  refine mean_congr _ fun p hp => ?_
  obtain ⟨near, uniform⟩ := valid P p hp
  rw [dif_pos ⟨fun k => (near k).trans (by norm_num), uniform⟩, LawfulMonad.bind_assoc, chance_choice, mean_draw P κ p]
  simp only [mean_bind', mean_pure', afterChoice_eq]
  refine congrArg₂ mean rfl (funext fun Γ => congrArg₂ mean rfl (funext fun w => congrArg _ (funext fun e => ?_)))
  exact chance_sample ..

/-! ## The game -/
/-- The keys are drawn on the oracles of the static game. -/
theorem mean_keys {α : Type} (k : Keys → Prog Query Query.Ans α) (ψ) :
    mean (lawWith (ro Query.law) ((tiedKeys seeds).via (fun z => call (R := Query.Ans) (.inl z)) >>= k) fun _ => none) ψ =
      mean (unif Key) fun ρ => mean (seeds ρ) fun seed => mean Deal.law fun d =>
        mean (lawWith (ro Query.law) (k (d.keys ρ seed)) (merge (d.table ρ seed) fun _ => none)) ψ := by
  rw [mean_lawWith_seq, ← merge_none (V := Oracle.Ans)]
  refine (congrArg (mean · _) (law_left Query.law ..)).trans ((mean_map ..).trans ?_)
  have := mean_tied pure fun r : Keys × Tab Oracle.Ans => mean (lawWith (ro Query.law) (k r.1) (merge r.2 fun _ => none)) ψ
  rw [bind_pure] at this
  refine this.trans ?_
  simp only [lawWith_pure, mean_pure]
/-- The chance of a win once the dealer has drawn and the reduction has its first coin. -/
def begun (d : Deal) (x : Party → RQ) (K : Party × Party → Key) (ρ seed : Key) (ω : Coin) : ℝ≥0∞ :=
  let κ := d.keys ρ seed
  mean Later.law fun z => chance T N F c (chosen T N h F c B (shown ω d.M d.a z) (image d.M d.κ.s))
    ⟨false, false, κ, dealt T N F κ.table (F.hash (.sharing κ.table.toPublished T N)) x K, []⟩
    (merge (merge (d.table ρ seed) fun _ => none) fun _ => none)
theorem game_eq : .ofReal (tied T N F c ((toIdeal T N h F).run B)) =
    mean (unif Key) fun ρ => mean (seeds ρ) fun seed => mean (given (unif Coin) fun ω => ω.bytes 10 = ρ ∧ ω.bytes 12 = seed) fun ω =>
      mean Deal.law fun d => mean (sharing T d.κ.ok) fun x => mean (unif _) fun K => begun T N h F c B d x K ρ seed ω := by
  refine (Env.ofReal_pr ..).trans ((Env.law_true ..).trans ((mean_pure ..).trans ((mean_keys ..).trans ?_)))
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun seed => Eq.trans (congrArg _ (funext fun d => ?_)) (mean_comm ..)))
  refine (mean_bind ..).trans (Eq.trans (congrArg _ (funext fun a => ?_)) (mean_comm ..))
  refine (mean_bind ..).trans (Eq.trans (congrArg _ (funext fun K => ?_)) (mean_comm ..))
  refine (mean_aside dist _ (below T N F) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ (fun r => verdict T N F c r.1 r.2) ind).trans ?_
  refine (chance_sample ..).trans (congrArg _ (funext fun ω => ?_))
  simp only [begun, Later.law, mean_bind', mean_pure']
  iterate 4 refine (chance_sample ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem begun_eq (valid : Valid) (d : Deal) (x K ω) : begun T N h F c B d x K (ω.bytes 10) (ω.bytes 12) ω =
    let κ := d.keys (ω.bytes 10) (ω.bytes 12)
    mean Later.law fun z => mean (Keygen.Whole.ideal (shown ω d.M d.a z) d.κ.value) fun I => mean Others.law fun R =>
      afterChoice T N h F c B (shown ω d.M d.a z) d.κ I R κ.table (F.hash (.sharing κ.table.toPublished T N)) x K := by
  refine congrArg (mean Later.law) (funext fun z => Eq.trans ?_
    (chance_chosen T N h F c B valid (shown ω d.M d.a z) d.κ d.Γ d.w d.b ..))
  refine congrArg (chance T N F c _ _) ?_
  rw [Deal.table]
  iterate 3 rw [merge_left (V' := fun x : Key × PrfInput => x.2.Ans)]
  rw [merge_none, merge_left, merge_left, merge_left, merge_none]
  exacts [rfl, inferInstance, inferInstance, inferInstance]
end Start
open Start

theorem idealStart (valid : Valid) : IdealStart := fun T N h E F c B _ φ bound => by
  rw [ENNReal.ofReal_mul (by positivity), game_eq]
  refine le_trans ?_ (coin_le fun ρ seed ω => mean Deal.law fun d => mean (sharing T d.κ.ok) fun x => mean (unif _) fun K =>
    begun T N h F c B d x K ρ seed ω)
  rw [mean_public]
  refine mean_mono _ fun ω _ => le_trans (le_of_eq ?_) ((deal_le fun M a κ => mean Later.law fun z =>
    mean (Keygen.Whole.ideal (shown ω M a z) κ.value) (φ (shown ω M a z) κ)).trans (mean_mono _ fun d _ => ?_))
  · refine congrArg _ (funext fun M => congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun κ => mean_mul ..))))
  · simp only [begun_eq T N h F c B valid]
    generalize (d.keys (ω.bytes 10) (ω.bytes 12)).table = t
    refine (mean_mono _ fun z _ => mean_mono _ fun I m => bound _ _ I m t (F.hash (.sharing t.toPublished T N))).trans (le_of_eq ?_)
    simp only [mean_comm _ (sharing T d.κ.ok)]
    refine congrArg _ (funext fun x => ?_)
    simp only [mean_comm _ (unif (Party × Party → Key))]
end Graupel.Adaptive.Keygen
