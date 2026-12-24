import Moulin.Proof.Chain.EndAll
import MoulinMajority.Proof.Reduction.Plan
import MoulinMajority.Proof.Reduction.TopBuilt
open Common Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common
open Common (Game)
open Shared.Gauss.Core (muOf highOf checkSis Solved eval_recompute eval_verify noDraw_recompute noDraw_verify noDraw_check pure_le length_muOf support_fixed leaves_mono sis_eq odds_real odds_unif)
open Common (length_take48)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first
variable {β : Type} (C : Caps)

def run (last : Claim → State → P β) (p : Prog Ask Ask.Reply Claim) (s : State) : P β :=
  p.serve (reply (simulate C)) s >>= fun r => last r.1 r.2
def plain (k : Mat → PMF (Vec 6 Fq)) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let t ← sample (k A); pure (A, State.start A t)) (reply (simulate C)) ending
theorem plain_eq (k B) : (plain C k).chance B = (((unif Mat).bind fun A => (k A).bind fun t =>
    lazy (fun _ => unif Out) (run C ending (B A) (.start A t)) fun _ => none) true).toReal := by
  rw [plain, chance_on]; rfl
theorem toKey_law (B : Inner) (i : Mat × Vec 6 Fq) : fixed (fun _ => ()) ((toMLWE C).run B i) =
    lazy (fun _ => unif Out) (run C ending (B i.1) (.start i.1 i.2)) fun _ => none := by
  rw [Layer.run, fixed_aside]
  refine congrArg (lazy _ · _) ?_
  change raise ((B i.1).serve (toMLWE C).host (.start i.1 i.2) >>= fun r => (toMLWE C).last r.1 r.2) = _
  refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans ?_) (funext fun r => raise_lower _))
  exact congrArg (Prog.serve · _ _) (funext fun x => funext fun s => raise_lower _)
theorem unguard (B : Inner) : (core C .first true).chance B ≤ (plain C fun A => keyLaw.map (Common.image A)).chance B := by
  refine on_le _ (fun _ σ s => σ.2 = s) (fun g F F' u => ?_) (fun g x σ s F F' e u => ?_) (fun g a σ s e => ?_) B
  · simp only [Core.fixed_sample, fixed_pure, PMF.bind_map, comp_def, avg_bind, avg_pure]
    exact avg_le_avg fun A _ => avg_le_avg fun s _ => u _ _ _ rfl
  · subst e; rw [fixed_map, avg_map]; exact avg_le_avg fun r _ => u _ _ _ rfl
  · subst e; rw [fixed_map, map_true, ← avg_true]
    have one (b d : Bool) : indB (b && d) ≤ indB b := by cases b <;> cases d <;> simp [indB]
    exact avg_le_avg fun b _ => one ..
theorem to_key (B : Inner) : (plain C fun A => keyLaw.map (Common.image A)).chance B ≤
    (plain C fun _ => unif _).chance B + mlwe ((toMLWE C).run B) := by
  rw [Chain.mlwe, odds_real, odds_unif, plain_eq, plain_eq]
  simp only [toKey_law]
  exact Core.le_add_abs _ _

theorem reply_solving {A t} (x) (s : State) (h : Solving A t s) : Leaves (fun v => Solving A t v.2) (reply (simulate C) x s) := by
  refine leaves_mono (reply_grows C x s) fun v ⟨a, b, g⟩ => ⟨a.trans h.A, b.trans h.T, fun y hy => ?_⟩
  rcases g with ⟨c, d⟩ | ⟨-, mu, r, A, wt, o, l, c, d⟩ <;> dsimp only at c d <;> rw [c] <;> rw [d] at hy
  · exact h.set y hy
  · rcases put_ne hy with e | ⟨j, rfl⟩
    · obtain ⟨m, hm, e⟩ := h.set y e; exact ⟨m, List.mem_cons_of_mem _ hm, e⟩
    · exact ⟨mu, List.mem_cons_self, l, _, rfl⟩
variable (g : Bytes → Out)
theorem run_le {A t} (no : ¬ ∃ x, Finds A t x) (p : Prog Ask Ask.Reply Claim) {s : State} (h : Solving A t s) :
    fixed g (run C ending p s) true ≤
      fixed g (run C (fun o s => (fun b : Prop => decide b) <$> (lastSis o s >>= checkSis A t)) p s) true := by
  refine (fixed_run g _ _ p s).trans_le (le_of_le_of_eq ?_ (fixed_run g _ (fun o s => (fun b : Prop => decide b) <$>
    (lastSis o s >>= checkSis A t)) p s).symm)
  refine val_le_rel (fun s s' => s = s' ∧ Solving A t s) (fun o s _ e => e.1 ▸ last_le g o e.2 no)
    (fun x s _ E E' e i => ?_) p s s ⟨rfl, h⟩
  obtain ⟨rfl, e⟩ := e
  exact avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, support_fixed g (reply_solving C x s e) r hr⟩
theorem toSis_run (B : Inner) (i : Mat × Vec 6 Fq) : (toSelfTarget C).run B i = run C lastSis (B i.1) (.start i.1 i.2) := by
  have e (p : P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : aside (toSelfTarget C).ν (upper p) = p := by
    rw [show (toSelfTarget C).ν = fun _ => pure () from funext fun e => e.elim]; exact Core.aside_upper p
  rw [← e (run ..)]
  refine congrArg (aside (toSelfTarget C).ν) ?_
  change (B i.1).serve (toSelfTarget C).host (.start i.1 i.2) >>= (fun r => (toSelfTarget C).last r.1 r.2) = upper (run ..)
  unfold run upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem to_sis (B : Inner) : (plain C fun _ => unif _).chance B ≤ selfTarget ((toSelfTarget C).run B) + eKey := by
  have k : 0 ≤ eKey := div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) (pow_nonneg (Nat.cast_nonneg _) _)
  rw [plain, chance_on, sis_eq, ← ENNReal.toReal_ofReal k, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) ?_
  refine (lazy_le _ _ (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> ((toSelfTarget C).run B i >>= checkSis i.1 i.2))
    (pure false) 1 (.ofReal eKey) fun g => ?_).trans
    (by rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero])
  rw [one_mul]
  refine le_trans ?_ (add_le_add le_self_add le_rfl)
  change fixed g (sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t => run C ending (B A) (.start A t)) true ≤ _
  rw [Core.fixed_sample, Core.fixed_sample, Reprogram.unif_prod, bind_true, bind_true,
    ← avg_const (unif Mat) (.ofReal eKey), ← Core.avg_add]
  refine avg_le_avg fun A _ => le_trans ?_ (add_le_add le_rfl (few_keys A))
  rw [Core.fixed_sample, bind_true, bind_true, ← Core.avg_add]
  refine avg_le_avg fun t _ => ?_
  split_ifs with no
  · exact (PMF.coe_le_one _ _).trans le_add_self
  · rw [add_zero, toSis_run]
    refine (run_le C g no _ ⟨rfl, rfl, fun _ h => (h rfl).elim⟩).trans (le_of_eq ?_)
    unfold run
    rw [LawfulMonad.bind_assoc, _root_.map_bind]
theorem ends : Ends := fun C B => by linarith [unguard C B, to_key C B, to_sis C B]
end MoulinMajority.Reduction
