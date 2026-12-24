import Graupel.Keygen.Whole.Proof.Plan
import Graupel.Keygen.Whole.Proof.Made
import Graupel.Keygen.Whole.Proof.Start.Noise
import Common.Tools.Prog
/-! # Key generation: the choice of the reduction in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole.Start
open Classical Finset Function Common Common.Threshold
open IdealKeygen (Choice cutGamma fillConfig)
open Graupel.Release (Entry)
open Tamper (Short)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep Short phi standIn prepare

/-- The keys of the dealer, with its first Γ, seed values and halves c₀. -/
def dealt (P : Public) (κ : Made) (Γ : Gamma) (w : Fin 3 → Parts) (b : Halves) : Keys :=
  ⟨{ P.table with t := image P.A κ.s, bodiesSk := b.1, bodiesOk := b.2 }, κ.s, Γ, κ.g, (κ.sk, w), κ.ok⟩
/-- The draw of the ideal game gives the chosen keys. -/
theorem mean_draw (P : Public) (κ : Made) (p : Prepared) (c : Choice) (Γ w b) (G : Keys → ℝ≥0∞) :
    mean (c.draw (dealt P κ Γ w b)) G = mean (cutGamma κ.s c.centre) fun Γ => mean c.values fun w =>
      mean (indep fun g : Group => if g.Seed then pure 0 else partsOf (gauss 3.2)) fun e => G (chosenKeys P κ ⟨p, Γ, e, w⟩) := by
  refine (mean_bind ..).trans (congrArg _ (funext fun Γ => (mean_bind ..).trans (congrArg _ (funext fun w => ?_))))
  refine Eq.trans ?_ (mean_noise fun e => G (dealt P κ Γ w (phi κ.value P.table Γ w + e))).symm
  refine (mean_bind ..).trans ((mean_map ..).trans (congrArg _ (funext fun e => (mean_bind ..).trans ((mean_map ..).trans
    (congrArg _ (funext fun e' => (mean_pure ..).trans (congrArg (fun b => G (dealt P κ Γ w b)) ?_)))))))
  have move {R : Type} [CommRing R] (a e m : R) : -a + e + m = m - a + e := by ring
  rw [Made.phi_made]
  exact Prod.ext (move ..) (move ..)

variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
abbrev Now := Bool × (Bool × Keys × Config (scheme F T N)) × List Entry
/-- The verdict of the ideal game on a forgery. -/
def verdict (r : Forgery types × Now T N F) : Prog Oracle Oracle.Ans Prop :=
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2
/-- The chance of a win if the ideal game answers p from the state u and the table t. -/
def chance (p : Below T N F (Forgery types)) (u : Now T N F) (t : Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) (p.serve (below T N C F) u >>= fun r => onOracle (verdict T N F r)) t) fun r => ind r.1
theorem chance_sample {β : Type} (l : PMF β) (k : β → Below T N F (Forgery types)) (u t) :
    chance T N C F (sample l >>= k) u t = mean l fun b => chance T N C F (k b) u t := mean_bind ..
theorem chance_choice (c : Choice) (k : Option Halves → Below T N F (Forgery types)) (κ g t) :
    chance T N C F (call (Sum.inl (Sum.inr c)) >>= k) (false, (false, κ, g), []) t = mean (c.draw κ) fun κ =>
      let b := (κ.table.bodiesSk, κ.table.bodiesOk)
      chance T N C F (k (some b)) (true, (false, κ, fillConfig F T N b g), []) t := mean_bind ..
def config (t : Table) (h : Digest) (x : Party → RQ) (K : Party × Party → Key) : Config (scheme F T N) :=
  ⟨⟨t, C.toList.map .corrupt⟩, fun i => ⟨⟨i, T, N, t, h, x i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩, ()⟩

variable (A : Adversary T N C loads F)
/-- The run of the adversary after the first part of the reduction. -/
def running (y : Unit × Kit × Bool × Run) : Below T N F (Forgery types) :=
  (A y.1).serve (toIdeal T N C loads F).host y.2 >>= fun r => pure r.1
theorem afterChoice_eq (P κ I R h x K) : afterChoice T N C loads F A P κ I R h x K =
    chance T N C F (running T N C loads F A ((), chosenKit P κ I R, false, (chosenKit P κ I R).lead.start N C R))
      (true, (false, chosenKeys P κ I, config T N C F (chosenKeys P κ I).table h x K), []) P.opened := by
  refine congrArg (fun p => mean (lawWith (ro dist) p P.opened) fun r => ind r.1) (Eq.symm ?_)
  refine (congrArg (· >>= _) (serve_seq ..)).trans ((LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun r => ?_)))
  exact via_map ..
/-- What the reduction does with the reply to its choice. -/
def received (P : Public) (x : Prepared) (t : Vec 6 Fq) (b : Option Halves) : Below T N F (Unit × Kit × Bool × Run) :=
  let b : Halves := b.getD 0
  let L := standIn P x.toSeen (b + x.rests.rows + phi 0 P.table x.move 0) t
  sample Others.law >>= fun R => pure ((), ⟨P, x, b, R, L⟩, false, L.start N C R)
/-- The reduction from its public values on. -/
def chosen (P : Public) (t : Vec 6 Fq) : Below T N F (Forgery types) := sample (prepare P) >>= fun x =>
  (if h : (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
    call (Sum.inl (Sum.inr ⟨⟨x.centre, h.1⟩, x.seeds, h.2⟩)) >>= received T N C F P x t
  else pure none >>= received T N C F P x t) >>= running T N C loads F A
theorem chance_chosen (valid : Valid) (P κ Γ w b h x K) :
    chance T N C F (chosen T N C loads F A P (image P.A κ.s))
      (false, (false, dealt P κ Γ w b, config T N C F (dealt P κ Γ w b).table h x K), []) P.opened =
    mean (ideal P κ.value) fun I => mean Others.law fun R => afterChoice T N C loads F A P κ I R h x K := by
  rw [chosen, chance_sample, ideal, mean_bind']
  refine mean_congr _ fun p hp => ?_
  obtain ⟨near, uniform⟩ := valid P p hp
  rw [dif_pos ⟨fun k => (near k).trans (by norm_num), uniform⟩, LawfulMonad.bind_assoc, chance_choice, mean_draw P κ p]
  simp only [mean_bind', mean_pure', afterChoice_eq]
  refine congrArg₂ mean rfl (funext fun Γ => congrArg₂ mean rfl (funext fun w => congrArg _ (funext fun e => ?_)))
  exact chance_sample ..
end Graupel.Keygen.Whole.Start
