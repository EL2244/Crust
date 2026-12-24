import Moulin.Proof.Chain.Seed
import MoulinHelped.Proof.KeyOnly.End
open Common Common.Hop Shared.Gauss MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Chain (upper)
open Moulin.Proof.Box (Caps Finds Output)
open Common (Game Gains Nothing Sends)
open Shared.Gauss (Key)
open Common.Hop (tools play)
open Shared.Gauss.Four Shared.Gauss.Tidy
open Shared.Gauss.Core (map_decide)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved first
variable (C : Caps) {β : Type}

theorem solver_run (out : Cl → St → β) (B : MoulinMajority.Reduction.Inner) (i : Mat × Vec 6 Fq) :
    (solver C out).run B i = run C (fun o s => pure (out o s)) (B i.1) (.start i.1 i.2) := by
  have e (p : P β) : aside (solver C out).ν (upper p) = p := by
    rw [show (solver C out).ν = fun _ => pure () from funext fun e => e.elim]; exact Core.aside_upper p
  rw [← e (run ..)]
  refine congrArg (aside (solver C out).ν) ?_
  change (B i.1).serve (solver C out).host (.start i.1 i.2) >>= (fun r => (solver C out).last r.1 r.2) = upper (run ..)
  unfold run upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
abbrev odds' (p : P Bool) : ℝ≥0∞ := lazy (fun _ : Bytes => unif Out) p (fun _ => none) true
theorem by'_eq (l : Cl → St → P Bool) (B : MoulinMajority.Reduction.Inner) : (by' C l).chance B =
    (avg (unif Mat) fun A => avg keyLaw fun s => odds' (run C l (B A) (.start A (Common.image A s)))).toReal := by
  rw [by', chance_on]
  refine congrArg _ ((bind_true _ _).trans (congrArg _ (funext fun A => (bind_true _ _).trans ?_)))
  exact Core.avg_map ..
theorem Pr_eq (p : P Prop) : Pr p = (odds' ((fun b : Prop => decide b) <$> p)).toReal := by
  rw [Pr, older.1, odds', lazy_map, map_decide]
theorem run_le' {l l' : Cl → St → P Bool} {Q : MoulinMajority.Reduction.Ask → Prop} {A t} (Inv : St → Prop) {p : Prog MoulinMajority.Reduction.Ask MoulinMajority.Reduction.Ask.Reply Cl}
    (step : ∀ x s, Q x → Inv s → Leaves (Inv ·.2) (reply (simulate C) x s)) (i : Inv (.start A t))
    (last : ∀ g o s, s.A = A → s.T = t → Inv s → fixed g (l o s) true ≤ fixed g (l' o s) true) (hp : Tidy' Q (fun _ => True) p) :
    odds' (run C l p (.start A t)) ≤ odds' (run C l' p (.start A t)) := by
  refine le_of_le_of_eq (lazy_le _ _ (run C l' p (.start A t)) (pure false) 1 0 fun g => ?_)
    (by rw [one_mul, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero, add_zero])
  rw [one_mul, add_zero]
  refine le_trans ?_ le_self_add
  unfold run
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r hr => ?_
  have := ends_serve'' (g := g) (Inv := fun s => s.A = A ∧ s.T = t ∧ Inv s) (fun x s hx h v hv =>
    let a := Core.support_fixed g (reply_grows C x s) v hv
    ⟨a.1.trans h.1, a.2.1.trans h.2.1, Core.support_fixed g (step x s hx h.2.2) v hv⟩) hp _ ⟨rfl, rfl, i⟩ r hr
  exact last g r.1 r.2 this.2.1 this.2.2.1 this.2.2.2
theorem found_le (B : MoulinMajority.IdealSigner.Caller) : (by' C found).chance ((keyFree C).run B) ≤ recover (finder C B) := by
  rw [by'_eq, recover, Pr_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine le_of_le_of_eq ?_ (bind_true _ _).symm
  refine avg_le_avg fun A _ => le_of_le_of_eq (avg_le_avg fun s _ => ?_) (bind_true _ _).symm
  refine (run_le' C (l := found) (l' := fun o s' => pure (decide (Finds A (Common.image A s) ((o.2.find? (Finds s'.A s'.T ·)).getD 0))))
    (fun _ => True) (fun _ _ _ _ => leaves_true _) trivial (fun g o s' a b _ => Core.pure_le fun e => ?_) (tidy_any' _)).trans_eq ?_
  · obtain ⟨x, hx, f⟩ := of_decide_eq_true e
    refine decide_eq_true ?_
    cases k : o.2.find? (Finds s'.A s'.T ·) with
    | none => exact (List.find?_eq_none.1 k x hx (decide_eq_true f)).elim
    | some y => have := List.find?_some k; rw [← b, ← a]; exact of_decide_eq_true this
  · refine congrArg odds' ?_
    show _ = (fun b : Prop => decide b) <$> (finder C B (A, Common.image A s) >>= fun x => pure (Finds A (Common.image A s) x))
    rw [finder, solver_run]
    simp only [run, LawfulMonad.bind_assoc, _root_.map_bind, pure_bind, map_pure]

def Names (rho : Key) : MoulinMajority.Reduction.Ask → Prop | .publish _ r => r = rho | _ => True
theorem tidy_moves {Q Z : Type} {R : Q → Type} {V : Z → Type} {P : Q ⊕ Z → Prop} (ω x k) :
    Tidy' P (fun _ => True) (keygenFree (R := Two R V) C ω x k) := by
  cases x with
  | mask j rid => simp only [keygenFree]; split_ifs; exacts [fun _ => trivial, trivial]
  | seed j =>
    simp only [keygenFree]; split
    · refine tidy_map' (E := fun _ => True) ?_ fun _ _ => trivial
      cases (if j = 0 then ω else none); exacts [fun _ => trivial, trivial]
    · trivial
  | sums j => simp only [keygenFree]; split; exacts [fun _ => trivial, trivial]
  | publish => trivial
  | use u => trivial
theorem tidy_coreAt (ω : Omega) (B : MoulinMajority.IdealSigner.Caller) (A : Mat) : Tidy' (Names (rhoOf ω)) (fun _ => True) ((toCoreAt C ω).run B A) := by
  refine tidy_run' (toCoreAt C ω) (fun s => s.2.1 = ω) (fun _ => rfl) (fun x s e => ?_) (E' := fun _ => True) (fun _ _ _ => trivial) (fun _ => tidy_any' _) A
  obtain ⟨A, ω', k⟩ := s
  obtain rfl : ω' = ω := e
  show Tidy' _ _ ((keyFree C).host x (A, ω', k))
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | κ, x⟩
  · exact ⟨trivial, fun _ => rfl⟩
  · simp only [keyFree]; split_ifs; exacts [rfl, ⟨trivial, fun _ => rfl⟩]
  · exact ⟨trivial, fun _ => rfl⟩
  · cases k <;> rfl
  · rcases k with _ | k
    · cases x <;> first | rfl | exact ⟨trivial, fun _ => rfl⟩
    · cases x with
      | use u => exact ⟨trivial, fun _ => rfl⟩
      | publish =>
        simp only [keyFree]; split
        · exact ⟨rfl, fun | some _ => fun _ => rfl | none => rfl⟩
        · rfl
      | _ => exact tidy_map' (tidy_moves C ..) fun | some _, _ => rfl | none, _ => rfl
  · cases k <;> rfl
theorem reply_names (rho : Key) (x s) (hx : Names rho x) (h : ∀ n ∈ s.named, n.2 = rho) :
    Leaves (fun v => ∀ n ∈ v.2.named, n.2 = rho) (reply (simulate C) x s) := by
  cases x with
  | hashCall y => exact leaves_map _ fun _ => h
  | publish cls r => simp only [reply]; split_ifs; exacts [by rintro _ ⟨⟩; exact hx, h]
  | use u =>
    simp only [reply]; split
    · exact leaves_map _ fun | some _ => h | none => h
    · exact h
def won (B : MoulinMajority.IdealSigner.Caller) (A : Mat) (s : Pair) (rho : Key) (ω : Omega) : ℝ≥0∞ :=
  odds' (run C (fun o _ => (fun b : Prop => decide b) <$> accepts call 55 ⟨rho, A, high (Common.image A s)⟩ (forgery o).1 (forgery o).2)
    ((toCoreAt C ω).run B A) (.start A (Common.image A s)))
theorem nma_eq (B : MoulinMajority.IdealSigner.Caller) : nma (forger C B) = (avg (unif Key) fun rho => avg (unif Mat) fun A => avg keyLaw fun s =>
    avg (given (unif Omega) (rhoOf · = rho)) fun ω => won C B A s rho ω).toReal := by
  rw [nma, Pr_eq]
  refine congrArg _ ((bind_true _ _).trans ((Up.mean_unif_prod _).trans ?_))
  refine congrArg _ (funext fun rho => congrArg _ (funext fun A => (bind_true _ _).trans (congrArg _ (funext fun s => ?_))))
  refine (bind_true _ _).trans (congrArg _ (funext fun ω => congrArg odds' ?_))
  show (fun b : Prop => decide b) <$> ((solver C fun o _ => forgery o).run ((toCoreAt C ω).run B) (A, Common.image A s) >>= fun f =>
    accepts call 55 ⟨rho, A, high (Common.image A s)⟩ f.1 f.2) = _
  rw [solver_run]
  simp only [run, LawfulMonad.bind_assoc, _root_.map_bind, pure_bind]
theorem avg_swap {α γ : Type} (p : PMF α) (q : PMF γ) (f : α → γ → ℝ≥0∞) :
    (avg p fun a => avg q (f a)) = avg q fun c => avg p fun a => f a c := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun c => tsum_congr fun a => mul_left_comm ..
theorem won_le (B A s rho ω) : won C B A s rho ω ≤ 1 := PMF.coe_le_one _ _
theorem named_le (B : MoulinMajority.IdealSigner.Caller) : (by' C named).chance ((keyFree C).run B) ≤ (1 + 1 / 2 ^ 180) * nma (forger C B) := by
  have k : (0 : ℝ) ≤ 1 + 1 / 2 ^ 180 := by positivity
  have le1 {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : avg p f ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans_eq (Core.avg_const p 1)
  rw [by'_eq, nma_eq, ← ENNReal.toReal_ofReal k, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    (le1 _ fun _ => le1 _ fun _ => le1 _ fun _ => le1 _ fun _ => won_le ..))) ?_
  have one (A s) : odds' (run C named ((keyFree C).run B A) (.start A (Common.image A s))) ≤
      .ofReal (1 + 1 / 2 ^ 180) * avg (unif Key) fun rho => avg (given (unif Omega) (rhoOf · = rho)) fun ω => won C B A s rho ω := by
    have a : odds' (run C named ((keyFree C).run B A) (.start A (Common.image A s))) =
        avg (unif Omega) fun ω => odds' (run C named ((toCoreAt C ω).run B A) (.start A (Common.image A s))) := bind_true _ _
    rw [a]
    refine (avg_le_avg fun ω _ => ?_).trans (Seed.mean_le (won C B A s))
    · refine run_le' C (fun s => ∀ n ∈ s.named, n.2 = rhoOf ω) (reply_names C _) nofun (fun g o s' a b h => ?_) (tidy_coreAt C ω B A)
      unfold named
      cases hn : s'.named with
      | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
      | some n => simp only [Option.elim, checks, Chain.State.pk, a, b, h n hn, le_refl]
  refine (avg_le_avg fun A _ => avg_le_avg fun s _ => one A s).trans_eq ?_
  simp only [Core.avg_mul]
  refine congrArg _ ?_
  exact (congrArg _ (funext fun A => avg_swap keyLaw (unif Key) _)).trans (avg_swap (unif Mat) (unif Key) _)
end MoulinHelped.KeyOnly
