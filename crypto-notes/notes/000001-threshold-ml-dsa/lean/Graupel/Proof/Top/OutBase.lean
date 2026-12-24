import Graupel.Proof.TextBase
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Reductions.Outer
open Common.Hop
/-! # Graupel: laws of programs for the outer hops, and routes through the game's code -/
noncomputable section
namespace Graupel.Out
open Classical Function Common Common.Threshold
open Common (Tab avg avg_pure lazyT laws lazy_ask_some lazy_ask_none lazy_draw)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc)
open scoped ENNReal
variable {Q Z Z' κ α β σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Laws -/
theorem law_random (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) : (Env.random ν).law p = lazy ν p fun _ => none := by
  have all (T : Tab V) : (lawWith (Env.random ν).answer p T).map Prod.fst = lazy ν p T := by
    induction p generalizing T with
    | ret a => exact PMF.pure_map ..
    | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b T))
    | ask z k ih =>
      refine (PMF.map_bind ..).trans ?_
      cases h : T z with
      | some v => rw [lazy_ask_some k h]; simp only [Env.random, h, PMF.pure_bind]; exact ih v T
      | none =>
        rw [lazy_ask_none k h]; simp only [Env.random, h, PMF.bind_map]; exact congrArg _ (funext fun v => ih v _)
  exact (PMF.pure_bind ..).trans (all _)
/-- The calls of the first family get the values of g. -/
def settle (g : (x : Q) → R x) : (c : Q ⊕ Z) → Prog Z V (Two R V c) | .inl x => pure (g x) | .inr z => call z
theorem fixed_side (g : (x : Q) → R x) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    fixed g (aside ν p) = lazy ν (p.via (settle g)) fun _ => none := by
  rw [aside, fixed_map]; generalize (fun _ => none : Tab V) = T
  induction p generalizing T with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b T))
  | ask c k ih =>
    rcases c with x | z
    · exact ih (g x) T
    · show (fixed g (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)).map _ = lazy ν (.ask z fun v => (k v).via _) T
      cases h : T z with
      | some v => rw [lazy_ask_some _ h]; simp only [keeps, h]; exact ih v T
      | none =>
        rw [lazy_ask_none _ h]; simp only [keeps, h]
        exact (PMF.map_bind ..).trans (congrArg _ (funext fun v => ih v _))
/-- Two uniform functions, one read where P holds and the other elsewhere, give one uniform function. -/
theorem avg_mix [Fintype (κ → β)] [Nonempty (κ → β)] (P : κ → Prop) (φ : (κ → β) → ℝ≥0∞) :
    avg (unif (κ → β)) (fun K => avg (unif (κ → β)) fun K₀ => φ fun c => if P c then K₀ c else K c) = avg (unif (κ → β)) φ := by
  let mix (a b : κ → β) : κ → β := fun c => if P c then a c else b c
  let e := Involutive.toPerm (fun x : (κ → β) × (κ → β) => (mix x.2 x.1, mix x.1 x.2)) fun x => by
    ext c <;> simp only [mix] <;> split_ifs <;> rfl
  let c : ℝ≥0∞ := (Fintype.card (κ → β) : ℝ≥0∞)⁻¹
  have pair (ψ : (κ → β) × (κ → β) → ℝ≥0∞) :
      avg (unif (κ → β)) (fun a => avg (unif (κ → β)) fun b => ψ (a, b)) = ∑' x, c * (c * ψ x) := by
    simp only [avg, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left, c]
  refine (pair fun x => φ (e x).1).trans ((e.tsum_eq fun x => c * (c * φ x.1)).trans ((pair fun x => φ x.1).symm.trans ?_))
  simp only [avg_const]

/-! ## Points that are read once -/
variable (ν : (z : Z) → PMF (V z)) (key : Z → Option κ)
/-- Lists the keys of the points that the program reads. -/
def note (z : Z) (l : List κ) : Prog Z V (V z × List κ) := .ask z fun y => .ret (y, (key z).toList ++ l)
/-- Points with a key get fresh draws. -/
def freshen (z : Z) : Prog Z V (V z) := if (key z).isSome then sample (ν z) else call z
theorem read_once (p : Prog Z V Bool) (l : List κ) (T T' : Tab V) (same : ∀ z, key z = none → T z = T' z)
    (new : ∀ z, ∀ k ∈ key z, k ∉ l → T z = none) :
    lazy ν ((fun r => r.1 && decide r.2.Nodup) <$> p.serve (note key) l) T true ≤ lazy ν (p.via (freshen ν key)) T' true := by
  induction p generalizing l T T' with
  | ret b =>
    show PMF.pure (b && _) true ≤ PMF.pure b true
    cases b; exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (PMF.pure_apply_self _).symm]
  | draw q k ih =>
    exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b l T T' same new).trans_eq (bind_true ..).symm)
  | ask z k ih =>
    show lazy ν (.ask z fun y => _ <$> (k y).serve (note key) ((key z).toList ++ l)) T true ≤
      lazy ν (freshen ν key z >>= fun y => (k y).via _) T' true
    rcases hk : key z with _ | c
    · simp only [freshen, hk, Option.isSome_none, Bool.false_eq_true, if_false, Option.toList_none, List.nil_append]
      show _ ≤ lazy ν (.ask z fun y => (k y).via _) T' true
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some _ ((same z hk).symm.trans h)]; exact ih v l T T' same new
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none _ ((same z hk).symm.trans h), bind_true, bind_true]
        refine avg_le_avg fun v _ => ih v l _ _ (fun y hy => ?_) fun y c hc hl => ?_
        · by_cases e : y = z
          · subst e; simp
          · rw [update_of_ne e, update_of_ne e, same y hy]
        · rw [update_of_ne (by rintro rfl; simp [hk] at hc), new y c hc hl]
    · simp only [freshen, hk, Option.isSome_some, if_true, Option.toList_some, List.singleton_append]
      by_cases old : c ∈ l
      · refine le_of_eq_of_le ?_ zero_le
        have lost (p : Prog Z V Bool) (l : List κ) (T) (h : ¬ l.Nodup) :
            lazy ν ((fun r => r.1 && decide r.2.Nodup) <$> p.serve (note key) l) T true = 0 := by
          induction p generalizing l T with
          | ret b => exact PMF.pure_apply_of_ne _ _ (by simp [h])
          | draw q k ih => exact (bind_true ..).trans (by simp only [avg]; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (ih b l T h)))
          | ask z k ih =>
            have h' : ¬ ((key z).toList ++ l).Nodup := fun n => h (List.Nodup.of_append_right n)
            show lazy ν (.ask z fun y => _ <$> (k y).serve (note key) ((key z).toList ++ l)) T true = 0
            cases e : T z with
            | some v => rw [lazy_ask_some _ e]; exact ih v _ T h'
            | none =>
              rw [lazy_ask_none _ e, bind_true]
              exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (ih b _ _ h'))
        have h' : ¬ (c :: l).Nodup := fun n => (List.nodup_cons.1 n).1 old
        cases e : T z with
        | some v => rw [lazy_ask_some _ e]; exact lost _ _ _ h'
        | none =>
          rw [lazy_ask_none _ e, bind_true]
          exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (lost _ _ _ h'))
      · rw [lazy_ask_none _ (new z c hk old), bind_true]
        refine (avg_le_avg fun v _ => ih v (c :: l) _ T' (fun y hy => ?_) fun y c' hc hl => ?_).trans_eq (bind_true ..).symm
        · rw [update_of_ne (by rintro rfl; simp [hk] at hy), same y hy]
        · rw [update_of_ne (by rintro rfl; simp_all), new y c' hc fun m => hl (List.mem_cons_of_mem _ m)]

/-! ## The game's code -/
instance : ∀ z : Oracle, Countable z.Ans := by rintro (_ | _) <;> infer_instance
instance : ∀ x : PrfInput, Countable x.Ans := by
  rintro (⟨_, _, _ | _, _⟩ | _ | ⟨_, _, _ | _, _⟩) <;> infer_instance
instance : ∀ c : Cell, Countable c.Ans := by rintro (_ | _) <;> infer_instance
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (mo : Moment) (C : Finset Party)
abbrev Conf := Config (scheme F T N)
/-- The run of the game with the answers answer from the state u, and the last step last. -/
def run (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)) (u : σ)
    (last : Forgery types → Conf F T N × σ → Prog Z V β) (A : Adversary F T N) : Prog Z V β :=
  play ((fun y => (y.1, y.2, u)) <$> opening F T N C ora) (hosting F T N ora answer) last A
section
variable (r : (z : Z) → Prog Z' V' (V z)) (ora : (z : Oracle) → Prog Z V z.Ans)
  (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ))
theorem opening_via : (opening F T N C ora).via r = opening F T N C fun z => (ora z).via r := by
  simp only [opening, Hop.via_map, via_twice]
theorem verdict_via (f g) : (verdict F T N mo ora f g).via r = verdict F T N mo (fun z => (ora z).via r) f g := by
  simp only [verdict, Hop.via_map, via_twice]
theorem hosting_via (x g) : (hosting F T N ora answer x g).via r =
    hosting F T N (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) x g := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact Hop.via_map ..
  · simp only [hosting, via_ite, Hop.via_map, Hop.via_pure]
    cases input (g.1.state i : State E).secrets x
    · rfl
    · simp only [Option.elim, Hop.via_serve]
  · rfl
  · exact x.elim
theorem run_via (u : σ) (last : Forgery types → Conf F T N × σ → Prog Z V β) (A) : (run F T N C ora answer u last A).via r =
    run F T N C (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) u (fun f g => (last f g).via r) A := by
  simp only [run, via_play, Hop.via_map, opening_via, hosting_via]
theorem keyed_via (hidden : (c : PrfCall) → Prog Z V c.Ans) (p j x) :
    (keyed F C hidden p j x).via r = keyed F C (fun c => (hidden c).via r) p j x := by
  simp only [keyed, via_ite, Hop.via_pure]
theorem listing_via (hidden : (c : PrfCall) → Prog Z V c.Ans) (p x l) : (listing F C ora hidden p x l).via r =
    listing F C (fun z => (ora z).via r) (fun c => (hidden c).via r) p x l := by
  cases x <;> simp only [listing, Hop.via_map, Hop.via_pure, keyed_via]
end
end Graupel.Out
