import Rime.Mldsa87.Proof.EndPlantMid
import Rime.Mldsa87.Proof.EndPlantOneRoute
import Rime.Mldsa87.Proof.EndPlantSame
import Rime.Mldsa87.Proof.EndPlantTwo
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

def worth (F : Whole → Tabs ρ T) (real guard : Bool) (w : Win) (B : Caller ρ T) : ℝ≥0∞ :=
  avg (unif Whole) fun ω => avg (startLaw real guard) fun y => Hop.val (step O (F ω)) (win (F ω) w) (B y.1) y.2
theorem step_slots (F : Tabs ρ T) (x : Call ρ T) (s : State ρ T) : ∀ r ∈ (step O F x s).support, r.2.A = s.A ∧
    (r.2.slots = s.slots ∨ ∃ tk t a, r.2.slots = update s.slots tk (some ⟨s.A, t, a⟩)) := by
  intro r hr
  cases x with
  | deal rest =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.deal; split_ifs <;> exact ⟨rfl, .inl rfl⟩
  | plant tk a =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.plant
    cases s.dealt with
    | none => exact ⟨rfl, .inl rfl⟩
    | some t => dsimp only; split_ifs; exacts [⟨rfl, .inr ⟨tk, t.1, a, rfl⟩⟩, ⟨rfl, .inl rfl⟩]
  | peek tk mu i =>
    simp only [step] at hr
    cases c : s.slots tk with
    | none => rw [c] at hr; simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, .inl rfl⟩
    | some d =>
      rw [c] at hr; dsimp only at hr
      by_cases a : (¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none) ∧ Named tk mu (F.γ (Box.head mu))
      · rw [if_pos a, PMF.mem_support_bind_iff] at hr
        obtain ⟨b, -, hb⟩ := hr
        by_cases u : b
        · rw [if_pos u, PMF.mem_support_pure_iff] at hb; subst hb; exact ⟨rfl, .inl rfl⟩
        rw [if_neg u] at hb
        split_ifs at hb with v
        · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact ⟨rfl, .inl rfl⟩
        · rw [PMF.mem_support_map_iff] at hb; obtain ⟨z, -, rfl⟩ := hb; exact ⟨rfl, .inl rfl⟩
      · rw [if_neg a, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, .inl rfl⟩
  | _ => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, .inl rfl⟩
theorem avg_congr_on {β : Type} {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, F b = F' b) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun b hb => (h b hb).le) (avg_le_avg fun b hb => (h b hb).ge)
theorem startLaw_mem {real : Bool} {y : (Key × Mat) × State ρ T} (hy : y ∈ (startLaw real true).support) :
    Kept O y.2 ∧ ∀ tk, y.2.slots tk = none := by
  simp only [startLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
  obtain ⟨i, -, t, -, rfl⟩ := hy
  refine ⟨⟨fun n => ?_, fun tk d e => by cases e⟩, fun _ => rfl⟩
  simpa [blank] using n
theorem worth_same {F F' : Whole → Tabs ρ T} {P : Data ρ → Prop} (hF : ∀ ω, (F ω).Same (F' ω) P)
    (hP : ∀ s : State ρ T, Kept O s → ¬ s.lost → ∀ t a, P ⟨s.A, t, a⟩) (real : Bool) (w : Win) (B : Caller ρ T) :
    worth O F real true w B = worth O F' real true w B := by
  unfold worth
  refine congrArg (avg (unif Whole)) (funext fun ω => avg_congr_on fun y hy => ?_)
  obtain ⟨k, n⟩ := startLaw_mem O hy
  refine val_step_congr O (fun s => Slots.All P s.slots) (fun x s g _ _ => (hF ω).step O g x)
    (fun x s g kp l r hr => .inl ?_) (fun o s g _ _ => (hF ω).ends g w o) (B y.1) y.2 (.inl ⟨fun tk d e => (by rw [n tk] at e; cases e), k⟩)
  obtain ⟨-, e | ⟨tk, t, a, e⟩⟩ := step_slots O (F ω) x s r hr
  · rw [e]; exact g
  · rw [e]; intro tk' d c
    by_cases q : tk' = tk
    · subst q; rw [update_self, Option.some.injEq] at c; subst c; exact hP s kp l t a
    · rw [update_of_ne q] at c; exact g tk' d c

variable (g : (z : Deep ρ T) → z.Ans Cn)
theorem take_length (o : Out) : (take 64 o).length = 64 := by
  simp only [take, List.length_take, List.length_ofFn]; rfl
theorem chal_pull (ω : Whole) (d : Data ρ) (c : Coins ρ) (o : Fin ρ.K → Out) (k : Fin ρ.K) :
    chal d (fun y => pull ω g (.f y)) c o k = chalW ω d c o k := by
  unfold chalW chal
  split_ifs
  · simp only [pull, take_length, if_true]
  · rfl
theorem opened_plain (G : (z : Cell ρ T) → z.Ans Cn) (d : Data ρ) (tk : Fin T) (mu : Dig) (k : Fin ρ.K) :
    openedOf O .plain G d tk mu k = none := if_neg (by decide)
theorem addr_plain (d : Data ρ) (tk : Fin T) (mu : Dig) : addr (T := T) .plain d tk mu = (some d, tk, mu) := by
  simp only [addr, if_neg (show Mode.plain ≠ Mode.first by decide)]
theorem digits_plain (ω : Whole) (d : Data ρ) (tk : Fin T) (mu : Dig) :
    digitsOf O .plain (pull ω g) d tk mu = fun k => (g (.seed (ω, d, tk, mu)) k).1 := by
  funext k; unfold digitsOf; rw [opened_plain, addr_plain]; rfl
theorem same_plain (ω : Whole) :
    (tabsOf O .plain (pull ω g)).Same (tabsP O g ω false) fun d => Lemmas.OneRound.Lat.Good ρ.V d.A where
  γ := rfl
  base := rfl
  plants := by simp [tabsOf, tabsP]
  stops := by simp [tabsOf, tabsP]
  may d h := by simp [tabsOf, tabsP, h]
  u := by funext d tk mu; exact digits_plain O g ω d tk mu
  offs := by funext d tk mu k; show (pull ω g (.seed (addr .plain d tk mu)) k).2 = _; rw [addr_plain]; rfl
  coins := by funext d tk mu; show pull ω g (.coins (addr .plain d tk mu)) = _; rw [addr_plain]; rfl
  own := by funext d tk mu; show pull ω g (.own (addr .plain d tk mu)) = _; rw [addr_plain]; rfl
  halt := by
    funext d tk mu l; show haltLaw O (openedOf O .plain (pull ω g) d tk mu) l = haltLaw O (fun _ => none) l
    rw [funext (opened_plain O (pull ω g) d tk mu)]
  sums := by
    funext d tk mu p
    show (if Mode.plain = Mode.planted then keptSums d (openedOf O .plain (pull ω g) d tk mu) p else
      lateSums O d (digitsOf O .plain (pull ω g) d tk mu) p) = lateSums O d (fun k => (g (.seed (ω, d, tk, mu)) k).1) p
    rw [if_neg (by decide), digits_plain]
theorem same_mid (ω : Whole) : (tabsP O g ω true).Same (tabsM O g ω false) fun _ => True where
  γ := rfl
  base := rfl
  plants := by simp [tabsP, tabsM]
  stops := Iff.rfl
  may _ _ := Iff.rfl
  u := rfl
  offs := rfl
  coins := rfl
  own := rfl
  halt := by
    funext d tk mu l
    simp only [tabsP, tabsM, haltLaw, Bool.false_eq_true, false_and, if_false]
    have e : ∀ (c : Prop) (I J : Decidable c) (a b : Prop), (@ite Prop c I a b ↔ @ite Prop c J a b) := fun c I J a b =>
      Iff.of_eq (by congr)
    refine Eq.trans (congrArg (PMF.map · _) (funext fun f => decide_eq_decide.2 Iff.rfl))
      ((halt_mix O (fun k => (chalW ω d (g (.coins (ω, d, tk, mu))) (fun k => g (.own (ω, d, tk, mu) k)) k).isSome = true)
        l).symm.trans ?_)
    exact congrArg _ (funext fun f' => congrArg (PMF.map · _) (funext fun fl =>
      decide_eq_decide.2 (and_congr Iff.rfl (exists_congr fun k => e _ _ _ _ _))))
  sums := by funext d tk mu p; simp [tabsP, tabsM, lateSums]
theorem opened_pull (ω : Whole) (d : Data ρ) (tk : Fin T) (mu : Dig) (k : Fin ρ.K) :
    openedOf O .planted (pull ω g) d tk mu k = (chalW ω d (g (.coins (ω, d, tk, mu))) (fun k => g (.own (ω, d, tk, mu) k)) k).map
      fun ch => O.sum d.A #d.a.H ch d.a.e (d.offset k ch) (d.a.d k) (g (.dice (ω, d, tk, mu)) k) := by
  simp only [openedOf, if_true, addr, if_neg (show Mode.planted ≠ Mode.first by decide)]
  exact congrArg _ (chal_pull g ω d _ _ k)
theorem same_planted (ω : Whole) : (tabsE O g ω false).Same (tabsOf O .planted (pull ω g)) fun _ => True where
  γ := rfl
  base := rfl
  plants := by simp [tabsE, tabsOf]
  stops := by simp [tabsE, tabsOf]
  may _ _ := by simp [tabsE, tabsOf]
  u := by
    funext d tk mu k
    simp only [tabsE, tabsOf, digitsOf, entVal, Bool.false_eq_true, false_and, if_false, opened_pull]; rfl
  offs := by funext d tk mu k; simp [tabsE, tabsOf, entVal, addr, pull]
  coins := by funext d tk mu; simp [tabsE, tabsOf, entVal, addr, pull]
  own := by funext d tk mu; simp [tabsE, tabsOf, entVal, addr, pull]
  halt := by
    funext d tk mu l
    simp only [tabsE, tabsOf, haltLaw, entVal, Bool.false_eq_true, false_and, if_false]
    refine congrArg (PMF.map · _) (funext fun fail => decide_eq_decide.2 (and_congr Iff.rfl (exists_congr fun k => ?_)))
    rw [opened_pull]
    cases chalW ω d (g (.coins (ω, d, tk, mu))) (fun k => g (.own (ω, d, tk, mu) k)) k <;> exact Iff.rfl
  sums := by
    funext d tk mu p
    simp only [tabsE, tabsOf, entVal, Bool.false_eq_true, false_and, if_false, if_true, keptZ, keptSums,
      funext fun k => opened_pull O g ω d tk mu k]
    refine congrArg _ (funext fun k => ?_)
    cases p k with
    | none => rfl
    | some y =>
      cases chalW ω d (g (.coins (ω, d, tk, mu))) (fun k => g (.own (ω, d, tk, mu) k)) k <;> rfl
end Rime.Mldsa87.Ideal
