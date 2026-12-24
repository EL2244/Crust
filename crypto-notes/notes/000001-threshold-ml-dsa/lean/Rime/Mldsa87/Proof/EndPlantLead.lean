import Rime.Mldsa87.Proof.EndPlantLeadBase
import Rime.Mldsa87.Proof.EndPlantPairs
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Deep ρ T) → z.Ans Cn) (ω : Whole)

theorem pick_lead (hT : T ≤ 2 ^ 72) {s : State ρ T} (hk : Kept O s) (hl : ¬ s.lost) {tk : Fin T} {d : Data ρ} {mu : Dig}
    (c : s.slots tk = some d) (n : Named tk mu (ω.1 (head mu))) {k : Fin ρ.K} (ha : d.All (g (.coins (ω, d, tk, mu))) k)
    (lone : Lone ((tabsM O g ω true).x d tk mu) k) {y : Pick}
    (hy : pickOf ρ.filt ((tabsM O g ω true).read s.slots) ((tabsM O g ω true).x d tk mu k) = some y) :
    chalAt g ω d tk mu k = some y.c := by
  have len : ((tabsM O g ω true).x d tk mu k).length = 1088 := One.ptB_length (ρ := ρ) (mu, _)
  have dig : toDig ((tabsM O g ω true).x d tk mu k) = mu := One.toDig_ptB (ρ := ρ) (mu, _)
  have pl : (tabsM O g ω true).place s.slots ((tabsM O g ω true).x d tk mu k) = some (g (.own (ω, d, tk, mu) k)) := by
    unfold Tabs.place
    rw [if_pos len, dig, named_eq (γ := (tabsM O g ω true).γ) hT n c, Option.bind_some,
      if_pos (show (tabsM O g ω true).may d from good_slot O hk hl c),
      spot_eq (show d.All ((tabsM O g ω true).coins d tk mu) k from ha) lone]
    rfl
  have rd : (tabsM O g ω true).read s.slots ((tabsM O g ω true).x d tk mu k) = g (.own (ω, d, tk, mu) k) := by
    unfold Tabs.read; rw [if_pos (show (tabsM O g ω true).plants from trivial), pl]; rfl
  have short (o : Out) : (tabsM O g ω true).read s.slots (take 64 o) = ω.2 (toB64 (take 64 o)) := by
    unfold Tabs.read Tabs.place
    rw [if_pos (show (tabsM O g ω true).plants from trivial), if_neg (by rw [take_length]; decide), Option.getD_none]
    dsimp only [tabsM]
    rw [if_pos (take_length o)]
  unfold pickOf at hy
  rw [rd, short, Option.map_eq_some_iff] at hy
  obtain ⟨ch, h1, rfl⟩ := hy
  exact (if_pos ha).trans h1
def LeadOk (s : State ρ T) : Prop := ∀ tk i mu, s.used tk i = some (some mu) →
  ∃ d, s.slots tk = some d ∧ (i = d.a.lead → Clear g ω d tk mu)
theorem step_lead (hT : T ≤ 2 ^ 72) {s : State ρ T} (h : LeadOk g ω s) (hk : Kept O s) (hl : ¬ s.lost) (x : Call ρ T) :
    step O (tabsM O g ω true) x s = step O (tabsE O g ω true) x s := by
  refine step_eq O (F := tabsM O g ω true) (F' := tabsE O g ω true) rfl (read_lead O g ω hk hl) Iff.rfl (fun tk d c mu => ?_)
    (fun tk d mu i c f n hb p co hp hc v q hq => ?_) x
  · obtain ⟨e1, e2, e3, -⟩ := parts_lead O g ω (fit_slot O hk hl c) tk mu
    exact ⟨e1, e2, e3, fun f => halt_lead O g ω (fit_slot O hk hl c f) tk mu⟩
  have hf := fit_slot O hk hl c f
  refine sums_lead O g ω hf tk mu q fun k y e => ?_
  obtain ⟨e₁, due⟩ := hq k y e
  have lone : Lone ((tabsM O g ω true).x d tk mu) k := by_contra fun m => v ⟨trivial, k, due, m⟩
  have ch := pick_lead O g ω hT hk hl c n (by have := due.2.1; rw [hc] at this; exact this) lone (by rw [hp] at e₁; exact e₁)
  refine ⟨ch, ?_⟩
  have clear : Clear g ω d tk mu := by
    by_cases li : i = d.a.lead
    · exact clear_of_halt O g ω hb li
    · have m := due.2.2 d.a.lead hf.2.2.1
      rw [mark_eq, if_neg fun e => li e.2.symm] at m
      obtain ⟨d', c', k'⟩ := h tk _ mu m
      obtain rfl : d' = d := Option.some.inj (c'.symm.trans c)
      exact k' rfl
  exact clear k (by rw [ch]; rfl)
theorem keep_lead {s : State ρ T} (h : LeadOk g ω s) (x : Call ρ T) :
    ∀ r ∈ (step O (tabsM O g ω true) x s).support, LeadOk g ω r.2 := by
  intro r hr
  cases x with
  | deal rest => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.deal; split_ifs <;> exact h
  | plant tk a =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.plant
    split
    · split_ifs with c
      · intro tk' i mu u
        obtain ⟨d, e, k⟩ := h tk' i mu u
        refine ⟨d, ?_, k⟩
        have ne : tk' ≠ tk := fun q => by rw [q, c.1] at e; cases e
        exact (update_of_ne ne _ _).trans e
      · exact h
    · exact h
  | peek tk mu i =>
    simp only [step] at hr
    cases c : s.slots tk with
    | none => rw [c] at hr; simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact h
    | some d =>
      rw [c] at hr; dsimp only at hr
      by_cases a : (¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none) ∧ Named tk mu ((tabsM O g ω true).γ (head mu))
      swap; · rw [if_neg a, PMF.mem_support_pure_iff] at hr; subst hr; exact h
      rw [if_pos a, PMF.mem_support_bind_iff] at hr
      obtain ⟨b, sb, hb⟩ := hr
      by_cases u : b = true
      · rw [if_pos u, PMF.mem_support_pure_iff] at hb; subst hb
        intro tk' i' mu' m
        change s.mark tk i none tk' i' = _ at m
        rw [mark_eq] at m
        split_ifs at m
        · cases m
        · exact h tk' i' mu' m
      rw [if_neg u] at hb
      obtain rfl : b = false := by simpa using u
      split_ifs at hb with v
      · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact h
      · rw [PMF.mem_support_map_iff] at hb; obtain ⟨z, -, rfl⟩ := hb
        intro tk' i' mu' m
        change s.mark tk i (some mu) tk' i' = _ at m
        rw [mark_eq] at m
        split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e
          cases m
          exact ⟨d, c, clear_of_halt O g ω sb⟩
        · exact h tk' i' mu' m
  | _ => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; exact h
theorem worth_lead (hT : T ≤ 2 ^ 72) (real : Bool) (w : Win) (B : Caller ρ T) :
    worth O (fun ω => tabsM O g ω true) real true w B = worth O (fun ω => tabsE O g ω true) real true w B := by
  unfold worth
  refine congrArg (avg (unif Whole)) (funext fun ω => avg_congr_on fun y hy => ?_)
  refine val_step_congr O (LeadOk g ω) (fun x s h k l => step_lead O g ω hT h k l x)
    (fun x s h _ _ r hr => .inl (keep_lead O g ω h x r hr)) (fun o s _ k l => ?_) (B y.1) y.2 (.inl ⟨?_, (startLaw_mem O hy).1⟩)
  · unfold verdict
    rw [read_lead O g ω k l, show (tabsM O g ω true).place s.slots = (tabsE O g ω true).place s.slots from
      funext (place_lead O g ω k l)]
  · simp only [startLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
    obtain ⟨i, -, t, -, rfl⟩ := hy
    exact fun tk i mu m => by cases m
end Rime.Mldsa87.Ideal
