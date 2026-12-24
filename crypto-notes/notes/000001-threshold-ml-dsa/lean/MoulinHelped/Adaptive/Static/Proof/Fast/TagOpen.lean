-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagOpen`.
import Moulin.Proof.First.Mean.Base
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLate
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalRow
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {s : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)} {C : Crowd G}
  {F F' : β × Z3 G → ℝ≥0∞} {pad : Pad G} {c : ℕ} {r : Broadcast G} {p : Private G} {b : OnlineRun G}

attribute [local irreducible] Check.instFintypeF4 instFintypeF8
def coined (n : Noise G) (i : Fin G.maxRuns) (ε : Elt) : Noise G := update n i (update (n i) 5 ε)
theorem mean_update {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (i : ι) (φ : (ι → V) → ℝ≥0∞) :
    avg (unif (ι → V)) φ = avg (unif (ι → V)) fun x => avg (unif V) fun e => φ (update x i e) := by
  have := Moulin.Base.mean_flat_update i φ
  show mean _ _ = mean _ fun _ => mean _ _
  convert this
theorem mean_coined (i : Fin G.maxRuns) (φ : Noise G → ℝ≥0∞) :
    avg (unif (Noise G)) φ = avg (unif Elt) fun ε => avg (unif (Noise G)) fun n => φ (coined n i ε) := by
  rw [Up.mean_comm, mean_update i φ, mean_update i fun n => avg (unif Elt) fun ε => φ (coined n i ε)]
  refine congrArg _ (funext fun n => (mean_update 5 _).trans ?_)
  simp only [coined, update_self, update_idem]
theorem nth_coined (n : Noise G) (i : Fin G.maxRuns) (ε : Elt) (m : ℕ) (k : Fin 8) :
    nth (coined n i ε) m k = if m = i ∧ k = 5 then ε else nth n m k := by
  rw [nth_eq, nth_eq]
  by_cases h : m < G.maxRuns
  · rw [dif_pos h, dif_pos h, coined]
    by_cases e : m = i
    · obtain rfl : i = ⟨m, h⟩ := Fin.ext e.symm
      rw [update_self]
      by_cases e' : k = 5
      · subst e'; simp
      · simp [e']
    · rw [update_of_ne fun c => e (congrArg Fin.val c), if_neg fun c => e c.1]
  · rw [dif_neg h, dif_neg h, if_neg fun c : m = i ∧ k = 5 => h (c.1 ▸ i.2)]
theorem realGap_coined (cs) (n : Noise G) (i ε) : realGap s Γ cs (coined n i ε) = realGap s Γ cs n := by
  have e (m) (k : Fin 8) (h : k ≠ 5) : nth (coined n i ε) m k = nth n m k := by rw [nth_coined, if_neg fun c => h c.2]
  have l (C : Crowd G) : loc s C Γ (coined n i ε) = loc s C Γ n := by
    simp only [loc, e _ 0 (by decide), e _ 1 (by decide), e _ 2 (by decide), e _ 3 (by decide), e _ 4 (by decide), e _ 6 (by decide),
      e _ 7 (by decide)]
  simp only [realGap, l, e _ 6 (by decide), e _ 7 (by decide)]
theorem row_zero : row (fun _ => 0) = 0 := by have := row_add (fun _ => 0) fun _ => 0; simp only [add_zero] at this; exact left_eq_add.1 this
theorem mask_coined {cs} (hC : cs[C.no]? = some C) (lt : C.no < G.maxRuns) (n : Noise G) :
    mask s Γ cs (coined n ⟨_, lt⟩ 0) = update (mask s Γ cs n) C.no 0 ∧ (Shut s C Γ → ∀ ε,
      mask s Γ cs (coined n ⟨_, lt⟩ ε) = Pi.single C.no (row (Pi.single C.coinAt ε)) + mask s Γ cs (coined n ⟨_, lt⟩ 0)) := by
  have z : row (Pi.single C.coinAt (0 : Elt)) = 0 := by rw [Pi.single_zero]; exact row_zero
  refine ⟨funext fun m => ?_, fun sh ε => funext fun m => ?_⟩ <;> by_cases e : m = C.no
  · subst e; simp only [mask, hC, Option.elim, nth_coined, and_self, if_true, z, ite_self, update_self]
  · simp only [mask, nth_coined, e, false_and, if_false, update_of_ne e]
  · subst e; simp only [mask, hC, Option.elim, nth_coined, and_self, if_true, z, if_pos sh, Pi.add_apply, Pi.single_eq_same, add_zero]
  · simp only [mask, nth_coined, e, false_and, if_false, Pi.add_apply, Pi.single_eq_of_ne e, zero_add]
theorem pay {α : Type} (p : PMF α) {φ ψ : α → ℝ≥0∞} {b c : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a + c ≤ ψ a + b) (hψ : avg p ψ ≤ c)
    (hc : c ≠ ⊤) : avg p φ ≤ b := by
  have := Up.mean_mono p h
  rw [Up.mean_add, Up.mean_add, Up.mean_const, Up.mean_const] at this
  exact (ENNReal.add_le_add_iff_right hc).1 (this.trans ((add_le_add hψ le_rfl).trans_eq (add_comm ..)))
theorem bad_le (h : Bad s Γ w ds) (φ : Noise G → ℝ≥0∞) (hφ : ∀ n, φ n ≤ 1) (x : ℝ≥0∞) : avg (unif (Noise G)) φ ≤ x + pot s Γ w ds :=
  (Up.mean_le _ fun n _ => hφ n).trans (le_add_left (by rw [pot, if_pos h]; exact le_self_add))
variable (stays : Stays) (turns : Turns) (blinds : Blinds) (truth : Truth) (kept : Kept') (hG : G.Ok) (B : Bounds g F F')
  (good : Good s Γ g w ds) (un : ¬ Bad s Γ w ds) (f : Response G → β) (hb : s.runs[c]? = some b) (hC : (crowds s w ds)[b.own.1]? = some C)
include stays turns blinds truth kept hG B good un hb hC in
theorem opening (sh : Shut s C Γ) (x : AtStep C (b.took r).transcript 2) (m : b.party ∈ C.t.testers) (fl : Flies g C b.party (b.took r).transcript)
    (tk : b.take s.tags (fun _ => False) r p = some (.inr (C.flow g b.party (b.took r).transcript))) :
    avg (unif (Noise G)) (realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F) ≤
      avg (unif (Noise G)) (idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F') + pot s Γ w ds := by
  have no := crowd_no good hC
  have hC₀ : (crowds s w ds)[C.no]? = some C := no ▸ hC
  have lt : C.no < G.maxRuns := lt_of_lt_of_le (by simpa [World.crowds] using (List.getElem?_eq_some_iff.1 hC₀).1) good.len
  obtain ⟨T, rare⟩ := turns G g s Γ w ds C (b.took r).transcript hG good hC₀ sh
  set S := fun ε : Elt => shift w (Pi.single C.no (row (Pi.single C.coinAt ε))) with hS
  let i : Fin G.maxRuns := ⟨C.no, lt⟩
  have mem (ε n) : member s Γ w ds (coined n i ε) = member ((S ε).state s) Γ ((S ε).world w) ds (coined n i 0) ∧
      ideal s Γ w ds (coined n i ε) = ideal ((S ε).state s) Γ ((S ε).world w) ds (coined n i 0) := by
    have e : ideal s Γ w ds (coined n i ε) = ideal ((S ε).state s) Γ ((S ε).world w) ds (coined n i 0) := by
      have h := ((T ε).2.2.2 (coined n i 0)).2
      dsimp only at h
      simp only [ideal, h]
      simp only [shift_world, hS, shift_add, state_add, i, (mask_coined hC₀ lt n).2 sh ε]
    exact ⟨by simp only [member, e, ((T ε).2.2.2 _).1, realGap_coined], e⟩
  have step (ε) : avg (unif (Noise G)) (fun n => realNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F (coined n i ε)) ≤
      avg (unif (Noise G)) (fun n => idealNext (g := g) (pad := pad) (c := c) (r := r) (p := p) f s Γ w ds F' (coined n i ε)) +
        pot (nextOf g ((S ε).state s) c r p).2 Γ ((S ε).world w) ds ∧
      pot (nextOf g ((S ε).state s) c r p).2 Γ ((S ε).world w) ds + 192 / 2 ^ 346 ≤
        (if ∃ C' ∈ (crowds ((S ε).state s) ((S ε).world w) ds)[C.no]?, RootAt ((S ε).state s) C' (b.took r).transcript then 1 else 0) + pot s Γ w ds := by
    obtain ⟨good₁, ⟨pot₁, bad₁⟩, ⟨C', hC', base, no', sh', flow⟩, -⟩ := T ε
    set s₁ := (S ε).state s
    set w₁ := (S ε).world w
    have hb₁ : s₁.runs[c]? = some ((S ε).run b) := (state_get ..).trans (by rw [hb]; rfl)
    have same {b' C''} (h1 : s₁.runs[c]? = some b') (h2 : (crowds s₁ w₁ ds)[b'.own.1]? = some C'') : b' = (S ε).run b ∧ C'' = C' := by
      obtain rfl := Option.some.inj (hb₁.symm.trans h1)
      exact ⟨rfl, Option.some.inj (h2.symm.trans (by rw [show ((S ε).run b).own.1 = C.no from no.symm]; exact hC'))⟩
    have at' (k) : AtStep C' (b.took r).transcript k ↔ AtStep C (b.took r).transcript k := by
      simp only [AtStep, Crowd.Under, Crowd.at, Crowd.len, Crowd.lag, Crowd.t, base]
    have far (k) (hk : k ∈ Icc 3 5) : ¬ AtStep C' (b.took r).transcript k := fun y => by
      have e := ((at' k).1 y).2.symm.trans x.2; have := mem_Icc.1 hk; unfold Crowd.lag at e; split at e <;> omega
    have W := well_next (c := c) (r := r) (p := p) kept hG good₁
    have calm := calm_next (c := c) (r := r) (p := p) (no := some C'.no) truth hG good₁ fun b' C'' h1 h2 _ _ _ => by
      obtain ⟨rfl, rfl⟩ := same h1 h2
      exact ⟨fun _ _ _ _ => rfl, fun k hk y => absurd y (far k hk)⟩
    have tags : ∃ v, (nextOf g s₁ c r p).2.tags = (b.party, (b.took r).transcript, v) :: s₁.tags := by
      obtain ⟨f', k, hf⟩ := fl
      have ok := (crowd_facts good.well.tidy (List.mem_of_getElem? hC)).1
      have he : b.party ∈ f'.echo := by rw [echo_of ok hf, x.2, echo_lag ok sh.1 (by decide)]; exact m
      have t : ((S ε).run b).take s₁.tags (fun _ => False) r p = _ := tk
      simp only [nextOf, hb₁, t, State.ends, hf, State.sends, Run.send]
      exact ⟨_, (if_pos he).trans (congrArg (_ :: ·) (called_tags _).1)⟩
    obtain ⟨v, tags⟩ := tags
    have vt : virt w₁ (nextOf g s₁ c r p).2 = virt w₁ s₁ := by unfold virt notes drew; rw [calm.1]
    obtain ⟨good₂, le, e⟩ := (stays G g s₁ _ Γ w₁ w₁ ds hG good₁ (vt ▸ W) rfl fun _ _ _ => id).2 C' _ _ v (no' ▸ hC') sh' ((at' 2).2 x) tags calm
      fun c => un (bad₁ c)
    refine ⟨le_trans (le_of_eq ?_) ((B.fam (f (nextOf g s₁ c r p).1) _ Γ w₁ ds good₂).trans (le_of_eq ?_)), le.trans ?_⟩
    rotate_left 2
    · rw [pot₁]
      refine add_le_add ?_ le_rfl
      split_ifs with h1 h2
      exacts [le_rfl, absurd ⟨C', hC', h1⟩ h2, zero_le, le_rfl]
    all_goals
      have both (n) := next_both (F := F) (F' := F') (pad := pad) f (coined n i 0) (next_blind blinds truth hG good₁ (fun c => un (bad₁ c))
        (coined n i 0) (c := c) (r := r) (p := p) fun b' C'' h1 h2 _ _ => by
          obtain ⟨rfl, rfl⟩ := same h1 h2
          exact ⟨fun k hk _ y => absurd y (far k hk), fun _ _ _ _ => by rw [nth_coined, if_pos ⟨no', rfl⟩]⟩)
      have mk (n) : mask s₁ Γ (crowds s₁ w₁ ds) (coined n i 0) = update (mask s₁ Γ (crowds s₁ w₁ ds) n) C'.no 0 := by
        have := (mask_coined (s := s₁) (Γ := Γ) (no' ▸ hC') (no' ▸ lt) n).1
        simpa only [no'] using this
    · refine congrArg _ (funext fun n => ?_)
      rw [realNext, (mem ε n).1]
      refine (both n).1.trans ?_
      simp only [member, ideal, above, coins, (e n).1, (e n).2, mk, realGap_coined]; rfl
    · refine congrArg (· + _) (congrArg _ (funext fun n => Eq.symm ?_))
      rw [idealNext, (mem ε n).2]
      refine (both n).2.trans ?_
      simp only [ideal, coins, (e n).2, mk]
  rw [mean_coined i, mean_coined i (idealNext f s Γ w ds F')]
  refine (Up.mean_mono _ fun ε _ => (step ε).1).trans ((Up.mean_add ..).trans_le (add_le_add le_rfl ?_))
  exact pay _ (fun ε _ => (step ε).2) rare (ENNReal.div_ne_top (by simp) (by simp))
end MoulinHelped.Adaptive.Tags
