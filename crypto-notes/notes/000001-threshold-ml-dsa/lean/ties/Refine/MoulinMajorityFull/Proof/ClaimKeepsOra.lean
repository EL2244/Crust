import Refine.MoulinMajorityFull.Proof.ClaimKeeps
import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraCall
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Moulin.Proof
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem fixed_ptCall (X : Tables) (f : Fun) : fixed X.pt (ptCall f) = PMF.pure (X.call f) := by
  cases f with
  | hash y => rfl
  | prf key l y => rfl
  | g s y =>
    by_cases h : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21,
        y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (Moulin.Engine.nth x.2.1)), le 2 x.2.2]
    · simp only [ptCall, Tables.call, dif_pos h]; rfl
    · simp only [ptCall, Tables.call, dif_neg h]; rfl
theorem mem_fixed_of_step {γ : Type} (P : ProgFed G γ) (X : Tables) (x : Move G) (u : Fin 3 → Sixty) (t : P.σ)
    (res : x.Reply × P.σ × List Point) (hres : res ∈ (P.toFed.step X x u t).support) :
    (res.1, res.2.1) ∈ (fixed X.pt (P.step x u t)).support := by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hres
  rw [← tracedAt_fst]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
theorem keeps_ora (d : Drawn) (z : Ora) : StepKeeps k N fin out last pq r M d (.ora z) := by
  rintro n w t hist u ht _ ⟨v, t', l⟩ hres _
  have h1 := mem_fixed_of_step (besideProg k (relayPlain k N fin) out last) _ _ u t (v, t', l) hres
  rw [besideProg_ora] at h1
  have h2 : (v, t') = ((Tables.of k r d).ora z, t) := (PMF.mem_support_pure_iff _ _).1 h1
  cases h2
  exact ⟨rfl, ht⟩
theorem keeps_fn (d : Drawn) (f : Fun) : StepKeeps k N fin out last pq r M d (.fn f) := by
  rintro n w t hist u ht _ ⟨v, t', l⟩ hres _
  have h1 := mem_fixed_of_step (besideProg k (relayPlain k N fin) out last) _ _ u t (v, t', l) hres
  rw [besideProg_fn] at h1
  erw [fixed_fmap, fixed_ptCall, PMF.pure_map] at h1
  have h2 : (v, t') = ((Tables.of k r d).call f, t) := (PMF.mem_support_pure_iff _ _).1 h1
  cases h2
  exact ⟨rfl, ht⟩

end Refine.MoulinMajorityFull
