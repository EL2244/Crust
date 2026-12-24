import Ml87.Glaze.Moulin.Proof.Engine.RunSwapParts
-- A copy of `Moulin.Proof.Engine.RunHub`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}
structure Paused (U : Upper F) (α : Type) where
  (s : Crs G) (μ : Mode F) (K : Seen G → Att F α) (w : World G) (a : Run G) (u : U.σ)
def noGot : Got G := ⟨{}, 0, 0, (0, 0, 1, 0), 0, none⟩
def noSec : FirstDraws G := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def noCont : Cont G := fun _ => failure
variable (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (i : ℕ)
section
variable (s : Crs G) (μ : Mode F)
def touch : (x : Move F) → (x.Reply → Att F α) → World G → U.σ → PMF (Got G × Option (Paused U α))
  | .reply _ r held off, K, w, u => match w.runs[i]?.bind fun a => a.wait.map fun p => (a, p.1) with
    | some (a, e) => if w.Admits i a e r then (lawU H U (w.fourFor μ e a.dg) u).map fun y =>
        (y.1.2.got μ a e r held off y.1.1, some ⟨s, μ, K, y.1.2, y.1.2.heard μ a e r off, y.2⟩) else .pure (noGot, none)
    | none => .pure (noGot, none)
  | _, _, _, _ => .pure (noGot, none)
def awaits : Att F α → World G → U.σ → PMF (Got G × Option (Paused U α))
  | .ret _, _, _ => .pure (noGot, none)
  | .coin n k, w, u => (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => awaits (k c) w u
  | .ask x K, w, u => if x.Touches i then touch H U i s μ x K w u else
    (lawMove H U ρ s μ x w u).bind fun r => awaits (K r.1.1) r.1.2 r.2
abbrev Begun (U : Upper F) (α : Type) := Scene G × Party G × Option (Paused U α)
def begins : (x : Move F) → (x.Reply → Att F α) → World G → U.σ → Option (Begun U α)
  | .start j t, K, w, u => if w.runs.length = i ∧ w.Starts ρ j t ∧ (honest t.old).head? = some j then
      some (scene ρ s t, j, some ⟨s, μ, K, w.push (.fresh j t noSec), .fresh j t noSec, u⟩) else none
  | _, _, _, _ => none
def before : Att F α → World G → U.σ → PMF (Option (Begun U α))
  | .ret _, _, _ => .pure none
  | .coin n k, w, u => (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => before (k c) w u
  | .ask x K, w, u => (begins U ρ i s μ x K w u).elim
    ((lawMove H U ρ s μ x w u).bind fun r => before (K r.1.1) r.1.2 r.2) fun y => .pure (some y)
end
def hubAt : Network G (Option (Paused U α))
  | _, none => .pure (noGot, none)
  | m, some y => let z := y.w.after y.μ i y.a (.inr (m, noCont)); awaits H U ρ i y.s y.μ (y.K z.1) z.2 y.u
def ending (φ : Payoff U α) (kept : Kept G) : Option (Paused U α) → ℝ≥0∞
  | none => 0
  | some y => let z := y.w.after y.μ i y.a (.inl (some kept)); earns H U ρ y.s y.μ φ (y.K z.1) z.2 y.u
def Run.log (a : Run G) : Option (Log G) := if a.dg.2 = [] then none else some (a.sums, a.first, a.rest)
variable {U} in
structure Paused.Fit (y : Paused U α) (s : Crs G) (μ : Mode F) (D : Scene G) (j : Party G) : Prop where
  (str : y.s = s) (mode : y.μ = μ) (seat : y.a.party = j) (scene : D = scene ρ s y.a.dg.1) (leads : y.a.Leads)
  (there : ∃ b ∈ y.w.runs[i]?, b.Leads) (kept : y.a.kept = none) (rest : y.a.dg.2 = [] → y.a.rest = none)
  (sane : ∀ z, (y.w.after μ i y.a z).2.Sane ρ)
variable {H U ρ i} {s : Crs G} {μ : Mode F}
theorem before_support {A : Att F α} {w u y} (h : some y ∈ (before H U ρ i s μ A w u).support) :
    ∃ t : Task G, t.Ok ∧ (honest t.old).head? = some y.2.1 ∧ y.1 = scene ρ s t := by
  induction A generalizing w u with
  | ret f => cases (PMF.mem_support_pure_iff _ _).1 h
  | coin n k ih => obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih c hc
  | ask x K ih =>
    rw [before] at h
    cases hb : begins U ρ i s μ x K w u with
    | none => rw [hb] at h; obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih _ hr
    | some z =>
      rw [hb] at h
      cases (PMF.mem_support_pure_iff _ _).1 h
      cases x with
      | start j t =>
        rw [begins] at hb
        split at hb
        next hs => cases hb; exact ⟨t, hs.2.1.1, hs.2.2, rfl⟩
        next => cases hb
      | _ => cases hb
end Moulin.Engine
