import Graupel.LockHides.Proof.Law
import Graupel.LockHides.Proof.Lead
import Graupel.LockHides.Proof.Each
/-! # The two games and the hybrids between them -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {σ σ' : Type} {S : Setting} (G : Table S)
abbrev Answer (σ : Type) := Picked → Family → (q : Request) → σ → PMF (Fin q.n → Symbol)
def bare (ans : Answer σ) : Rules S PMF σ Unit where
  read _ z := .pure (look G (fun _ => none) z)
  opens _ s := (values S).map (·, s)
  select := armed G
  picked _ _ s := .pure ((), s)
  answer k a _ q s := ans a (G (.inr k)) q s
def middle (ans : Answer σ) : Rules S PMF (σ × Written S) Family where
  read s z := .pure (look G s.2 z)
  opens τ s := (values S).bind fun w => (unif (Fin 16 → Family)).map fun o => (w, s.1, s.2.put (fun j => (τ, S.hash (w j))) o)
  select := armed G
  picked k _ s := (unif Family).map fun F => (F, s.1, update s.2 k (some F))
  answer _ a F q s := ans a F q s.1
variable (S) in
def outcome (s : ℕ) : Answer (Fin 5 → LockSecret) := fun a F q D =>
  if ∃ k ∈ lead (a.delta q.v') (a.rejected q.v'), turn k < s then unif _
  else masked S q (mask (fun j => F (lockTag j q.v')) D (a.delta q.v') (a.rejected q.v'))
theorem Has.congr {c : ℝ} {f f' : Table S → ℝ≥0∞} (h : Has c f) (e : ∀ G, f G = f' G) : Has c f' :=
  funext e ▸ h
theorem has_boxed (T : Tables) (start : PMF σ) {answer : Label S → Picked → (q : Request) → σ → GameCode S (Fin q.n → Symbol)} {ans : Answer σ}
    (h : ∀ G k a q s, told (fun z => .pure (look G (fun _ => none) z)) (answer k a q s) = ans a (G (.inr k)) q s)
    (B : Caller (Call.Reply S)) : Has ((game S start answer).chance B)
      fun G => worth (start.map fun s => (.start, s)) (bare G ans).serve B := by
  rw [game, chance_on]
  refine (has_cells T _).congr fun G => ?_
  rw [← fixed_told, fixed_play, fixed_told, told_map, told_sample, worth, avg_map, avg_map]
  refine congrArg _ (funext fun s => ?_)
  simp only [fixed_told, told_code, told_pure, pure_true, comp_def]
  simp only [Rules.told, told_call, told_map, told_sample, told_via, told_pure, h]
  rfl
theorem bare_proj {ans : Answer σ} {ans' : Answer σ'} (π : σ' → σ) (h : ∀ a F q s, ans a F q (π s) = ans' a F q s)
    (x : Call S) (s : Attempts S Unit × σ') :
    (bare G ans).serve x (s.1, π s.2) = ((bare G ans').serve x s).map fun r => (r.1, r.2.1, π r.2.2) := by
  obtain ⟨t, s⟩ := s
  cases x with
  | oracle z => simp only [Rules.serve, bare, pmf_map, PMF.pure_map]
  | challenge τ x =>
    simp only [Rules.serve, bare]
    split
    · split_ifs
      · simp only [pmf_bind, PMF.bind_map, PMF.map_bind, comp_def]
        refine congrArg _ (funext fun w => congrArg _ (funext fun b => ?_))
        cases b <;> simp only [pmf_pure, pmf_map, PMF.pure_map]
      · simp only [pmf_pure, PMF.pure_map]
    · simp only [pmf_pure, PMF.pure_map]
  | lock τ q =>
    simp only [Rules.serve, bare]
    split
    · simp only [pmf_map, PMF.map_comp, h, comp_def]
    · simp only [pmf_pure, PMF.pure_map]
theorem outcome_five (a F q D) :
    (if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _) = outcome S 5 a F q D := by
  unfold outcome
  cases h : lead (a.delta q.v') (a.rejected q.v') with
  | none =>
    rw [if_pos (lead_none.1 h), if_neg (by simp)]
    exact congrArg _ (funext fun x => ((level a q.v').2.2 h _ _ x).symm)
  | some k =>
    rw [if_neg fun e => by simp [lead_none.2 e] at h, if_pos ⟨k, rfl, (by decide : ∀ k, turn k < 5) k⟩]
end Graupel.Lock
