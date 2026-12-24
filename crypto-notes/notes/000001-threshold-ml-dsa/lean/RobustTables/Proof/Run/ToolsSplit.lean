import RobustTables.Proof.Run.Plan

/-! # The run for `u`: the further oracles as two tables, and the simulated tools as one host -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {Q β α τ σ : Type} {A : Q → Type}

namespace ToolsProof
/-- The state of the host below, with the two tables. -/
abbrev Low (Y : X.Course) (C : Finset p.Party) (β : Type) := β × ChainTab Y × HashTab Y C
variable (g : (z : Q) → β → PMF (A z × β))
/-- The host below, with the chain and the hash of tallies on tables of their own. -/
def split : (z : Q ⊕ Y.Extra C) → Low Y C β → PMF (Two A Extra.Val z × Low Y C β)
  | .inl z, s => (g z s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inl z), s => (chainRo z s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | .inr (.inr z), s => (hashRo z s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)
/-- The two tables as one. -/
def joined (ch : ChainTab Y) (hs : HashTab Y C) : (z : Y.Extra C) → Option z.Val | .inl z => ch z | .inr z => hs z

theorem joined_left (ch : ChainTab Y) (hs : HashTab Y C) (z v) : joined (update ch z v) hs = update (joined ch hs) (.inl z) v := by
  funext y
  rcases y with y | y
  · by_cases e : y = z
    · subst e; simp [joined]
    · rw [update_of_ne (by simpa using e)]; simp [joined, update_of_ne e]
  · rw [update_of_ne (by simp)]; rfl
theorem joined_right (ch : ChainTab Y) (hs : HashTab Y C) (z v) : joined ch (update hs z v) = update (joined ch hs) (.inr z) v := by
  funext y
  rcases y with y | y
  · rw [update_of_ne (by simp)]; rfl
  · by_cases e : y = z
    · subst e; simp [joined]
    · rw [update_of_ne (by simpa using e)]; simp [joined, update_of_ne e]

theorem split_step (z : Q ⊕ Y.Extra C) (s : Low Y C β) :
    (split g z s).map (fun r => (r.1, joined r.2.2.1 r.2.2.2, r.2.1)) = under g (keeps Extra.law) z (joined s.2.1 s.2.2, s.1) := by
  obtain ⟨t, ch, hs⟩ := s
  rcases z with z | z | z
  · simp only [split, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · have law : Extra.law (Y := Y) (C := C) (.inl z) = Proof.Chain.answer Y.Coins z := by cases z <;> rfl
    rcases h : ch z with _ | v
    · have h' : joined ch hs (.inl z) = none := h
      simp only [split, under, keeps, chainRo, ro_none _ h, h', lawWith_map, lawWith_sample, PMF.map_comp, law, Function.comp_def, joined_left]
      congr!
    · have h' : joined ch hs (.inl z) = some v := h
      simp only [split, under, keeps, chainRo, ro_some _ h, h', lawWith_pure, PMF.pure_map]
  · have law : Extra.law (Y := Y) (C := C) (.inr z) = unif Y.Dg := rfl
    rcases h : hs z with _ | v
    · have h' : joined ch hs (.inr z) = none := h
      simp only [split, under, keeps, hashRo, ro_none _ h, h', lawWith_map, lawWith_sample, PMF.map_comp, law, Function.comp_def, joined_right]
      congr!
    · have h' : joined ch hs (.inr z) = some v := h
      simp only [split, under, keeps, hashRo, ro_some _ h, h', lawWith_pure, PMF.pure_map]

theorem aside_split (x : Y.Below C Q A α) (t : β) :
    lawWith g (aside Extra.law x) t = (lawWith (split g) x (t, fun _ => none, fun _ => none)).map fun r => (r.1, r.2.1) := by
  have := lawWith_abs (h := split (Y := Y) (C := C) g) (fun s => (joined s.2.1 s.2.2, s.1)) (split_step g) x (t, fun _ => none, fun _ => none)
  have e : joined (Y := Y) (C := C) (fun _ => none) (fun _ => none) = fun _ => none := funext fun z => by cases z <;> rfl
  refine ext_mean fun φ => ?_
  rw [aside, mean_lawWith_map, mean_lawWith_serve, ← e, ← this, mean_map, mean_map]

/-- The host that answers the tools by `h` and passes all else on. -/
def passing (h : (x : Y.Tool C) → σ → Y.Below C Q A (x.Reply × σ)) :
    (z : (Q ⊕ Y.Extra C) ⊕ Y.Tool C) → σ → Y.Below C Q A (Two (Two A Extra.Val) Tool.Reply z × σ)
  | .inl z, s => (·, s) <$> call (R := Two A Extra.Val) z
  | .inr z, s => h z s

theorem tooled_law (h : (x : Y.Tool C) → σ → Y.Below C Q A (x.Reply × σ)) (s : σ) (B : Y.Over C Q A α) (t : β) :
    lawWith g (tooled h s B) t =
      (lawWith (under (split g) (passing h)) B (s, t, fun _ => none, fun _ => none)).map fun r => (r.1, r.2.2.1) := by
  have e : tooled h s B = aside Extra.law (Prod.fst <$> B.serve (passing h) s) := by
    unfold tooled; congr 3
  refine ext_mean fun φ => ?_
  rw [e, aside_split, mean_map, mean_lawWith_map, mean_lawWith_serve, mean_map]

/-- Code that calls the hash of tallies alone reads and changes its table alone. -/
theorem hash_via (x : (Y.tallying C).commits.Code α) (s : Low Y C β) :
    lawWith (split g) (x.via fun z => own (V := Extra.Val) (.inr z)) s = (lawWith hashRo x s.2.2).map fun r => (r.1, s.1, s.2.1, r.2) := by
  rw [lawWith_via]
  refine (lawWith_abs (h := hashRo) (fun hs => (s.1, s.2.1, hs)) (fun z hs => ?_) x s.2.2).symm
  exact (lawWith_call (split g) (.inr (.inr z)) (s.1, s.2.1, hs)).symm
end ToolsProof
open ToolsProof

theorem drawnLaw : DrawnLaw Y C := by
  intro Q β α A g B t₀
  have := lawWith_abs (h := machine (Y := Y) (C := C) g) (h' := under (split g) (passing drawnTools))
    (fun s => ((s.2.wl, s.2.cs, s.2.tl), s.1, s.2.ch, s.2.hs)) (fun z s => ?_) B (t₀, {})
  · rw [tooled_law, ← this, PMF.map_comp]; rfl
  · rcases z with (z | z | z) | c | x <;>
      simp only [machine, under, passing, drawnTools, split, lawWith_map, lawWith_call, lawWith_sample, hash_via, PMF.map_comp] <;> rfl

end RobustTables.Run
