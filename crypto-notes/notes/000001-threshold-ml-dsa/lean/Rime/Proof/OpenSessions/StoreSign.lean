import Rime.Proof.OpenSessions.StoreStep
noncomputable section
namespace Rime.Sess.Store
open Classical Finset Function Common Rime.Open
open Shared.Games Shared.GamesRime
variable {ℓ : Line} {W : World ℓ.n}
attribute [local irreducible] gaussianSample floorRule short sumTest
variable {g : Tab' ℓ W} {C' : PieceSet (setting ℓ W)} {K : Kept ℓ W} {G : Group (setting ℓ W)} {a : Share (setting ℓ W)}

def told (G : Group (setting ℓ W)) (i : Parties ℓ) (t : Tok ℓ W) (cs : Seed) (j : Index ℓ) : Option (Pick × Tries.Result) → Outcome × Vec 6 ℤ
  | none => (.idle, 0)
  | some (x, .accept z) => (if short (placeOf ℓ i t.S.1) z (resOf G i t j x.c z) then .answer z else .mark, resOf G i t j x.c z)
  | some (_, .excuse _) => (.excuse cs, 0)
  | some (_, .mark) => (.mark, 0)
theorem result_fn : @Tries.result = fun P c N x xi U R => match floorRule P c N x xi (le U) (le R) with
    | .accept => .accept (x.1 + scale c N.1) | .excuse => .excuse U | .mark => .mark := rfl
theorem outcome_eq {k t} (r : TokRel g G.gid G.A a.i C' K k t) (j : Index ℓ) (x : Pick) (U R : B 8) :
    outcome G a t.S (valuesV g G.gid a.i k) j x.c (le U) (le R) = told G a.i t ((valuesV g G.gid a.i k).seed j).2 j
      (some (x, Tries.result (placeOf ℓ a.i t.S.1) x.c (shareOf a.E a.i t.S) (t.x j) (dither t.dv j) U R)) := by
  rw [show t.x j = ((valuesV g G.gid a.i k).nonce j).getD 0 from congrFun r.x j, r.dv, result_fn]
  beta_reduce
  rw [outcome]
  generalize floorRule _ _ _ _ _ _ _ = v
  cases v <;> simp only [told, resOf, r.hv]
theorem fx_outcomes {k t} (r : TokRel g G.gid G.A a.i C' K k t) (c : Cont ℓ) (fl) (rs : Results ℓ) :
    fixed g (outcomes real G a t c fl rs K) = .pure (fun j =>
      (told G a.i t ((valuesV g G.gid a.i k).seed (live ℓ.K c.pick j)).2 (live ℓ.K c.pick j) (rs j)).1, K) := by
  refine Exists.elim (fx_loop g (fun _ L => L = K) (fun j L l => ⟨L, ?_, l⟩) rfl) fun L h => h.2 ▸ h.1
  subst l
  rcases rs j with _ | ⟨x, z | U | _⟩
  · rfl
  · rfl
  · exact congrArg (fun y => PMF.pure (Outcome.excuse y, L)) (r.off.seed _).2
  · rfl
theorem answers_eq (t : Tok ℓ W) (c : Cont ℓ) (rs : Results ℓ) (cs : Fin ℓ.K → Seed) (F : Fin ℓ.K → Option (Challenge × Vec 5 ℤ × Vec 6 ℤ))
    (h : ∀ j, F j = match (rs j).map (·.1), told G a.i t (cs j) (live ℓ.K c.pick j) (rs j) with
      | some x, (.answer z, res) => some (x.c, z, res) | _, _ => none) :
    (List.finRange ℓ.K).filterMap F = answers G a t c rs := by
  refine List.filterMap_congr fun j _ => (h j).trans ?_
  rcases rs j with _ | ⟨x, z | U | _⟩
  · rfl
  · simp only [told, Option.map_some]; split_ifs <;> rfl
  · rfl
  · rfl
variable (k : Parties ℓ → Key) (room : Room)
theorem under_sign {s t} (h : LinkRel g G.gid G.A a.i C' K s t) (u sd sig) :
    Under (fixed (asks g a.i k) (Open.step G a room (.sign u sd sig) s)) (fixed g (step real C' G a room (.sign u sd sig) t K))
      (StepRel g G.gid G.A a.i C' K) := by
  rcases s with ⟨s₁, s₂⟩; rcases t with ⟨t₁, t₂⟩
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨tk, tk', _ | c, rfl, rfl, r⟩
  · exact still h (.refl K) _ _
  · exact still h (.refl K) _ _
  have gone {L} (w : Grow K L) : LinkRel g G.gid G.A a.i C' L ⟨s₁, none⟩ ⟨t₁, none⟩ := ⟨h.1.grow w, .inl ⟨rfl, rfl⟩⟩
  have hr (a k c pad U) : real.results G a k c pad U = eager real.f G a k c pad U := rfl
  simp only [Open.step, step, r.off.u, Option.map_some, hr, ite_self]
  by_cases c₁ : tk.u = u
  swap
  · rw [if_neg c₁, if_neg c₁]; exact still h (.refl K) _ _
  let o (j : Parties ℓ) : Dig × Wraps ℓ := if j ∈ tk'.S.1 then hv g (.cm G.gid j tk'.S (sd j)) else (c.cms j, 0)
  obtain ⟨K₁, e₁, k₁⟩ := fx_loop g (v := o) (f := fun j => if j ∈ tk'.S.1 then look real (.cm G.gid j tk'.S (sd j)) else pure (c.cms j, 0))
    (fun _ L => Keep K L) (fun j L l => by
      simp only [o]; split_ifs
      · exact ⟨_, rfl, l.1, l.2⟩
      · exact ⟨L, rfl, l⟩) (K := K) ⟨rfl, rfl⟩
  have w := k₁.grow
  rw [if_pos c₁, if_pos c₁, fx_step g e₁, fx_bind, ← r.S, fx_each (v := o) _ fun j => by simp only [o]; split_ifs <;> rfl,
    PMF.pure_bind]
  by_cases c₂ : (∀ j, (o j).1 = c.cms j) ∧ ∀ j ∈ tk'.S.1.erase a.i, ∃ v ∈ G.vs j,
    W.identity.verify v (ascii "rime/open-65/session") (signed G.gid (_root_.Rime.number (G := setting ℓ W) j) c.ct) (sig j)
  swap
  · rw [if_neg (by exact c₂), if_neg c₂]; exact still (gone w) w _ _
  let K₂ : Kept ℓ W := { K₁ with passed := (tk'.S, c.ct, sig) :: K₁.passed }
  have w₂ : Grow K K₂ := w
  let fl (j : Fin ℓ.K) : B 8 := hv g (.floor c.ct a.i (live ℓ.K c.pick j))
  obtain ⟨_, e₂, rfl⟩ := fx_loop g (v := fl) (f := fun j => ask real (.floor c.ct a.i (live ℓ.K c.pick j)))
    (fun _ L => L = K₂) (fun _ L l => ⟨L, rfl, l⟩) (K := K₂) rfl
  let p := picksV G (fun y => g (.f y)) c.content (∑ j, (o j).2)
  let res (j : Fin ℓ.K) (x : Pick) := Tries.result (placeOf ℓ a.i tk'.S.1) x.c (shareOf a.E a.i tk'.S) (tk'.x (live ℓ.K c.pick j))
    (dither tk'.dv (live ℓ.K c.pick j)) (xor (tk'.o.cell (live ℓ.K c.pick j)).2.2 (fl j)) (tk'.coins (.ofNat _ (live ℓ.K c.pick j)))
  let rs : Results ℓ := fun j => (p j).map fun x => (x, res j x)
  have e₃ : fixed g ((up (eager real.f G a tk' c (∑ j, (o j).2) fun j => xor (tk'.o.cell (live ℓ.K c.pick j)).2.2 (fl j)) : RM ℓ W _) K₂)
      = .pure (rs, K₂) := by
    rw [run_up, fx_map, eager, resultsOf, fx_map, fx_picks G (φ := fun y => g (.f y)) fun _ => rfl, PMF.pure_bind, PMF.pure_bind]
  let rv (j : Fin ℓ.K) := told G a.i tk' ((valuesV g G.gid a.i tk).seed (live ℓ.K c.pick j)).2 (live ℓ.K c.pick j) (rs j)
  have n (j) : (rs j).map (·.1) = p j := by simp only [rs]; cases p j <;> rfl
  have i : (∃ j, (p j).isSome) ↔ ∃ j, (rs j).isSome := by simp only [rs, Option.isSome_map]
  rw [if_pos (by exact c₂), if_pos c₂, fx_step g (K' := K₂) (a := ()) rfl, fx_step g e₂, fx_step g e₃, fx_bind,
    fx_picks G (φ := fun y => g (.f y)) fun _ => rfl, PMF.pure_bind, fx_bind, fx_values, PMF.pure_bind, fx_bind, fxO_coins,
    PMF.pure_bind, fx_bind, fx_each (v := rv) _ fun j => ?_, PMF.pure_bind, funext n,
    answers_eq (G := G) (a := a) tk' c rs (fun j => ((valuesV g G.gid a.i tk).seed (live ℓ.K c.pick j)).2) _ fun j => by rw [n]; rfl]
  · by_cases c₃ : (∃ j, (rs j).isSome) ∧ sumTest (placeOf ℓ a.i tk'.S.1) (answers G a tk' c rs)
    · rw [if_pos c₃, if_pos ⟨i.2 c₃.1, c₃.2⟩, fx_step g (fx_outcomes (r.grow w₂) c fl rs)]
      exact Under.pure ⟨rfl, rfl, rfl, gone w₂, w₂⟩
    · rw [if_neg c₃, if_neg fun x => c₃ ⟨i.1 x.1, x.2⟩]
      exact Under.pure ⟨rfl, rfl, rfl, gone w₂, w₂⟩
  · show fixed _ ((p j).elim _ _) = _
    simp only [rv, rs]
    rcases p j with _ | x
    · rfl
    · rw [Option.elim_some, fx_bind, fxH_floor, PMF.pure_bind, fx_pure, ← r.coins, outcome_eq r]
      simp only [res, r.off.cell]; rfl
theorem under_step {s t} (h : LinkRel g G.gid G.A a.i C' K s t) (x : Req ℓ W) :
    Under (fixed (asks g a.i k) (Open.step G a room x s)) (fixed g (step real C' G a room x t K)) (StepRel g G.gid G.A a.i C' K) := by
  cases x with
  | offer => exact under_offerStep k room h
  | commit u salt S => exact under_commit k room h u salt S
  | reveal u pick cms sealed ctx M => exact under_reveal k room h u pick cms sealed ctx M
  | sign u sd sig => exact under_sign k room h u sd sig
end Rime.Sess.Store
