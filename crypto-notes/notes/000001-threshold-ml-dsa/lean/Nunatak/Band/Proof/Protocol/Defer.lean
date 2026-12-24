import Nunatak.Band.Proof.Protocol.Equi
/-! # Redrawing parts of attempts

A *kernel* gives, for each attempt, a law of changes to it. A *redraw* of a state applies an independent change to each
attempt. If a host's step, on every change that the kernel allows, is the step with the change applied after it, and the
step leaves the kernel's law of each attempt alone, then the redraw commutes with the step. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)

/-- Independent draws, one for each entry of a list. -/
def listDraw {α : Type} : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: ps => p.bind fun a => (listDraw ps).map (a :: ·)

theorem mem_listDraw {α : Type} {ps : List (PMF α)} {l : List α} (h : l ∈ (listDraw ps).support) :
    List.Forall₂ (fun a p => a ∈ p.support) l ps := by
  induction ps generalizing l with
  | nil => simp [listDraw] at h; subst h; exact List.Forall₂.nil
  | cons p ps ih =>
    simp only [listDraw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨a, ha, l', hl', rfl⟩ := h
    exact List.Forall₂.cons ha (ih hl')

variable {M : Mac}

/-- The change of attempt `k` from a list of changes; none past its end. -/
def fnOf (fs : List (AttemptRec M → AttemptRec M)) : ℕ → AttemptRec M → AttemptRec M := fun k => fs.getD k id

/-- The redraw of a state by a kernel. -/
def redraw (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (u : State M × Extra M) : PMF (State M × Extra M) :=
  (listDraw (u.1.attempts.map K)).map fun fs => (mapAt (fnOf fs) u.1, u.2)

theorem mapAt_mapAt (f g : ℕ → AttemptRec M → AttemptRec M) (st : State M) :
    mapAt f (mapAt g st) = mapAt (fun k => f k ∘ g k) st := by
  simp only [mapAt, List.mapIdx_mapIdx]

/-- A change of each attempt, split into the change of attempt `j` and those of the others. -/
theorem fnOf_split (fs : List (AttemptRec M → AttemptRec M)) (j : ℕ) (hj : j < fs.length) (st : State M) :
    mapAt (fnOf fs) st = mapAt (onlyAt j fs[j]) (mapAt (fnOf (fs.set j id)) st) := by
  rw [mapAt_mapAt]
  congr 1
  funext k t
  simp only [fnOf, onlyAt, Function.comp]
  by_cases hk : k = j
  · subst hk; simp [List.getD_eq_getElem?_getD, hj]
  · simp [hk, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

section Commute
variable (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M))

/-- **A redraw commutes with a step** that every allowed change commutes with, and that keeps the kernel's laws. -/
theorem redraw_commute {β : Type} (F : State M × Extra M → PMF (β × State M × Extra M)) (u : State M × Extra M)
    (hgood : ∀ fs ∈ (listDraw (u.1.attempts.map K)).support,
      F (mapAt (fnOf fs) u.1, u.2) = (F u).map fun r => (r.1, mapAt (fnOf fs) r.2.1, r.2.2))
    (hsame : ∀ r ∈ (F u).support, r.2.1.attempts.map K = u.1.attempts.map K) :
    (redraw K u).bind F = (F u).bind fun r => (redraw K r.2).map fun v => (r.1, v) := by
  simp only [redraw, PMF.bind_map]
  calc (listDraw (u.1.attempts.map K)).bind (fun fs => F (mapAt (fnOf fs) u.1, u.2))
      = (listDraw (u.1.attempts.map K)).bind (fun fs =>
          (F u).map fun r => (r.1, mapAt (fnOf fs) r.2.1, r.2.2)) :=
        bind_congr_support _ fun fs hfs => hgood fs hfs
    _ = (F u).bind (fun r => (listDraw (u.1.attempts.map K)).map fun fs => (r.1, mapAt (fnOf fs) r.2.1, r.2.2)) := by
        simp only [PMF.map]
        exact PMF.bind_comm _ _ _
    _ = _ := by
        refine bind_congr_support _ fun r hr => ?_
        rw [hsame r hr, PMF.map_comp]
        rfl
end Commute

/-! ## A new attempt -/

theorem listDraw_append {α : Type} (ps : List (PMF α)) (p : PMF α) :
    listDraw (ps ++ [p]) = (listDraw ps).bind fun fs => p.map fun g => fs ++ [g] := by
  induction ps with
  | nil =>
    show p.bind (fun a => (PMF.pure []).map (a :: ·)) = (PMF.pure []).bind (fun fs => p.map fun g => fs ++ [g])
    simp only [PMF.pure_map, PMF.pure_bind, List.nil_append]
    exact PMF.bind_pure_comp _ _
  | cons q ps ih =>
    simp only [List.cons_append, listDraw, ih, PMF.bind_bind, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [PMF.bind_map, PMF.map_comp]
    rfl

theorem fnOf_append (fs : List (AttemptRec M → AttemptRec M)) (g : AttemptRec M → AttemptRec M) (st : State M) :
    mapAt (fnOf (fs ++ [g])) st = mapAt (fnOf fs) (mapAt (onlyAt fs.length g) st) := by
  rw [mapAt_mapAt]
  congr 1
  funext k t
  simp only [fnOf, onlyAt, Function.comp, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy k fs.length with hk | hk | hk
  · simp [List.getElem?_append_left hk, hk.ne, List.getElem?_eq_getElem hk]
  · subst hk; simp
  · have h1 : fs.length ≤ k := by omega
    have h2 : (fs ++ [g]).length ≤ k := by simp; omega
    simp [List.getElem?_eq_none h1, List.getElem?_eq_none h2, hk.ne']

/-- The kernel at the new attempt. -/
def newK (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (len : ℕ) (st : State M) :
    PMF (AttemptRec M → AttemptRec M) :=
  (st.attempts[len]?).elim (PMF.pure id) K

section Prep
variable (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M))

/-- **A redraw commutes with preparing**, if preparing commutes with changes of old attempts and the law of the new
attempt is the same after the kernel's redraw. -/
theorem redraw_commute_prep {β : Type} (F : State M × Extra M → PMF (β × State M × Extra M)) (u : State M × Extra M)
    (hgood : ∀ fs ∈ (listDraw (u.1.attempts.map K)).support,
      F (mapAt (fnOf fs) u.1, u.2) = (F u).map fun r => (r.1, mapAt (fnOf fs) r.2.1, r.2.2))
    (happ : ∀ r ∈ (F u).support, ∃ t, r.2.1.attempts = u.1.attempts ++ [t])
    (hinv : (F u).bind (fun r => (newK K u.1.attempts.length r.2.1).map fun g =>
      (r.1, mapAt (onlyAt u.1.attempts.length g) r.2.1, r.2.2)) = F u) :
    (redraw K u).bind F = (F u).bind fun r => (redraw K r.2).map fun v => (r.1, v) := by
  have lhs : (redraw K u).bind F = (F u).bind fun r =>
      (listDraw (u.1.attempts.map K)).map fun fs => (r.1, mapAt (fnOf fs) r.2.1, r.2.2) := by
    simp only [redraw, PMF.bind_map]
    calc (listDraw (u.1.attempts.map K)).bind (fun fs => F (mapAt (fnOf fs) u.1, u.2))
        = (listDraw (u.1.attempts.map K)).bind (fun fs =>
            (F u).map fun r => (r.1, mapAt (fnOf fs) r.2.1, r.2.2)) :=
          bind_congr_support _ fun fs hfs => hgood fs hfs
      _ = _ := by simp only [PMF.map]; exact PMF.bind_comm _ _ _
  have hlen : ∀ fs ∈ (listDraw (u.1.attempts.map K)).support, fs.length = u.1.attempts.length := fun fs hfs => by
    simpa using (mem_listDraw hfs).length_eq
  have rhs : ∀ r ∈ (F u).support, (redraw K r.2).map (fun v => (r.1, v)) =
      (newK K u.1.attempts.length r.2.1).bind fun g => (listDraw (u.1.attempts.map K)).map fun fs =>
        (r.1, mapAt (fnOf fs) (mapAt (onlyAt u.1.attempts.length g) r.2.1), r.2.2) := by
    intro r hr
    obtain ⟨t, ht⟩ := happ r hr
    have hk : newK K u.1.attempts.length r.2.1 = K t := by
      simp [newK, ht]
    rw [hk]
    simp only [redraw, ht, List.map_append, List.map_cons, List.map_nil, listDraw_append, PMF.map_bind, PMF.map_comp]
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun g => bind_congr_support _ fun fs hfs => ?_)
    simp only [Function.comp, fnOf_append, hlen fs hfs]
  rw [lhs]
  calc (F u).bind (fun r => (listDraw (u.1.attempts.map K)).map fun fs => (r.1, mapAt (fnOf fs) r.2.1, r.2.2))
      = ((F u).bind (fun r => (newK K u.1.attempts.length r.2.1).map fun g =>
          (r.1, mapAt (onlyAt u.1.attempts.length g) r.2.1, r.2.2))).bind (fun r =>
            (listDraw (u.1.attempts.map K)).map fun fs => (r.1, mapAt (fnOf fs) r.2.1, r.2.2)) := by rw [hinv]
    _ = (F u).bind (fun r => (newK K u.1.attempts.length r.2.1).bind fun g =>
          (listDraw (u.1.attempts.map K)).map fun fs =>
            (r.1, mapAt (fnOf fs) (mapAt (onlyAt u.1.attempts.length g) r.2.1), r.2.2)) := by
        rw [PMF.bind_bind]
        refine congrArg _ (funext fun r => ?_)
        rw [PMF.bind_map]; rfl
    _ = _ := bind_congr_support _ fun r hr => (rhs r hr).symm
end Prep
end Nunatak.Band.Protocol
