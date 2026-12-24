import Nunatak.Band.Proof.Protocol.DeferHide
/-! # The lazy ideal parties

The lazy ideal parties redraw the hidden part of an attempt just before the step that settles it. A run of the ideal
parties has the law of a run of the lazy ones followed by the redraw of every open attempt's hidden part. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- The kernel at attempt `j` of a state. -/
def kAt (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (st : State M) (j : ℕ) :
    PMF (AttemptRec M → AttemptRec M) :=
  (st.attempts[j]?).elim (PMF.pure id) K

section Lazy
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
variable (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M))

/-- **The lazy ideal parties.** A step that settles an attempt first redraws its hidden part by the kernel. -/
def lazyHost : (x : Empty ⊕ Ask M) → State M × Extra M → PMF (PReply M x × State M × Extra M)
  | .inl y, _ => y.elim
  | .inr x, u =>
    match touched x u.1 with
    | some j => if Settles c x u.1 j then (kAt K u.1 j).bind fun g =>
        hostIX H E c a s piece (.inr x) (mapAt (onlyAt j g) u.1, u.2) else hostIX H E c a s piece (.inr x) u
    | none => hostIX H E c a s piece (.inr x) u

theorem lazyHost_of (x : Ask M) (u : State M × Extra M) (h : ∀ j, ¬ Settles c x u.1 j) :
    lazyHost H E c a s piece K (.inr x) u = hostIX H E c a s piece (.inr x) u := by
  simp only [lazyHost]
  split
  · rename_i j _; rw [if_neg (h j)]
  · rfl

/-- The ideal parties commute with changes of the attempts that a step does not touch. -/
theorem hostIX_local (x : Ask M) (u : State M × Extra M) (f : ℕ → AttemptRec M → AttemptRec M)
    (hf : ∀ j, touched x u.1 = some j → f j = id) :
    hostIX H E c a s piece (.inr x) (mapAt f u.1, u.2) =
      (hostIX H E c a s piece (.inr x) u).map fun r => (r.1, mapAt f r.2.1, r.2.2) := by
  have hb : bookAt (Q := Empty) c (.inr x) (mapAt f u.1) u.2 = bookAt (Q := Empty) c (.inr x) u.1 u.2 :=
    book_touch c x u.1 u.2 f fun j hj => by rw [mapAt_get, hf j hj]; simp
  have hl := partiesI_local (PW H E) c a s piece x u.1 f hf
  unfold hostIX
  rw [hb]
  refine Eq.trans (congrArg (fun q : (PW H E).Prog (PReply M (.inr x) × State M) =>
    LowerBounds.Exact.law ((fun r : PReply M (.inr x) × State M => (r.1, r.2, bookAt c (Sum.inr x) u.1 u.2)) <$> q)) hl) ?_
  exact law_map_map' _ _ _ _ _ fun _ => rfl

theorem kernel_fields {K} (hK : HideKernel c K) {t : AttemptRec M} {g : AttemptRec M → AttemptRec M}
    (hg : g ∈ (K t).support) : (g t).roles = t.roles ∧ (g t).message = t.message := by
  by_cases ho : Open c t
  · rcases hK.hides t ho g hg with rfl | ⟨h, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · rw [hK.closed t ho] at hg; simp at hg; subst hg; exact ⟨rfl, rfl⟩

theorem closed_of_settled {K} (hK : HideKernel c K) {t : AttemptRec M} (h : Settled c t) : K t = PMF.pure id :=
  hK.closed t fun ho => ho.1 h

/-- **The redraw of open attempts commutes with a step that settles an attempt, if the lazy parties take it.** -/
theorem hide_commute_settle (hK : HideKernel c K) (x : Ask M) (u : State M × Extra M) (j : ℕ)
    (hs : Settles c x u.1 j) :
    (redraw K u).bind (hostIX H E c a s piece (.inr x)) =
      (lazyHost H E c a s piece K (.inr x) u).bind fun r => (redraw K r.2).map fun v => (r.1, v) := by
  obtain ⟨i, msg, t, rfl, ht, h1, h2, h3⟩ := hs
  have hlt : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  set ps := u.1.attempts.map K with hps
  have hjp : j < ps.length := by simp [hps, hlt]
  have hpj : ps[j] = K t := by simp [hps, (List.getElem?_eq_some_iff.1 ht).2]
  set ps' := ps.set j (PMF.pure id) with hps'
  have hlazy : lazyHost H E c a s piece K (.inr (.step1 j i msg)) u =
      (K t).bind fun g => hostIX H E c a s piece (.inr (.step1 j i msg)) (mapAt (onlyAt j g) u.1, u.2) := by
    simp only [lazyHost, touched]
    rw [if_pos ⟨i, msg, t, rfl, ht, h1, h2, h3⟩]
    simp [kAt, ht]
  -- the others' changes after the step
  have hid : ∀ fs' ∈ (listDraw ps').support, fs'.length = ps.length ∧ ∃ hl : j < fs'.length, fs'[j] = id := by
    intro fs' hfs'
    have h2' := mem_listDraw hfs'
    have hl : fs'.length = ps.length := by simpa [hps'] using h2'.length_eq
    refine ⟨hl, by omega, ?_⟩
    have := forall₂_get h2' j (by omega) (by simp [hps']; omega)
    simpa [hps', List.getElem_set_self] using this
  have hafter : ∀ g ∈ (K t).support, ∀ r ∈ (hostIX H E c a s piece (.inr (.step1 j i msg))
      (mapAt (onlyAt j g) u.1, u.2)).support, r.2.1.attempts.map K = ps' := by
    intro g hg r hr
    obtain ⟨g1, g2⟩ := kernel_fields c hK hg
    obtain ⟨-, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
    have hgj : (mapAt (onlyAt j g) u.1).attempts[j]? = some (g t) := by rw [mapAt_onlyAt_get, ht]; rfl
    have hl := leaves_law (settle_leaves (PW H E) c a s piece j i msg (mapAt (onlyAt j g) u.1) (g t) hgj
      (by rw [g1]; exact h1) (by rw [g2]; exact h2) (by rw [g1, g2]; exact h3)) r' hr'
    obtain ⟨t'', he, hset⟩ := hl
    rw [e2] at he
    rw [he, hps', hps]
    apply List.ext_getElem (by simp [mapAt])
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_set]
    by_cases hkj : j = k
    · subst hkj; simp [closed_of_settled c hK hset]
    · simp only [hkj, if_false, mapAt, List.getElem_mapIdx, onlyAt, Ne.symm hkj, if_false]
  -- the main computation
  have e1 : (redraw K u).bind (hostIX H E c a s piece (.inr (.step1 j i msg))) =
      (listDraw ps').bind fun fs' => (K t).bind fun g =>
        (hostIX H E c a s piece (.inr (.step1 j i msg)) (mapAt (onlyAt j g) u.1, u.2)).map
          fun r => (r.1, mapAt (fnOf fs') r.2.1, r.2.2) := by
    simp only [redraw]
    rw [← hps, listDraw_split ps j hjp id, PMF.map_bind, PMF.bind_bind]
    refine bind_congr_support _ fun fs' hfs' => ?_
    obtain ⟨hl, hl', hfid⟩ := hid fs' hfs'
    rw [hpj, PMF.map_comp, PMF.bind_map]
    refine congrArg _ (funext fun g => ?_)
    simp only [Function.comp]
    rw [fnOf_set_split fs' j hl' hfid g u.1]
    exact hostIX_local H E c a s piece _ (mapAt (onlyAt j g) u.1, u.2) (fnOf fs') fun k hk => by
      rw [touched_mapAt] at hk; simp only [touched, Option.some.injEq] at hk; subst hk
      simp [fnOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', hfid]
  rw [e1, hlazy, PMF.bind_bind]
  rw [PMF.bind_comm]
  refine bind_congr_support _ fun g hg => ?_
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  refine bind_congr_support _ fun r hr => ?_
  rw [show (redraw K r.2) = (listDraw ps').map (fun fs => (mapAt (fnOf fs) r.2.1, r.2.2)) by
    simp only [redraw, hafter g hg r hr]]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp]

/-- Preparing settles nothing. -/
theorem prepare_settles_none (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (st : State M) (j : ℕ) :
    ¬ Settles c (.prepare roles X u' own keys tags) st j := by
  rintro ⟨i, msg, t, h, -⟩; cases h

/-- The law of a new attempt is the same after the kernel's redraw. -/
def PrepInv (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) : Prop :=
  ∀ (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (u : State M × Extra M),
  (hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u).bind (fun r =>
    (newK K u.1.attempts.length r.2.1).map fun g => (r.1, mapAt (onlyAt u.1.attempts.length g) r.2.1, r.2.2)) =
    hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u

/-- **The redraw of open attempts commutes with every step, if the lazy parties take the settling ones.** -/
theorem hide_commute_all (hK : HideKernel c K) (hp : PrepInv H E c a s piece K) (x : Empty ⊕ Ask M)
    (u : State M × Extra M) :
    (redraw K u).bind (hostIX H E c a s piece x) =
      (lazyHost H E c a s piece K x u).bind fun r => (redraw K r.2).map fun v => (r.1, v) := by
  rcases x with y | x
  · exact y.elim
  by_cases hs : ∃ j, Settles c x u.1 j
  · obtain ⟨j, hj⟩ := hs
    exact hide_commute_settle H E c a s piece K hK x u j hj
  simp only [not_exists] at hs
  rw [lazyHost_of H E c a s piece K x u hs]
  cases hx : x.isPrepare
  · exact hide_commute H E c a s piece hK x hx u hs
  · cases x with
    | prepare roles X u' own keys tags =>
      exact redraw_commute_prep K _ u (fun fs hfs => hide_good H E c a s piece hK _ u hs fs hfs)
        (fun r hr => prep_mem H E c a s piece hr) (hp roles X u' own keys tags u)
    | _ => simp [Ask.isPrepare] at hx

/-- **A run of the ideal parties has the law of a run of the lazy ones followed by the redraw.** -/
theorem hide_defer (hK : HideKernel c K) (hp : PrepInv H E c a s piece K) {α : Type}
    (p : Prog (Empty ⊕ Ask M) (PReply M) α) (u : State M × Extra M) (hu : u.1.attempts = []) :
    lawWith (hostIX H E c a s piece) p u =
      (lawWith (lazyHost H E c a s piece K) p u).bind fun r => (redraw K r.2).map fun v => (r.1, v) := by
  have := Nunatak.lawWith_defer (h := hostIX H E c a s piece) (h' := lazyHost H E c a s piece K)
    (redraw K) (Inv := fun _ => True) (fun x v _ => hide_commute_all H E c a s piece K hK hp x v)
    (fun _ _ _ _ _ => trivial) p (s := u) trivial
  rw [show u = (u.1, u.2) from rfl, redraw_start _ _ _ hu, PMF.pure_bind] at this
  exact this
end Lazy
end Nunatak.Band.Protocol
