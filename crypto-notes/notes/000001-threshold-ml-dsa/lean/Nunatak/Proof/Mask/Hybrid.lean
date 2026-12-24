import Nunatak.Proof.Mask.Defer
/-! # The hybrid over the attempts

Once every attempt draws its own hidden nonce piece when its message comes (Step 2 of the plan), Gyre's hybrid runs over
the attempts of the game. The ordinary game never reads a nonce's hidden piece beyond its rounding, the pieces that an
attempt used, or a signature (`val_erase`). So after an attempt, the rest of the run reads only what the attempt shows and
whether opening it stops the run (`key`), and a comparison of four answers to one attempt carries over to the whole run
(`hop`). A value that only one attempt reads may be drawn at that attempt (`mix`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## What the ordinary game never reads -/

/-- A hidden nonce piece with the rounding of `X`, chosen once for all. -/
def pick (J : Piece) (X : Piece → NoncePiece) : NoncePiece := Classical.epsilon fun x => gOf (update X J x) = gOf X
/-- The pieces `X` with the hidden one replaced by `pick`. -/
def canon (J : Piece) (X : Piece → NoncePiece) : Piece → NoncePiece := update X J (pick J X)

theorem gOf_canon (J : Piece) (X : Piece → NoncePiece) : gOf (canon J X) = gOf X :=
  Classical.epsilon_spec (p := fun x => gOf (update X J x) = gOf X) ⟨X J, by rw [update_eq_self]⟩
theorem canon_update {J : Piece} {X : Piece → NoncePiece} {x : NoncePiece} (h : gOf (update X J x) = gOf X) :
    canon J (update X J x) = canon J X := by
  unfold canon pick
  rw [update_idem]
  congr 2
  funext y
  rw [update_idem, h]
theorem canon_canon (J : Piece) (X : Piece → NoncePiece) : canon J (canon J X) = canon J X := canon_update (gOf_canon J X)
theorem update_canon (J : Piece) (X : Piece → NoncePiece) (x : NoncePiece) : update (canon J X) J x = update X J x := by
  simp only [canon, update_idem]
theorem redrawn_canon (J : Piece) (X : Piece → NoncePiece) : redrawn J (canon J X) = redrawn J X := by
  simp only [redrawn, update_canon, gOf_canon]

/-- A nonce with its hidden piece replaced by `pick`. -/
def NonceRec.canon (r : NonceRec) : NonceRec := { r with X := Nunatak.canon r.J r.X }
/-- An attempt with the pieces that it used and its signature forgotten. -/
def AttemptRec.erase (t : AttemptRec) : AttemptRec :=
  { t with X := fun _ => 0, P := fun _ => Classical.ofNonempty, sig := none }
/-- The state with all that the ordinary game never reads forgotten. -/
def State.erase (s : State) : State :=
  ⟨s.nonces.map NonceRec.canon, s.attempts.map AttemptRec.erase, s.log.map fun e => (e.1, none), s.stopped⟩

theorem NonceRec.canon_canon (r : NonceRec) : r.canon.canon = r.canon := by
  simp only [NonceRec.canon, Nunatak.canon_canon]
theorem AttemptRec.erase_erase (t : AttemptRec) : t.erase.erase = t.erase := rfl
theorem State.erase_erase (s : State) : s.erase.erase = s.erase := by
  simp only [State.erase, List.map_map]
  congr 1
  · exact List.map_congr_left fun r _ => NonceRec.canon_canon r
theorem State.erase_attempts_length (s : State) : s.erase.attempts.length = s.attempts.length := List.length_map _

theorem State.erase_afterAttempt (s : State) (n : ℕ) (r : NonceRec) (msg : Bytes)
    (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
    (s.erase.afterAttempt n r.canon msg res).erase = (s.afterAttempt n r msg res).erase := by
  simp only [State.erase, State.afterAttempt, List.map_set, List.map_map, List.map_append, List.map_cons, List.map_nil,
    List.length_map]
  congr 2
  exact List.map_congr_left fun r _ => NonceRec.canon_canon r

theorem State.afterAttempt_erase (s : State) (n : ℕ) (r : NonceRec) (msg : Bytes)
    {res res' : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h1 : Nunatak.canon r.J res.1 = Nunatak.canon r.J res'.1) (h2 : key res = key res') :
    (s.afterAttempt n r msg res).erase = (s.afterAttempt n r msg res').erase := by
  simp only [key, Prod.mk.injEq] at h2
  simp only [State.erase, State.afterAttempt, List.map_set, List.map_append, List.map_cons, List.map_nil,
    NonceRec.canon, AttemptRec.erase, h1, h2.1, h2.2]

section Lazy
variable (H : Bytes → Out) (pk : PK) (F : Body)

theorem law_lazy_canon (j : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) (P : Piece → AttemptPiece)
    (msg mu : Bytes) : law (lazy F j J (canon J X) prev P msg mu) = law (lazy F j J X prev P msg mu) := by
  rw [law_lazy, law_lazy, redrawn_canon]
  simp only [update_canon]

theorem State.erase_nonces_get (s : State) (n : ℕ) : s.erase.nonces[n]? = s.nonces[n]?.map NonceRec.canon :=
  List.getElem?_map ..
theorem State.erase_attempts_get (s : State) (a : ℕ) : s.erase.attempts[a]? = s.attempts[a]?.map AttemptRec.erase :=
  List.getElem?_map ..

theorem State.erase_reveal (s : State) (a : ℕ) :
    ((s.erase.reveal a).1, (s.erase.reveal a).2.erase) = ((s.reveal a).1, (s.reveal a).2.erase) := by
  unfold State.reveal
  rw [State.erase_attempts_get]
  rcases s.attempts[a]? with _ | t
  · simp only [Option.map_none, State.erase_erase]
  · simp only [Option.map_some]
    rw [show t.erase.nonce = t.nonce from rfl, State.erase_nonces_get]
    rcases s.nonces[t.nonce]? with _ | r
    · simp only [Option.map_none, State.erase_erase]
    · simp only [Option.map_some]
      by_cases hc : r.spent = false ∧ r.last = some a
      · have hc' : r.canon.spent = false ∧ r.canon.last = some a := hc
        rw [if_pos hc', if_pos hc]
        simp only [Prod.mk.injEq]
        simp only [State.erase, AttemptRec.erase, NonceRec.canon, List.map_set, List.map_map, List.map_append,
          Function.comp_def, Nunatak.canon_canon, State.mk.injEq, and_true]
        refine ⟨trivial, rfl, rfl, ?_⟩
        by_cases h : t.rel.isSome = true <;> simp [h]
      · have hc' : ¬ (r.canon.spent = false ∧ r.canon.last = some a) := hc
        rw [if_neg hc', if_neg hc]
        simp only [State.erase_erase]

theorem lazy_erase_step (x : Empty ⊕ Ask) (s : State) :
    (host H pk (lazy F) x s).map (fun r => (r.1, r.2.erase)) =
      (host H pk (lazy F) x s.erase).map (fun r => (r.1, r.2.erase)) := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    rw [host_nonce, host_nonce, PMF.map_comp, PMF.map_comp]
    congr 1
    funext x
    simp only [Function.comp, State.erase, List.map_append, List.map_map, List.map_cons, List.map_nil, Prod.mk.injEq,
      true_and]
    congr 1
    congr 1
    exact List.map_congr_left fun r _ => by simp only [Function.comp, NonceRec.canon_canon]
  | attempt n P msg =>
    rw [host_attempt, host_attempt, State.erase_nonces_get]
    rcases s.nonces[n]? with _ | r
    · simp only [Option.map_none, PMF.pure_map, State.erase_erase]
    · simp only [Option.map_some]
      show _ = PMF.map _ (if r.spent = true then _ else _)
      split_ifs
      · simp only [PMF.pure_map, State.erase_erase]
      · rw [PMF.map_comp, PMF.map_comp, State.erase_attempts_length]
        simp only [NonceRec.canon]
        rw [law_lazy_canon]
        congr 1
        funext res
        simp only [Function.comp]
        have := State.erase_afterAttempt s n r msg res
        simp only [NonceRec.canon] at this
        rw [this]
  | reveal a =>
    rw [host_reveal, host_reveal, PMF.pure_map, PMF.pure_map]
    exact congrArg PMF.pure (State.erase_reveal s a).symm

/-- The ordinary game never reads what `State.erase` forgets. -/
theorem val_erase {last : Bytes × Sig → State → ℝ≥0∞} (hl : ∀ o s, last o s.erase = last o s) (p : Run) (s : State) :
    val H pk (lazy F) last p s = val H pk (lazy F) last p s.erase := by
  have e1 := lawWith_abs (h := host H pk (lazy F)) State.erase (h' := fun x t => (host H pk (lazy F) x t).map
    fun r => (r.1, r.2.erase)) (fun x t => lazy_erase_step H pk F x t) p s
  have e2 := lawWith_abs (h := host H pk (lazy F)) State.erase (h' := fun x t => (host H pk (lazy F) x t).map
    fun r => (r.1, r.2.erase)) (fun x t => lazy_erase_step H pk F x t) p s.erase
  rw [State.erase_erase] at e2
  unfold val
  rw [← mean_congr _ fun r _ => hl r.1 r.2, ← mean_congr (lawWith _ p s.erase) fun r _ => hl r.1 r.2]
  have m1 := congrArg (mean · fun r => last r.1 r.2) e1
  have m2 := congrArg (mean · fun r => last r.1 r.2) e2
  simp only [mean_map] at m1 m2
  rw [m1, m2]

theorem wins_erase (o : Bytes × Sig) (s : State) : wins H pk false o s.erase = wins H pk false o s := by
  simp only [wins, State.erase, List.map_map, Bool.false_eq_true, if_false]
  rfl
end Lazy

/-! ## Later attempts, and four answers to one attempt -/
section Hop
variable (H : Bytes → Out) (pk : PK)

theorem State.reveal_attempts (s : State) (a : ℕ) : (s.reveal a).2.attempts = s.attempts := by
  unfold State.reveal
  rcases s.attempts[a]? with _ | t
  · rfl
  · dsimp only
    rcases s.nonces[t.nonce]? with _ | r
    · rfl
    · dsimp only; split_ifs <;> rfl

theorem host_length (ans : Ans) (x : Empty ⊕ Ask) (s : State) :
    ∀ r ∈ (host H pk ans x s).support, s.attempts.length ≤ r.2.attempts.length := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    intro r hr; rw [host_nonce, PMF.mem_support_map_iff] at hr; obtain ⟨x, -, rfl⟩ := hr; exact le_rfl
  | attempt n P msg =>
    intro r hr; rw [host_attempt] at hr
    rcases e : s.nonces[n]? with _ | rec
    · rw [e] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]
    · rw [e] at hr; dsimp only at hr; split_ifs at hr
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]
      · obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        simp [State.afterAttempt]
  | reveal a =>
    intro r hr; rw [host_reveal, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
    rw [State.reveal_attempts]

theorem host_congr {ans ans' : Ans} (x : Empty ⊕ Ask) (s : State) (h : ans s.attempts.length = ans' s.attempts.length) :
    host H pk ans x s = host H pk ans' x s := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X => rw [host_nonce, host_nonce]
  | attempt n P msg => rw [host_attempt, host_attempt, h]
  | reveal a => rw [host_reveal, host_reveal]

theorem lazy_congr {F F' : Body} {j : ℕ} (h : F j = F' j) : lazy F j = lazy F' j := by
  funext J X prev P msg mu
  simp only [lazy, h]

/-- A run reads only the answers to attempts that are still to come. -/
theorem val_later {F F' : Body} {last : Bytes × Sig → State → ℝ≥0∞} (p : Run) (s : State)
    (h : ∀ j, s.attempts.length ≤ j → F j = F' j) : val H pk (lazy F) last p s = val H pk (lazy F') last p s := by
  unfold val
  rw [lawWith_congr (Inv := fun t => s.attempts.length ≤ t.attempts.length)
    (fun x t ht => host_congr H pk x t (lazy_congr (h _ ht)))
    (fun x t ht r hr => le_trans ht (host_length H pk _ x t r hr)) p le_rfl]

theorem gOf_of_redrawn {J : Piece} {X : Piece → NoncePiece} {x : NoncePiece} (hx : x ∈ (redrawn J X).support) :
    gOf (update X J x) = gOf X := by
  refine given_passes (event_ne_zero_iff.2 ⟨X J, ?_, by simp⟩) hx
  show gOf (update X J (X J)) = gOf X
  rw [update_eq_self]

theorem val_ask (ans : Ans) (last : Bytes × Sig → State → ℝ≥0∞) (x : Ask)
    (k : Ask.Reply x → Run) (s : State) : val H pk ans last (.ask (.inr x) k) s =
      mean (host H pk ans (.inr x) s) fun r => val H pk ans last (k r.1) r.2 := by
  simp only [val, lawWith, mean_bind]

theorem val_draw (ans : Ans) (last : Bytes × Sig → State → ℝ≥0∞) {β : Type} (q : PMF β) (k : β → Run) (s : State) :
    val H pk ans last (.draw q k) s = mean q fun b => val H pk ans last (k b) s := by
  simp only [val, lawWith, mean_bind]

/-- **One hop.** An inequality between four answers to attempt `τ`, for every test of what the attempt shows, carries over
to the four runs of the ordinary game. -/
theorem hop {F1 F2 F3 F4 : Body} {τ : ℕ} {δ : ℝ≥0∞}
    (hF : ∀ j, j ≠ τ → F2 j = F1 j ∧ F3 j = F1 j ∧ F4 j = F1 j)
    (hX : ∀ F ∈ [F1, F2, F3, F4], ∀ j J X P msg mu, ∀ res ∈ (law (F j J X P msg mu)).support, res.1 = X)
    (hs : ∀ J X P msg (ψ : Shown × Bool → ℝ≥0∞), (∀ z, ψ z ≤ 1) →
      let onF (F : Body) := mean (law (lazy F τ J X none P msg (Gyre.Online.muOf H pk msg))) fun r => ψ (key r)
      onF F1 + onF F2 ≤ onF F3 + onF F4 + δ) (p : Run) (s : State) :
    val H pk (lazy F1) (wins H pk false) p s + val H pk (lazy F2) (wins H pk false) p s ≤
      val H pk (lazy F3) (wins H pk false) p s + val H pk (lazy F4) (wins H pk false) p s + δ := by
  induction p generalizing s with
  | ret o => simp only [val, lawWith, mean_pure]; exact le_self_add
  | draw q k ih =>
    simp only [val_draw, ← mean_add]
    exact (mean_mono q fun b _ => ih b s).trans_eq (by rw [mean_add_const, mean_add])
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val_ask]
    -- the steps in which the four hosts agree
    have same (h2 : host H pk (lazy F2) (.inr x) s = host H pk (lazy F1) (.inr x) s)
        (h3 : host H pk (lazy F3) (.inr x) s = host H pk (lazy F1) (.inr x) s)
        (h4 : host H pk (lazy F4) (.inr x) s = host H pk (lazy F1) (.inr x) s) :
        (mean (host H pk (lazy F1) (.inr x) s) fun r => val H pk (lazy F1) (wins H pk false) (k r.1) r.2) +
          (mean (host H pk (lazy F2) (.inr x) s) fun r => val H pk (lazy F2) (wins H pk false) (k r.1) r.2) ≤
        (mean (host H pk (lazy F3) (.inr x) s) fun r => val H pk (lazy F3) (wins H pk false) (k r.1) r.2) +
          (mean (host H pk (lazy F4) (.inr x) s) fun r => val H pk (lazy F4) (wins H pk false) (k r.1) r.2) + δ := by
      rw [h2, h3, h4, ← mean_add, ← mean_add]
      exact (mean_mono _ fun r _ => ih r.1 r.2).trans_eq (by rw [mean_add_const])
    by_cases hτ : s.attempts.length = τ
    swap
    · exact same (host_congr H pk _ s (lazy_congr (hF _ hτ).1)) (host_congr H pk _ s (lazy_congr (hF _ hτ).2.1))
        (host_congr H pk _ s (lazy_congr (hF _ hτ).2.2))
    cases x with
    | nonce J X =>
      exact same (by rw [host_nonce, host_nonce]) (by rw [host_nonce, host_nonce]) (by rw [host_nonce, host_nonce])
    | reveal a =>
      exact same (by rw [host_reveal, host_reveal]) (by rw [host_reveal, host_reveal]) (by rw [host_reveal, host_reveal])
    | attempt n P msg =>
      simp only [host_attempt]
      rcases hr : s.nonces[n]? with _ | r
      · simp only [mean_pure]; exact ih _ s
      · dsimp only
        by_cases hsp : r.spent = true
        · simp only [hsp, if_true, mean_pure]; exact ih _ s
        simp only [if_neg hsp, mean_map]
        set mu := Gyre.Online.muOf H pk msg
        -- the continuation is common, and reads the attempt's result only through its key
        have later (F : Body) (hF' : ∀ j, j ≠ τ → F j = F1 j) (res) :
            val H pk (lazy F) (wins H pk false) (k (some (replyOf res))) (s.afterAttempt n r msg res) =
              val H pk (lazy F1) (wins H pk false) (k (some (replyOf res))) (s.afterAttempt n r msg res).erase := by
          have hlen : (s.afterAttempt n r msg res).attempts.length = τ + 1 := by
            simp only [State.afterAttempt, List.length_append, List.length_singleton, hτ]
          rw [val_later H pk _ _ fun j hj => hF' j (by rw [hlen] at hj; omega)]
          exact val_erase H pk F1 (wins_erase H pk) _ _
        set ψ : Shown × Bool → ℝ≥0∞ := fun z => val H pk (lazy F1) (wins H pk false)
          (k (some (z.1.1.1, z.1.1.2.1)))
          (s.afterAttempt n r msg (canon r.J r.X, (fun _ => Classical.ofNonempty), (z.1, none), z.2)).erase
        have onKey (F : Body) (hF' : ∀ j, j ≠ τ → F j = F1 j) (hXF : ∀ j J X P msg mu, ∀ res ∈ (law (F j J X P msg mu)).support,
            res.1 = X) : (mean (law (lazy F s.attempts.length r.J r.X r.last P msg mu)) fun res =>
              val H pk (lazy F) (wins H pk false) (k (some (replyOf res))) (s.afterAttempt n r msg res)) =
            mean (law (lazy F τ r.J r.X none P msg mu)) fun res => ψ (key res) := by
          rw [hτ]
          refine mean_congr _ fun res hres => ?_
          rw [later F hF' res]
          rw [law_lazy, PMF.mem_support_bind_iff] at hres
          obtain ⟨x, hx, hres⟩ := hres
          have h1 := hXF _ _ _ _ _ _ res hres
          simp only [ψ]
          congr 1
          refine State.afterAttempt_erase s n r msg ?_ rfl
          rw [h1, canon_update (gOf_of_redrawn hx), canon_canon]
        have a1 := onKey F1 (fun _ _ => rfl) (hX F1 (by simp))
        have a2 := onKey F2 (fun j hj => (hF j hj).1) (hX F2 (by simp))
        have a3 := onKey F3 (fun j hj => (hF j hj).2.1) (hX F3 (by simp))
        have a4 := onKey F4 (fun j hj => (hF j hj).2.2) (hX F4 (by simp))
        rw [a1, a2, a3, a4]
        exact hs r.J r.X P msg ψ fun z => val_le_one H pk _ (fun o t => wins_le_one H pk false o t) _ _
end Hop

/-! ## A value that one attempt reads -/
section Mix
variable (H : Bytes → Out) (pk : PK)

/-- **A draw moved into the one attempt that reads it.** If the bodies `G b` differ only at attempt `τ`, and there
`Fm` draws `b` from `ν` and then acts as `G b`, then drawing `b` before the run is drawing it at attempt `τ`. -/
theorem mix {β : Type} (ν : PMF β) (G : β → Body) (Fm : Body) (τ : ℕ) (hj : ∀ b j, j ≠ τ → G b j = Fm j)
    (hτ : ∀ J X P msg mu, law (Fm τ J X P msg mu) = ν.bind fun b => law (G b τ J X P msg mu))
    (last : Bytes × Sig → State → ℝ≥0∞) (p : Run) (s : State) :
    mean ν (fun b => val H pk (lazy (G b)) last p s) = val H pk (lazy Fm) last p s := by
  unfold val
  rw [← mean_bind]
  refine congrArg (mean · _) (lawWith_mix ν (Used := fun t => τ < t.attempts.length)
    (fun x t b ht => host_congr H pk x t (lazy_congr (hj b _ (Nat.ne_of_gt ht))))
    (fun x t ht r hr => lt_of_lt_of_le ht (host_length H pk _ x t r hr)) (fun x t ht => ?_) p s)
  by_cases ht' : t.attempts.length = τ
  swap
  · exact Or.inl fun b => host_congr H pk x t (lazy_congr (hj b _ ht'))
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X => exact Or.inl fun b => by rw [host_nonce, host_nonce]
  | reveal a => exact Or.inl fun b => by rw [host_reveal, host_reveal]
  | attempt n P msg =>
    rcases e : t.nonces[n]? with _ | r
    · exact Or.inl fun b => by rw [host_attempt, host_attempt, e]
    · by_cases hsp : r.spent = true
      · exact Or.inl fun b => by rw [host_attempt, host_attempt, e]; simp only [hsp, if_true]
      refine Or.inr ⟨?_, fun b r' hr' => ?_⟩
      · simp only [host_attempt, e, if_neg hsp]
        refine ext_mean fun g => ?_
        simp only [mean_bind, mean_map, law_lazy, ht', hτ]
        exact mean_comm _ _ _
      · rw [host_attempt, e] at hr'
        dsimp only at hr'
        rw [if_neg hsp] at hr'
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
        simp only [State.afterAttempt, List.length_append, List.length_singleton, ht']
        omega
end Mix

end Nunatak
