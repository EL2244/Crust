import Stateless.Proof.Listed.Late
/-! # The detach phase

Hybrid `d` answers each attempt that is not late on a fresh lacking nonce piece, with the nonce's rounding, if the previous
attempt on its nonce is below `d` (`detachAns`). Hybrids `τ` and `τ + 1` differ only at attempts that follow attempt `τ` on its
nonce. If attempt `τ` is not late and passes (T1) and (T2), every later attempt on its nonce is late, and the two agree
(`detach_after`); the distinguishers stop there. Otherwise attempt `τ` shows only its view, which on the true masks has the
law of the view on the distinguisher's sample. So hybrid `τ` less hybrid `τ + 1` is the first distinguisher on the true
masks less the second (`detach_eq`), and on a uniform sample the two distinguishers have one law (`DetachFlat`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

section Detach
variable (H : Bytes → Out) (J : Party) (a : Rho × Mat) (s : Pair)

/-- The answer of `detachTest fresh τ` on the sample `b`. -/
def detachTestAns (fresh : Bool) (τ : ℕ) (b : Vec 6 Fq) : Answer Empty fun _ => Unit := fun j late X prev P _ mu =>
  if late then idealLate X else do
    let X ← if prev.elim false (· < if fresh then τ + 1 else τ) then (update X J ·) <$> sample (drawGiven J X (gOf X))
      else pure X
    if j = τ then do
      let v ← onSample H J a.2 s X P mu b
      pure (X, ((v, none), none), decide (PassesLow (Common.image a.2 s) (cOf H mu v.1) v.1 v.2.1))
    else trueAttempt H J a.2 s X P mu

theorem detachTest_eq (expandA : Rho → Mat) (N : ℕ) (B : Forger) (fresh : Bool) (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    detachTest H expandA J N B fresh τ a b =
      (do let s ← sample Stock.key; play H expandA J N B a s (detachTestAns H J a s fresh τ b)) := rfl

/-- The answers that draw the sample from `ν` at attempt `τ` and use it there as `detachTest fresh τ` does, and are its
hybrid elsewhere. -/
def detachMid (fresh : Bool) (τ : ℕ) (ν : PMF (Vec 6 Fq)) : Kern := fun j =>
  if j = τ then fun late r P msg mu => ν.bind fun b => Kern.of (detachTestAns H J a s fresh τ b) j late r P msg mu
  else Kern.of (detachAns H J a s (if fresh then τ + 1 else τ)) j

theorem detach_mix (N : ℕ) (fresh : Bool) (τ : ℕ) (ν : PMF (Vec 6 Fq)) (pk : PK) (t : Vec 6 Fq)
    (last : Bytes × Sig → St → ℝ≥0∞) (p : Run) (st : St) :
    mean ν (fun b => val H J N pk t (Kern.of (detachTestAns H J a s fresh τ b)) last p st) =
      val H J N pk t (detachMid H J a s fresh τ ν) last p st := by
  refine mix H J N pk t ν _ _ τ (fun b j hj => ?_) (fun late r P msg mu => ?_) last p st
  · funext late r P msg mu
    simp only [detachMid, Kern.of, detachTestAns, detachAns, if_neg hj]
  · simp only [detachMid, if_true]

/-- The law of the nonce's pieces that an attempt uses. -/
def refreshLaw (d : ℕ) (X : Party → NoncePiece) (prev : Option ℕ) : PMF (Party → NoncePiece) :=
  if prev.elim false (· < d) then (drawGiven J X (gOf X)).map (update X J) else PMF.pure X

theorem law_refresh (d : ℕ) (X : Party → NoncePiece) (prev : Option ℕ) :
    law ((if prev.elim false (· < d) then (update X J ·) <$> sample (drawGiven J X (gOf X)) else pure X :
      Gyre.Online.Closed (Party → NoncePiece))) = refreshLaw J d X prev := by
  unfold refreshLaw
  split_ifs
  · rw [Gyre.Online.law_map, Gyre.Online.law_sample]
  · exact Gyre.Online.law_pure _

/-- The result that an attempt on the sample `b` gives, with its stop. -/
def onK (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) (b : Vec 6 Fq) : PMF Res :=
  (unif (Vec 6 (Fin 16))).map fun u => (X, ((viewOn H a.2 s J X P mu b u, none), none),
    decide (PassesLow (Common.image a.2 s) (cOf H mu (viewOn H a.2 s J X P mu b u).1) (viewOn H a.2 s J X P mu b u).1
      (viewOn H a.2 s J X P mu b u).2.1))

theorem kern_detach (d τ : ℕ) (late : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes) :
    Kern.of (detachAns H J a s d) τ late r P msg mu = if late then law (idealLate r.X : Gyre.Online.Closed Res) else
      (refreshLaw J d r.X r.last).bind fun X => law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res) := by
  unfold Kern.of detachAns
  dsimp only
  by_cases hl : late
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl]
    by_cases hc : (r.last.elim false fun x => decide (x < d)) = true
    · rw [if_pos hc, Gyre.Online.law_bind, Gyre.Online.law_map, Gyre.Online.law_sample, refreshLaw, if_pos hc, PMF.bind_map]
    · rw [if_neg hc, Gyre.Online.law_bind, Gyre.Online.law_pure, PMF.pure_bind, refreshLaw, if_neg hc, PMF.pure_bind]

theorem kern_test (fresh : Bool) (τ : ℕ) (b : Vec 6 Fq) (late : Prop) (r : NonceRec) (P : Party → AttemptPiece)
    (msg mu : Bytes) : Kern.of (detachTestAns H J a s fresh τ b) τ late r P msg mu =
      if late then law (idealLate r.X : Gyre.Online.Closed Res) else
        (refreshLaw J (if fresh then τ + 1 else τ) r.X r.last).bind fun X => onK H J a s X P mu b := by
  unfold Kern.of detachTestAns
  dsimp only
  by_cases hl : late
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl]
    have inner (X : Party → NoncePiece) : law ((if τ = τ then do
          let v ← onSample H J a.2 s X P mu b
          pure (X, ((v, none), none), decide (PassesLow (Common.image a.2 s) (cOf H mu v.1) v.1 v.2.1))
        else trueAttempt H J a.2 s X P mu) : Gyre.Online.Closed Res) = onK H J a s X P mu b := by
      rw [if_pos rfl, Gyre.Online.law_bind, law_onSample, PMF.bind_map, onK, ← PMF.bind_pure_comp]
      exact congrArg _ (funext fun u => Gyre.Online.law_pure _)
    by_cases hc : (r.last.elim false fun x => decide (x < if fresh then τ + 1 else τ)) = true
    · rw [if_pos hc, Gyre.Online.law_bind, Gyre.Online.law_map, Gyre.Online.law_sample, refreshLaw, if_pos hc, PMF.bind_map,
        PMF.bind_map]
      exact congrArg _ (funext fun x => inner _)
    · rw [if_neg hc, Gyre.Online.law_bind, Gyre.Online.law_pure, PMF.pure_bind, refreshLaw, if_neg hc, PMF.pure_bind]
      exact inner _
end Detach

/-! ## The view of a true attempt, split by (T1) and (T2) -/
section Split
variable (H : Bytes → Out) (J : Party) (a : Rho × Mat) (s : Pair)

/-- (T1) and (T2) on a view, under `μ`. -/
def LowOk (mu : Bytes) (v : View) : Prop := PassesLow (Common.image a.2 s) (cOf H mu v.1) v.1 v.2.1

theorem settle_fail (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes)
    (h : ¬ LowOk H a s mu (settle H a.2 s J X P mu).1.1) :
    settle H a.2 s J X P mu = (((settle H a.2 s J X P mu).1.1, none), none) := by
  unfold LowOk at h
  unfold settle at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hp
  · exact absurd hp.1 h
  · rfl

/-- A true attempt: its part that passes (T1) and (T2), and the rest, which has the law of the view on a sample of the
masks. -/
theorem true_split (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) (φ : Res → ℝ≥0∞)
    (hφ : ∀ z, z.2.2 = true → φ z = 0) :
    mean (law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res)) φ =
      mean (unif AttemptPiece) (fun p => if LowOk H a s mu (settle H a.2 s J X (update P J p) mu).1.1 then
          φ (X, settle H a.2 s J X (update P J p) mu, false) else 0) +
        mean (maskKey.map (Common.image a.2)) (fun b => mean (onK H J a s X P mu b) φ) := by
  rw [law_trueAttempt, mean_map]
  set ρ : View → ℝ≥0∞ := fun v => if LowOk H a s mu v then 0 else φ (X, ((v, none), none), false) with hρ
  have pt (v : View) : φ (X, ((v, none), none), decide (PassesLow (Common.image a.2 s) (cOf H mu v.1) v.1 v.2.1)) =
      if PassesLow (Common.image a.2 s) (cOf H mu v.1) v.1 v.2.1 then 0 else φ (X, ((v, none), none), false) := by
    by_cases h : PassesLow (Common.image a.2 s) (cOf H mu v.1) v.1 v.2.1
    · rw [if_pos h]; refine hφ _ ?_; exact decide_eq_true h
    · rw [if_neg h, decide_eq_false h]
  have hrest : mean (maskKey.map (Common.image a.2)) (fun b => mean (onK H J a s X P mu b) φ) =
      mean (unif AttemptPiece) fun p => ρ (viewOn H a.2 s J X P mu (maskImage a.2 p) p.2.2) := by
    rw [show maskKey = (unif AttemptPiece).map fun p => (maskOf p, -mask'Of p) from rfl, PMF.map_comp, mean_map]
    conv_rhs => rw [mean_attemptPiece]
    refine congrArg _ (funext fun p => ?_)
    simp only [onK, mean_map, Function.comp]
    refine congrArg _ (funext fun u => ?_)
    have e : maskImage a.2 (p.1, p.2.1, u) = Common.image a.2 (maskOf p, -mask'Of p) := rfl
    simp only [hρ, LowOk, e]
    exact pt _
  rw [hrest, ← mean_add]
  refine congrArg _ (funext fun p => ?_)
  simp only [hρ, ← settle_view]
  split_ifs with h
  · rw [add_zero]
  · rw [zero_add, settle_fail H J a s X _ mu h]
end Split

/-! ## Hybrids `τ` and `τ + 1` -/
section Induction
variable (H : Bytes → Out) (J : Party) (N : ℕ) (a : Rho × Mat) (s : Pair) (τ : ℕ)

/-- Every nonce whose newest attempt is `τ` has found the first of its attempts to pass (T1) and (T2). -/
def InvT (u : St) : Prop :=
  ∀ (key : Key) (r : NonceRec), u.1.nonces key = some r → r.last = some τ → r.found.isSome = true

theorem host_settled_le {pk : PK} {t : Vec 6 Fq} {k : Kern} {x : Ask} {u : St} {r : x.Reply × St}
    (hr : r ∈ (kHost H J N pk t k x u).support) : r.2.1.settled ≤ u.1.settled + 1 := by
  rcases host_step H J N pk t hr with ⟨e, -, -⟩ | ⟨msg, ν, P, nr, res, -, -, -, -, -, -, e⟩
  · rw [e]; omega
  · rw [e]; simp [next]

theorem host_invT {pk : PK} {t : Vec 6 Fq} {k : Kern} {x : Ask} {u : St} (hτ : τ < u.1.settled) (hi : InvT τ u) :
    ∀ r ∈ (kHost H J N pk t k x u).support, InvT τ r.2 := by
  intro r hr
  obtain ⟨st, ks⟩ := u
  cases x with
  | nonce msg ν X =>
    simp only [kHost] at hr
    split_ifs at hr
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      intro key r' h hl
      simp only [made] at h
      by_cases e : key = (muOf H pk msg, ν)
      · rw [update_apply, if_pos e] at h
        obtain rfl := Option.some.inj h
        simp at hl
      · rw [update_apply, if_neg e] at h
        exact hi key r' h hl
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
  | attempt msg ν P =>
    simp only [kHost] at hr
    rcases h : st.nonces (muOf H pk msg, ν) with _ | nr
    · rw [h] at hr; rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi
    · rw [h] at hr
      dsimp only at hr
      by_cases hc : st.settled < N ∧ nr.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν
      · rw [if_pos hc] at hr
        obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        intro key r' h' hl
        simp only [next] at h'
        by_cases e : key = (muOf H pk msg, ν)
        · rw [update_apply, if_pos e] at h'
          obtain rfl := Option.some.inj h'
          simp only [Option.some.injEq] at hl
          exact absurd hl (by simp only at hτ; omega)
        · rw [update_apply, if_neg e] at h'
          exact hi key r' h' hl
      · rw [if_neg hc, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hi

theorem refresh_agree (X : Party → NoncePiece) (prev : Option ℕ) (h : prev ≠ some τ) :
    refreshLaw J τ X prev = refreshLaw J (τ + 1) X prev := by
  unfold refreshLaw
  rcases e : prev with _ | p
  · rfl
  · have hp : p ≠ τ := fun hp => h (by rw [e, hp])
    by_cases h1 : p < τ
    · have h2 : p ≤ τ := Nat.le_of_lt h1
      simp [h1, h2]
    · have h2 : ¬ p ≤ τ := by omega
      simp [h1, h2]

/-- The two hybrids' kernels agree on a nonce whose newest attempt is not `τ`, and on a late attempt. -/
theorem kern_agree (j : ℕ) (late : Prop) (r : NonceRec) (P : Party → AttemptPiece) (msg mu : Bytes)
    (h : ¬ late → r.last ≠ some τ) :
    Kern.of (detachAns H J a s τ) j late r P msg mu = Kern.of (detachAns H J a s (τ + 1)) j late r P msg mu := by
  rw [kern_detach, kern_detach]
  by_cases hl : late
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl, refresh_agree J τ r.X r.last (h hl)]

/-- **After a pass.** From a state in which the nonce of attempt `τ` has found its pass, the two hybrids agree. -/
theorem detach_after (pk : PK) (t : Vec 6 Fq) (last : Bytes × Sig → St → ℝ≥0∞) (p : Run) (u : St) (hw : Wf u)
    (hτ : τ < u.1.settled) (hi : InvT τ u) :
    val H J N pk t (Kern.of (detachAns H J a s τ)) last p u = val H J N pk t (Kern.of (detachAns H J a s (τ + 1))) last p u := by
  unfold val
  rw [lawWith_congr (Inv := fun v : St => Wf v ∧ τ < v.1.settled ∧ InvT τ v)
    (fun x v hv => host_congr' H J N pk t x v fun msg ν P r hr => kern_agree H J a s τ _ _ r P msg _ fun hl e =>
      hl (Or.inl (hv.2.2 _ r hr e)))
    (fun x v hv r hr => ⟨host_wf H J N pk t hv.1 r hr, lt_of_lt_of_le hv.2.1 (host_settled H J N pk t hr),
      host_invT H J N τ hv.2.1 hv.2.2 r hr⟩) p ⟨hw, hτ, hi⟩]
end Induction

section Eq
variable (H : Bytes → Out) (J : Party) (N : ℕ) (a : Rho × Mat) (s : Pair) (τ : ℕ)

theorem wf_next {t : Vec 6 Fq} {st : State} {ks : List Key} (hw : Wf (st, ks)) (al : List Bytes) (mu : Bytes) (ν : ℕ)
    (r : NonceRec) (late : Prop) [Decidable late] (res : Res) :
    Wf (next H t { st with approved := al } mu ν r late res, ks) := by
  intro key r' p h' hl
  simp only [next] at h' ⊢
  by_cases e : key = (mu, ν)
  · rw [update_apply, if_pos e] at h'
    obtain rfl := Option.some.inj h'
    simp only [Option.some.injEq] at hl
    omega
  · rw [update_apply, if_neg e] at h'
    exact Nat.lt_succ_of_lt (hw key r' p h' hl)

theorem invT_next {st : State} {ks : List Key} (hw : Wf (st, ks)) (hτ : st.settled = τ) (al : List Bytes) (mu : Bytes)
    (ν : ℕ) (r : NonceRec) (late : Prop) [Decidable late] (res : Res) (hf : r.found = none)
    (hp : PassesLow (Common.image a.2 s) (cOf H mu res.2.1.1.1.1) res.2.1.1.1.1 res.2.1.1.1.2.1) :
    InvT τ (next H (Common.image a.2 s) { st with approved := al } mu ν r late res, ks) := by
  intro key r' h' hl
  simp only [next] at h'
  by_cases e : key = (mu, ν)
  · rw [update_apply, if_pos e] at h'
    obtain rfl := Option.some.inj h'
    simp [hf, hp]
  · rw [update_apply, if_neg e] at h'
    have := hw key r' τ h' hl
    simp only at this
    omega

/-- **Hybrids `τ` and `τ + 1`.** Hybrid `τ` with the second distinguisher on the true masks has the chance of hybrid `τ + 1`
with the first. -/
theorem detach_eq {last : Bytes × Sig → St → ℝ≥0∞} (hls : ∀ o u, u.1.stopped = true → last o u = 0) (p : Run) (u : St)
    (hw : Wf u) (hu : u.1.settled ≤ τ) :
    val H J N (PK.of a (Common.image a.2 s)) (Common.image a.2 s) (Kern.of (detachAns H J a s τ)) last p u +
        val H J N (PK.of a (Common.image a.2 s)) (Common.image a.2 s)
          (detachMid H J a s true τ (maskKey.map (Common.image a.2))) last p u =
      val H J N (PK.of a (Common.image a.2 s)) (Common.image a.2 s) (Kern.of (detachAns H J a s (τ + 1))) last p u +
        val H J N (PK.of a (Common.image a.2 s)) (Common.image a.2 s)
          (detachMid H J a s false τ (maskKey.map (Common.image a.2))) last p u := by
  set pk := PK.of a (Common.image a.2 s)
  set t := Common.image a.2 s
  set ν := maskKey.map (Common.image a.2)
  set Ka := Kern.of (detachAns H J a s τ)
  set Kc := Kern.of (detachAns H J a s (τ + 1))
  set Kb := detachMid H J a s false τ ν
  set Kd := detachMid H J a s true τ ν
  have eb (j : ℕ) (hj : j ≠ τ) : Kb j = Ka j := by simp only [Kb, Ka, detachMid, if_neg hj, Bool.false_eq_true, if_false]
  have ed (j : ℕ) (hj : j ≠ τ) : Kd j = Kc j := by simp only [Kd, Kc, detachMid, if_neg hj, if_true]
  induction p generalizing u with
  | ret o => simp only [val, lawWith, mean_pure]
  | draw q k ih =>
    simp only [val, lawWith, mean_bind] at ih ⊢
    rw [← mean_add, ← mean_add]
    exact congrArg _ (funext fun b => ih b u hw hu)
  | ask x k ih =>
    have vask (F : Kern) : val H J N pk t F last (.ask x k) u =
        mean (kHost H J N pk t F x u) fun r => val H J N pk t F last (k r.1) r.2 := by
      simp only [val, lawWith, mean_bind]
    rw [vask, vask, vask, vask]
    rcases Nat.lt_or_ge u.1.settled τ with hlt | hge
    · have e1 : kHost H J N pk t Kb x u = kHost H J N pk t Ka x u := host_congr H J N pk t x u (eb _ (Nat.ne_of_lt hlt))
      have e2 : kHost H J N pk t Kd x u = kHost H J N pk t Kc x u := host_congr H J N pk t x u (ed _ (Nat.ne_of_lt hlt))
      have e3 : kHost H J N pk t Kc x u = kHost H J N pk t Ka x u :=
        (host_congr' H J N pk t x u fun msg ν' P r hr => kern_agree H J a s τ _ _ r P msg _ fun _ e =>
          absurd (hw _ r τ hr e) (by omega)).symm
      rw [e1, e2, e3, ← mean_add, ← mean_add]
      exact mean_congr _ fun r hr => ih r.1 r.2 (host_wf H J N pk t hw r hr)
        (le_trans (host_settled_le H J N hr) (by omega))
    · have hτ : u.1.settled = τ := le_antisymm hu hge
      obtain ⟨st, ks⟩ := u
      simp only at hτ hw
      have hw' (al : List Bytes) : Wf (({ st with approved := al } : State), ks) := fun key r p h hl => hw key r p h hl
      cases x with
      | nonce msg ν' X =>
        have e (F F' : Kern) : kHost H J N pk t F (.nonce msg ν' X) (st, ks) = kHost H J N pk t F' (.nonce msg ν' X) (st, ks) :=
          rfl
        rw [e Kb Ka, e Kd Ka, e Kc Ka, ← mean_add, ← mean_add]
        refine mean_congr _ fun r hr => ih r.1 r.2 (host_wf H J N pk t hw r hr) ?_
        rcases host_step H J N pk t hr with ⟨e', -, -⟩ | ⟨msg', ν'', P', nr, res, -, hx, -⟩
        · rw [e']; exact hu
        · cases hx
      | attempt msg ν' P =>
        simp only [kHost]
        rcases hn : st.nonces (muOf H pk msg, ν') with _ | r
        · simp only [mean_pure]
          exact ih _ _ (hw' _) hu
        · dsimp only
          by_cases hc : st.settled < N ∧ r.count < 1024 ∧ st.ResolvedBelow (muOf H pk msg) ν'
          swap
          · simp only [if_neg hc, mean_pure]; exact ih _ _ (hw' _) hu
          simp only [if_pos hc, mean_map]
          set mu := muOf H pk msg
          set st' : State := { st with approved := msg :: st.approved }
          have hC (F F' : Kern) (hF : ∀ j, τ + 1 ≤ j → F j = F' j) (z : Res) :
              val H J N pk t F last (k (some (shownOf H t mu r (r.found.isSome = true ∨ st.SignedBelow mu ν') z))) (next H t st' mu ν' r (r.found.isSome = true ∨ st.SignedBelow mu ν') z, ks) =
                val H J N pk t F' last (k (some (shownOf H t mu r (r.found.isSome = true ∨ st.SignedBelow mu ν') z))) (next H t st' mu ν' r (r.found.isSome = true ∨ st.SignedBelow mu ν') z, ks) :=
            val_later H J N pk t _ _ fun j hj => hF j (by simp only [next, st'] at hj; omega)
          have hCb := hC Kb Ka fun j hj => eb j (by omega)
          have hCd := hC Kd Kc fun j hj => ed j (by omega)
          simp only [hCb, hCd]
          have hC0 (F : Kern) (z : Res) (hz : z.2.2 = true) :
              val H J N pk t F last (k (some (shownOf H t mu r (r.found.isSome = true ∨ st.SignedBelow mu ν') z))) (next H t st' mu ν' r (r.found.isSome = true ∨ st.SignedBelow mu ν') z, ks) = 0 :=
            val_stopped H J N pk t F hls _ (by simp [next, hz])
          rw [show st.settled = τ from hτ]
          by_cases hl : (r.found.isSome = true ∨ st.SignedBelow mu ν')
          · have ea : Ka τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = law (idealLate r.X : Gyre.Online.Closed Res) := by
              simp only [Ka]; rw [kern_detach, if_pos hl]
            have ec : Kc τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = law (idealLate r.X : Gyre.Online.Closed Res) := by
              simp only [Kc]; rw [kern_detach, if_pos hl]
            have eb' : Kb τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = law (idealLate r.X : Gyre.Online.Closed Res) := by
              simp only [Kb, detachMid, if_true, kern_test, if_pos hl, PMF.bind_const]
            have ed' : Kd τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = law (idealLate r.X : Gyre.Online.Closed Res) := by
              simp only [Kd, detachMid, if_true, kern_test, if_pos hl, PMF.bind_const]
            rw [ea, ec, eb', ed', add_comm]
          · have hf : r.found = none := by
              rcases e : r.found with _ | f
              · rfl
              · exact absurd (Or.inl (by simp [e])) hl
            have hlast : r.last ≠ some τ := fun e => absurd (hw _ r τ hn e) (by omega)
            have hR := refresh_agree J τ r.X r.last hlast
            have ea : Ka τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = (refreshLaw J τ r.X r.last).bind fun X =>
                law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res) := by
              simp only [Ka]; rw [kern_detach, if_neg hl]
            have ec : Kc τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = (refreshLaw J τ r.X r.last).bind fun X =>
                law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res) := by
              simp only [Kc]; rw [kern_detach, if_neg hl, hR]
            have eb' : Kb τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = ν.bind fun b => (refreshLaw J τ r.X r.last).bind fun X =>
                onK H J a s X P mu b := by
              simp only [Kb, detachMid, if_true, kern_test, if_neg hl, Bool.false_eq_true, if_false]
            have ed' : Kd τ (r.found.isSome = true ∨ st.SignedBelow mu ν') r P msg mu = ν.bind fun b => (refreshLaw J τ r.X r.last).bind fun X =>
                onK H J a s X P mu b := by
              simp only [Kd, detachMid, if_true, kern_test, if_neg hl, hR]
            rw [ea, ec, eb', ed']
            set Ca := fun z => val H J N pk t Ka last (k (some (shownOf H t mu r (r.found.isSome = true ∨ st.SignedBelow mu ν') z))) (next H t st' mu ν' r (r.found.isSome = true ∨ st.SignedBelow mu ν') z, ks)
            set Cc := fun z => val H J N pk t Kc last (k (some (shownOf H t mu r (r.found.isSome = true ∨ st.SignedBelow mu ν') z))) (next H t st' mu ν' r (r.found.isSome = true ∨ st.SignedBelow mu ν') z, ks)
            have split (φ : Res → ℝ≥0∞) (hφ : ∀ z, z.2.2 = true → φ z = 0) :
                mean ((refreshLaw J τ r.X r.last).bind fun X => law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res)) φ =
                  mean (refreshLaw J τ r.X r.last) (fun X => mean (unif AttemptPiece) fun p =>
                    if LowOk H a s mu (settle H a.2 s J X (update P J p) mu).1.1 then
                      φ (X, settle H a.2 s J X (update P J p) mu, false) else 0) +
                  mean (ν.bind fun b => (refreshLaw J τ r.X r.last).bind fun X => onK H J a s X P mu b) φ := by
              rw [mean_bind, mean_bind]
              simp only [true_split H J a s _ P mu φ hφ, mean_bind]
              rw [mean_add]
              congr 1
              exact mean_comm _ _ _
            have hT : (mean (refreshLaw J τ r.X r.last) fun X => mean (unif AttemptPiece) fun p =>
                  if LowOk H a s mu (settle H a.2 s J X (update P J p) mu).1.1 then
                    Ca (X, settle H a.2 s J X (update P J p) mu, false) else 0) =
                mean (refreshLaw J τ r.X r.last) fun X => mean (unif AttemptPiece) fun p =>
                  if LowOk H a s mu (settle H a.2 s J X (update P J p) mu).1.1 then
                    Cc (X, settle H a.2 s J X (update P J p) mu, false) else 0 := by
              refine congrArg _ (funext fun X => congrArg _ (funext fun p => ?_))
              split_ifs with hp
              · exact detach_after H J N a s τ pk t last _ _ (wf_next H hw _ _ _ _ _ _) (by simp [next, st', hτ])
                  (invT_next H a s τ hw hτ _ _ _ r (r.found.isSome = true ∨ st.SignedBelow mu ν') _ hf hp)
              · rfl
            rw [split Ca (hC0 Ka), split Cc (hC0 Kc), hT]
            ring
end Eq

section DetachChain
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)

/-- One hop of the detach phase, under one seed and key. -/
theorem detach_hop (a : Rho × Mat) (s : Pair) (τ : ℕ) :
    chance H J N B (fun a s => detachAns H J a s τ) a s +
        mean maskKey (fun e => chance H J N B (fun a s => detachTestAns H J a s true τ (Common.image a.2 e)) a s) =
      chance H J N B (fun a s => detachAns H J a s (τ + 1)) a s +
        mean maskKey (fun e => chance H J N B (fun a s => detachTestAns H J a s false τ (Common.image a.2 e)) a s) := by
  have em (fresh : Bool) : mean maskKey (fun e => chance H J N B (fun a s => detachTestAns H J a s fresh τ (Common.image a.2 e)) a s) =
      mean (maskKey.map (Common.image a.2)) (fun b => chance H J N B (fun a s => detachTestAns H J a s fresh τ b) a s) := by
    simp only [chance, mean_map]
  rw [em, em]
  simp only [chance]
  rw [detach_mix, detach_mix]
  exact detach_eq H J N a s τ (wins_stopped H _) _ _ wf_empty (Nat.zero_le _)

theorem detachTest_mlwe (fresh : Bool) (τ : ℕ) : (World.plain H expandA).mlwe maskKey (detachTest H expandA J N B fresh τ) =
    (Gyre.Online.overKeys expandA fun a s =>
      mean maskKey fun e => chance H J N B (fun a s => detachTestAns H J a s fresh τ (Common.image a.2 e)) a s).toReal -
    (Gyre.Online.overKeys expandA fun a s =>
      mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => detachTestAns H J a s fresh τ b) a s).toReal :=
  mlwe_sampled H expandA J N B maskKey (fun a s b => detachTestAns H J a s fresh τ b) _
    (fun a b => detachTest_eq H J expandA N B fresh τ a b)

theorem detach_chain (hf : DetachFlat) (n : ℕ) :
    (Gyre.Online.overKeys expandA (chance H J N B fun a s => detachAns H J a s 0)).toReal =
      (Gyre.Online.overKeys expandA (chance H J N B fun a s => detachAns H J a s n)).toReal +
        ∑ τ ∈ range n, ((World.plain H expandA).mlwe maskKey (detachTest H expandA J N B false τ) -
          (World.plain H expandA).mlwe maskKey (detachTest H expandA J N B true τ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hop : Gyre.Online.overKeys expandA (chance H J N B fun a s => detachAns H J a s n) +
        (Gyre.Online.overKeys expandA fun a s =>
          mean maskKey fun e => chance H J N B (fun a s => detachTestAns H J a s true n (Common.image a.2 e)) a s) =
        Gyre.Online.overKeys expandA (chance H J N B fun a s => detachAns H J a s (n + 1)) +
        (Gyre.Online.overKeys expandA fun a s =>
          mean maskKey fun e => chance H J N B (fun a s => detachTestAns H J a s false n (Common.image a.2 e)) a s) := by
      simp only [Gyre.Online.overKeys, ← mean_add]
      exact congrArg _ (funext fun rho => congrArg _ (funext fun s => detach_hop H J N B (rho, expandA rho) s n))
    have flat := hf H expandA J N B n
    dsimp only at flat
    rw [pr_sampled H expandA J N B (fun _ b => b) (fun a s b => detachTestAns H J a s false n b) _
        (fun a b => detachTest_eq H J expandA N B false n a b),
      pr_sampled H expandA J N B (fun _ b => b) (fun a s b => detachTestAns H J a s true n b) _
        (fun a b => detachTest_eq H J expandA N B true n a b)] at flat
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ : ℕ) : Gyre.Online.overKeys expandA (chance H J N B fun a s => detachAns H J a s τ) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => chance_le_one H J N B _ _ _)
    have a2 (fresh : Bool) : (Gyre.Online.overKeys expandA fun a s =>
        mean maskKey fun e => chance H J N B (fun a s => detachTestAns H J a s fresh n (Common.image a.2 e)) a s) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chance_le_one H J N B _ _ _)
    have h := congrArg ENNReal.toReal hop
    rw [ENNReal.toReal_add (a1 _) (a2 true), ENNReal.toReal_add (a1 _) (a2 false)] at h
    rw [sum_range_succ, detachTest_mlwe, detachTest_mlwe, ih]
    linarith
end DetachChain

/-- **The detach phase**, given that the two distinguishers have one law on a uniform sample. -/
theorem detachPhase_of (hf : DetachFlat) : DetachPhase := by
  intro H expandA J N B
  dsimp only
  rw [detachGame, detachGame, pr_gameWith, pr_gameWith, detach_chain H expandA J N B hf N]
end Stateless.Listed
