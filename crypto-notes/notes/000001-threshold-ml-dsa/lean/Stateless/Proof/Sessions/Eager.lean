import Stateless.Proof.Sessions.Fresh
import Stateless.Proof.Sessions.Inv
/-! # The game of listed values with its draws made at the start

The host of the game of listed values draws piece `J` of a nonce when the nonce is made, and of an attempt when it is
settled. Each key, a nonce `ν` of a label or its attempt `a`, is drawn at most once, so the host has the law of one that
reads all of them from a table drawn before the run (`lstep`). The same holds for the simulator's item tags of a label,
drawn when the label's first session for attempts passes step 5. -/
noncomputable section
namespace Stateless
open Classical Function Common
open scoped ENNReal

/-! ## Fresh keys on the states of an invariant -/
section FreshInv
variable {Q α σ K : Type} {R : Q → Type} {V : K → Type}

theorem lawWith_agree_off_inv (Inv : σ → Prop) (used : σ → Set K) (new : (x : Q) → σ → Set K)
    (he : ((k : K) → V k) → (x : Q) → σ → PMF (R x × σ))
    (keep : ∀ x s f, Inv s → ∀ r ∈ (he f x s).support, Inv r.2)
    (disj : ∀ x s, Inv s → Disjoint (new x s) (used s))
    (reads : ∀ x s f f', Inv s → (∀ k ∈ new x s, f k = f' k) → he f x s = he f' x s)
    (grows : ∀ x s f, Inv s → ∀ r ∈ (he f x s).support, used s ∪ new x s ⊆ used r.2)
    (p : Prog Q R α) (s : σ) (hs : Inv s) (f f' : (k : K) → V k) (h : ∀ k ∉ used s, f k = f' k) :
    lawWith (he f) p s = lawWith (he f') p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s hs h)
  | ask x k ih =>
    show (he f x s).bind _ = (he f' x s).bind _
    have e : he f x s = he f' x s := reads x s f f' hs fun k hk => h k (Set.disjoint_left.1 (disj x s hs) hk)
    rw [← e]
    refine bind_congr_support _ fun r hr => ih r.1 r.2 (keep x s f hs r hr) fun k hk => h k fun hu => hk ?_
    exact grows x s f hs r hr (Or.inl hu)

variable [Fintype K] [DecidableEq K] [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]

/-- **Draws at fresh keys**, on the states of an invariant that every step keeps. -/
theorem lawWith_fresh_inv (Inv : σ → Prop) (used : σ → Set K) (new : (x : Q) → σ → Set K)
    (he : ((k : K) → V k) → (x : Q) → σ → PMF (R x × σ)) (hl : (x : Q) → σ → PMF (R x × σ))
    (keep : ∀ x s f, Inv s → ∀ r ∈ (he f x s).support, Inv r.2)
    (disj : ∀ x s, Inv s → Disjoint (new x s) (used s))
    (reads : ∀ x s f f', Inv s → (∀ k ∈ new x s, f k = f' k) → he f x s = he f' x s)
    (grows : ∀ x s f, Inv s → ∀ r ∈ (he f x s).support, used s ∪ new x s ⊆ used r.2)
    (lazy : ∀ x s, Inv s → hl x s = (unif ((k : K) → V k)).bind fun f => he f x s)
    (p : Prog Q R α) (s : σ) (hs : Inv s) :
    (unif ((k : K) → V k)).bind (fun f => lawWith (he f) p s) = lawWith hl p s := by
  induction p generalizing s with
  | ret a => exact PMF.bind_const _ _
  | draw l k ih =>
    show (unif _).bind (fun f => l.bind fun b => lawWith (he f) (k b) s) = l.bind fun b => lawWith hl (k b) s
    rw [PMF.bind_comm]; exact congrArg l.bind (funext fun b => ih b s hs)
  | ask x k ih =>
    show (unif _).bind (fun f => (he f x s).bind fun r => lawWith (he f) (k r.1) r.2) =
      (hl x s).bind fun r => lawWith hl (k r.1) r.2
    let L : ((k : K) → V k) → R x × σ → PMF (α × σ) := fun h r => lawWith (he h) (k r.1) r.2
    have hmix : ∀ f f', ((he f x s).bind fun r => L f r) =
        (he (mixOn (new x s) f f') x s).bind fun r => L (mixOn (new x s) f' f) r := fun f f' => by
      rw [reads x s (mixOn (new x s) f f') f hs fun j hj => by simp [mixOn, hj]]
      refine bind_congr_support _ fun r hr => ?_
      refine lawWith_agree_off_inv Inv used new he keep disj reads grows (k r.1) r.2 (keep x s f hs r hr) f
        (mixOn (new x s) f' f) fun j hj => ?_
      have hn : j ∉ new x s := fun hn => hj (grows x s f hs r hr (Or.inr hn))
      simp [mixOn, hn]
    refine ext_mean fun φ => ?_
    rw [mean_bind, mean_bind]
    calc mean (unif _) (fun f => mean ((he f x s).bind fun r => L f r) φ)
        = mean (unif _) (fun f => mean (unif _) fun f' =>
            mean ((he (mixOn (new x s) f f') x s).bind fun r => L (mixOn (new x s) f' f) r) φ) := by
          refine congrArg _ (funext fun f => ?_)
          rw [← mean_const (unif ((k : K) → V k)) (mean ((he f x s).bind fun r => L f r) φ)]
          exact congrArg _ (funext fun f' => by rw [hmix f f'])
      _ = mean (unif (((k : K) → V k) × ((k : K) → V k))) (fun u =>
            mean ((he (swapOn (new x s) u).1 x s).bind fun r => L (swapOn (new x s) u).2 r) φ) := by
          rw [mean_unif_prod]; simp only [swapOn_apply]
      _ = mean (unif (((k : K) → V k) × ((k : K) → V k))) (fun u =>
            mean ((he u.1 x s).bind fun r => L u.2 r) φ) :=
          mean_unif_equiv (swapOn (new x s)) (fun u => mean ((he u.1 x s).bind fun r => L u.2 r) φ)
      _ = mean (unif _) (fun g => mean (he g x s) fun r => mean (lawWith hl (k r.1) r.2) φ) := by
          rw [mean_unif_prod]
          refine congrArg _ (funext fun g => ?_)
          simp only [mean_bind]
          rw [mean_comm]
          refine mean_congr _ fun r hr => ?_
          rw [← ih r.1 r.2 (keep x s g hs r hr), mean_bind]
      _ = mean (hl x s) (fun r => mean (lawWith hl (k r.1) r.2) φ) := by
          rw [lazy x s hs, mean_bind]

/-- One key of a uniform table is uniform. -/
theorem unif_map_eval (k0 : K) : (unif ((k : K) → V k)).map (fun f => f k0) = unif (V k0) := by
  refine ext_mean fun g => ?_
  rw [mean_map]
  have e := mean_unif_congr (Equiv.piSplitAt k0 V).symm (fun f => g (f k0))
  rw [← e, mean_unif_prod]
  simp only [Equiv.piSplitAt_symm_apply, dite_true]
  refine congrArg _ (funext fun a => ?_)
  exact mean_const _ _
end FreshInv
end Stateless

namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-- The keys of the table: a nonce of a label, or an attempt of it. -/
abbrev Key := (Dig × Index) ⊕ (Dig × Index × Index)
/-- The piece at a key. -/
abbrev KeyVal : Key → Type := Sum.elim (fun _ => NoncePiece) (fun _ => AttemptPiece)
instance instFintypeKeyVal : (k : Key) → Fintype (KeyVal k)
  | .inl _ => inferInstanceAs (Fintype NoncePiece)
  | .inr _ => inferInstanceAs (Fintype AttemptPiece)
instance instNonemptyKeyVal : (k : Key) → Nonempty (KeyVal k)
  | .inl _ => inferInstanceAs (Nonempty NoncePiece)
  | .inr _ => inferInstanceAs (Nonempty AttemptPiece)

/-- The pieces that a table holds, by label and nonce. -/
def ownOf (f : (k : Key) → KeyVal k) : Dig → Index → NoncePiece × (Index → AttemptPiece) :=
  fun l ν => (f (.inl (l, ν)), fun a => f (.inr (l, ν, a)))

/-- The tables and the pieces by label and nonce are one. -/
def ownEquiv : ((k : Key) → KeyVal k) ≃ (Dig → Index → NoncePiece × (Index → AttemptPiece)) where
  toFun := ownOf
  invFun own := fun k => match k with
    | .inl (l, ν) => (own l ν).1
    | .inr (l, ν, a) => (own l ν).2 a
  left_inv f := by funext k; rcases k with ⟨l, ν⟩ | ⟨l, ν, a⟩ <;> rfl
  right_inv own := by funext l ν; rfl

set_option synthInstance.maxSize 2048 in
theorem mean_unif_ownOf (g : (Dig → Index → NoncePiece × (Index → AttemptPiece)) → ℝ≥0∞) :
    mean (unif ((k : Key) → KeyVal k)) (fun f => g (ownOf f)) = mean (unif _) g :=
  mean_unif_congr ownEquiv g

/-- A state of the game of listed values whose nonces stand for nonces of labels of 64 bytes. -/
def ListedOK (L : Listed.State) : Prop :=
  ∀ mu ν r, L.nonces (mu, ν) = some r → mu = List.ofFn (label mu) ∧ ν < 1024 ∧ r.count ≤ 1024

/-- The keys that a state has read: its nonces, and their settled attempts. -/
def usedKeys (L : Listed.State) : Set Key := {k | match k with
  | .inl (l, ν) => (L.nonces (List.ofFn l, (ν : ℕ))).isSome
  | .inr (l, ν, a) => ∃ r ∈ L.nonces (List.ofFn l, (ν : ℕ)), (a : ℕ) < r.count}

section Listed
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- The answer to an attempt of the game of listed values: a true attempt. -/
def trueAns : Listed.Answer Empty (fun _ => Unit) := fun _ _ X _ P _ mu => Listed.trueAttempt H J A s X P mu
/-- The host of the game of listed values as a law of one step, beside the closed world's state. -/
def hostLaw (x : Listed.Ask) (u : Listed.State × Env.closed.σ) : PMF (x.Reply × Listed.State × Env.closed.σ) :=
  (lawWith Env.closed.answer (Listed.host H J N pk t (trueAns H A s J) x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
/-- The host that reads its draws from the table `f`. -/
def hostTab (f : (k : Key) → KeyVal k) (x : Listed.Ask) (u : Listed.State × Env.closed.σ) :
    PMF (x.Reply × Listed.State × Env.closed.σ) :=
  PMF.pure ((lstep H A s J N pk t (ownOf f) x u.1).1, (lstep H A s J N pk t (ownOf f) x u.1).2, u.2)

theorem mean_unif_key (k0 : Key) (g : KeyVal k0 → ℝ≥0∞) :
    mean (unif ((k : Key) → KeyVal k)) (fun f => g (f k0)) = mean (unif (KeyVal k0)) g := by
  rw [← unif_map_eval k0, mean_map]

theorem mean_unif_attempt (x : Dig × Index × Index) (g : AttemptPiece → ℝ≥0∞) :
    mean (unif ((k : Key) → KeyVal k)) (fun f => g (f (.inr x))) = mean (unif AttemptPiece) g :=
  mean_unif_key (.inr x) g

set_option maxRecDepth 20000 in
/-- A step of the host is a step of the host that reads a uniform table. -/
theorem hostLaw_eq (x : Listed.Ask) (u : Listed.State × Env.closed.σ) :
    hostLaw H A s J N pk t x u = (unif ((k : Key) → KeyVal k)).bind fun f => hostTab H A s J N pk t f x u := by
  rcases u with ⟨L, w⟩
  refine ext_mean fun φ => ?_
  rw [mean_bind]
  rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
  · by_cases hc : ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none
    · simp only [hostLaw, hostTab, Listed.host, lstep, hc, and_self, if_true]
      rw [mean_map, lawWith_sample_seq, mean_bind]
      simp only [lawWith_pure, mean_pure]
      exact (mean_unif_key (.inl (label (muOf H pk msg), idx ν)) _).symm
    · simp only [hostLaw, hostTab, Listed.host, lstep, hc, if_false]
      rw [mean_map, lawWith_pure, mean_pure]
      simp only [mean_pure, mean_const]
  · cases hr : L.nonces (muOf H pk msg, ν) with
    | none =>
      simp only [hostLaw, hostTab, Listed.host, lstep, hr]
      rw [mean_map, lawWith_pure, mean_pure]
      simp only [mean_pure, mean_const]
    | some r =>
      by_cases hc : L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν
      · have hc' : L.settled < N ∧ r.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν := hc
        simp only [hostLaw, hostTab, Listed.host, lstep, hr, hc', and_self, if_true]
        rw [mean_map]
        simp only [trueAns, Listed.trueAttempt, lawWith_seq, lawWith_sample, lawWith_pure, mean_bind, mean_pure,
          mean_map]
        rw [← mean_unif_attempt (label (muOf H pk msg), idx ν, idx r.count)]
        rfl
      · have hc' : ¬ (L.settled < N ∧ r.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν) := hc
        simp only [hostLaw, hostTab, Listed.host, lstep, hr, hc', if_false]
        rw [mean_map, lawWith_pure, mean_pure]
        simp only [mean_pure, mean_const]
end Listed

section ListedFresh
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- The keys that a step reads: piece `J` of a new nonce, or of the next attempt of a nonce. -/
def newKeys : Listed.Ask → Listed.State → Set Key
  | .nonce msg ν _, L => if ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none then {.inl (label (muOf H pk msg), idx ν)} else ∅
  | .attempt msg ν _, L => match L.nonces (muOf H pk msg, ν) with
    | some r => if L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν then
        {.inr (label (muOf H pk msg), idx ν, idx r.count)} else ∅
    | none => ∅

/-- How a step changes the nonces: it adds a new one with no attempts, or settles one more attempt of one. -/
theorem lstep_nonces_of (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) (x : Listed.Ask) (L : Listed.State)
    (key : Bytes × ℕ) (r' : Listed.NonceRec) (h : (lstep H A s J N pk t own x L).2.nonces key = some r') :
    L.nonces key = some r' ∨ (L.nonces key = none ∧ key.2 < 1024 ∧ ∃ msg, key.1 = muOf H pk msg ∧ r'.count = 0) ∨
      ∃ r, L.nonces key = some r ∧ r.count < 1024 ∧ r'.count = r.count + 1 ∧ ∃ msg, key.1 = muOf H pk msg := by
  rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
  · by_cases hc : ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none
    · simp only [lstep, hc, and_self, if_true] at h
      by_cases hk : key = (muOf H pk msg, ν)
      · subst hk; rw [update_self] at h; cases h
        exact Or.inr (Or.inl ⟨hc.2, hc.1, msg, rfl, rfl⟩)
      · rw [update_of_ne hk] at h; exact Or.inl h
    · simp only [lstep, hc, if_false] at h; exact Or.inl h
  · cases hr : L.nonces (muOf H pk msg, ν) with
    | none => simp only [lstep, hr] at h; exact Or.inl h
    | some r =>
      by_cases hc : L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν
      · have hc' : L.settled < N ∧ r.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν := hc
        simp only [lstep, hr, hc', and_self, if_true] at h
        by_cases hk : key = (muOf H pk msg, ν)
        · subst hk; rw [update_self] at h; cases h
          exact Or.inr (Or.inr ⟨r, hr, hc.2.1, rfl, msg, rfl⟩)
        · rw [update_of_ne hk] at h; exact Or.inl h
      · have hc' : ¬ (L.settled < N ∧ r.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν) := hc
        simp only [lstep, hr, hc', if_false] at h; exact Or.inl h

/-- A step keeps every nonce, with at least as many settled attempts. -/
theorem lstep_nonces_keep (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) (x : Listed.Ask) (L : Listed.State)
    (key : Bytes × ℕ) (r : Listed.NonceRec) (h : L.nonces key = some r) :
    ∃ r', (lstep H A s J N pk t own x L).2.nonces key = some r' ∧ r.count ≤ r'.count := by
  rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
  · by_cases hc : ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none
    · simp only [lstep, hc, and_self, if_true]
      by_cases hk : key = (muOf H pk msg, ν)
      · subst hk; rw [hc.2] at h; cases h
      · exact ⟨r, by rw [update_of_ne hk]; exact h, le_rfl⟩
    · simp only [lstep, hc, if_false]; exact ⟨r, h, le_rfl⟩
  · cases hr : L.nonces (muOf H pk msg, ν) with
    | none => simp only [lstep, hr]; exact ⟨r, h, le_rfl⟩
    | some r0 =>
      by_cases hc : L.settled < N ∧ r0.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν
      · have hc' : L.settled < N ∧ r0.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν := hc
        simp only [lstep, hr, hc', and_self, if_true]
        by_cases hk : key = (muOf H pk msg, ν)
        · subst hk; rw [hr] at h; cases h
          exact ⟨_, update_self .., Nat.le_succ _⟩
        · exact ⟨r, by rw [update_of_ne hk]; exact h, le_rfl⟩
      · have hc' : ¬ (L.settled < N ∧ r0.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν) := hc
        simp only [lstep, hr, hc', if_false]; exact ⟨r, h, le_rfl⟩

theorem listedOK_lstep (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) (x : Listed.Ask) (L : Listed.State)
    (hL : ListedOK L) : ListedOK (lstep H A s J N pk t own x L).2 := by
  intro mu ν r' h
  rcases lstep_nonces_of H A s J N pk t own x L (mu, ν) r' h with e | ⟨-, hν, msg, hm, hc⟩ | ⟨r, e, hlt, hc, msg, hm⟩
  · exact hL mu ν r' e
  · simp only at hm hν; subst hm; exact ⟨(ofFn_label_muOf H pk msg).symm, hν, by omega⟩
  · obtain ⟨a, b, -⟩ := hL mu ν r e; exact ⟨a, b, by omega⟩

theorem disj_newKeys (x : Listed.Ask) (L : Listed.State) (hL : ListedOK L) :
    Disjoint (newKeys H N pk x L) (usedKeys L) := by
  rw [Set.disjoint_left]
  rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
  · intro k hk hu
    simp only [newKeys] at hk
    split_ifs at hk with hc
    · rw [Set.mem_singleton_iff] at hk; subst hk
      simp only [usedKeys, Set.mem_ofPred_eq, ofFn_label_muOf, idx_of_lt hc.1, hc.2, Option.isSome_none] at hu
      exact Bool.false_ne_true hu
    · exact hk
  · intro k hk hu
    simp only [newKeys] at hk
    cases hr : L.nonces (muOf H pk msg, ν) with
    | none => simp only [hr] at hk; exact hk
    | some r =>
      simp only [hr] at hk
      split_ifs at hk with hc
      · rw [Set.mem_singleton_iff] at hk; subst hk
        obtain ⟨-, hν, -⟩ := hL _ _ r hr
        simp only [usedKeys, Set.mem_ofPred_eq, ofFn_label_muOf, idx_of_lt hν, hr, Option.mem_def, Option.some.injEq,
          exists_eq_left', idx_of_lt hc.2.1] at hu
        exact lt_irrefl _ hu
      · exact hk
end ListedFresh

section ListedRun
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

set_option maxRecDepth 20000 in
theorem reads_newKeys (x : Listed.Ask) (u : Listed.State × Env.closed.σ) (f f' : (k : Key) → KeyVal k)
    (hf : ∀ k ∈ newKeys H N pk x u.1, f k = f' k) : hostTab H A s J N pk t f x u = hostTab H A s J N pk t f' x u := by
  rcases u with ⟨L, w⟩
  rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
  · by_cases hc : ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none
    · have e : f (.inl (label (muOf H pk msg), idx ν)) = f' (.inl (label (muOf H pk msg), idx ν)) :=
        hf _ (by simp only [newKeys, hc, and_self, if_true, Set.mem_singleton_iff])
      simp only [hostTab, lstep, hc, and_self, if_true, ownOf]
      rw [e]
    · simp only [hostTab, lstep, hc, if_false]
  · cases hr : L.nonces (muOf H pk msg, ν) with
    | none => simp only [hostTab, lstep, hr]
    | some r =>
      by_cases hc : L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν
      · have hc' : L.settled < N ∧ r.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν := hc
        have e : f (.inr (label (muOf H pk msg), idx ν, idx r.count)) =
            f' (.inr (label (muOf H pk msg), idx ν, idx r.count)) :=
          hf _ (by simp only [newKeys, hr, hc, and_self, if_true, Set.mem_singleton_iff])
        have e' : (ownOf f (label (muOf H pk msg)) (idx ν)).2 (idx r.count) =
            (ownOf f' (label (muOf H pk msg)) (idx ν)).2 (idx r.count) := e
        simp only [hostTab, lstep, hr, hc', and_self, if_true, e']
      · have hc' : ¬ (L.settled < N ∧ r.count < 1024 ∧
            ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν) := hc
        simp only [hostTab, lstep, hr, hc', if_false]

set_option maxRecDepth 20000 in
theorem grows_newKeys (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) (x : Listed.Ask) (L : Listed.State)
    (hL : ListedOK L) : usedKeys L ∪ newKeys H N pk x L ⊆ usedKeys (lstep H A s J N pk t own x L).2 := by
  intro k hk
  rcases hk with hk | hk
  · rcases k with ⟨l, ν⟩ | ⟨l, ν, a⟩
    · simp only [usedKeys, Set.mem_ofPred_eq, Option.isSome_iff_exists] at hk ⊢
      obtain ⟨r, hr⟩ := hk
      obtain ⟨r', h', -⟩ := lstep_nonces_keep H A s J N pk t own x L _ r hr
      exact ⟨r', h'⟩
    · simp only [usedKeys, Set.mem_ofPred_eq] at hk ⊢
      obtain ⟨r, hr, ha⟩ := hk
      obtain ⟨r', h', hle⟩ := lstep_nonces_keep H A s J N pk t own x L _ r hr
      exact ⟨r', h', lt_of_lt_of_le ha hle⟩
  · rcases x with ⟨msg, ν, X⟩ | ⟨msg, ν, P⟩
    · by_cases hc : ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none
      · simp only [newKeys, hc, and_self, if_true, Set.mem_singleton_iff] at hk
        subst hk
        simp only [usedKeys, Set.mem_ofPred_eq, ofFn_label_muOf, idx_of_lt hc.1, lstep, hc, and_self, if_true,
          update_self, Option.isSome_some]
      · simp only [newKeys, hc, if_false, Set.mem_empty_iff_false] at hk
    · cases hr : L.nonces (muOf H pk msg, ν) with
      | none => simp only [newKeys, hr, Set.mem_empty_iff_false] at hk
      | some r =>
        by_cases hc : L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν
        · have hc' : L.settled < N ∧ r.count < 1024 ∧
              ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν := hc
          simp only [newKeys, hr, hc, and_self, if_true, Set.mem_singleton_iff] at hk
          subst hk
          obtain ⟨-, hν, -⟩ := hL _ _ r hr
          simp only [usedKeys, Set.mem_ofPred_eq, ofFn_label_muOf, idx_of_lt hν, lstep, hr, hc', and_self, if_true,
            update_self, Option.mem_def, Option.some.injEq, exists_eq_left', idx_of_lt hc.2.1]
          omega
        · simp only [newKeys, hr, hc, if_false, Set.mem_empty_iff_false] at hk

/-- **The game of listed values with its draws made at the start.** A run of any program against the host of the game of
listed values has the law of a run against the host that reads its draws from one uniform table. -/
theorem listed_eager {α : Type} (p : Prog Listed.Ask Listed.Ask.Reply α) (L : Listed.State) (hL : ListedOK L)
    (w : Env.closed.σ) :
    (unif ((k : Key) → KeyVal k)).bind (fun f => lawWith (hostTab H A s J N pk t f) p (L, w)) =
      lawWith (hostLaw H A s J N pk t) p (L, w) :=
  lawWith_fresh_inv (fun u => ListedOK u.1) (fun u => usedKeys u.1) (fun x u => newKeys H N pk x u.1)
    (hostTab H A s J N pk t) (hostLaw H A s J N pk t)
    (fun x u f hu r hr => by
      rw [hostTab, PMF.mem_support_pure_iff] at hr; subst hr; exact listedOK_lstep H A s J N pk t _ x u.1 hu)
    (fun x u hu => disj_newKeys H N pk x u.1 hu)
    (fun x u f f' _ hf => reads_newKeys H A s J N pk t x u f f' hf)
    (fun x u f hu r hr => by
      rw [hostTab, PMF.mem_support_pure_iff] at hr; subst hr; exact grows_newKeys H A s J N pk t _ x u.1 hu)
    (fun x u _ => hostLaw_eq H A s J N pk t x u) p (L, w) hL
end ListedRun

end Stateless.Sessions
