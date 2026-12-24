import Nunatak.Proof.Mask.Hybrid
import Gyre.Online.Proof.Inside
import Common.Tools.Prog
import Common.Tools.Given
/-! # With every attempt simulated, the run is the reduction's run inside the stock game

Under the bound on attempts, every attempt of the last hybrid is simulated. The simulation reads a nonce's pieces only
through the two known pieces and the rounding, so the hidden piece that the hybrid draws at each attempt, and the pieces
that an attempt keeps, change nothing that follows. The run is then the reduction's run with the stock signer's law in
place of the signing oracle. Inside the stock game the oracle is asked only for the message of an attempt, so a message
that no attempt took was never signed. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Runs under hosts -/

/-- Two hosts that agree while a budget of marked calls lasts give one run. -/
theorem lawWith_congr_budget {h h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Inv : ℕ → σ → Prop}
    (e : ∀ x s n, (o x).toNat ≤ n → Inv n s → h x s = h' x s)
    (hi : ∀ x s n, (o x).toNat ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - (o x).toNat) r.2)
    {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) {s : σ} (hs : Inv n s) : lawWith h p s = lawWith h' p s := by
  induction p generalizing n s with
  | ret a => rfl
  | draw q k ih =>
    show q.bind (fun b => lawWith h (k b) s) = q.bind fun b => lawWith h' (k b) s
    exact congrArg q.bind (funext fun b => ih b (hp b) hs)
  | ask x k ih =>
    show (h x s).bind (fun r => lawWith h (k r.1) r.2) = (h' x s).bind fun r => lawWith h' (k r.1) r.2
    rw [← e x s n hp.1 hs]
    exact bind_congr_support _ fun r hr => ih r.1 (hp.2 r.1) (hi x s n hp.1 hs r hr)

/-- A run served by a host that makes no calls is a run under the host's laws. -/
theorem serve_mean_closed (k : (x : Q) → σ → Closed (R x × σ)) (p : Prog Q R α) (u : σ) (φ : α × σ → ℝ≥0∞) :
    mean (law (p.serve k u)) φ = mean (lawWith (fun x u => law (k x u)) p u) φ := by
  induction p generalizing u with
  | ret a =>
    show mean (law (Prog.ret (a, u) : Closed _)) φ = mean (PMF.pure (a, u)) φ
    rw [Gyre.Online.law_ret]
  | draw q k' ih =>
    show mean (law (Prog.draw q fun b => (k' b).serve k u)) φ = mean (q.bind fun b => lawWith _ (k' b) u) φ
    rw [Gyre.Online.law_draw, mean_bind, mean_bind]
    exact congrArg _ (funext fun b => ih b u)
  | ask x k' ih =>
    show mean (law ((k x u).bind fun r => (k' r.1).serve k r.2)) φ =
      mean ((law (k x u)).bind fun r => lawWith _ (k' r.1) r.2) φ
    rw [Gyre.Online.law_bind', mean_bind, mean_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- A host whose answers do not read its state, which only records them, runs as the same calls with no state. -/
theorem serve_records {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q) → Prog Q'' R'' (R x)) (f : (x : Q) → R x → σ → σ)
    {h : (x : Q) → σ → Prog Q'' R'' (R x × σ)} (hh : ∀ x s, h x s = (fun r => (r, f x r s)) <$> g x) (p : Prog Q R α)
    (s : σ) : Prod.fst <$> p.serve h s = p.via g := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih =>
    show Prod.fst <$> Prog.draw q (fun b => (k b).serve h s) = Prog.draw q fun b => (k b).via g
    exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show Prod.fst <$> (h x s).bind (fun r => (k r.1).serve h r.2) = (g x).bind fun r => (k r).via g
    rw [hh, ← bind_eq, ← bind_eq, map_eq_bind_pure_comp, bind_assoc, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    rw [← ih r (f x r s), map_eq_bind_pure_comp]

/-! ## The simulation commutes with a change of host -/
section Natural
variable (hash : Bytes → Prog Q R Out) (g : (x : Q) → Prog Q' R' (R x))
theorem via_failingG (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    (failing hash t mu n).via g = failing (fun x => (hash x).via g) t mu n := by
  simp only [failing, via_map, via_firstSome, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_fitG (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (gg : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (sg : Sig) :
    (fit hash A t J X gg P sg).via g = fit (fun x => (hash x).via g) A t J X gg P sg := by
  simp only [fit, via_bind, via_sample, via_pure]
/-- The simulation as a chain of binds. -/
theorem simulated_eqG (L : ℕ) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (signer : Prog Q R (Option Sig)) (mu : Bytes) :
    simulated hash L A t J X P signer mu = Gyre.Online.asks hash L t mu >>= fun a =>
      (if a then signer else pure none) >>= fun sg => (sg.elim (pure none) (fit hash A t J X (gOf X) P) >>= fun sh =>
        sh.elim ((·, none) <$> failing hash t mu 128) pure >>= fun v => pure (v, sg)) := by
  unfold simulated
  refine congrArg _ (funext fun a => ?_)
  split_ifs <;> rfl
theorem via_simulatedG (L : ℕ) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (signer : Prog Q R (Option Sig)) (mu : Bytes) :
    (simulated hash L A t J X P signer mu).via g = simulated (fun x => (hash x).via g) L A t J X P (signer.via g) mu := by
  rw [simulated_eqG, simulated_eqG, via_bind, Gyre.Online.via_asks]
  refine congrArg _ (funext fun b => ?_)
  rw [via_bind, via_ite, via_pure]
  refine congrArg _ (funext fun o => ?_)
  rw [via_bind]
  congr 1
  · cases o with
    | none => rfl
    | some sg => exact via_fitG hash g A t J X (gOf X) P sg
  · funext sh
    rw [via_bind]
    congr 1
    · cases sh with
      | none => simp only [Option.elim_none, via_map, via_failingG]
      | some x => rfl
end Natural

/-! ## A canonical hidden piece -/

theorem canon_ne {J K : Piece} (X : Piece → NoncePiece) (h : K ≠ J) : canon J X K = X K := update_of_ne h _ _

/-- A fresh hidden piece keeps the rounding. -/
theorem redrawn_gOf {J : Piece} {X : Piece → NoncePiece} {x : NoncePiece} (hx : x ∈ (redrawn J X).support) :
    gOf (update X J x) = gOf X := by
  have h : (unif NoncePiece).toOuterMeasure {x | gOf (update X J x) = gOf X} ≠ 0 := by
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨X J, by simp [PMF.support_uniformOfFintype], by simp⟩
  unfold redrawn at hx
  exact given_passes h hx
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## The simulation reads the known pieces and the rounding alone -/
section Congr
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
theorem fit_congrG (A : Mat) (t : Vec 6 Fq) (J : Piece) {X X' : Piece → NoncePiece} (h : ∀ K, K ≠ J → X K = X' K) :
    fit hash A t J X = fit hash A t J X' := by
  have e (u : Vec 5 (ZMod 8)) : update (fun K => dither (X K)) J u = update (fun K => dither (X' K)) J u := by
    funext K
    by_cases hK : K = J
    · subst hK; simp
    · simp [update_of_ne hK, h K hK]
  funext gg P sg
  simp only [fit, e]
theorem simulated_congrG (L : ℕ) (A : Mat) (t : Vec 6 Fq) (J : Piece) {X X' : Piece → NoncePiece}
    (h : ∀ K, K ≠ J → X K = X' K) (hg : gOf X = gOf X') (P : Piece → AttemptPiece) (signer : Prog Q R (Option Sig))
    (mu : Bytes) : simulated hash L A t J X P signer mu = simulated hash L A t J X' P signer mu := by
  unfold simulated
  rw [hg, fit_congrG hash A t J h]
end Congr

/-! ## Forgetting the hidden pieces -/

/-- A nonce with its canonical hidden piece. -/
def absRec (r : NonceRec) : NonceRec := { r with X := canon r.J r.X }
/-- An attempt without the pieces that it used. -/
def absAtt (t : AttemptRec) : AttemptRec := { t with X := fun _ => 0 }
/-- A state with every nonce's hidden piece canonical and no attempt's pieces. -/
def absSt (st : State) : State := { st with nonces := st.nonces.map absRec, attempts := st.attempts.map absAtt }

theorem absRec_absRec : absRec ∘ absRec = absRec := by
  funext r; simp only [comp_apply, absRec, canon_canon]
theorem absAtt_absAtt : absAtt ∘ absAtt = absAtt := rfl
theorem absSt_absSt (st : State) : absSt (absSt st) = absSt st := by
  simp only [absSt, List.map_map, absRec_absRec, absAtt_absAtt]

/-- The attempt step of the parties, for a nonce that is not spent. -/
theorem parties_attempt {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
    (hash : Bytes → Prog Q R Out) (pk : PK) (answer : Answer Q R) (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes)
    (st : State) (r : NonceRec) (hr : st.nonces[n]? = some r) (hs : r.spent = false) :
    parties up hash pk answer (.inr (.attempt n P msg)) st = digest hash pk msg >>= fun mu =>
      answer st.attempts.length r.J r.X r.last P msg mu >>= fun res =>
      pure (some (res.2.2.1.1.1.1, res.2.2.1.1.1.2.1), { st with
        nonces := st.nonces.set n { r with X := res.1, last := some st.attempts.length },
        attempts := st.attempts ++ [⟨n, msg, res.1, res.2.1, res.2.2.1.1.1, res.2.2.1.1.2, res.2.2.1.2, res.2.2.2⟩],
        log := (msg, none) :: st.log }) := by
  simp only [parties, hr, hs, Bool.false_eq_true, if_false]
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section AbsSteps
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (hash : Bytes → Prog Q R Out) (pk : PK)

theorem absRec_idem (r : NonceRec) : absRec (absRec r) = absRec r := congrFun absRec_absRec r
theorem absRec_spent (r : NonceRec) (b : Bool) : absRec { absRec r with spent := b } = absRec { r with spent := b } := by
  simp only [absRec, canon_canon]
theorem absRec_X (r : NonceRec) (X : Piece → NoncePiece) (l : Option ℕ) :
    absRec { absRec r with X := X, last := l } = absRec { r with X := X, last := l } := rfl

/-- Forgetting the hidden pieces commutes with a new nonce, whatever the answers. -/
theorem parties_abs_nonce (ans ans' : Answer Q R) (J : Piece) (X : Piece → NoncePiece) (st : State) :
    (fun r => (r.1, absSt r.2)) <$> parties up hash pk ans (.inr (.nonce J X)) st =
      (fun r => (r.1, absSt r.2)) <$> parties up hash pk ans' (.inr (.nonce J X)) (absSt st) := by
  simp only [parties, map_bind, map_pure]
  refine congrArg _ (funext fun x => ?_)
  simp only [absSt, List.map_append, List.map_map, absRec_absRec, absAtt_absAtt, List.map_cons, List.map_nil]

/-- The same for an opening. -/
theorem parties_abs_reveal (ans ans' : Answer Q R) (a : ℕ) (st : State) :
    (fun r => (r.1, absSt r.2)) <$> parties up hash pk ans (.inr (.reveal a)) st =
      (fun r => (r.1, absSt r.2)) <$> parties up hash pk ans' (.inr (.reveal a)) (absSt st) := by
  have ha : (absSt st).attempts[a]? = st.attempts[a]?.map absAtt := List.getElem?_map ..
  cases ht : st.attempts[a]? with
  | none => simp only [parties, ha, ht, Option.map_none, map_pure, absSt_absSt]
  | some t =>
    have hn : (absSt st).nonces[t.nonce]? = st.nonces[t.nonce]?.map absRec := List.getElem?_map ..
    have e1 : (absSt st).attempts[a]? = some (absAtt t) := by rw [ha, ht]; rfl
    cases hr : st.nonces[t.nonce]? with
    | none =>
      have e2 : (absSt st).nonces[t.nonce]? = none := by rw [hn, hr]; rfl
      simp only [parties, ht, hr, e1, absAtt, e2, map_pure, absSt_absSt]
    | some r =>
      have e2 : (absSt st).nonces[t.nonce]? = some (absRec r) := by rw [hn, hr]; rfl
      simp only [parties, ht, hr, e1, absAtt, e2, absRec]
      by_cases h : r.spent = false ∧ r.last = some a
      · simp only [h, and_self, if_true, map_pure]
        simp [absSt, absRec, List.map_set, canon_canon, absRec_absRec, absAtt_absAtt]
      · simp only [h, if_false, map_pure, absSt_absSt]
end AbsSteps
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Hosts
variable (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair)
/-- The reduction's answer with the stock signer's law in place of the signing oracle. -/
def stockAns : Ans := fun _ J X _ P msg mu => do
  pure (X, P, ← simulated (fixedHash H) L a.2 (image a.2 s) J X P (Stock.sign (fixedHash H) 55 L a s msg) mu, false)
end Hosts

/-- The state after an attempt on nonce `n`, whose record is `r`, that used the pieces `X` and `P`. -/
def newSt (st : State) (n : ℕ) (r : NonceRec) (X : Piece → NoncePiece) (msg : Bytes) (P : Piece → AttemptPiece)
    (v : View) (rel : Option Rel) (sg : Option Sig) (stops : Bool) : State :=
  { st with
    nonces := st.nonces.set n { r with X := X, last := some st.attempts.length },
    attempts := st.attempts ++ [⟨n, msg, X, P, v, rel, sg, stops⟩],
    log := (msg, none) :: st.log }

/-- The state after an attempt, once the hidden pieces are forgotten, reads the nonce's pieces only through their
canonical form. -/
theorem absSt_new (st : State) (n : ℕ) (r : NonceRec) {X X' : Piece → NoncePiece} (hX : canon r.J X = canon r.J X')
    (msg : Bytes) (P : Piece → AttemptPiece) (v : View) (rel : Option Rel) (sg : Option Sig) (stops : Bool) :
    absSt (newSt st n r X msg P v rel sg stops) = absSt (newSt (absSt st) n (absRec r) X' msg P v rel sg stops) := by
  simp [newSt, absSt, absRec, absAtt, List.map_set, hX, absRec_absRec, absAtt_absAtt]

section AttemptStep
variable (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (pk : PK)

/-- The reply and state of an attempt, mapped to the forgetting state. -/
abbrev fOut (r : Option (Vec 6 (ZMod 16) × Vec 6 Fq) × State) : Option (Vec 6 (ZMod 16) × Vec 6 Fq) × State :=
  (r.1, absSt r.2)

theorem digest_fixed (msg : Bytes) : digest (fixedHash H) pk msg = pure (Gyre.Online.muOf H pk msg) := rfl

theorem law_map_bind {γ δ ε : Type} (p : Closed γ) (k : γ → Closed δ) (f : δ → ε) :
    law (f <$> (p >>= k)) = (law p).bind fun c => law (f <$> k c) := by
  rw [map_bind, Gyre.Online.law_bind]

/-- The simulated attempt with a fresh hidden piece, against the reduction's answer on the canonical pieces. -/
theorem attempt_abs_lazy (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (st : State) (r : NonceRec)
    (hr : st.nonces[n]? = some r) (hs : r.spent = false) :
    law ((fun r => (r.1, absSt r.2)) <$> parties (fun y => call y) (fixedHash H) pk (lazy (simBody H L a s))
      (.inr (.attempt n P msg)) st) =
    law ((fun r => (r.1, absSt r.2)) <$> parties (fun y => call y) (fixedHash H) pk (stockAns H L a s)
      (.inr (.attempt n P msg)) (absSt st)) := by
  have hr' : (absSt st).nonces[n]? = some (absRec r) := by
    rw [show (absSt st).nonces = st.nonces.map absRec from rfl, List.getElem?_map, hr]; rfl
  rw [parties_attempt _ _ _ _ n P msg st r hr hs, parties_attempt _ _ _ _ n P msg (absSt st) (absRec r) hr' hs,
    digest_fixed, pure_bind, pure_bind]
  simp only [lazy, simBody, stockAns, bind_assoc, pure_bind]
  rw [law_map_bind, Gyre.Online.law_sample]
  conv_rhs => rw [← PMF.bind_const (redrawn r.J r.X) (law _)]
  refine bind_congr_support _ fun x hx => ?_
  have hg : gOf (update r.X r.J x) = gOf (canon r.J r.X) := (redrawn_gOf hx).trans (gOf_canon _ _).symm
  have hoff : ∀ K, K ≠ r.J → update r.X r.J x K = canon r.J r.X K := fun K hK => by
    rw [update_of_ne hK, canon_ne _ hK]
  rw [simulated_congrG _ L a.2 (image a.2 s) r.J hoff hg]
  simp only [absRec, map_bind, map_pure]
  congr 1
  refine congrArg (fun k => _ >>= k) (funext fun z => ?_)
  obtain ⟨⟨v, rel⟩, sg⟩ := z
  exact congrArg (fun st' => pure (_, st')) (absSt_new st n r (canon_update (redrawn_gOf hx) |>.trans (canon_canon _ _).symm)
    msg P v rel sg false)
end AttemptStep
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section HostSteps
variable (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (pk : PK)

/-- The reduction's answer on a nonce's pieces against the same on the canonical pieces. -/
theorem attempt_abs_stock (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (st : State) (r : NonceRec)
    (hr : st.nonces[n]? = some r) (hs : r.spent = false) :
    law ((fun r => (r.1, absSt r.2)) <$> parties (fun y => call y) (fixedHash H) pk (stockAns H L a s)
      (.inr (.attempt n P msg)) st) =
    law ((fun r => (r.1, absSt r.2)) <$> parties (fun y => call y) (fixedHash H) pk (stockAns H L a s)
      (.inr (.attempt n P msg)) (absSt st)) := by
  have hr' : (absSt st).nonces[n]? = some (absRec r) := by
    rw [show (absSt st).nonces = st.nonces.map absRec from rfl, List.getElem?_map, hr]; rfl
  rw [parties_attempt _ _ _ _ n P msg st r hr hs, parties_attempt _ _ _ _ n P msg (absSt st) (absRec r) hr' hs,
    digest_fixed, pure_bind, pure_bind]
  simp only [stockAns, bind_assoc, pure_bind]
  have hg : gOf r.X = gOf (canon r.J r.X) := (gOf_canon _ _).symm
  have hoff : ∀ K, K ≠ r.J → r.X K = canon r.J r.X K := fun K hK => (canon_ne _ hK).symm
  rw [simulated_congrG _ L a.2 (image a.2 s) r.J hoff hg]
  simp only [absRec, map_bind, map_pure]
  congr 1
  refine congrArg (fun k => _ >>= k) (funext fun z => ?_)
  obtain ⟨⟨v, rel⟩, sg⟩ := z
  exact congrArg (fun st' => pure (_, st')) (absSt_new st n r (canon_canon _ _).symm msg P v rel sg false)

/-- A step of the parties on an attempt whose nonce is missing or spent changes nothing. -/
theorem attempt_abs_idle {Q : Type} {R : Q → Type} (up : (y : Empty) → Prog Q R Unit) (hash : Bytes → Prog Q R Out)
    (ans ans' : Answer Q R) (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (st : State)
    (h : ∀ r, st.nonces[n]? = some r → r.spent = true) :
    (fun r => (r.1, absSt r.2)) <$> parties up hash pk ans (.inr (.attempt n P msg)) st =
      (fun r => (r.1, absSt r.2)) <$> parties up hash pk ans' (.inr (.attempt n P msg)) (absSt st) := by
  have e : (absSt st).nonces[n]? = st.nonces[n]?.map absRec := List.getElem?_map ..
  cases hr : st.nonces[n]? with
  | none => simp only [parties, e, hr, Option.map_none, map_pure, absSt_absSt]
  | some r =>
    have hs := h r hr
    have e' : (absSt st).nonces[n]? = some (absRec r) := by rw [e, hr]; rfl
    simp only [parties, hr, e', absRec, hs, if_true, map_pure, absSt_absSt]

/-- The hybrid's host and the reduction's host agree once the hidden pieces are forgotten. -/
theorem host_abs (ans : Ans) (hans : ans = lazy (simBody H L a s) ∨ ans = stockAns H L a s) (x : Empty ⊕ Ask)
    (st : State) : (host H pk ans x st).map (fun r => (r.1, absSt r.2)) =
      (host H pk (stockAns H L a s) x (absSt st)).map (fun r => (r.1, absSt r.2)) := by
  unfold host
  rw [← Gyre.Online.law_map, ← Gyre.Online.law_map]
  rcases x with y | ⟨J, X⟩ | ⟨n, P, msg⟩ | b
  · exact y.elim
  · rw [parties_abs_nonce]
  · by_cases h : ∀ r, st.nonces[n]? = some r → r.spent = true
    · rw [attempt_abs_idle pk _ _ ans _ n P msg st h]
    · push Not at h
      obtain ⟨r, hr, hs⟩ := h
      have hs' : r.spent = false := by simpa using hs
      rcases hans with rfl | rfl
      · exact attempt_abs_lazy H L a s pk n P msg st r hr hs'
      · exact attempt_abs_stock H L a s pk n P msg st r hr hs'
  · rw [parties_abs_reveal]

/-- The hybrid with every attempt simulated is the run of the reduction's answers. -/
theorem val_lazy_sim (last : Bytes × Sig → State → ℝ≥0∞) (hl : ∀ o st, last o (absSt st) = last o st) (p : Run)
    (st : State) : val H pk (lazy (simBody H L a s)) last p st = val H pk (stockAns H L a s) last p st := by
  unfold val
  have e (ans : Ans) (hans : ans = lazy (simBody H L a s) ∨ ans = stockAns H L a s) :
      mean (lawWith (host H pk ans) p st) (fun r => last r.1 r.2) =
        mean (lawWith (fun x u => (host H pk (stockAns H L a s) x u).map fun r => (r.1, absSt r.2)) p (absSt st))
          (fun r => last r.1 r.2) := by
    rw [← lawWith_abs absSt (fun x u => host_abs H L a s pk ans hans x u) p st, mean_map]
    exact congrArg _ (funext fun r => (hl r.1 r.2).symm)
  rw [e _ (Or.inl rfl), e _ (Or.inr rfl)]
end HostSteps
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Results of programs -/
section Leaves
variable {Q : Type} {R : Q → Type} {α β : Type}
theorem leaves_bind {P : β → Prop} {P' : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P' p)
    (hf : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
/-- Each result that a program without calls can give meets what all its results meet. -/
theorem mem_law_leaves {P : α → Prop} {p : Closed α} (hp : Leaves P p) {a : α} (ha : a ∈ (law p).support) : P a := by
  unfold LowerBounds.Exact.law Env.law at ha
  simp only [Env.closed, Env.fixed, PMF.pure_bind, PMF.support_map, Set.mem_image] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hp () r hr
end Leaves

/-! ## The signer is asked only for an attempt's own message -/

/-- A program that asks the signer and nothing else. -/
abbrev Asker := Prog (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Sig)
/-- Every call of the program asks the signer for a message of `S`. -/
def CallsIn (S : Set Bytes) {α : Type} : Asker α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, CallsIn S (k b)
  | .ask x k => (∃ m ∈ S, x = Sum.inr m) ∧ ∀ r, CallsIn S (k r)

section CallsIn
variable (S : Set Bytes) {α β : Type}
theorem callsIn_bind {p : Asker α} {f : α → Asker β} (hp : CallsIn S p) (hf : ∀ a, CallsIn S (f a)) :
    CallsIn S (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem callsIn_pure (a : α) : CallsIn S (pure a : Asker α) := trivial
theorem callsIn_sample (q : PMF α) : CallsIn S (sample q : Asker α) := fun _ => trivial
theorem callsIn_map {p : Asker α} (f : α → β) (hp : CallsIn S p) : CallsIn S (f <$> p) :=
  callsIn_bind S hp fun _ => trivial
theorem callsIn_call {m : Bytes} (hm : m ∈ S) : CallsIn S (call (Sum.inr m) : Asker (Option Sig)) :=
  ⟨⟨m, hm, rfl⟩, fun _ => trivial⟩
theorem callsIn_via (p : Closed α) (g : (x : Empty) → Asker Unit) : CallsIn S (p.via g) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact x.elim
end CallsIn
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Parties
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (hash : Bytes → Prog Q R Out) (pk : PK)

/-- The parties read the answer only at the index of a new attempt. -/
theorem parties_congr_at {ans ans' : Answer Q R} (x : Q₀ ⊕ Ask) (st : State)
    (h : ans st.attempts.length = ans' st.attempts.length) : parties up hash pk ans x st = parties up hash pk ans' x st := by
  rcases x with y | ⟨J, X⟩ | ⟨n, P, msg⟩ | b
  · rfl
  · rfl
  · simp only [parties, h]
  · rfl

/-- A step adds at most one attempt, and only on an attempt's ask. -/
theorem parties_grows (ans : Answer Q R) (x : Q₀ ⊕ Ask) (st : State) :
    Leaves (fun r => r.2.attempts.length ≤ st.attempts.length + (Sum.elim (fun _ => false) Ask.isAttempt x).toNat)
      (parties up hash pk ans x st) := by
  rcases x with y | ⟨J, X⟩ | ⟨n, P, msg⟩ | b
  · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_pure (by simp)
  · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_pure (by simp)
  · cases hr : st.nonces[n]? with
    | none => simp only [parties, hr]; exact leaves_pure (by simp)
    | some r =>
      cases hs : r.spent with
      | true => simp only [parties, hr, hs, if_true]; exact leaves_pure (by simp)
      | false =>
        rw [parties_attempt up hash pk ans n P msg st r hr hs]
        exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ =>
          leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_pure (by simp [Ask.isAttempt])
  · simp only [parties]
    split <;> (try split) <;> (try split_ifs) <;> exact leaves_pure (Nat.le_add_right _ _)
end Parties

section Cap
variable (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (pk : PK)
/-- Under the bound on attempts, the last hybrid simulates every attempt. -/
theorem val_hyb_cap (N : ℕ) (last : Bytes × Sig → State → ℝ≥0∞) (p : Run)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) :
    val H pk (lazy (hybBody H L N a s)) last p State.empty = val H pk (lazy (simBody H L a s)) last p State.empty := by
  unfold val
  congr 1
  refine lawWith_congr_budget (Inv := fun n st => st.attempts.length + n ≤ N) (fun x st n hn hi => ?_)
    (fun x st n hn hi r hr => ?_) hp (by simp [State.empty])
  · unfold host
    congr 1
    rcases x with y | ⟨J, X⟩ | ⟨m, P, msg⟩ | b
    · exact y.elim
    · rfl
    · refine parties_congr_at _ _ _ _ st ?_
      have hlt : st.attempts.length < N := by simp [Ask.isAttempt] at hn; omega
      funext J X prev P msg mu
      simp only [lazy, hybBody, if_pos hlt]
    · rfl
  · have := mem_law_leaves (parties_grows (fun y => call y) (fixedHash H) pk _ x st) hr
    omega
end Cap
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section MoreLeaves
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type}
theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem leaves_serve_fst {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (leaves_all _ fun _ => trivial) fun r _ => ih r.1 (hp r.1) r.2
end MoreLeaves

/-- The parties commute with a change of host. -/
theorem via_parties {Q₀ Q Q' : Type} {R₀ : Q₀ → Type} {R : Q → Type} {R' : Q' → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
    (hash : Bytes → Prog Q R Out) (pk : PK) (answer : Answer Q R) (g : (x : Q) → Prog Q' R' (R x)) (x : Q₀ ⊕ Ask)
    (st : State) : (parties up hash pk answer x st).via g = parties (fun y => (up y).via g) (fun m => (hash m).via g) pk
      (fun j J X prev P msg mu => (answer j J X prev P msg mu).via g) x st := by
  rcases x with y | ⟨J, X⟩ | ⟨n, P, msg⟩ | b
  · simp only [parties, via_map]
  · simp only [parties, via_bind, via_sample, via_pure]
  · cases hr : st.nonces[n]? with
    | none => simp only [parties, hr, via_pure]
    | some r =>
      cases hs : r.spent with
      | true => simp only [parties, hr, hs, if_true, via_pure]
      | false =>
        rw [parties_attempt _ _ _ _ n P msg st r hr hs, parties_attempt _ _ _ _ n P msg st r hr hs]
        simp only [via_bind, via_digest', via_pure]
  · cases h1 : st.attempts[b]? with
    | none => simp only [parties, h1, via_pure]
    | some t =>
      cases h2 : st.nonces[t.nonce]? with
      | none => simp only [parties, h1, h2, via_pure]
      | some r =>
        by_cases h3 : r.spent = false ∧ r.last = some b
        · simp only [parties, h1, h2, h3, and_self, if_true, via_pure]
        · simp only [parties, h1, h2, h3, if_false, via_pure]

section Stock
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The stock game's signing oracle under fixed functions. -/
def orc : (x : Empty ⊕ Bytes) → List (Bytes × Option Sig) →
    Closed (Two (fun _ : Empty => Unit) (fun _ => Option Sig) x × List (Bytes × Option Sig)) :=
  ((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)
/-- What the oracle answers, without its log. -/
def signG : (x : Empty ⊕ Bytes) → Closed (Two (fun _ : Empty => Unit) (fun _ => Option Sig) x)
  | .inl y => y.elim
  | .inr m => Stock.sign (fixedHash H) 55 L a s m
/-- How the oracle's log grows. -/
def logStep : (x : Empty ⊕ Bytes) → Two (fun _ : Empty => Unit) (fun _ => Option Sig) x → List (Bytes × Option Sig) →
    List (Bytes × Option Sig)
  | .inl y => y.elim
  | .inr m => fun r log => (m, r) :: log
theorem orc_eq (x : Empty ⊕ Bytes) (log : List (Bytes × Option Sig)) :
    orc H expandA L a s x log = (fun r => (r, logStep x r log)) <$> signG H L a s x := by
  rcases x with y | m
  · exact y.elim
  · rfl

/-- The calls of the reduction's answer to a message ask only for that message. -/
theorem leaves_serve_log (S : Set Bytes) (log0 : List (Bytes × Option Sig)) {α : Type} (p : Asker α) (hp : CallsIn S p)
    (log : List (Bytes × Option Sig)) (hlog : ∀ e ∈ log, e ∈ log0 ∨ e.1 ∈ S) :
    Leaves (fun r => ∀ e ∈ r.2, e ∈ log0 ∨ e.1 ∈ S) (p.serve (orc H expandA L a s) log) := by
  induction p generalizing log with
  | ret b => exact hlog
  | draw q k ih => exact fun b => ih b (hp b) log hlog
  | ask x k ih =>
    obtain ⟨⟨m, hm, rfl⟩, hk⟩ := hp
    refine leaves_bind (P' := fun r => r.2 = (m, r.1) :: log) ?_ fun r hr => ih r.1 (hk r.1) r.2 ?_
    · rw [orc_eq]
      exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_pure rfl
    · intro e he
      rw [hr] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr hm
      · exact hlog e he

/-- The reduction's pieces, as `toStock` writes them. -/
def upS : (y : Empty) → Asker Unit := fun y => call (Sum.inl y)
def hashS : Bytes → Asker Out := fun x => LowerBounds.Exact.up (World.plain H expandA) ((World.plain H expandA).hash x)
def ansS : Answer (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Sig) := fun _ J X _ P msg mu => do
  pure (X, P, ← simulated (hashS H expandA) L a.2 (image a.2 s) J X P (call (Sum.inr msg)) mu, false)
theorem hashS_eq : hashS H expandA = fun x => (fixedHash H x).via upS := rfl

theorem callsIn_simulatedS (S : Set Bytes) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) {msg : Bytes} (hm : msg ∈ S) (mu : Bytes) :
    CallsIn S (simulated (hashS H expandA) L A t J X P (call (Sum.inr msg)) mu) := by
  rw [simulated_eqG, hashS_eq, ← Gyre.Online.via_asks]
  refine callsIn_bind S (callsIn_via S _ _) fun b => callsIn_bind S ?_ fun sg => callsIn_bind S ?_ fun sh =>
    callsIn_bind S ?_ fun v => callsIn_pure S _
  · split_ifs
    · exact callsIn_call S hm
    · exact callsIn_pure S _
  · cases sg with
    | none => exact callsIn_pure S _
    | some sg => rw [Option.elim_some, ← via_fitG]; exact callsIn_via S _ _
  · cases sh with
    | none => rw [Option.elim_none, ← via_failingG]; exact callsIn_map S _ (callsIn_via S _ _)
    | some x => exact callsIn_pure S _
end Stock
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem leaves_mono {Q : Type} {R : Q → Type} {α : Type} {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p)
    (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

section StockRun
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The reduction's parties. -/
abbrev partiesS (pk : PK) := parties upS (hashS H expandA) pk (ansS H expandA L a s)

theorem callsIn_digestS (S : Set Bytes) (pk : PK) (msg : Bytes) : CallsIn S (digest (hashS H expandA) pk msg) := by
  rw [hashS_eq, ← via_digest']; exact callsIn_via S _ _

theorem stock_combine (S : Set Bytes) {β : Type} (p : Asker (β × State)) (hp : CallsIn S p) (st : State)
    (hq : Leaves (fun res => st.log ⊆ res.2.log ∧ ∀ m ∈ S, m ∈ res.2.log.map Prod.fst) p) (log : List (Bytes × Option Sig)) :
    Leaves (fun r => (∀ e ∈ r.2, e ∈ log ∨ e.1 ∈ r.1.2.log.map Prod.fst) ∧ st.log ⊆ r.1.2.log)
      (p.serve (orc H expandA L a s) log) := by
  have h1 := leaves_serve_log H expandA L a s S log p hp log fun e he => Or.inl he
  have h2 := leaves_serve_fst hq (orc H expandA L a s) log
  refine leaves_mono (leaves_and h1 h2) fun r ⟨hr1, hr2⟩ => ⟨fun e he => ?_, hr2.1⟩
  rcases hr1 e he with h | h
  · exact Or.inl h
  · exact Or.inr (hr2.2 _ h)

/-- In one step, the oracle's log grows only by messages that the parties' log holds, and the parties' log grows. -/
theorem stock_step (pk : PK) (x : Empty ⊕ Ask) (st : State) (log : List (Bytes × Option Sig)) :
    Leaves (fun r => (∀ e ∈ r.2, e ∈ log ∨ e.1 ∈ r.1.2.log.map Prod.fst) ∧ st.log ⊆ r.1.2.log)
      ((partiesS H expandA L a s pk x st).serve (orc H expandA L a s) log) := by
  rcases x with y | ⟨J, X⟩ | ⟨n, P, msg⟩ | b
  · exact y.elim
  · refine stock_combine H expandA L a s ∅ _ ?_ st ?_ log
    · exact callsIn_bind ∅ (callsIn_sample ∅ _) fun _ => callsIn_pure ∅ _
    · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ =>
        leaves_pure ⟨List.Subset.refl _, fun m hm => hm.elim⟩
  · cases hr : st.nonces[n]? with
    | none =>
      simp only [partiesS, parties, hr]
      exact ⟨fun e he => Or.inl he, List.Subset.refl _⟩
    | some r =>
      cases hs : r.spent with
      | true =>
        simp only [partiesS, parties, hr, hs, if_true]
        exact ⟨fun e he => Or.inl he, List.Subset.refl _⟩
      | false =>
        rw [partiesS, parties_attempt _ _ _ _ n P msg st r hr hs]
        refine stock_combine H expandA L a s {msg} _ ?_ st ?_ log
        · refine callsIn_bind _ (callsIn_digestS H expandA _ pk msg) fun mu => callsIn_bind _ ?_ fun _ => callsIn_pure _ _
          exact callsIn_bind _ (callsIn_simulatedS H expandA L _ _ _ _ _ _ (Set.mem_singleton msg) _)
            fun _ => callsIn_pure _ _
        · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_bind (leaves_all _ fun _ => trivial)
            fun _ _ => leaves_pure ⟨List.subset_cons_of_subset _ (List.Subset.refl _), fun m hm => by
              rw [Set.mem_singleton_iff] at hm; subst hm; simp⟩
  · refine stock_combine H expandA L a s ∅ _ ?_ st ?_ log
    · simp only [partiesS, parties]
      split <;> (try split) <;> (try split_ifs) <;> exact callsIn_pure _ _
    · simp only [partiesS, parties]
      split <;> (try split) <;> (try split_ifs) <;>
        first
        | exact leaves_pure ⟨List.Subset.refl _, fun m hm => hm.elim⟩
        | exact leaves_pure ⟨List.subset_append_of_subset_right _ (List.Subset.refl _), fun m hm => hm.elim⟩
end StockRun
end Nunatak

namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section StockTop
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The reduction's host, on the parties' state and the oracle's log. -/
def combS (pk : PK) (x : Empty ⊕ Ask) (u : State × List (Bytes × Option Sig)) :
    Closed (Two (fun _ : Empty => Unit) Ask.Reply x × State × List (Bytes × Option Sig)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (partiesS H expandA L a s pk x u.1).serve (orc H expandA L a s) u.2

theorem hashS_via : (fun m => (hashS H expandA m).via (signG H L a s)) = fixedHash H := funext fun _ => rfl

theorem ansS_via : (fun j J X prev P msg mu => (ansS H expandA L a s j J X prev P msg mu).via (signG H L a s)) =
    stockAns H L a s := by
  funext j J X prev P msg mu
  simp only [ansS, stockAns, via_bind, via_pure, via_simulatedG, via_call, hashS_via]
  rfl

/-- Without the oracle's log, the reduction's host is the host of the reduction's answers. -/
theorem combS_fst (pk : PK) (x : Empty ⊕ Ask) (u : State × List (Bytes × Option Sig)) :
    (law (combS H expandA L a s pk x u)).map (fun r => (r.1, r.2.1)) = host H pk (stockAns H L a s) x u.1 := by
  calc (law (combS H expandA L a s pk x u)).map (fun r => (r.1, r.2.1))
      = law (Prod.fst <$> (partiesS H expandA L a s pk x u.1).serve (orc H expandA L a s) u.2) := by
        unfold combS; rw [← Gyre.Online.law_map, Functor.map_map]
    _ = law ((partiesS H expandA L a s pk x u.1).via (signG H L a s)) :=
        congrArg LowerBounds.Exact.law (serve_records (signG H L a s) logStep (orc_eq H expandA L a s) _ _)
    _ = host H pk (stockAns H L a s) x u.1 := by
        unfold host partiesS
        rw [via_parties, hashS_via, ansS_via]
        congr 2
        funext y
        exact y.elim

/-- The oracle's log holds only messages of the parties' log. -/
theorem stock_inv (pk : PK) (x : Empty ⊕ Ask) (u : State × List (Bytes × Option Sig))
    (hu : ∀ e ∈ u.2, e.1 ∈ u.1.log.map Prod.fst) :
    ∀ r ∈ (law (combS H expandA L a s pk x u)).support, ∀ e ∈ r.2.2, e.1 ∈ r.2.1.log.map Prod.fst := by
  intro r hr
  refine mem_law_leaves (P := fun r => ∀ e ∈ r.2.2, e.1 ∈ r.2.1.log.map Prod.fst) ?_ hr
  unfold combS
  rw [map_eq_bind_pure_comp]
  refine leaves_bind (stock_step H expandA L a s pk x u.1 u.2) fun r hr' => leaves_pure fun e he => ?_
  rcases hr'.1 e he with h | h
  · exact List.map_subset _ hr'.2 (hu e h)
  · exact h

/-- The reduction's run inside the stock game wins at least as often as the run of its answers. -/
theorem stock_le (pk : PK) (p : Run) :
    val H pk (stockAns H L a s) (wins H pk false) p State.empty ≤
    mean (law ((Prod.fst <$> p.serve (partiesS H expandA L a s pk) State.empty).serve (orc H expandA L a s) []))
      fun r => valid H pk r.1 * ind (r.1.1 ∉ r.2.map Prod.fst) := by
  have e1 : (Prod.fst <$> p.serve (partiesS H expandA L a s pk) State.empty).serve (orc H expandA L a s) [] =
      (fun r => (r.1, r.2.2)) <$> p.serve (combS H expandA L a s pk) (State.empty, []) := by
    rw [serve_map, serve_serve_pair, Functor.map_map]
    rfl
  rw [e1, Gyre.Online.law_map, mean_map, serve_mean_closed]
  have hinv := lawWith_inv (h := fun x u => law (combS H expandA L a s pk x u))
    (Inv := fun u => ∀ e ∈ u.2, e.1 ∈ u.1.log.map Prod.fst)
    (fun x u hu r hr => stock_inv H expandA L a s pk x u hu r hr) p (s := (State.empty, [])) (by simp)
  have habs := lawWith_abs Prod.fst (h' := host H pk (stockAns H L a s)) (fun x u => combS_fst H expandA L a s pk x u)
    p (State.empty, [])
  unfold val
  rw [show State.empty = (State.empty, ([] : List (Bytes × Option Sig))).1 from rfl, ← habs, mean_map]
  refine mean_mono _ fun r hr => ?_
  have hi := hinv r hr
  simp only [wins, Bool.false_eq_true, if_false]
  refine mul_le_mul' le_rfl (ind_mono fun h c => h.1 ?_)
  obtain ⟨e, he, he'⟩ := List.mem_map.1 c
  rw [← he']
  exact hi e he
end StockTop

theorem insideG : InsideG := by
  intro H expandA L N B a s hN
  dsimp only
  refine (val_hyb_cap H L a s _ N _ _ (hN _)).trans_le ((val_lazy_sim H L a s _ _ (fun _ _ => rfl) _ _).trans_le ?_)
  exact stock_le H expandA L a s _ _
end Nunatak
