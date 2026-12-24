import Nunatak.Proof.Honest.Steps
/-! # From the preprocessing to the signature

An honest run draws the MAC keys of the batch, the hidden nonce piece, the hidden attempt piece, one value `η` and the one-time
keys, and then runs the steps, which draw nothing. It signs exactly if the hidden pieces meet the premises of `Completes`,
which read neither the keys nor `η`. Under a named rule it ends in order unless both tests pass and the challenge is not whole. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (Closed law_bind law_pure law_sample law_draw law_ret pr_eq_law)
open scoped ENNReal

variable {M : EtaMac}

/-- The premises of `Completes` on the pieces `X` and `P`. -/
def Meets (E : EarlyRule) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes) : Prop :=
  (∃ σ, PassesBoth E H a s piece roles J X P msg σ) ∧ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))
/-- Both tests pass on the pieces `X` and `P`, and the challenge is not whole. -/
def Stalls (E : EarlyRule) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes) : Prop :=
  (∃ σ, PassesBoth E H a s piece roles J X P msg σ) ∧ ¬ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))
/-- A named rule does not drop the top bits of values modulo `q`. -/
theorem EarlyRule.Named.keeps {R : EarlyRule} (hR : R.Named) (v : Vec 6 Fq) : ¬ R.drops (topBits v) := by
  rcases hR with rfl | rfl
  · exact id
  · rintro ⟨k, hk⟩
    have hv : (v k).val < 8380417 := ZMod.val_lt _
    rw [topBits_val] at hk
    omega
/-- The end of a run from a state with the counts `z`: one more batch, nonce and attempt, and a valid and logged signature if
`meets` holds, and else none. -/
def Ending (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (z : ℕ × ℕ × ℕ) (meets : Prop)
    (r : Option Sig × State M) : Prop :=
  r.2.sizes = (z.1 + 1, z.2.1 + 1, z.2.2 + 1) ∧
    (meets → ∃ σ, r.1 = some σ ∧ accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True ∧
      r.2.log.head? = some (msg, some σ)) ∧ (¬ meets → r.1 = none)

section
variable (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The steps on a new honest batch, nonce and attempt. -/
theorem steps_ending (roles : Roles) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (kB kB' : Signer → BatchKey) (kA kA' : Signer → AttemptKey M) (g1 : Signer → Fin 256 → Tag) (g2 : Signer → AttemptTags M)
    (msg : Bytes) (B : List BatchRec) (N : List NonceRec) (T : List (AttemptRec M)) (L : Log)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    let c : Corruption := ⟨p, false⟩
    let b := newBatch c piece roles kB kB' g1
    let n : NonceRec := ⟨roles, X, gOf X, fun _ => none, fun _ => false⟩
    let t := newAttempt c a.2 b N.length n P eta (highBitsOf a.2 X P + eta 0 + eta 1) kA kA' g2
    ∃ r, (honestSteps (.plain H E) T.length msg).serve (@parties M R (.plain H E) c a s piece)
        ⟨B ++ [b], N ++ [n], T ++ [t], L⟩ = pure r ∧
      Ending H a s msg (B.length, N.length, T.length) (Meets R H a s piece roles J X P msg) r ∧
      (R.Named → (¬ Orderly ⟨B, N, T, L⟩ r.1 r.2 ↔ Stalls R H a s piece roles J X P msg)) := by
  intro c b n t
  let _ := R
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = fixedMu H (.of a (image a.2 s)) msg := ⟨_, rfl⟩
  obtain ⟨pass, hp⟩ : ∃ pass, pass = Passes (image a.2 s) (cOf H mu (w1Of (commit a.2 X P)))
    (w1Of (commit a.2 X P), psi'Of (commit a.2 X P) (cOf H mu (w1Of (commit a.2 X P))) s,
      psiOf X (cOf H mu (w1Of (commit a.2 X P))) s) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = signature a.2 (image a.2 s) (ctOf H mu (w1Of (commit a.2 X P))) (cOf H mu (w1Of (commit a.2 X P)))
    (gOf X) (w1Of (commit a.2 X P), psi'Of (commit a.2 X P) (cOf H mu (w1Of (commit a.2 X P))) s,
      psiOf X (cOf H mu (w1Of (commit a.2 X P))) s) (ditherSum fun K => dither (X K)) (maskSum P) := ⟨_, rfl⟩
  have hso : (settleOut H a.2 s J X P mu).2 = if pass then some σ else none := by
    unfold settleOut
    dsimp only
    by_cases h : pass
    · rw [if_pos h, if_pos (hp ▸ h), hσ]
    · rw [if_neg h, if_neg (hp ▸ h)]
  have hpo : pass → Gyre.Online.passOut H a.2 s mu (nonceOf X P) = some σ := fun h =>
    passOut_of_settle ⟨h1, h2⟩ (hso.trans (if_pos h))
  have F : pass → Facts a.2 s X P (cOf H mu (w1Of (commit a.2 X P))) := fun h =>
    facts (Gyre.Online.bounds _ ⟨h1, h2⟩ _) (hp ▸ h)
  have hacc : pass → accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True := fun h =>
    Gyre.Online.passOut_valid (s := s) ⟨h1, h2⟩ (by have := hpo h; rw [hmu] at this; exact this)
  have hexact : pass → Exact8 (gOf X) (psiOf X (cOf H mu (w1Of (commit a.2 X P))) s) (ditherSum fun K => dither (X K)) :=
    fun h i => ⟨centred (nonceOf X P + scale (cOf H mu (w1Of (commit a.2 X P))) (modq s.1)) i + maskSum P i + (G : ℤ),
      by linarith [(F h).psi i]⟩
  have hlead : pass → hintsTo a.2 (image a.2 s) (cOf H mu (w1Of (commit a.2 X P))) σ = w1Of (commit a.2 X P) := fun h => by
    have := passOut_hints ⟨h1, h2⟩ (hpo h)
    rw [(F h).nonce] at this
    exact this.symm
  obtain ⟨out, st, e, hsz, y, n', o⟩ := steps_run H E p a s piece roles X P eta kB kB' kA kA' g1 g2 msg (B ++ [b]) N T L B b rfl
    hsum mu hmu (commit a.2 X P) rfl _ rfl pass hp σ hσ hacc hexact hlead _ rfl _ rfl
  have both : (∃ σ, PassesBoth R H a s piece roles J X P msg σ) ↔ EarlyRule.opens (image a.2 s) (cOf H mu (w1Of (commit a.2 X P)))
      (w1Of (commit a.2 X P))
      ((responsePiece a.2 (gOf X) 0 (X 0) (P 0) (cOf H mu (w1Of (commit a.2 X P))) (keyPieceAt piece roles 0)).2 +
        (responsePiece a.2 (gOf X) 2 (X 2) (P 2) (cOf H mu (w1Of (commit a.2 X P))) (keyPieceAt piece roles 2)).2)
      (topBits (responsePiece a.2 (gOf X) 1 (X 1) (P 1) (cOf H mu (w1Of (commit a.2 X P))) (keyPieceAt piece roles 1)).2) ∧
      pass := by
    unfold PassesBoth
    rw [← hmu]
    constructor
    · rintro ⟨σ', ho, x, hx⟩
      refine ⟨ho, by_contra fun h => ?_⟩
      rw [settle_fixed] at hx
      have := congrArg Prod.snd (Prog.ret.inj hx)
      rw [hso, if_neg h] at this
      cases this
    · rintro ⟨ho, h⟩
      refine ⟨σ, ho, (settleOut H a.2 s J X P mu).1, ?_⟩
      rw [settle_fixed, ← if_pos h (t := some σ) (e := none), ← hso]
  have iff := (and_congr_left' (c := Whole (cOf H mu (w1Of (commit a.2 X P)))) both).trans and_assoc
  have iff' := (and_congr_left' (c := ¬ Whole (cOf H mu (w1Of (commit a.2 X P)))) both).trans and_assoc
  subst hmu
  refine ⟨(out, st), e, ⟨?_, fun h => ?_, fun h => n' (mt iff.2 h)⟩, fun hR => (o (hR.keeps _)).trans iff'.symm⟩
  · rw [hsz, List.length_append, List.length_singleton]
  · obtain ⟨y1, y2⟩ := y (iff.1 h)
    exact ⟨σ, y1, hacc (iff.1 h).2.1, y2⟩

/-- The piece that the fixed party lacks in the roles of a run. -/
abbrev hidden (v : Holdings M) : Piece := lackedBy ((⟨p, false⟩ : Corruption).role v.roles)

/-- **The draws of a run.** -/
theorem run_draws (st : State M) (v : Holdings M) (msg : Bytes) :
    (honestRun (.plain H E) st.batches.length st.nonces.length st.attempts.length v msg).serve
        (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st =
      .draw (unif (Signer → BatchKey)) fun kB => .draw (unif NoncePiece) fun x => .draw (unif AttemptPiece) fun y =>
        .draw (unif Eta) fun η => .draw (unif (Signer → AttemptKey M)) fun kA =>
          let c : Corruption := ⟨p, false⟩
          let X := update v.X (hidden p v) x
          let P := update v.P (hidden p v) y
          let eta := etaValues (c.role v.roles) v.eta η
          let b := newBatch c piece v.roles v.batchKeys kB 0
          let n : NonceRec := ⟨v.roles, X, gOf X, fun _ => none, fun _ => false⟩
          let t := newAttempt c a.2 b st.nonces.length n P eta (highBitsOf a.2 X P + eta 0 + eta 1) v.keys kA 0
          (honestSteps (.plain H E) st.attempts.length msg).serve (@parties M R (.plain H E) c a s piece)
            ⟨st.batches ++ [b], st.nonces ++ [n], st.attempts ++ [t], st.log⟩ := by
  let _ := R
  obtain ⟨B, N, T, L⟩ := st
  dsimp only
  unfold honestRun
  generalize honestSteps (M := M) (.plain H E) T.length msg = K
  refine congrArg (Prog.draw _) (funext fun kB => ?_)
  show (parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.nonce B.length v.X))
    ⟨B ++ [newBatch ⟨p, false⟩ piece v.roles v.batchKeys kB 0], N, T, L⟩).bind _ = _
  simp only [parties, List.getElem?_concat_length]
  refine congrArg (Prog.draw _) (funext fun x => ?_)
  show (parties (.plain H E) ⟨p, false⟩ a s piece (.inr (.prepare B.length N.length v.P v.eta v.keys 0))
    ⟨B ++ [newBatch ⟨p, false⟩ piece v.roles v.batchKeys kB 0], N ++ [⟨v.roles, update v.X (hidden p v) x,
      gOf (update v.X (hidden p v) x), fun _ => none, fun _ => false⟩], T, L⟩).bind _ = _
  simp only [parties, List.getElem?_concat_length]
  rw [if_pos (show (newBatch ⟨p, false⟩ piece v.roles v.batchKeys kB 0).roles = v.roles from rfl)]
  rfl

/-- The law of a program under fixed functions. -/
def fixedLaw {α : Type} (u : (World.plain H E).Prog α) : PMF α := law u
theorem fixedLaw_pure {α : Type} (r : α) : fixedLaw H E (pure r) = PMF.pure r := law_pure r
theorem fixedLaw_draw {α γ : Type} (d : PMF γ) (k : γ → (World.plain H E).Prog α) :
    fixedLaw H E (Prog.draw d k) = d.bind fun b => fixedLaw H E (k b) := law_draw d k
theorem fixedLaw_bind {α β : Type} (u : (World.plain H E).Prog α) (f : α → (World.plain H E).Prog β) :
    fixedLaw H E (u >>= f) = (fixedLaw H E u).bind fun b => fixedLaw H E (f b) := law_bind u f
/-- The law of the output and the last state of a run. -/
def runLaw (st : State M) (v : Holdings M) (msg : Bytes) : PMF (Option Sig × State M) :=
  fixedLaw H E ((honestRun (.plain H E) st.batches.length st.nonces.length st.attempts.length v msg).serve
    (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st)
/-- The hidden pieces `x` and `y` meet the premises of `Completes` beside the named values `v`. -/
abbrev MeetsAt (v : Holdings M) (msg : Bytes) (x : NoncePiece) (y : AttemptPiece) : Prop :=
  Meets R H a s piece v.roles (hidden p v) (update v.X (hidden p v) x) (update v.P (hidden p v) y) msg

/-- The hidden pieces `x` and `y` pass both tests under a challenge that is not whole. -/
abbrev StallsAt (v : Holdings M) (msg : Bytes) (x : NoncePiece) (y : AttemptPiece) : Prop :=
  Stalls R H a s piece v.roles (hidden p v) (update v.X (hidden p v) x) (update v.P (hidden p v) y) msg

theorem run_law (st : State M) (v : Holdings M) (msg : Bytes)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    ∃ out : (Signer → BatchKey) → NoncePiece → AttemptPiece → Eta → (Signer → AttemptKey M) → Option Sig × State M,
      (∀ φ, mean (runLaw R H E p a s piece st v msg) φ = mean (unif _) fun kB => mean (unif _) fun x => mean (unif _) fun y =>
        mean (unif _) fun η => mean (unif _) fun kA => φ (out kB x y η kA)) ∧
      ∀ kB x y η kA, Ending H a s msg st.sizes (MeetsAt R H p a s piece v msg x y) (out kB x y η kA) ∧
        (R.Named → (¬ Orderly st (out kB x y η kA).1 (out kB x y η kA).2 ↔ StallsAt R H p a s piece v msg x y)) := by
  have h := fun kB x y η kA => steps_ending R H E p a s piece v.roles (hidden p v) (update v.X (hidden p v) x)
    (update v.P (hidden p v) y) (etaValues ((⟨p, false⟩ : Corruption).role v.roles) v.eta η) v.batchKeys kB v.keys kA 0 0
    msg st.batches st.nonces st.attempts st.log h1 h2 hsum
  dsimp only at h
  choose out e hout using h
  refine ⟨out, fun φ => ?_, hout⟩
  unfold runLaw
  rw [run_draws]
  dsimp only
  simp only [e, fixedLaw_draw, fixedLaw_pure, mean_bind, mean_pure]

theorem run_ge (st : State M) (v : Holdings M) (msg : Bytes)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (φ : Option Sig × State M → ℝ≥0∞) (ψ : Prop → ℝ≥0∞) (h : ∀ m r, Ending H a s msg st.sizes m r → ψ m ≤ φ r) :
    (mean (unif _) fun x => mean (unif _) fun y => ψ (MeetsAt R H p a s piece v msg x y)) ≤
      mean (runLaw R H E p a s piece st v msg) φ := by
  obtain ⟨out, e, hout⟩ := run_law R H E p a s piece st v msg h1 h2 hsum
  rw [e]
  refine le_mean _ fun kB _ => mean_mono _ fun x _ => mean_mono _ fun y _ => le_mean _ fun η _ => le_mean _ fun kA _ => ?_
  exact h _ _ (hout kB x y η kA).1

theorem run_le (st : State M) (v : Holdings M) (msg : Bytes)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (φ : Option Sig × State M → ℝ≥0∞) (ψ : Prop → ℝ≥0∞) (h : ∀ m r, Ending H a s msg st.sizes m r → φ r ≤ ψ m) :
    mean (runLaw R H E p a s piece st v msg) φ ≤
      mean (unif _) fun x => mean (unif _) fun y => ψ (MeetsAt R H p a s piece v msg x y) := by
  obtain ⟨out, e, hout⟩ := run_law R H E p a s piece st v msg h1 h2 hsum
  rw [e]
  refine mean_le _ fun kB _ => mean_mono _ fun x _ => mean_mono _ fun y _ => mean_le _ fun η _ => mean_le _ fun kA _ => ?_
  exact h _ _ (hout kB x y η kA).1

/-- The verdict on the output and the last state of a network. -/
def verdict (msg : Bytes) (r : Option Sig × State M) : Closed Prop :=
  r.1.elim (pure False) fun σ => do
    pure ((← accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ) ∧ r.2.log.head? = some (msg, some σ))

theorem signed_eq (network : Prog ((World.plain H E).Q ⊕ Ask M) (Two (World.plain H E).R Ask.Reply) (Option Sig))
    (st : State M) (msg : Bytes) : (World.plain H E).Pr (signed R (.plain H E) p a s piece network st msg) =
      (mean (fixedLaw H E (network.serve (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st))
        fun r => mean (law (verdict H a s msg r)) ind).toReal := by
  rw [← mean_bind, mean_ind_true]
  exact congrArg (fun d : PMF Prop => (d True).toReal) (fixedLaw_bind H E _ fun r => verdict H a s msg r)

/-- At the end of a run the verdict is true exactly if the premises were met. -/
theorem verdict_ending {msg : Bytes} {z : ℕ × ℕ × ℕ} {m : Prop} {r : Option Sig × State M} (h : Ending H a s msg z m r) :
    mean (law (verdict H a s msg r)) ind = ind m := by
  unfold verdict
  by_cases hm : m
  · obtain ⟨σ, e, hacc, hl⟩ := h.2.1 hm
    rw [e, Option.elim_some, hacc, pure_bind, law_pure, mean_pure, ind_pos hm, ind_pos ⟨trivial, hl⟩]
  · rw [h.2.2 hm, Option.elim_none, law_pure, mean_pure, ind_neg hm, ind_false]

/-- The chance that a run signs, as a mean over the hidden pieces. -/
theorem signsFrom_eq (st : State M) (v : Holdings M) (msg : Bytes)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    signsFrom R H E p a s piece st v msg =
      (mean (unif _) fun x => mean (unif _) fun y => ind (MeetsAt R H p a s piece v msg x y)).toReal := by
  unfold signsFrom
  dsimp only
  rw [signed_eq]
  exact congrArg ENNReal.toReal (le_antisymm
    (run_le R H E p a s piece st v msg h1 h2 hsum _ ind fun _ _ h => (verdict_ending H a s h).le)
    (run_ge R H E p a s piece st v msg h1 h2 hsum _ ind fun _ _ h => (verdict_ending H a s h).ge))
end

/-- **From the preprocessing to the signature.** -/
theorem fromStart : FromStart := by
  intro R H E M p a s piece st v msg h1 h2 hsum
  rw [signsFrom_eq R H E p a s piece st v msg h1 h2 hsum, pr_eq_law, ← mean_ind_true]
  simp only [law_bind, law_sample, law_pure, mean_bind, mean_pure]
  rfl

/-- The chance that a run does not end in order, as a mean over the hidden pieces. -/
theorem stalls_eq (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) (hR : R.Named)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    (mean (runLaw R H E p a s piece st v msg) fun r => ind (¬ Orderly st r.1 r.2)) =
      mean (unif _) fun x => mean (unif _) fun y => ind (StallsAt R H p a s piece v msg x y) := by
  obtain ⟨out, e, hout⟩ := run_law R H E p a s piece st v msg h1 h2 hsum
  rw [e]
  simp only [fun kB x y η kA => (hout kB x y η kA).2 hR, mean_const]

/-- **Honest parties abort only on a challenge that is not whole.** -/
theorem endsOrderly : EndsOrderly := by
  intro R H E M p a s piece st v msg hR h1 h2 hsum
  dsimp only
  rw [pr_eq_law, ← mean_ind_true]
  simp only [law_bind, law_sample, law_pure, mean_bind, mean_pure]
  refine Eq.trans ?_ (congrArg ENNReal.toReal (stalls_eq R H E p a s piece st v msg hR h1 h2 hsum))
  have e := fixedLaw_bind H E ((honestRun (.plain H E) st.batches.length st.nonces.length st.attempts.length v msg).serve
    (@parties M R (.plain H E) ⟨p, false⟩ a s piece) st) fun r => pure (¬ Orderly st r.1 r.2)
  simp only [fixedLaw_pure] at e
  refine (congrArg (fun d : PMF Prop => (d True).toReal) e).trans ?_
  rw [← mean_ind_true, mean_bind]
  simp only [mean_pure]
  rfl

/-- **Honest parties sign with a positive chance.** -/
theorem maySign : MaySign := by
  intro R H E M p a s piece st v msg hR h1 h2 hsum hw
  rw [signsFrom_eq R H E p a s piece st v msg h1 h2 hsum]
  obtain ⟨x, y, σ, ha, hb, hw'⟩ := canSign H a s piece v.roles (hidden p v) v.X v.P msg h1 h2 hsum hw
  have hm : MeetsAt R H p a s piece v msg x y := ⟨⟨σ, by rcases hR with rfl | rfl <;> assumption⟩, hw'⟩
  refine ENNReal.toReal_pos (fun h0 => ?_) (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)
  rw [← mean_unif_prod (fun z : NoncePiece × AttemptPiece => ind (MeetsAt R H p a s piece v msg z.1 z.2)),
    mean_ind_eq_zero] at h0
  exact h0 (x, y) (PMF.mem_support_uniformOfFintype _) hm
end Nunatak.Protocol
