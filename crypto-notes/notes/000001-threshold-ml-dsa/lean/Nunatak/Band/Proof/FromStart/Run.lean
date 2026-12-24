import Nunatak.Band.Proof.FromStart.Tail
/-! # A run from the preprocessing, step by step

The preprocessing draws the hidden nonce piece, the hidden dither, the fresh opening and the tag keys. Step 1 of the first
signer marks the attempt, and step 1 of the second reads `𝖦` at the attempt's point and logs the attempt's outcome. Steps 2 to 5
draw nothing. -/
noncomputable section
namespace Nunatak.Band.Protocol.FromStartProof
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy pieceOf roleOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Run
variable (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- What the attempt `t` gives on its true values and the offsets `ζ`. -/
def trueOut (c : Corruption) (t : AttemptRec M) (ζ : Offsets) (msg : Bytes) : Option Sig :=
  (settleOut H a.2 s (namedOf piece t (lackedBy (c.role t.roles)) ζ) (t.X (lackedBy (c.role t.roles)))
    (t.u (lackedBy (c.role t.roles))) ζ (fixedMu H (.of a (image a.2 s)) msg)).2

/-- The band of the attempt `t` on its true values and the offsets `ζ`. -/
def trueBand (c : Corruption) (t : AttemptRec M) (ζ : Offsets) (msg : Bytes) : Places :=
  (settleOut H a.2 s (namedOf piece t (lackedBy (c.role t.roles)) ζ) (t.X (lackedBy (c.role t.roles)))
    (t.u (lackedBy (c.role t.roles))) ζ (fixedMu H (.of a (image a.2 s)) msg)).1.1.band

/-- The state after step 1 of both signers, where `z` holds the offsets and the table of `𝖦`. -/
def afterFirst (c : Corruption) (st : State M) (t : AttemptRec M) (msg : Bytes) (z : Offsets × Table) : State M :=
  ⟨z.2, st.attempts ++ [{ t with message := fun _ => some msg, trueOffsets := z.1 }],
    (msg, trueOut H a s piece c t z.1 msg) :: st.log⟩

/-- **Step 1 of both signers**, if both are honest. The first marks the attempt, and the second reads `𝖦` and logs the outcome. -/
theorem step1_pair (c : Corruption) (t : AttemptRec M) (st : State M) (msg : Bytes)
    (K : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Reply) (Option Sig))
    (hA : ∀ i : Signer, c.At t.roles (roleOf i) = False) (n1 : t.message = fun _ => none) :
    (toBoth (PW H E) (.step1 st.attempts.length · msg) K).serve
        (parties (PW H E) c a s piece) ⟨st.table, st.attempts ++ [t], st.log⟩ =
      lookup st.table (st.attempts.length, fun k => (t.own k).2) >>= fun z =>
        K.serve (parties (PW H E) c a s piece) (afterFirst H a s piece c st t msg z) := by
  obtain ⟨T, pre, L⟩ := st
  have hb' : ∀ {α β : Type} (u : α) (f : α → (PW H E).Prog β), Prog.bind (pure u) f = f u := fun _ _ => rfl
  have hb : ∀ {α β : Type} (u : α) (f : α → (PW H E).Prog β), (pure u >>= f) = f u := fun _ _ => rfl
  have hd : digest (PW H E).hash (.of a (image a.2 s)) msg = pure (fixedMu H (.of a (image a.2 s)) msg) := rfl
  have hs : ∀ n x u ζ mu, settle (PW H E).hash a.2 s n x u ζ mu = pure (settleOut H a.2 s n x u ζ mu) :=
    fun _ _ _ _ _ => rfl
  have e : update (update (fun _ : Signer => (none : Option Bytes)) 0 (some msg)) 1 (some msg) = fun _ => some msg := by
    funext j; fin_cases j <;> simp
  have s1a : parties (PW H E) c a s piece (.inr (.step1 pre.length 0 msg)) ⟨T, pre ++ [t], L⟩ =
      pure (some none, ⟨T, pre ++ [{ t with message := update (fun _ => none) 0 (some msg) }], L⟩) := by
    simp only [parties, List.getElem?_concat_length, hA, if_false, false_or, not_false_eq_true, true_and]
    rw [if_pos (by rw [n1]), if_neg (by simp [n1])]
    simp only [State.put, set_last, n1]
  have s1b : parties (PW H E) c a s piece (.inr (.step1 pre.length 1 msg))
      ⟨T, pre ++ [{ t with message := update (fun _ => none) 0 (some msg) }], L⟩ =
      lookup T (pre.length, fun k => (t.own k).2) >>= fun z =>
        pure (some none, afterFirst H a s piece c ⟨T, pre, L⟩ t msg z) := by
    simp only [parties, List.getElem?_concat_length, hA, if_false, false_or, not_false_eq_true, true_and]
    rw [if_pos (by simp), if_pos (by simp)]
    simp only [hd, hb, hs, e, set_last]
    rfl
  simp only [toBoth, Prog.serve, s1a, hb', s1b]
  unfold lookup
  split <;> rfl

/-- The prepared attempt, as the preprocessing makes it. -/
def prepared (c : Corruption) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) : AttemptRec M :=
  let J := lackedBy (c.role roles)
  newAttempt c roles (gOf (update X J x)) (update X J x) (update u J d) own fr
    (fun own => highOf a.2 (update X J x) (update u J d) + (own 0).1 + (own 1).1) keys ks tags

/-- **The draws of a run** with two honest signers. The run from `st` draws the hidden nonce piece, the hidden dither, the fresh
opening and the tag keys, reads `𝖦`, and then runs steps 2 to 5 on the state after step 1. -/
theorem run_law {β : Type} (c : Corruption) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low) (st : State M) (hA : ∀ i : Signer, c.At roles (roleOf i) = False)
    (f : Option Sig × State M → (PW H E).Prog β) :
    lawW H E ((honestRun (PW H E) roles X u own keys tags st.attempts.length msg m₁ m₂ m₃ m₄).serve
        (parties (PW H E) c a s piece) st >>= f) =
      (unif NoncePiece).bind fun x => (unif Dither).bind fun d => (unif (Eta × Omega)).bind fun fr =>
        (unif (Signer → M.F × M.F)).bind fun ks =>
          let t := prepared a c roles X u own keys tags x d fr ks
          (lawW H E (lookup st.table (st.attempts.length, fun k => (t.own k).2))).bind fun z =>
            lawW H E ((tail (PW H E) st.attempts.length m₁ m₂ m₃ m₄).serve (parties (PW H E) c a s piece)
              (afterFirst H a s piece c st t msg z) >>= f) := by
  have e : (honestRun (PW H E) roles X u own keys tags st.attempts.length msg m₁ m₂ m₃ m₄).serve
      (parties (PW H E) c a s piece) st =
      sample (unif NoncePiece) >>= fun x => sample (unif Dither) >>= fun d => sample (unif (Eta × Omega)) >>= fun fr =>
        sample (unif (Signer → M.F × M.F)) >>= fun ks =>
          (toBoth (PW H E) (.step1 st.attempts.length · msg) (tail (PW H E) st.attempts.length m₁ m₂ m₃ m₄)).serve
            (parties (PW H E) c a s piece)
            ⟨st.table, st.attempts ++ [prepared a c roles X u own keys tags x d fr ks], st.log⟩ := rfl
  rw [e]
  simp only [lawW_bind, lawW_sample, PMF.bind_bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun d => congrArg _ (funext fun fr =>
    congrArg _ (funext fun ks => ?_))))
  rw [step1_pair H E a s piece c _ st msg _ hA rfl, lawW_bind, PMF.bind_bind]

/-- A read of `𝖦` leaves a value at its point, keeps all values, and adds none at another point. -/
theorem lookup_support {T : Table} {x : Point} {z : Offsets × Table} (h : z ∈ (lawW H E (lookup T x)).support) :
    z.2 x = some z.1 ∧ ∀ y, y ≠ x ∨ T y ≠ none → z.2 y = T y := by
  unfold lookup at h
  split at h
  · rename_i ζ hT
    rw [lawW_pure, PMF.mem_support_pure_iff] at h
    subst h
    exact ⟨hT, fun _ _ => rfl⟩
  · rename_i hT
    rw [lawW_map, PMF.mem_support_map_iff] at h
    obtain ⟨ζ, -, rfl⟩ := h
    exact ⟨update_self _ _ _, fun y hy => update_of_ne (hy.elim id fun h e => h (e ▸ hT)) _ _⟩

/-- Where `𝖦` has no value, a read draws uniform offsets. -/
theorem mean_lookup {T : Table} {x : Point} (hT : T x = none) (g : Offsets → ℝ≥0∞) :
    mean (lawW H E (lookup T x)) (fun z => g z.1) = mean (unif Offsets) g := by
  simp only [lookup, hT, lawW_map, lawW_sample, mean_map]

/-- **A run with no corrupt party, as a mean over its draws.** After the draws it outputs what the attempt gives on its true
values, logs this value, and ends in order, where `E₂` stops exactly if the true band passes the cap. -/
theorem run_mean (p : Party) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low) (st : State M) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (f : Option Sig × State M → (PW H E).Prog Prop)
    (g : Places → Option Sig → ℝ≥0∞) (hf : ∀ π out st', Orderly st msg out st' →
      (∀ σ ∈ out, accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True) →
      (∀ t, st'.attempts = st.attempts ++ [t] → (t.stopped 1 = true ↔ ¬ members π ≤ 190)) →
      mean (lawW H E (f (out, st'))) ind = g π out) :
    mean (lawW H E ((honestRun (PW H E) roles X u own keys tags st.attempts.length msg m₁ m₂ m₃ m₄).serve
        (parties (PW H E) ⟨p, false⟩ a s piece) st >>= f)) ind =
      mean (unif NoncePiece) fun x => mean (unif Dither) fun d => mean (unif (Eta × Omega)) fun fr =>
        mean (unif (Signer → M.F × M.F)) fun ks =>
          let t := prepared a ⟨p, false⟩ roles X u own keys tags x d fr ks
          mean (lawW H E (lookup st.table (st.attempts.length, fun k => (t.own k).2))) fun z =>
            g (trueBand H a s piece ⟨p, false⟩ t z.1 msg) (trueOut H a s piece ⟨p, false⟩ t z.1 msg) := by
  rw [run_law H E a s piece ⟨p, false⟩ roles X u own keys tags msg m₁ m₂ m₃ m₄ st (fun _ => noAt _ _ _)]
  simp only [mean_bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun d => congrArg _ (funext fun fr =>
    congrArg _ (funext fun ks => mean_congr _ fun z hz => ?_))))
  obtain ⟨hz, keep⟩ := lookup_support H E hz
  generalize ht : prepared a ⟨p, false⟩ roles X u own keys tags x d fr ks = t at hz keep ⊢
  have hg : t.g = gOf t.X := ht ▸ rfl
  obtain ⟨t', run, ends, cap⟩ := tail_run H E p a s piece { t with message := fun _ => some msg, trueOffsets := z.1 } st.attempts
    ((msg, trueOut H a s piece ⟨p, false⟩ t z.1 msg) :: st.log) z.2 z.1 msg m₁ m₂ m₃ m₄
    (lackedBy ((⟨p, false⟩ : Corruption).role t.roles)) h1 h2 hsum hg (ht ▸ rfl)
    (fun i => ht ▸ if_neg fun h => by simp [Corruption.At] at h) rfl (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl)
    rfl hz (trueOut H a s piece ⟨p, false⟩ t z.1 msg) rfl
  rw [afterFirst, run]
  refine hf _ _ _ ⟨t', rfl, rfl, fun y hy => keep y (hy.imp_left fun h e => h (congrArg Prod.fst e)), ends⟩ (fun σ hσ => ?_)
    fun t'' e => List.singleton_inj.1 (List.append_cancel_left e) ▸ cap
  exact (assembles H M a s piece t (lackedBy ((⟨p, false⟩ : Corruption).role t.roles)) 1 z.1 msg σ h1 h2 hsum hg
    ⟨_, by rw [settle_fixed]; exact congrArg pure (Prod.ext rfl hσ)⟩).2
end Run
end Nunatak.Band.Protocol.FromStartProof
