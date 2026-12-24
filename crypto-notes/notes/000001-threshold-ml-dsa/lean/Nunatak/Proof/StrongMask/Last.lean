import Nunatak.Proof.Mask.Top
import Nunatak.Proof.StrongPlan
import Nunatak.Proof.Signs.Pass
/-! # The strong form: the last step of its games

In a world of fixed functions, the last step of `detachedFar` and of `strongMaskTest` draws nothing: it is a test of the
forgery and of the last state. Each asks the signature to verify, the pair to be missing from the log, the run not to have
stopped, and each attempt that is never opened to be kept clear of the forgery. What keeps an attempt clear depends on the
game and on the attempt: the forgery is not near it, or it is not the attempt's own triple, or nothing. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- Whether the forgery `f` is near the attempt `r` under a fixed hash (`near`, which draws nothing). -/
def nearP (H : Bytes → Out) (pk : PK) (A : Mat) (J : Piece) (r : AttemptRec) (b : Vec 6 Fq) (f : Bytes × Sig) : Prop :=
  let ct := ctOf H (Gyre.Online.muOf H pk r.msg) r.view.1
  let U := ditherSum fun K => dither (r.X K)
  let known : Vec 5 ℤ := fun i => ∑ K ∈ univ.erase J, maskOf (r.P K) i
  let m : Vec 5 ℤ := fun i => ((r.view.2.2 i).val + (gOf r.X i).val - U i) / 8 - G - known i - centred f.2.z i
  f.1 = r.msg ∧ f.2.ct = ct ∧ (∀ i, -171 ≤ m i ∧ m i ≤ 170) ∧
    ∀ k, -9 ≤ centred (A.app (modq m) - b) k ∧ centred (A.app (modq m) - b) k ≤ 8

theorem near_fixed (H : Bytes → Out) (pk : PK) (A : Mat) (J : Piece) (r : AttemptRec) (b : Vec 6 Fq) (f : Bytes × Sig) :
    near (fixedHash H) pk A J r b f = pure (nearP H pk A J r b f) := rfl

/-- The forgery is the attempt's own triple: the attempt showed an accepted outcome, and the forgery is its message and
signature. -/
def triple (r : AttemptRec) (o : Bytes × Sig) : Prop := r.rel.isSome ∧ r.msg = o.1 ∧ r.sig = some o.2

/-- What keeps one attempt clear of the forgery: a test of the attempt, its nonce, and the forgery. -/
abbrev Clear := AttemptRec → Option NonceRec → Bytes × Sig → Prop
/-- The forgery is not near the attempt, on the attempt's own masks. -/
def cNear (H : Bytes → Out) (pk : PK) (A : Mat) : Clear := fun r n o => match n with
  | some n => ¬ nearP H pk A n.J r (maskImage A (r.P n.J)) o
  | none => True
/-- The forgery is not the attempt's own triple. -/
def cTriple : Clear := fun r _ o => ¬ triple r o
/-- Nothing. -/
def cNone : Clear := fun _ _ _ => True

/-- Every attempt `j` that is never opened is kept clear by `c j`. -/
def clearAll (c : ℕ → Clear) (o : Bytes × Sig) (st : State) : Prop :=
  ∀ j : Fin st.attempts.length, st.Opened j ∨ c j st.attempts[j] st.nonces[st.attempts[j].nonce]? o
/-- The strong win with attempts kept clear by `c`. -/
def lastC (H : Bytes → Out) (pk : PK) (c : ℕ → Clear) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  valid H pk o * ind ((o.1, some o.2) ∉ st.log ∧ st.stopped = false ∧ clearAll c o st)

/-- Hybrid `k` of the strong form: attempts below `k` are kept clear of their own triple, the others of being near. -/
def cHyb (H : Bytes → Out) (pk : PK) (A : Mat) (k : ℕ) : ℕ → Clear := fun j => if j < k then cTriple else cNear H pk A
/-- The condition of `strongMaskTest` for attempt `τ`. -/
def cTest (H : Bytes → Out) (pk : PK) (A : Mat) (τ : ℕ) : ℕ → Clear := fun j =>
  if j < τ then cTriple else if j = τ then cNone else cNear H pk A

theorem lastC_le_one (H : Bytes → Out) (pk : PK) (c : ℕ → Clear) (o : Bytes × Sig) (st : State) : lastC H pk c o st ≤ 1 :=
  mul_le_one' (valid_le_one H pk o) (ind_le_one _)

/-! ## The last steps as tests -/

theorem law_each_pure {β : Type} : ∀ (n : ℕ) (f : Fin n → Prog Empty (fun _ => Unit) β) (c : Fin n → β),
    (∀ j, law (f j) = PMF.pure (c j)) → law (each n f) = PMF.pure c
  | 0, f, c, _ => by
    rw [show c = Fin.elim0 from funext fun j => j.elim0]
    exact Gyre.Online.law_pure _
  | n + 1, f, c, h => by
    simp only [each]
    rw [Gyre.Online.law_bind, h 0, PMF.pure_bind, Gyre.Online.law_bind,
      law_each_pure n _ (fun j => c j.succ) fun j => h j.succ, PMF.pure_bind, Gyre.Online.law_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail c)

/-- The last step of a strong game with the tests `c`, as its verdicts. -/
theorem law_last (H : Bytes → Out) (pk : PK) (c : ℕ → Clear) (o : Bytes × Sig) (st : State)
    (f : Fin st.attempts.length → Prog Empty (fun _ => Unit) Prop)
    (hf : ∀ j, law (f j) = PMF.pure (st.Opened j ∨ c j st.attempts[j] st.nonces[st.attempts[j].nonce]? o)) :
    law (do
      let clear ← each st.attempts.length f
      pure ((← accepts (fixedHash H) 55 pk o.1 o.2) ∧ (o.1, some o.2) ∉ st.log ∧ st.stopped = false ∧ ∀ j, clear j) :
      Prog Empty (fun _ => Unit) Prop) True = lastC H pk c o st := by
  rw [Gyre.Online.law_bind, law_each_pure _ f _ hf, PMF.pure_bind, ← mean_ind_true, Gyre.Online.law_bind, mean_bind,
    lastC, valid, ← mean_ind_true, ← mean_mul_const]
  refine congrArg _ (funext fun b => ?_)
  rw [Gyre.Online.law_pure, mean_pure, ← ind_and]
  rfl

theorem far_one (H : Bytes → Out) (pk : PK) (A : Mat) (o : Bytes × Sig) (st : State) (j : Fin st.attempts.length) :
    law (do
      let r := st.attempts[j]
      if st.Opened j then pure True
      else match st.nonces[r.nonce]? with
        | some n => (¬ ·) <$> near (fixedHash H) pk A n.J r (maskImage A (r.P n.J)) o
        | none => pure True : Prog Empty (fun _ => Unit) Prop) =
      PMF.pure (st.Opened j ∨ cHyb H pk A 0 j st.attempts[j] st.nonces[st.attempts[j].nonce]? o) := by
  simp only [cHyb, Nat.not_lt_zero, if_false, cNear]
  by_cases ho : st.Opened j
  · rw [if_pos ho, Gyre.Online.law_pure]
    exact congrArg PMF.pure (propext ⟨fun _ => Or.inl ho, fun _ => trivial⟩)
  · rw [if_neg ho]
    rcases st.nonces[st.attempts[j].nonce]? with _ | n
    · rw [Gyre.Online.law_pure]
      exact congrArg PMF.pure (propext ⟨fun _ => Or.inr trivial, fun _ => trivial⟩)
    · dsimp only
      rw [near_fixed, Gyre.Online.law_map, Gyre.Online.law_pure, PMF.pure_map]
      exact congrArg PMF.pure (propext ⟨fun h => Or.inr h, fun h => h.resolve_left ho⟩)

theorem test_one (H : Bytes → Out) (pk : PK) (A : Mat) (τ : ℕ) (o : Bytes × Sig) (st : State) (j : Fin st.attempts.length) :
    law (do
      let r := st.attempts[j]
      if st.Opened j then pure True
      else if (j : ℕ) < τ then pure (¬ (r.rel.isSome ∧ r.msg = o.1 ∧ r.sig = some o.2))
      else if (j : ℕ) = τ then pure True
      else match st.nonces[r.nonce]? with
        | some n => (¬ ·) <$> near (fixedHash H) pk A n.J r (maskImage A (r.P n.J)) o
        | none => pure True : Prog Empty (fun _ => Unit) Prop) =
      PMF.pure (st.Opened j ∨ cTest H pk A τ j st.attempts[j] st.nonces[st.attempts[j].nonce]? o) := by
  simp only [cTest]
  by_cases ho : st.Opened j
  · rw [if_pos ho, Gyre.Online.law_pure]
    exact congrArg PMF.pure (propext ⟨fun _ => Or.inl ho, fun _ => trivial⟩)
  rw [if_neg ho]
  by_cases h1 : (j : ℕ) < τ
  · rw [if_pos h1, if_pos h1, Gyre.Online.law_pure]
    exact congrArg PMF.pure (propext ⟨fun h => Or.inr h, fun h => h.resolve_left ho⟩)
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (j : ℕ) = τ
  · rw [if_pos h2, if_pos h2, Gyre.Online.law_pure]
    exact congrArg PMF.pure (propext ⟨fun _ => Or.inr trivial, fun _ => trivial⟩)
  rw [if_neg h2, if_neg h2]
  simp only [cNear]
  rcases st.nonces[st.attempts[j].nonce]? with _ | n
  · rw [Gyre.Online.law_pure]
    exact congrArg PMF.pure (propext ⟨fun _ => Or.inr trivial, fun _ => trivial⟩)
  · dsimp only
    rw [near_fixed, Gyre.Online.law_map, Gyre.Online.law_pure, PMF.pure_map]
    exact congrArg PMF.pure (propext ⟨fun h => Or.inr h, fun h => h.resolve_left ho⟩)

/-- The tests read of the nonces only their hidden piece's name, whether they are spent, and their newest attempt. -/
theorem lastC_alike (H : Bytes → Out) (pk : PK) (c : ℕ → Clear) (hc : ∀ j r n n' o, Option.map NonceRec.J n = Option.map NonceRec.J n' →
      c j r n o = c j r n' o) (o : Bytes × Sig) (st : State) (l : List NonceRec) (hl : NoncesAlike l st.nonces) :
    lastC H pk c o { st with nonces := l } = lastC H pk c o st := by
  have key (i : ℕ) : (l[i]?).map (fun r => (r.J, r.spent, r.last)) = (st.nonces[i]?).map fun r => (r.J, r.spent, r.last) := by
    rw [← List.getElem?_map, ← List.getElem?_map, hl]
  have op (j : ℕ) : ({ st with nonces := l } : State).Opened j ↔ st.Opened j := by
    unfold State.Opened
    simp only
    constructor
    · rintro ⟨r, hr, n, hn, hs, hla⟩
      have := key r.nonce
      rw [hn] at this
      rcases e : st.nonces[r.nonce]? with _ | n'
      · rw [e] at this; cases this
      · rw [e] at this
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        exact ⟨r, hr, n', Option.mem_def.2 e, this.2.1 ▸ hs, this.2.2 ▸ hla⟩
    · rintro ⟨r, hr, n, hn, hs, hla⟩
      have := key r.nonce
      rw [hn] at this
      rcases e : l[r.nonce]? with _ | n'
      · rw [e] at this; cases this
      · rw [e] at this
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        exact ⟨r, hr, n', Option.mem_def.2 e, this.2.1.symm ▸ hs, this.2.2.symm ▸ hla⟩
  have jj (i : ℕ) : (l[i]?).map NonceRec.J = (st.nonces[i]?).map NonceRec.J := by
    have := congrArg (Option.map Prod.fst) (key i)
    simpa only [Option.map_map, Function.comp_def] using this
  unfold lastC clearAll
  refine congrArg _ (ind_congr ?_)
  simp only
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => or_congr (op j) ?_
  exact iff_of_eq (hc _ _ _ _ _ (jj _))

/-! ## The games as runs whose attempts draw at their message -/

theorem cNear_alike (H : Bytes → Out) (pk : PK) (A : Mat) (r : AttemptRec) (n n' : Option NonceRec) (o : Bytes × Sig)
    (h : Option.map NonceRec.J n = Option.map NonceRec.J n') : cNear H pk A r n o = cNear H pk A r n' o := by
  rcases n with _ | n <;> rcases n' with _ | n'
  · rfl
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    simp only [cNear, h]

theorem cHyb_alike (H : Bytes → Out) (pk : PK) (A : Mat) (k j : ℕ) (r : AttemptRec) (n n' : Option NonceRec)
    (o : Bytes × Sig) (h : Option.map NonceRec.J n = Option.map NonceRec.J n') :
    cHyb H pk A k j r n o = cHyb H pk A k j r n' o := by
  unfold cHyb; split_ifs
  · rfl
  · exact cNear_alike H pk A r n n' o h

theorem cTest_alike (H : Bytes → Out) (pk : PK) (A : Mat) (τ j : ℕ) (r : AttemptRec) (n n' : Option NonceRec)
    (o : Bytes × Sig) (h : Option.map NonceRec.J n = Option.map NonceRec.J n') :
    cTest H pk A τ j r n o = cTest H pk A τ j r n' o := by
  unfold cTest; split_ifs
  · rfl
  · rfl
  · exact cNear_alike H pk A r n n' o h

section Games
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : Forger (.plain H expandA))

/-- The strong win, with the tests `c`, of the run whose attempts have the bodies `F`. -/
def runWinS (F : Body) (c : ℕ → Clear) (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  val H (pkOf a s) (lazy F) (lastC H (pkOf a s) c) (B (a, image a.2 s)) State.empty

theorem runWinS_le_one (F : Body) (c : ℕ → Clear) (a : Rho × Mat) (s : Pair) : runWinS H expandA B F c a s ≤ 1 :=
  val_le_one H _ _ (fun o t => lastC_le_one H _ c o t) _ _

theorem strong_run {N : ℕ} (hN : Starts _ B N) (a : Rho × Mat) (s : Pair) (F : Body) (c : ℕ → Clear)
    (hc : ∀ j r n n' o, Option.map NonceRec.J n = Option.map NonceRec.J n' → c j r n o = c j r n' o)
    (fin : (Bytes × Sig) × State → Prog Empty (fun _ => Unit) Prop)
    (hfin : ∀ o st, law (fin (o, st)) True = lastC H (pkOf a s) c o st) :
    law (runOf (.plain H expandA) B a s (eager N F) >>= fin) True = runWinS H expandA B F c a s := by
  rw [← mean_ind_true, runOf_law]
  simp only [mean_ind_true]
  refine (mean_congr _ fun r _ => hfin r.1 r.2).trans ?_
  exact (capAll H _ F _ N (B (a, image a.2 s)) (hN _)).trans
    (defers H _ F _ (fun o st l hl => lastC_alike H _ c hc o st l hl) _)

theorem far_eq_last {N} (hN : Starts _ B N) :
    (World.plain H expandA).Pr (detachedFar (.plain H expandA) N B) =
      (Gyre.Online.overKeys expandA fun a s => runWinS H expandA B (realBody H a.2 s) (cHyb H (pkOf a s) a.2 0) a s).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  refine (strong_run H expandA B hN (rho, expandA rho) s (realBody H (expandA rho) s) _
    (fun j r n n' o h => cHyb_alike H _ _ 0 j r n n' o h) _ fun o st => ?_)
  exact law_last H _ _ o st _ fun j => far_one H _ _ o st j

theorem strongTest_answer (N τ : ℕ) (a : Rho × Mat) (s : Pair) (b : Vec 6 Fq) :
    (fun j J X prev P msg mu => do
      let X ← refresh (Q := Empty) (R := fun _ => Unit) N J X prev
      if j < τ then pure (X, P, ← simulated (fixedHash H) L a.2 (image a.2 s) J X P (Stock.sign (fixedHash H) 55 L a s msg) mu,
        false)
      else if j = τ then (X, P, ·) <$> probe (fixedHash H) true a.2 s b J X P mu
      else do
        let p ← sample (unif AttemptPiece)
        pure (X, update P J p, ← settle (fixedHash H) a.2 s J X (update P J p) mu, false) : Ans) =
      eager N (testBody H L τ a s b) := maskTest_answer H L N τ a s b

theorem strongTest_eq {N} (hN : Starts _ B N) (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    law (strongMaskTest (.plain H expandA) L N B τ a b) True =
      mean Stock.key fun s => runWinS H expandA B (testBody H L τ a s b) (cTest H (pkOf a s) a.2 τ) a s := by
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_)))
  rw [mean_ind_true, ← strong_run H expandA B hN a s _ _ (fun j r n n' o h => cTest_alike H _ _ τ j r n n' o h)
    (fun x => do
      let clear ← each x.2.attempts.length fun j => do
        let r := x.2.attempts[j]
        if x.2.Opened j then pure True
        else if (j : ℕ) < τ then pure (¬ (r.rel.isSome ∧ r.msg = x.1.1 ∧ r.sig = some x.1.2))
        else if (j : ℕ) = τ then pure True
        else match x.2.nonces[r.nonce]? with
          | some n => (¬ ·) <$> near (fixedHash H) (pkOf a s) a.2 n.J r (maskImage a.2 (r.P n.J)) x.1
          | none => pure True
      pure ((← accepts (fixedHash H) 55 (pkOf a s) x.1.1 x.1.2) ∧ (x.1.1, some x.1.2) ∉ x.2.log ∧ x.2.stopped = false ∧
        ∀ j, clear j))
    (fun o st => law_last H _ _ o st _ fun j => test_one H _ _ τ o st j), ← strongTest_answer]
  rfl
end Games

end Nunatak
