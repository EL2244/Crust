import ExactSeeds.Statement.Further
import ExactSeeds.Proof.Detach
import ExactSeeds.Proof.ValuesExact
/-! # One attempt with no lie, step by step

Once the nonce is drawn, the result of an attempt with no lie and the record that it leaves are functions of the nonce. -/
noncomputable section
namespace ExactSeeds.Proof.NoLie
open Classical Online Further Detach
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_map law_sample)
open scoped ENNReal

/-! ## Any core -/
section Steps
variable {α β δ : Type} (S : Setting) (c : Core Empty (fun _ => Unit) δ) {st : State δ} {j : ℕ} {h h' : δ} {m : Bytes}

theorem mean_asked {σ : Type} (g : (x : Empty ⊕ Ask) → σ → PMF (Answer x × σ)) (x : Ask) (f : x.Reply → Asker β) (t : σ)
    (φ : β × σ → ℝ≥0∞) :
    mean (lawWith g (ask x >>= f) t) φ = mean (g (.inr x) t) fun r => mean (lawWith g (f r.1) r.2) φ := mean_bind _ _ _
theorem step_top {msg : Bytes} {w1 : Tops} (hr : st.attempts[j]? = some ⟨h, .ready, m⟩) (e : c.top h msg = pure (w1, h')) :
    step S c (.inr (.top j msg)) st = .pure (some w1, st.put j ⟨h', .topped, msg⟩ [(msg, none)]) := by
  simp only [step, host, hr, e]; exact law_pure _
theorem step_low {lie : Option Chal} {l : Option (Leak 6)} (hr : st.attempts[j]? = some ⟨h, .topped, m⟩)
    (e : c.low h lie = pure l) : step S c (.inr (.low j lie)) st = .pure (some l, st.put j ⟨h, .low l.isNone, m⟩) := by
  simp only [step, host, hr, e]; exact law_pure _
theorem step_nonce {b : Bool} {lie : Option Chal} {l : Option (Leak 5)} (hr : st.attempts[j]? = some ⟨h, .low b, m⟩)
    (e : c.nonce h b lie = pure l) :
    step S c (.inr (.nonce j lie)) st = .pure (some l, st.put j ⟨h, .nonce b l.isNone, m⟩) := by
  simp only [step, host, hr, e]; exact law_pure _
theorem step_window {b : Bool} {nm : Vec 6 ℤ} (hr : st.attempts[j]? = some ⟨h, .nonce true b, m⟩)
    (hn : ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023) :
    step S c (.inr (.window j nm)) st = (law (c.window h b nm)).map fun v => (some v, st.put j ⟨h, .opened b, m⟩) := by
  simp only [step, host, hr, if_pos hn]; exact law_map _ _
theorem step_release (hr : st.attempts[j]? = some ⟨h, .opened true, m⟩) : step S c (.inr (.release j)) st =
    .pure (some (c.release h), st.put j ⟨h, .closed, m⟩ ((c.release h).elim [] fun σ => [(m, some σ)])) := by
  simp only [step, host, hr]; exact law_pure _

/-- The steps after the attempt is made. -/
def rest (named : Vec 6 ℤ) (j : ℕ) (msg : Bytes) : Asker (Option Sig × Bool) := do
  let _ ← ask (.top j msg)
  if (← ask (.low j none)) ≠ some none then pure (none, true)
  else if (← ask (.nonce j none)) ≠ some none then pure (none, false)
  else do
    let _ ← ask (.window j named)
    pure ((← ask (.release j)).join, false)
theorem attemptOn_eq (named : Vec 6 ℤ) (j : ℕ) (old : Option ℕ) (msg : Bytes) :
    attemptOn named j old msg = ask (.attempt old) >>= fun _ => rest named j msg := rfl
/-- The result, from the answers of the two tests and the release. -/
def ending (l : Option (Leak 6)) (n : Option (Leak 5)) (o : Option Sig) : Option Sig × Bool :=
  if l ≠ none then (none, true) else if n ≠ none then (none, false) else (o, false)
/-- The last stage. -/
def lastStage (l : Option (Leak 6)) (n : Option (Leak 5)) : Stage :=
  if l ≠ none then .low false else if n ≠ none then .nonce true false else .closed
theorem lastStage_free {l : Option (Leak 6)} {n : Option (Leak 5)} {o : Option Sig} (e : (ending l n o).2 = true) :
    (lastStage l n).Free := by
  unfold ending at e; unfold lastStage
  split_ifs at e ⊢; trivial

theorem mean_rest {nm : Vec 6 ℤ} {msg : Bytes} {w1 : Tops} {l : Option (Leak 6)} {n : Option (Leak 5)}
    (hn : ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023) (hr : st.attempts[j]? = some ⟨h, .ready, m⟩)
    (e1 : c.top h msg = pure (w1, h')) (e2 : c.low h' none = pure l) (e3 : c.nonce h' true none = pure n)
    (φ : (Option Sig × Bool) × State δ → ℝ≥0∞) :
    mean (lawWith (step S c) (rest nm j msg) st) φ = φ (ending l n (c.release h'), st.put j ⟨h', lastStage l n, msg⟩
      (((ending l n (c.release h')).1.elim [] fun σ => [(msg, some σ)]) ++ [(msg, none)])) := by
  have hj := (List.getElem?_eq_some_iff.1 hr).1
  have get (r : Rec δ) (more : Log) := put_get st r hj more
  have put (r r' : Rec δ) (more more' : Log) : (st.put j r more).put j r' more' = st.put j r' (more' ++ more) := by
    simp [State.put]
  rw [rest, mean_asked, step_top S c hr e1, mean_pure, mean_asked, step_low S c (get _ _) e2, mean_pure, put]
  rcases l with _ | l
  · dsimp only [Option.isNone_none]
    rw [if_neg (not_not.2 rfl), mean_asked, step_nonce S c (get _ _) e3, mean_pure, put]
    rcases n with _ | n
    · dsimp only [Option.isNone_none]
      rw [if_neg (not_not.2 rfl), mean_asked, step_window S c (get _ _) hn, mean_map]
      simp only [put, mean_const]
      rw [mean_asked, step_release S c (get _ _), mean_pure, mean_lawWith_pure, put]
      rfl
    · rw [if_pos (by simp), mean_lawWith_pure]; rfl
  · rw [if_pos (by simp), mean_lawWith_pure]; rfl

/-- The kept part that the call names may be carried. -/
def Carries (st : State δ) (old : Option ℕ) (h : Option δ) : Prop :=
  match old, h with
  | none, none => True
  | some i, some h => S.carry ∧ ∃ g m, st.attempts[i]? = some ⟨h, g, m⟩ ∧ g.Free
  | _, _ => False
/-- The state with the carried attempt closed. -/
def shut (st : State δ) (old : Option ℕ) : State δ :=
  ⟨old.elim st.attempts fun i => st.attempts.modify i fun r => { r with stage := .closed }, st.log⟩
theorem shut_length (st : State δ) (old : Option ℕ) : (shut st old).attempts.length = st.attempts.length := by
  cases old <;> simp [shut]
theorem shut_get (st : State δ) {old : Option ℕ} {i : ℕ} (hi : some i ≠ old) : (shut st old).attempts[i]? = st.attempts[i]? := by
  rcases old with _ | k
  · rfl
  · exact List.getElem?_modify_ne _ _ fun e => hi (congrArg some e.symm)
theorem step_make {old : Option ℕ} {o : Option δ} (hc : Carries S st old o) : step S c (.inr (.attempt old)) st =
    (law (c.make st.attempts.length o)).map fun h => (some (), add (shut st old) h) := by
  rcases old with _ | i <;> rcases o with _ | h <;> try exact hc.elim
  · exact step_new S c st
  · obtain ⟨hc, g, m, e, f⟩ := hc
    rw [step_carry S c e ⟨hc, f⟩]
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 e
    have : st.put i ⟨h, .closed, m⟩ = shut st (some i) := by
      simp only [State.put, shut, Option.elim_some, List.nil_append, List.modify_eq_set_getElem?, List.getElem?_eq_getElem hi, e]
      rfl
    exact congrArg (fun z => PMF.map (fun h => (some (), add z h)) _) this
end Steps

/-! ## The true answers -/
variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (msg : Bytes)
/-- The digest of the message. -/
def muOf : Bytes := take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ msg))
theorem digest_fixed : (digest (fixedHash H) (.of a (image a.2 s)) msg : Plain Bytes) = pure (muOf H a s msg) := rfl
/-- The data of an attempt on the nonce `y` once it has taken the message. -/
def taken (y : Vec 5 ℤ) : Truth :=
  ⟨y, take 48 (H (muOf H a s msg ++ w1Encode (tops (a.2.app (modq y))))),
    sampleInBall (H (take 48 (H (muOf H a s msg ++ w1Encode (tops (a.2.app (modq y)))))))⟩
/-- All marks of the low part are 0. -/
def LowClear (h : Truth) : Prop := S.σ.low.Clear (leakW (a.2.app (modq h.y)) (scale h.c s.2))
/-- All marks of the nonce are 0. -/
def NonceClear (h : Truth) : Prop := S.σ.ClearY (leakY h.y (scale h.c s.1))
def lowAnswer (h : Truth) : Option (Leak 6) :=
  if LowClear S a s h then none else some (leakW (a.2.app (modq h.y)) (scale h.c s.2))
def nonceAnswer (h : Truth) : Option (Leak 5) := if NonceClear S s h then none else some (leakY h.y (scale h.c s.1))
/-- The result of an attempt with no lie on the nonce `y`. -/
def result (y : Vec 5 ℤ) : Option Sig × Bool := ending (lowAnswer S a s (taken H a s msg y))
  (nonceAnswer S s (taken H a s msg y)) ((real (fixedHash H) S a s).release (taken H a s msg y))
/-- The state after it. -/
def after (st : State Truth) (old : Option ℕ) (y : Vec 5 ℤ) : State Truth :=
  ⟨(shut st old).attempts ++ [⟨taken H a s msg y,
      lastStage (lowAnswer S a s (taken H a s msg y)) (nonceAnswer S s (taken H a s msg y)), msg⟩],
    ((result H S a s msg y).1.elim [] fun σ => [(msg, some σ)]) ++ (msg, none) :: st.log⟩

variable (mk : ℕ → Option Truth → Plain Truth)
theorem top_true (h : Truth) :
    (remake H S a s mk).top h msg = pure (tops (a.2.app (modq h.y)), taken H a s msg h.y) := by
  simp only [remake, real, digest, challengeOf, fixedHash, taken, muOf, LowerBounds.Exact.prog_pure_bind]
theorem low_true (h : Truth) : (remake H S a s mk).low h none = pure (lowAnswer S a s h) := by
  simp only [remake, real, true_and, Option.getD_none, lowAnswer, LowClear]
  exact congrArg pure (if_congr Iff.rfl rfl rfl)
theorem nonce_true (h : Truth) : (remake H S a s mk).nonce h true none = pure (nonceAnswer S s h) := by
  simp only [remake, real, true_and, Option.getD_none, nonceAnswer, NonceClear]
  exact congrArg pure (if_congr Iff.rfl rfl rfl)
theorem release_remake : (remake H S a s mk).release = (real (fixedHash H) S a s).release := by
  unfold remake; generalize real (fixedHash H) S a s = c; rfl

variable {S}
/-- **One attempt with no lie,** from any state in which its call for an attempt is taken. -/
theorem mean_attemptOn {nm : Vec 6 ℤ} (hn : ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023) {st : State Truth} {old : Option ℕ}
    {o : Option Truth} (hc : Carries S st old o) (φ : (Option Sig × Bool) × State Truth → ℝ≥0∞) :
    mean (lawWith (step S (remake H S a s mk)) (attemptOn nm st.attempts.length old msg) st) φ =
      mean (law (mk st.attempts.length o)) fun h => φ (result H S a s msg h.y, after H S a s msg st old h.y) := by
  rw [attemptOn_eq, mean_asked, step_make S _ hc, mean_map]
  refine congrArg _ (funext fun h => ?_)
  have hr : (add (shut st old) h).attempts[st.attempts.length]? = some ⟨h, .ready, []⟩ := by
    rw [← shut_length st old]; simp [add]
  rw [mean_rest S _ hn hr (top_true H S a s msg mk h) (low_true H S a s mk _) (nonce_true H S a s mk _), release_remake, ← result,
    ← shut_length st old]
  simp only [State.put, add, after, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

theorem after_length (st : State Truth) (old : Option ℕ) (y : Vec 5 ℤ) :
    (after H S a s msg st old y).attempts.length = st.attempts.length + 1 := by simp [after, shut_length]
theorem after_get {st : State Truth} {old : Option ℕ} {i : ℕ} (hi : i < st.attempts.length) (ho : some i ≠ old) (y : Vec 5 ℤ) :
    (after H S a s msg st old y).attempts[i]? = st.attempts[i]? := by
  rw [after, List.getElem?_append_left (by rwa [shut_length]), shut_get st ho]
theorem after_last (st : State Truth) (old : Option ℕ) {y : Vec 5 ℤ} (e : (result H S a s msg y).2 = true) :
    ∃ g m, (after H S a s msg st old y).attempts[st.attempts.length]? = some ⟨taken H a s msg y, g, m⟩ ∧ g.Free :=
  ⟨_, msg, by rw [← shut_length st old]; simp [after], lastStage_free e⟩
theorem result_free (y : Vec 5 ℤ) : (result H S a s msg y).2 = true ↔ ¬ LowClear S a s (taken H a s msg y) := by
  unfold result ending lowAnswer
  split_ifs <;> simp_all
theorem result_fst (y : Vec 5 ℤ) : (result H S a s msg y).1 =
    if LowClear S a s (taken H a s msg y) ∧ NonceClear S s (taken H a s msg y) then
      (real (fixedHash H) S a s).release (taken H a s msg y) else none := by
  unfold result ending lowAnswer nonceAnswer
  by_cases b : LowClear S a s (taken H a s msg y) <;> by_cases d : NonceClear S s (taken H a s msg y) <;> simp [b, d]
theorem release_true (h : Truth) (w : Vec 6 Fq) (hw : w = a.2.app (modq h.y)) : (real (fixedHash H) S a s).release h =
    if #{k | Hints (top (w k)) (scale h.c (low (image a.2 s)) k) (kappa (w k) + scale h.c s.2 k)} ≤ 55 then
      some (assemble a.2 (image a.2 s) (tops w) h.ct h.c (modq h.y + scale h.c (modq s.1))) else none := by
  subst hw; unfold real; dsimp only; congr 1
/-- The release of the game is the result of the steps on true values, under each gate in range. -/
theorem honest_result (k2 : size s.2 ≤ 4) (y : Vec 5 ℤ) {m : Vec 6 ℤ} (hm : ∀ k, 0 ≤ m k ∧ m k ≤ S.B) :
    honest (fixedHash H) S.σ S.B a.2 s (muOf H a s msg) y m = pure (result H S a s msg y).1 := by
  have e : (taken H a s msg y).y = y := by simp only [taken]
  rw [honest_fixed H S.σ a.2 _ y k2 hm rfl (ct := (taken H a s msg y).ct) (c := (taken H a s msg y).c)
    (by simp only [taken]) (by simp only [taken]), result_fst,
    release_true H a s _ (a.2.app (modq y)) (by rw [e]), ← ite_and, LowClear, NonceClear, e]
  refine congrArg pure (if_congr ?_ rfl rfl)
  rw [clear_iff, over_shift S.σ _ y (scale (taken H a s msg y).c s.2) 0 (scale (taken H a s msg y).c s.1) 0, and_assoc, and_assoc]
theorem gate_range {nm : Vec 6 ℤ} (hn : ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023) (m : Gate) (k) :
    0 ≤ ((m k).val : ℤ) + nm k ∧ ((m k).val : ℤ) + nm k ≤ S.B := by
  have := hn k; have := (m k).2; simp only [Setting.B]; push_cast; omega
end ExactSeeds.Proof.NoLie
