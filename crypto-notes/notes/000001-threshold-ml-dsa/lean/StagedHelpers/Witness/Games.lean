import StagedHelpers.Witness.Moves
import StagedHelpers.Witness.StepsPlay
import StagedHelpers.Witness.Lock
import Gyre.Online.Main
/-! # The game on messages can be played, won and lost

One player runs a batch with one nonce and one attempt, and hands a message to the honest signer. All its moves are served, and the message is then signed. With no bound on its work it
finds a signature that the stock verifier accepts. On another message this wins both games for sure. On the signed message it loses the ordinary game and wins the strong one.
A signature that fails loses both. The design's lock and a count of moves go with a forger that wins. The last part is the control for the threshold. -/
noncomputable section
namespace StagedHelpers.Witness
open Classical Finset Function Common Common.Hop Common.Regularity Nunatak StagedHelpers.Honest
open Nunatak.Protocol (Party Role Roles ModPair lackedBy lacking roleOf)
open scoped BigOperators
variable {L : Lock} {α β : Type}

/-! ## Forgers from players -/
/-- The forger that runs the player, and outputs `o` if no move was refused and a blank signature otherwise. -/
def forger (p : Play L α) (o : Key → Bytes × Sig) : Forger L :=
  ⟨Key, fun pk => pure (0, pk), fun pk => (fun r => r.elim ([], blank) fun _ => o pk) <$> p.run⟩
/-- The win, read on the end of a run. -/
def Wins (Γ : Setting) (H : Bytes → Out) (strong : Bool) (pk : Key) (o : Bytes × Sig) (B : Book L) (log : Log) : Prop :=
  Valid H pk o ∧ (if strong then (o.1, some o.2) ∉ log else ¬ B.Signed Γ o.1) ∨ B.slip
section Chance
variable {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop}
theorem env_pr_one (h : ∀ r ∈ (E.law p).support, r) : E.Pr p = 1 := by
  have e : E.law p True = 1 := by
    rw [← mean_ind_true]
    exact (mean_congr _ fun r hr => ind_pos (h r hr)).trans (mean_const _ 1)
  rw [Env.Pr, e, ENNReal.toReal_one]
theorem env_pr_zero (h : ∀ r ∈ (E.law p).support, ¬ r) : E.Pr p = 0 := by
  rw [Env.Pr, (PMF.apply_eq_zero_iff _ _).2 fun t => h True t trivial, ENNReal.toReal_zero]
end Chance
theorem accepts_code {Q : Type} {R : Q → Type} (H : Bytes → Out) (pk : Key) (o : Bytes × Sig) :
    accepts (fun x => (pure (H x) : Prog Q R Out)) 55 (.of pk.1 pk.2) o.1 o.2 = pure (Valid H pk o) := by
  obtain ⟨P, e, e'⟩ : ∃ P, accepts (LowerBounds.Exact.fixedHash H) 55 (.of pk.1 pk.2) o.1 o.2 = pure P ∧
    accepts (fun x => (pure (H x) : Prog Q R Out)) 55 (.of pk.1 pk.2) o.1 o.2 = pure P := ⟨_, rfl, rfl⟩
  rw [e', ← Prog.ret.inj (e.symm.trans (accepts_valid H pk o))]
section Wins
variable {Γ : Setting} {keep : Rule → Prop} {H : Bytes → Out} {E : Rho → Mat} {strong : Bool} {p : Play L α} {o : Key → Bytes × Sig}
/-- The event that a run ends in a win, with the key of the run. -/
theorem wins_eq : wins Γ keep H E strong (forger p o) = (((unif Rho).bind fun rho => Stock.key.bind fun s =>
    (outcome Γ keep H (rho, E rho) s fun _ => p).map fun y => let pk := ((rho, E rho), image (E rho) s)
      Wins Γ H strong pk (y.1.elim ([], blank) fun _ => o pk) y.2.1 y.2.2) True).toReal := by
  simp only [wins, Env.Pr, Env.law_sample_seq, outcome, ← Env.law_map]
  congr 4
  funext rho
  congr 1
  funext s
  congr 1
  simp only [run, forger, via_pure, pure_bind, serve_map, bind_map_left]
  rw [← bind_pure_comp]
  congr 1
  funext y
  erw [accepts_code H ((rho, E rho), image (E rho) s)]
  rfl
theorem wins_one (h : ∀ rho s, Gyre.Online.Short s → ∀ y ∈ (outcome Γ keep H (rho, E rho) s fun _ => p).support, let pk := ((rho, E rho), image (E rho) s)
    Wins Γ H strong pk (y.1.elim ([], blank) fun _ => o pk) y.2.1 y.2.2) : wins Γ keep H E strong (forger p o) = 1 := by
  rw [wins_eq, ← mean_ind_true, mean_congr _ (g' := fun _ => 1) fun r hr => ind_pos ?_, mean_const, ENNReal.toReal_one]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨rho, -, s, hs, y, hy, rfl⟩ := hr
  exact h rho s (Stock.key_short hs) y hy
theorem wins_zero (h : ∀ rho s, Gyre.Online.Short s → ∀ y ∈ (outcome Γ keep H (rho, E rho) s fun _ => p).support, let pk := ((rho, E rho), image (E rho) s)
    ¬ Wins Γ H strong pk (y.1.elim ([], blank) fun _ => o pk) y.2.1 y.2.2) : wins Γ keep H E strong (forger p o) = 0 := by
  rw [wins_eq, ← mean_ind_true, mean_congr _ (g' := fun _ => 0) fun r hr => ind_neg ?_, mean_const, ENNReal.toReal_zero]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨rho, -, s, hs, y, hy, rfl⟩ := hr
  exact h rho s (Stock.key_short hs) y hy
end Wins

/-! ## One batch and one message -/
/-- Helper 2 is corrupt, `S` has `T` signers of whom `j` alone is honest, the form is served, and one attempt may take a message. -/
structure Crew (Γ : Setting) (form : Form) (S : Finset ℕ) (j : ℕ) : Prop where
  (corrupt : Γ.corrupt = 2) (honest : Γ.honest S = {j}) (size : #S = Γ.T) (form : form ∈ Γ.forms) (cap : 1 ≤ Γ.cap)
theorem Cast.crew {Γ : Setting} {S : Finset ℕ} {j : ℕ} (h : Cast Γ S j) (form : Form) : Crew Γ form S j :=
  ⟨h.corrupt, h.honest, h.size, h.forms ▸ Set.mem_univ _, one_le_two.trans h.cap⟩
/-- The request for one nonce and one attempt. -/
def oneAttempt (form : Form) (S : Finset ℕ) : Batch L := request form S ⟨1, [(none, 0)]⟩ 0 default
/-- The player runs the batch and hands `msg` to signer `j`. -/
def taker (form : Form) (S : Finset ℕ) (j : ℕ) (msg : Bytes) : Play L Unit := do
  enrol S
  tell (.name 0 (oneAttempt form S))
  let _ ← prepare j 0 (oneAttempt form S) 0 0
  let _ ← start j (0, 0) msg
  pure ()
instance (form S j msg) : Sure (taker (L := L) form S j msg).run := by unfold taker; infer_instance
section Taker
variable {Γ : Setting} {form : Form} {S : Finset ℕ} {j : ℕ} (crew : Crew Γ form S j) (H : Bytes → Out)
include crew
/-- **All moves are served.** Each run ends with `msg` as the one signed message, an empty log and no false token. -/
theorem taker_served (a : Rho × Mat) (s : Pair) (msg : Bytes) : ∀ y ∈ (outcome Γ allRules H a s fun _ => taker (L := L) form S j msg).support,
    y.1 = some () ∧ (∀ m, y.2.1.Signed Γ m ↔ m = msg) ∧ y.2.2 = [] ∧ ¬ y.2.1.slip := by
  intro y hy
  obtain ⟨g, rfl⟩ := of_mem_outcome hy
  have mem : j ∈ S ∧ j ∉ Γ.bad := mem_honest.1 (crew.honest ▸ mem_singleton_self j)
  have few : #{i ∈ S | i ∈ Γ.bad} < Γ.T := crew.size ▸ card_lt_card (filter_ssubset.2 ⟨j, mem.1, mem.2⟩)
  refine Gives.enrol (c := ⟨Γ, allRules, H, a, s, g⟩) (j := j)
    (P := fun y => y.1 = some () ∧ (∀ m, y.2.1.Signed Γ m ↔ m = msg) ∧ y.2.2 = [] ∧ ¬ y.2.1.slip) few ?_
  refine .name rfl (by simp [oneAttempt, request, Plan.old]) ?_
  refine .prepareFor rfl crew.corrupt crew.honest crew.size ⟨crew.form, ⟨j, mem.1⟩, by simp, by simp, by simp, by simp [Plan.old]⟩ rfl (by simp [Plan.old]) ?_
  refine .start ⟨by simp [Local.accepted], by simp [oneAttempt, request], rfl, by simp [Local.accepted, nonceAt, oneAttempt, request, Plan.nonce], rfl, crew.cap⟩ ?_
  refine .pure fun B log hB => ⟨rfl, fun m => ?_, hB.quiet trivial, hB.calm⟩
  simp [Book.Signed, Book.All, pool_eq, hB.shelf, hB.tries, hB.took, Local.started, Local.accepted, oneAttempt, request, crew.honest, eq_comm]
variable (E : Rho → Mat)
/-- **The game can be played and won.** After `msg` is signed, the forger outputs a signature on another message `msg'`. -/
theorem winnable (strong : Bool) (msg msg' : Bytes) (h : msg' ≠ msg) :
    wins Γ allRules H E strong (forger (taker (L := L) form S j msg) fun pk => (msg', forgeryOn H pk msg')) = 1 :=
  wins_one fun rho s hs y hy => by
    obtain ⟨e1, e2, e3, -⟩ := taker_served crew H _ s msg y hy
    rw [e1, e3]
    exact .inl ⟨valid_forgeryOn H _ hs msg', by cases strong <;> simp [e2, h]⟩
/-- **A signed message counts.** A valid signature on the signed message loses the ordinary game, and wins the strong one since no attempt gave it. -/
theorem signed_message (msg : Bytes) : let A := forger (taker (L := L) form S j msg) fun pk => (msg, forgeryOn H pk msg)
    wins Γ allRules H E false A = 0 ∧ wins Γ allRules H E true A = 1 := by
  refine ⟨wins_zero fun rho s hs y hy => ?_, wins_one fun rho s hs y hy => ?_⟩ <;> obtain ⟨e1, e2, e3, e4⟩ := taker_served crew H _ s msg y hy
  · simp [Wins, e1, e2, e4]
  · rw [e1, e3]
    exact .inl ⟨valid_forgeryOn H _ hs msg, by simp⟩
/-- **A signature that fails loses.** -/
theorem blank_loses (strong : Bool) (msg msg' : Bytes) : wins Γ allRules H E strong (forger (taker (L := L) form S j msg) fun _ => (msg', blank)) = 0 :=
  wins_zero fun rho s _ y hy => by
    obtain ⟨e1, -, -, e4⟩ := taker_served crew H _ s msg y hy
    rw [e1]
    exact fun h => h.elim (fun h => not_valid_blank H _ _ h.1) e4
end Taker

/-! ## The premises -/
section Counts
variable {Q ι : Type} {R : Q → Type} {o : Q → Bool}
theorem calls_bind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {a b : ℕ} (h : p.run.Calls o a) (h' : ∀ x, (f x).run.Calls o b) :
    (p >>= f).run.Calls o (a + b) := Prog.Calls.bind (p := p.run) h fun | some x => h' x | none => trivial
theorem calls_mapM {f : ι → OptionT (Prog Q R) α} {a : ℕ} (h : ∀ i, (f i).run.Calls o a) (l : List ι) : (l.mapM f).run.Calls o (l.length * a) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (calls_bind (h i) fun _ => calls_bind ih fun _ => Prog.Calls.pure _ 0).mono (by simp [Nat.succ_mul, add_comm])
end Counts
theorem taker_moves (form : Form) (S : Finset ℕ) (j : ℕ) (msg : Bytes) (o : Move L → Bool) (k : ℕ) (h : ∀ x, x.isHash = false → (o x).toNat ≤ k) :
    (taker form S j msg).run.Calls o ((2 * #S + 8) * k) := by
  have one (x : Move L) (hx : x.isHash = false) : (move x).Calls o k := (Prog.Calls.call x).mono (h x hx)
  have told (x : Move L) (hx : x.isHash = false) : (tell x).run.Calls o k := Prog.Calls.bind_le (one x hx) (fun _ => Prog.Calls.pure _ 0) le_rfl
  have last {γ : Type} (x : γ) : (pure x : Play L γ).run.Calls o 0 := trivial
  refine (calls_bind (calls_bind (calls_mapM (fun i => calls_bind (told (.list 0 i) rfl) fun _ => told (.list 1 i) rfl) _) fun _ => last _) fun _ =>
    calls_bind (told _ rfl) fun _ => calls_bind (calls_bind (one (.deal 0) rfl) fun _ => calls_bind (told _ rfl) fun _ => calls_bind (told _ rfl) fun _ =>
      calls_bind (told _ rfl) fun _ => calls_bind (one (.deliver 0 0) rfl) fun _ => calls_bind (one (.accept ..) rfl).map fun _ => last _) fun _ =>
    calls_bind (one (.start ..) rfl) fun _ => last _).mono ?_
  rw [length_toList]
  exact le_of_eq (by ring)
/-- The forger calls no oracle and makes `2 |S| + 8` moves. -/
theorem taker_calls (form : Form) (S : Finset ℕ) (j : ℕ) (msg : Bytes) (o : Key → Bytes × Sig) : (forger (taker (L := L) form S j msg) o).Calls 0 (2 * #S + 8) :=
  ⟨fun _ => trivial, fun _ => ⟨(taker_moves form S j msg _ 0 fun _ hx => by simp [hx]).map,
    ((taker_moves form S j msg (!·.isHash) 1 fun _ _ => Bool.toNat_le _).mono (mul_one _).le).map⟩⟩
/-- The setting with threshold `T` and one form, where all signers below `T` but signer 0 are corrupt. -/
def oneForm (T : ℕ) (form : Form) (N : ℕ) : Setting := ⟨T, {form}, 2, {i | 0 < i ∧ i < T}, N⟩
theorem crew_oneForm {T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) (form : Form) : Crew (oneForm T form N) form (range T) 0 :=
  ⟨rfl, by ext i; simp only [mem_honest, oneForm, mem_range, Set.mem_setOf, mem_singleton]; omega, card_range T, rfl, hN⟩
/-- **The premise on locks, a count of calls and a key that serves one form can be met** beside a forger that wins for sure, at each threshold, cap and form. -/
theorem premises (T N : ℕ) (hT : 1 ≤ T) (hN : 1 ≤ N) (form : Form) (H : Bytes → Out) (E : Rho → Mat) :
    ∃ A : Forger designLock, designLock.Ok (1 / q ^ 11) ∧ A.Calls 0 (2 * T + 8) ∧ (form ≠ .early → .early ∉ (oneForm T form N).forms) ∧
      ∀ strong, wins (oneForm T form N) allRules H E strong A = 1 :=
  ⟨forger (taker form (range T) 0 [0]) fun pk => ([], forgeryOn H pk []), designLock_ok, by simpa using taker_calls form (range T) 0 [0] _,
    fun h e => h (Set.mem_singleton_iff.1 e).symm, fun strong => winnable (crew_oneForm hT hN form) H E strong _ _ (by simp)⟩

section Vanish
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop}
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_seq (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_serve {p : Prog Q R α} (h : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_seq (k x s) fun r => ih r.1 (h r.1) r.2
theorem leaves_run {p : Prog Q R α} (h : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves P (Prod.fst <$> p.serve k s) :=
  leaves_bind (leaves_serve h k s) fun _ h => h
theorem pr_leaves (E : Env Q R) {p : Prog Q R Prop} (h : Leaves Not p) : E.Pr p = 0 := env_pr_zero E fun r hr => by
  obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_leaves h s y hy
end Vanish
/-- Some function in place of ExpandA meets the premise on the matrix. -/
theorem exists_expandA : ∃ E : Rho → Mat, (𝔼 rho, min 1 (7 / 4 * fine (E rho))) ≤ (2 : ℝ) ^ (-394 : ℝ) := by
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty Gyre.Online.small'
  refine ⟨fun _ => A, ?_⟩
  rw [expect_const univ_nonempty, Real.rpow_neg (by norm_num), ← one_div]
  exact_mod_cast hA

/-! ## The threshold -/
/-- The player lists `S`, names a request on the streams `σ` with no attempt, and adds the known streams to the dealer's correction of `s₁`. -/
def reader (form : Form) (S : Finset ℕ) (σ : Seeds L) : Play L (Vec 5 Fq) := do
  enrol S
  tell (.name 0 (request form S ⟨0, []⟩ 0 σ))
  let rows ← deal 0
  pure (rows.s + σ.total S 0 (·.s) + σ.total S 1 (·.s))
instance (form S σ) : Sure (reader (L := L) form S σ).run := by unfold reader; infer_instance
/-- **The threshold.** If helpers serve fewer than `T` signers, a set of corrupt signers reads `s₁` from one message of the dealer. With all rules kept the dealer refuses. -/
theorem threshold (Γ : Setting) (form : Form) (S : Finset ℕ) (σ : Seeds L) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hc : Γ.corrupt = 2) (hf : form ∈ Γ.forms)
    (hS : S.Nonempty) (bad : ∀ i ∈ S, i ∈ Γ.bad) (few : #S < Γ.T) :
    (∀ y ∈ (outcome Γ (without [.threshold]) H a s fun _ => reader form S σ).support, y.1 = some (modq s.1)) ∧
      ∀ y ∈ (outcome Γ allRules H a s fun _ => reader form S σ).support, y.1 = none := by
  have few' : #{i ∈ S | i ∈ Γ.bad} < Γ.T := (card_filter_le ..).trans_lt few
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨g, rfl⟩ := of_mem_outcome hy
  · refine Gives.enrol (c := ⟨Γ, _, H, a, s, g⟩) (j := 0) (P := fun y => y.1 = some (modq s.1)) few' ?_
    refine .name rfl (by simp [request, Plan.old]) ?_
    refine .deal rfl hc ⟨hf, hS, by simp, by simp, by simp, by simp [Plan.old]⟩ (by simp [without]) (.pure fun _ _ _ => congrArg some ?_)
    have e (K) : Seeds.total (Scene.seeds ⟨Γ, without [.threshold], H, a, s, g⟩ [(0, request form S ⟨0, []⟩ 0 σ)] 0) S K (·.s) = σ.total S K (·.s) :=
      sum_congr rfl fun i hi => by rw [Scene.seeds_eq]; simp [bad i hi, request]
    simp only [List.nil_append, Scene.rows, rowsOf, Rows.trim, batchAt_cons, sends, if_true]
    erw [sum_pair (by decide), e, e]
    simp [Scene.piece, hc, request, lacking]
    abel
  · refine Gives.enrol (c := ⟨Γ, _, H, a, s, g⟩) (j := 0) (P := fun y => y.1 = none) few' ?_
    exact .name rfl (by simp [request, Plan.old]) (.deal_no rfl (fun h => (h.2 trivial).not_gt few) fun _ _ _ => rfl)
/-- The premises of `threshold` can be met at each threshold from 2 on, by the `T - 1` corrupt signers of the setting in which `winnable` is played. -/
theorem threshold_met {T : ℕ} (hT : 2 ≤ T) (form : Form) (N : ℕ) : let Γ := oneForm T form N
    Γ.corrupt = 2 ∧ form ∈ Γ.forms ∧ (Ioo 0 T).Nonempty ∧ (∀ i ∈ Ioo 0 T, i ∈ Γ.bad) ∧ #(Ioo 0 T) < Γ.T :=
  ⟨rfl, rfl, ⟨1, by simp; omega⟩, fun _ => mem_Ioo.1, by simp [oneForm]; omega⟩

end StagedHelpers.Witness
