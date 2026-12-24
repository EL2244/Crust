import GyreHelped.Statement.Online
import Wrapped.Proof.Top
/-! # The online game with false replies as a recursion

With fixed functions in place of the hash and of ExpandA, each step of the parties has a distribution, and a run is the mean
of a final value over `lawWith`. This file gives each step in closed form, the invariant that attempts have distinct
indices below the count, and the fact that an opening at false high bits is never undone. -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

/-- A forger once it has its key, in a world of fixed functions. -/
abbrev Run := Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig)
/-- How attempts are answered, with no calls. -/
abbrev Ans := ℕ → Vec 6 Fq → Bytes → Prog Empty (fun _ => Unit) (Shown × Option Sig)
/-- How openings at false high bits are answered, with no calls. -/
abbrev Lie := ℕ → View → (Fin 256 → ℤ) → (Fin 256 → ℤ) → Prog Empty (fun _ => Unit) (Vec 5 Fq × Vec 6 Fq)

/-- The parties as a host whose answers are distributions. -/
def host (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie) (x : Empty ⊕ Ask) (st : State) :
    PMF (Two (fun _ : Empty => Unit) Ask.Reply x × State) :=
  law (parties (fun y => call y) H pk ans lie x st)
/-- The mean of `last` at the end of a run from the state `st`. -/
def val (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie) (last : Bytes × Sig → State → ℝ≥0∞) (p : Run) (st : State) :
    ℝ≥0∞ :=
  mean (lawWith (host H pk ans lie) p st) fun r => last r.1 r.2
/-- The win at the end of a run. -/
def wins (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  Wrapped.valid H pk o * ind (o.1 ∉ st.log)
/-- The win together with an opening of attempt `τ` at false high bits. -/
def winsLied (H : Bytes → Out) (pk : PK) (τ : ℕ) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  wins H pk o st * ind (st.Lied τ)
/-- The win with no opening of attempt `τ` at false high bits. -/
def winsNot (H : Bytes → Out) (pk : PK) (τ : ℕ) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  wins H pk o st * ind (¬ st.Lied τ)

section Laws
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie)

theorem serve_law {β : Type} (fin : (Bytes × Sig) × State → Prog Empty (fun _ => Unit) β) (φ : β → ℝ≥0∞) (p : Run)
    (st : State) : mean (law ((p.serve (parties (fun y => call y) H pk ans lie) st) >>= fin)) φ =
      mean (lawWith (host H pk ans lie) p st) fun r => mean (law (fin r)) φ := by
  induction p generalizing st with
  | ret o => simp only [Prog.serve, lawWith, mean_pure]; rfl
  | draw q k ih =>
    refine (congrArg (mean · φ) (Gyre.Online.law_draw q _)).trans ?_
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [Prog.serve, bind_eq, Law.bind_assoc]
    rw [Gyre.Online.law_bind', mean_bind]
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem wins_le_one (o : Bytes × Sig) (st : State) : wins H pk o st ≤ 1 :=
  mul_le_one' (Wrapped.Prep.valid_le_one H pk o) (ind_le_one _)
theorem winsLied_le_one (τ : ℕ) (o : Bytes × Sig) (st : State) : winsLied H pk τ o st ≤ 1 :=
  mul_le_one' (wins_le_one H pk o st) (ind_le_one _)
theorem winsNot_le_one (τ : ℕ) (o : Bytes × Sig) (st : State) : winsNot H pk τ o st ≤ 1 :=
  mul_le_one' (wins_le_one H pk o st) (ind_le_one _)
theorem wins_split (τ : ℕ) (o : Bytes × Sig) (st : State) : wins H pk o st = winsLied H pk τ o st + winsNot H pk τ o st := by
  unfold winsLied winsNot
  by_cases h : st.Lied τ <;> simp [h]
theorem val_le_one {last : Bytes × Sig → State → ℝ≥0∞} (h : ∀ o st, last o st ≤ 1) (p : Run) (st : State) :
    val H pk ans lie last p st ≤ 1 := mean_le_one _ fun r => h r.1 r.2
theorem val_add (f g : Bytes × Sig → State → ℝ≥0∞) (p : Run) (st : State) :
    val H pk ans lie (fun o t => f o t + g o t) p st = val H pk ans lie f p st + val H pk ans lie g p st :=
  mean_add _ _ _
end Laws

/-- The win of a run, as a distribution. -/
theorem law_Wins (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair) (r : (Bytes × Sig) × State) :
    law (Wins H expandA a s r) = (law (accepts (fixedHash H) 55 (PK.of a (image a.2 s)) r.1.1 r.1.2)).bind
      fun b => PMF.pure (b ∧ r.1.1 ∉ r.2.log) := by
  rw [show Wins H expandA a s r = (accepts (fixedHash H) 55 (PK.of a (image a.2 s)) r.1.1 r.1.2).bind
    fun b => .ret (b ∧ r.1.1 ∉ r.2.log) from rfl, Gyre.Online.law_bind']
  simp only [Gyre.Online.law_ret]

theorem mean_Wins (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair) (r : (Bytes × Sig) × State)
    (E : Prop) : mean (law (Wins H expandA a s r)) (fun w => ind (w ∧ E)) =
      wins H (PK.of a (image a.2 s)) r.1 r.2 * ind E := by
  rw [law_Wins, mean_bind, wins, Wrapped.valid, ← mean_ind_true, ← mean_mul_const, ← mean_mul_const]
  refine congrArg _ (funext fun b => ?_)
  rw [mean_pure, ← ind_and, ← ind_and, and_assoc]

/-- The game, and each distinguisher, is the recursion `val` with its test at the end. -/
theorem game_law (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger H expandA) (a : Rho × Mat) (s : Pair) (ans : Ans)
    (lie : Lie) : law (run H expandA B a s ans lie >>= fun r => Wins H expandA a s r) True =
      val H (PK.of a (image a.2 s)) ans lie (wins H (PK.of a (image a.2 s))) (B (a, image a.2 s)) State.empty := by
  rw [← mean_ind_true]
  refine (serve_law H (PK.of a (image a.2 s)) ans lie _ ind (B (a, image a.2 s)) State.empty).trans ?_
  unfold val
  refine congrArg _ (funext fun r => ?_)
  have := mean_Wins H expandA a s r True
  simp only [and_true, ind_true, mul_one] at this
  exact this

theorem test_law (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger H expandA) (a : Rho × Mat) (s : Pair) (ans : Ans)
    (lie : Lie) (τ : ℕ) : law (run H expandA B a s ans lie >>= fun r =>
      Wins H expandA a s r >>= fun w => pure (w ∧ r.2.Lied τ)) True =
      val H (PK.of a (image a.2 s)) ans lie (winsLied H (PK.of a (image a.2 s)) τ) (B (a, image a.2 s)) State.empty := by
  rw [← mean_ind_true]
  refine (serve_law H (PK.of a (image a.2 s)) ans lie _ ind (B (a, image a.2 s)) State.empty).trans ?_
  unfold val
  refine congrArg _ (funext fun r => ?_)
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (Wins H expandA a s r)
    fun w => .ret (w ∧ r.2.Lied τ))).trans ?_
  rw [mean_bind]
  simp only [Gyre.Online.law_ret, mean_pure]
  exact mean_Wins H expandA a s r _

/-! ## One step of the parties -/

/-- The state after an attempt on nonce `n` after `D`, on `msg` with `μ`, with the answer `x`. -/
def State.afterAttempt (s : State) (n : ℕ) (d : Vec 6 Fq) (msg mu : Bytes) (x : Shown × Option Sig) : State :=
  ⟨s.nonces.set n ⟨d, some ⟨s.count, msg, mu, x.1, x.2, none⟩⟩, s.count + 1, msg :: s.log⟩
/-- The state after the attempt `t` of nonce `n` is opened at `w₁`. -/
def State.opened (s : State) (n : ℕ) (d : Vec 6 Fq) (t : AttemptRec) (w1 : Vec 6 (ZMod 16)) : State :=
  { s with nonces := s.nonces.set n ⟨d, some { t with opened := some w1 }⟩ }

section Steps
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie)

theorem host_nonce (d : Vec 6 Fq) (s : State) :
    host H pk ans lie (.inr (.nonce d)) s = PMF.pure ((), { s with nonces := s.nonces ++ [⟨d, none⟩] }) := by
  simp only [host, parties]; exact Gyre.Online.law_pure _

theorem host_attempt {n : ℕ} {msg : Bytes} {s : State} {d : Vec 6 Fq} (h : s.nonces[n]? = some ⟨d, none⟩) :
    host H pk ans lie (.inr (.attempt n msg)) s = (law (ans s.count d (Gyre.Online.muOf H pk msg))).map fun x =>
      (some x.1.1.1, s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) x) := by
  simp only [host, parties, h]
  rw [show digest (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) pk msg = pure (Gyre.Online.muOf H pk msg)
    from rfl, pure_bind, Gyre.Online.law_bind]
  refine ext_mean fun g => ?_
  rw [mean_bind, mean_map]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨x, σ⟩ := x
  rw [Gyre.Online.law_pure, mean_pure]
  rfl

theorem host_attempt_none {n : ℕ} {msg : Bytes} {s : State} (h : ∀ d, s.nonces[n]? ≠ some ⟨d, none⟩) :
    host H pk ans lie (.inr (.attempt n msg)) s = PMF.pure (none, s) := by
  rcases e : s.nonces[n]? with _ | ⟨d, _ | t⟩
  · simp only [host, parties, e]; exact Gyre.Online.law_pure _
  · exact absurd e (h d)
  · simp only [host, parties, e]; exact Gyre.Online.law_pure _

theorem host_reveal_none {n : ℕ} {w1 : Vec 6 (ZMod 16)} {s : State}
    (h : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome) :
    host H pk ans lie (.inr (.reveal n w1)) s = PMF.pure (none, s) := by
  rcases e : s.nonces[n]? with _ | ⟨d, _ | t⟩
  · simp only [host, parties, e]; exact Gyre.Online.law_pure _
  · simp only [host, parties, e]; exact Gyre.Online.law_pure _
  · simp only [host, parties, e, h d t e, if_true]; exact Gyre.Online.law_pure _

theorem host_reveal_true {n : ℕ} {w1 : Vec 6 (ZMod 16)} {s : State} {d : Vec 6 Fq} {t : AttemptRec}
    (h : s.nonces[n]? = some ⟨d, some t⟩) (ho : t.opened = none) (hw : w1 = t.shown.1.1) :
    host H pk ans lie (.inr (.reveal n w1)) s = PMF.pure (some (t.shown.1.2, t.shown.2), s.opened n d t w1) := by
  simp only [host, parties, h, ho, Option.isSome_none, Bool.false_eq_true, if_false, hw, if_true]
  subst hw
  exact Gyre.Online.law_pure _

theorem host_reveal_false {n : ℕ} {w1 : Vec 6 (ZMod 16)} {s : State} {d : Vec 6 Fq} {t : AttemptRec}
    (h : s.nonces[n]? = some ⟨d, some t⟩) (ho : t.opened = none) (hw : w1 ≠ t.shown.1.1) :
    host H pk ans lie (.inr (.reveal n w1)) s =
      (law (lie t.index t.shown.1 (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1))).map fun o =>
        (some (o, none), s.opened n d t w1) := by
  simp only [host, parties, h, ho, Option.isSome_none, Bool.false_eq_true, if_false, hw]
  rw [Gyre.Online.law_bind]
  refine ext_mean fun g => ?_
  rw [mean_bind, mean_map]
  refine congrArg _ (funext fun o => ?_)
  rw [Gyre.Online.law_pure, mean_pure]
  rfl
end Steps

/-! ## What a step keeps -/

theorem get_set {α : Type} {l : List α} {n i : ℕ} {v r : α} (h : (l.set n v)[i]? = some r) :
    (i = n ∧ r = v) ∨ (i ≠ n ∧ l[i]? = some r) := by
  rw [List.getElem?_set] at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1.symm, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨Ne.symm h1, h⟩

theorem get_append {α : Type} {l : List α} {v r : α} {i : ℕ} (h : (l ++ [v])[i]? = some r) :
    (i = l.length ∧ r = v) ∨ l[i]? = some r := by
  rcases lt_trichotomy i l.length with hi | hi | hi
  · right; rwa [List.getElem?_append_left hi] at h
  · left; subst hi; rw [List.getElem?_concat_length] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_append_right hi.le, List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at h
    exact absurd h (by simp)

theorem mem_set_of {α : Type} {l : List α} {n : ℕ} {v r : α} (hr : r ∈ l) (hn : l[n]? ≠ some r) : r ∈ l.set n v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  refine List.mem_iff_getElem?.2 ⟨i, ?_⟩
  rw [List.getElem?_set_ne (fun e => hn (by rw [e]; exact hi))]
  exact hi

/-- A nonce whose attempt has been opened. -/
def Opened (q : NonceRec) : Prop := ∃ t w, q.att = some t ∧ t.opened = some w

section Keeps
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie)

/-- Each step leaves the state, adds a nonce, adds an attempt to a nonce that has none, or opens an attempt. -/
theorem host_cases (x : Empty ⊕ Ask) (s : State) : ∀ r ∈ (host H pk ans lie x s).support,
    r.2 = s ∨ (∃ d, r.2 = { s with nonces := s.nonces ++ [⟨d, none⟩] }) ∨
    (∃ n d msg mu y, s.nonces[n]? = some ⟨d, none⟩ ∧ r.2 = s.afterAttempt n d msg mu y) ∨
    (∃ n d t w1, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none ∧ r.2 = s.opened n d t w1) := by
  intro r hr
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d =>
    rw [host_nonce, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inr (Or.inl ⟨d, rfl⟩)
  | attempt n msg =>
    by_cases h : ∃ d, s.nonces[n]? = some ⟨d, none⟩
    · obtain ⟨d, h⟩ := h
      rw [host_attempt H pk ans lie h, PMF.mem_support_map_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr
      exact Or.inr (Or.inr (Or.inl ⟨n, d, msg, _, y, h, rfl⟩))
    · rw [host_attempt_none H pk ans lie (fun d e => h ⟨d, e⟩), PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact Or.inl rfl
  | reveal n w1 =>
    by_cases h : ∃ d t, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d, t, h, ho⟩ := h
      by_cases hw : w1 = t.shown.1.1
      · rw [host_reveal_true H pk ans lie h ho hw, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact Or.inr (Or.inr (Or.inr ⟨n, d, t, w1, h, ho, rfl⟩))
      · rw [host_reveal_false H pk ans lie h ho hw, PMF.mem_support_map_iff] at hr
        obtain ⟨o, -, rfl⟩ := hr
        exact Or.inr (Or.inr (Or.inr ⟨n, d, t, w1, h, ho, rfl⟩))
    · have hn : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ h
        | some w => rfl
      rw [host_reveal_none H pk ans lie hn, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact Or.inl rfl

/-- A nonce whose attempt is open stays. -/
theorem host_keeps (x : Empty ⊕ Ask) (s : State) : ∀ r ∈ (host H pk ans lie x s).support,
    ∀ q ∈ s.nonces, Opened q → q ∈ r.2.nonces := by
  intro r hr q hq ho
  obtain ⟨t, w, ht, hw⟩ := ho
  rcases host_cases H pk ans lie x s r hr with e | ⟨d, e⟩ | ⟨n, d, msg, mu, y, hn, e⟩ | ⟨n, d, t', w1, hn, ho', e⟩ <;>
    rw [e]
  · exact hq
  · exact List.mem_append_left _ hq
  · refine mem_set_of hq fun h' => ?_
    rw [hn] at h'; cases Option.some.inj h'; simp at ht
  · refine mem_set_of hq fun h' => ?_
    rw [hn] at h'; cases Option.some.inj h'; cases Option.some.inj ht; rw [ho'] at hw; exact absurd hw (by simp)

/-- An opening at false high bits is never undone. -/
theorem host_lied {τ : ℕ} (x : Empty ⊕ Ask) (s : State) (hs : s.Lied τ) : ∀ r ∈ (host H pk ans lie x s).support,
    r.2.Lied τ := by
  intro r hr
  obtain ⟨q, hq, t, w, ht, hi, hw, hne⟩ := hs
  exact ⟨q, host_keeps H pk ans lie x s r hr q hq ⟨t, w, ht, hw⟩, t, w, ht, hi, hw, hne⟩
end Keeps

/-! ## Distinct attempts, and an attempt opened at its own high bits -/

/-- Attempts have distinct indices below the count. -/
def State.Uniq (s : State) : Prop :=
  (∀ (n : ℕ) (r : NonceRec) (t : AttemptRec), s.nonces[n]? = some r → r.att = some t → t.index < s.count) ∧
  ∀ (n n' : ℕ) (r r' : NonceRec) (t t' : AttemptRec), s.nonces[n]? = some r → r.att = some t →
    s.nonces[n']? = some r' → r'.att = some t' → t.index = t'.index → n = n'
/-- Attempt `τ` was opened at its own high bits. -/
def State.Told (st : State) (τ : ℕ) : Prop :=
  ∃ r ∈ st.nonces, ∃ t, r.att = some t ∧ t.index = τ ∧ t.opened = some t.shown.1.1

theorem uniq_empty : State.empty.Uniq :=
  ⟨fun n r t h => by simp [State.empty] at h, fun n n' r r' t t' h => by simp [State.empty] at h⟩

theorem not_lied_of_told {s : State} {τ : ℕ} (hu : s.Uniq) (ht : s.Told τ) : ¬ s.Lied τ := by
  rintro ⟨q, hq, t, w, hqt, hi, hw, hne⟩
  obtain ⟨q', hq', t', hqt', hi', hw'⟩ := ht
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hq
  obtain ⟨n', hn'⟩ := List.mem_iff_getElem?.1 hq'
  have := hu.2 n n' q q' t t' hn hqt hn' hqt' (hi.trans hi'.symm)
  subst this
  rw [hn] at hn'; cases Option.some.inj hn'
  rw [hqt] at hqt'; cases Option.some.inj hqt'
  rw [hw] at hw'; exact hne (Option.some.inj hw')

theorem lied_opened {s : State} {n : ℕ} {d : Vec 6 Fq} {t : AttemptRec} {w1 : Vec 6 (ZMod 16)} {τ : ℕ}
    (h : s.nonces[n]? = some ⟨d, some t⟩) (hi : t.index = τ) (hw : w1 ≠ t.shown.1.1) : (s.opened n d t w1).Lied τ := by
  have hl : n < s.nonces.length := by
    by_contra c; rw [List.getElem?_eq_none (Nat.le_of_not_lt c)] at h; exact absurd h (by simp)
  exact ⟨_, List.mem_iff_getElem?.2 ⟨n, List.getElem?_set_self hl⟩, { t with opened := some w1 }, w1, rfl, hi, rfl, hw⟩

section Keeps2
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie)

theorem host_uniq (x : Empty ⊕ Ask) (s : State) (hs : s.Uniq) : ∀ r ∈ (host H pk ans lie x s).support, r.2.Uniq := by
  intro r hr
  obtain ⟨h1, h2⟩ := hs
  rcases host_cases H pk ans lie x s r hr with e | ⟨d, e⟩ | ⟨n, d, msg, mu, y, hn, e⟩ | ⟨n, d, t0, w1, hn, ho', e⟩ <;>
    rw [e]
  · exact ⟨h1, h2⟩
  · refine ⟨fun i q t hq ht => ?_, fun i i' q q' t t' hq ht hq' ht' he => ?_⟩
    · rcases get_append hq with ⟨-, rfl⟩ | hq
      · simp at ht
      · exact h1 i q t hq ht
    · rcases get_append hq with ⟨-, rfl⟩ | hq
      · simp at ht
      rcases get_append hq' with ⟨-, rfl⟩ | hq'
      · simp at ht'
      exact h2 i i' q q' t t' hq ht hq' ht' he
  · simp only [State.Uniq, State.afterAttempt]
    refine ⟨fun i q t hq ht => ?_, fun i i' q q' t t' hq ht hq' ht' he => ?_⟩
    · rcases get_set hq with ⟨-, rfl⟩ | ⟨-, hq⟩
      · cases Option.some.inj ht; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h1 i q t hq ht)
    · rcases get_set hq with ⟨hi, rfl⟩ | ⟨hi, hq⟩ <;> rcases get_set hq' with ⟨hi', rfl⟩ | ⟨hi', hq'⟩
      · exact hi.trans hi'.symm
      · cases Option.some.inj ht; have := h1 i' q' t' hq' ht'; dsimp only at he; omega
      · cases Option.some.inj ht'; have := h1 i q t hq ht; dsimp only at he; omega
      · exact h2 i i' q q' t t' hq ht hq' ht' he
  · simp only [State.Uniq, State.opened]
    refine ⟨fun i q t hq ht => ?_, fun i i' q q' t t' hq ht hq' ht' he => ?_⟩
    · rcases get_set hq with ⟨-, rfl⟩ | ⟨-, hq⟩
      · cases Option.some.inj ht; exact h1 n _ t0 hn rfl
      · exact h1 i q t hq ht
    · rcases get_set hq with ⟨hi, rfl⟩ | ⟨hi, hq⟩ <;> rcases get_set hq' with ⟨hi', rfl⟩ | ⟨hi', hq'⟩
      · exact hi.trans hi'.symm
      · cases Option.some.inj ht; exact hi.trans (h2 n i' _ q' t0 t' hn rfl hq' ht' he)
      · cases Option.some.inj ht'; exact (h2 i n q _ t t0 hq ht hn rfl he).trans hi'.symm
      · exact h2 i i' q q' t t' hq ht hq' ht' he

theorem host_told {τ : ℕ} (x : Empty ⊕ Ask) (s : State) (hs : s.Told τ) : ∀ r ∈ (host H pk ans lie x s).support,
    r.2.Told τ := by
  intro r hr
  obtain ⟨q, hq, t, ht, hi, hw⟩ := hs
  exact ⟨q, host_keeps H pk ans lie x s r hr q hq ⟨t, _, ht, hw⟩, t, ht, hi, hw⟩

/-- Once attempt `τ` is opened at its own high bits, it is never opened at false ones. -/
theorem val_told {τ : ℕ} (p : Run) {s : State} (hu : s.Uniq) (ht : s.Told τ) :
    val H pk ans lie (winsLied H pk τ) p s = 0 :=
  Nunatak.mean_lawWith_of_dead (Inv := State.Uniq) (Dead := fun s => s.Told τ ∧ s.Uniq)
    (fun x t hu' hd r hr => ⟨host_uniq H pk ans lie x t hu' r hr, host_told H pk ans lie x t hd.1 r hr,
      host_uniq H pk ans lie x t hu' r hr⟩)
    (fun r hd => by simp only [winsLied, not_lied_of_told hd.2 hd.1, ind_false, mul_zero]) p hu ⟨ht, hu⟩
end Keeps2

/-- The parties read the answer to false openings only at the attempt that is opened. -/
theorem host_lie_congr (H : Bytes → Out) (pk : PK) (ans : Ans) {lie lie' : Lie} (x : Empty ⊕ Ask) (s : State)
    (h : ∀ n w1 d t, x = .inr (.reveal n w1) → s.nonces[n]? = some ⟨d, some t⟩ → t.opened = none →
      w1 ≠ t.shown.1.1 → lie t.index = lie' t.index) : host H pk ans lie x s = host H pk ans lie' x s := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d => rw [host_nonce, host_nonce]
  | attempt n msg =>
    by_cases hn : ∃ d, s.nonces[n]? = some ⟨d, none⟩
    · obtain ⟨d, hn⟩ := hn; rw [host_attempt H pk ans lie hn, host_attempt H pk ans lie' hn]
    · rw [host_attempt_none H pk ans lie (fun d e => hn ⟨d, e⟩), host_attempt_none H pk ans lie' (fun d e => hn ⟨d, e⟩)]
  | reveal n w1 =>
    by_cases hn : ∃ d t, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d, t, hn, ho⟩ := hn
      by_cases hw : w1 = t.shown.1.1
      · rw [host_reveal_true H pk ans lie hn ho hw, host_reveal_true H pk ans lie' hn ho hw]
      · rw [host_reveal_false H pk ans lie hn ho hw, host_reveal_false H pk ans lie' hn ho hw,
          h n w1 d t rfl hn ho hw]
    · have hn' : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ hn
        | some w => rfl
      rw [host_reveal_none H pk ans lie hn', host_reveal_none H pk ans lie' hn']

/-- **Identical until a false opening of attempt `τ`.** Two answers to false openings that differ at attempt `τ` alone give
one chance of a win with no false opening of attempt `τ`. -/
theorem val_notLied (H : Bytes → Out) (pk : PK) (ans : Ans) {lie lie' : Lie} {τ : ℕ} (hl : ∀ j, j ≠ τ → lie j = lie' j)
    (p : Run) (s : State) : val H pk ans lie (winsNot H pk τ) p s = val H pk ans lie' (winsNot H pk τ) p s := by
  unfold val
  refine Nunatak.mean_lawWith_dead (Inv := fun _ => True) (Dead := fun s => s.Lied τ) (fun x s _ hd r hr => ?_)
    (fun x s _ hd => ⟨host_lied H pk ans lie x s hd, host_lied H pk ans lie' x s hd⟩)
    (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    (fun r hd => by simp only [winsNot, hd, not_true_eq_false, ind_false, mul_zero]) p trivial
  by_cases hx : ∃ n w1 d t, x = .inr (.reveal n w1) ∧ s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none ∧
      w1 ≠ t.shown.1.1 ∧ t.index = τ
  · obtain ⟨n, w1, d, t, rfl, hn, ho, hw, hi⟩ := hx
    rw [host_reveal_false H pk ans lie hn ho hw, host_reveal_false H pk ans lie' hn ho hw]
    have z (l : Lie) : ((law (l t.index t.shown.1 (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1))).map
        fun o => (some (o, none), s.opened n d t w1) : PMF _) r = 0 := by
      refine (PMF.apply_eq_zero_iff _ _).2 fun hm => ?_
      obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      exact hr (e ▸ lied_opened hn hi hw)
    rw [z, z]
  · rw [host_lie_congr H pk ans x s fun n w1 d t ex hn ho hw =>
      hl _ fun hi => hx ⟨n, w1, d, t, ex, hn, ho, hw, hi⟩]

end GyreHelped.Online
