import GyreHelped.Proof.Online.Run
/-! # Changing the hidden values of one attempt

The parties read the values of attempt `τ`, and its mask, only when it is opened. A change of those values commutes
with every other step, and once the attempt is open no step reads them again. -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

section Map
variable (τ : ℕ) (f : AttemptRec → AttemptRec)
/-- `f` applied to attempt `τ` alone. -/
def mapT (t : AttemptRec) : AttemptRec := if t.index = τ then f t else t
/-- The same for a nonce. -/
def mapR (r : NonceRec) : NonceRec := ⟨r.d, r.att.map (mapT τ f)⟩
/-- The same for a state. -/
def State.mapAt (s : State) : State := { s with nonces := s.nonces.map (mapR τ f) }
/-- `f` keeps the index, `μ`, the high bits and whether the attempt is opened, and commutes with opening it. -/
def Keeps : Prop := ∀ t : AttemptRec, (f t).index = t.index ∧ (f t).mu = t.mu ∧ (f t).opened = t.opened ∧
  (f t).shown.1.1 = t.shown.1.1 ∧ ∀ o, f { t with opened := o } = { f t with opened := o }
end Map

section MapLemmas
variable {τ : ℕ} {f : AttemptRec → AttemptRec}

theorem get_mapAt (s : State) (n : ℕ) : (s.mapAt τ f).nonces[n]? = (s.nonces[n]?).map (mapR τ f) := List.getElem?_map ..

theorem mapT_of_ne {t : AttemptRec} (h : t.index ≠ τ) : mapT τ f t = t := if_neg h

theorem mapT_index (hk : Keeps f) (t : AttemptRec) : (mapT τ f t).index = t.index := by
  unfold mapT; split_ifs; exacts [(hk t).1, rfl]
theorem mapT_opened (hk : Keeps f) (t : AttemptRec) : (mapT τ f t).opened = t.opened := by
  unfold mapT; split_ifs; exacts [(hk t).2.2.1, rfl]
theorem mapT_high (hk : Keeps f) (t : AttemptRec) : (mapT τ f t).shown.1.1 = t.shown.1.1 := by
  unfold mapT; split_ifs; exacts [(hk t).2.2.2.1, rfl]
theorem mapT_mu (hk : Keeps f) (t : AttemptRec) : (mapT τ f t).mu = t.mu := by
  unfold mapT; split_ifs; exacts [(hk t).2.1, rfl]
theorem mapT_open (hk : Keeps f) (t : AttemptRec) (o : Option (Vec 6 (ZMod 16))) :
    mapT τ f { t with opened := o } = { mapT τ f t with opened := o } := by
  unfold mapT
  by_cases h : t.index = τ
  · rw [if_pos h, if_pos h]; exact (hk t).2.2.2.2 o
  · rw [if_neg h, if_neg h]

theorem mapR_none_iff (r : NonceRec) (d : Vec 6 Fq) : mapR τ f r = ⟨d, none⟩ ↔ r = ⟨d, none⟩ := by
  obtain ⟨d', a⟩ := r
  cases a <;> simp [mapR]

theorem uniq_mapAt (hk : Keeps f) {s : State} (hs : s.Uniq) : (s.mapAt τ f).Uniq := by
  refine ⟨fun n r t hr ht => ?_, fun n n' r r' t t' hr ht hr' ht' he => ?_⟩
  · rw [get_mapAt] at hr
    obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨t0, h1, rfl⟩ := Option.map_eq_some_iff.1 ht
    rw [mapT_index hk]; exact hs.1 n r0 t0 h0 h1
  · rw [get_mapAt] at hr hr'
    obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨t0, h1, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨r0', h0', rfl⟩ := Option.map_eq_some_iff.1 hr'
    obtain ⟨t0', h1', rfl⟩ := Option.map_eq_some_iff.1 ht'
    rw [mapT_index hk, mapT_index hk] at he
    exact hs.2 n n' r0 r0' t0 t0' h0 h1 h0' h1' he

theorem mem_mapAt {s : State} {q : NonceRec} : q ∈ (s.mapAt τ f).nonces ↔ ∃ r ∈ s.nonces, mapR τ f r = q :=
  List.mem_map

theorem lied_mapAt (hk : Keeps f) (s : State) (j : ℕ) : (s.mapAt τ f).Lied j ↔ s.Lied j := by
  constructor
  · rintro ⟨q, hq, t, w, ht, hi, hw, hne⟩
    obtain ⟨r, hr, rfl⟩ := mem_mapAt.1 hq
    obtain ⟨t0, h1, rfl⟩ := Option.map_eq_some_iff.1 ht
    rw [mapT_index hk] at hi; rw [mapT_opened hk] at hw; rw [mapT_high hk] at hne
    exact ⟨r, hr, t0, w, h1, hi, hw, hne⟩
  · rintro ⟨r, hr, t, w, ht, hi, hw, hne⟩
    refine ⟨mapR τ f r, mem_mapAt.2 ⟨r, hr, rfl⟩, mapT τ f t, w, by simp [mapR, ht], ?_, ?_, ?_⟩
    · rw [mapT_index hk]; exact hi
    · rw [mapT_opened hk]; exact hw
    · rw [mapT_high hk]; exact hne

theorem told_mapAt (hk : Keeps f) (s : State) (j : ℕ) : (s.mapAt τ f).Told j ↔ s.Told j := by
  constructor
  · rintro ⟨q, hq, t, ht, hi, hw⟩
    obtain ⟨r, hr, rfl⟩ := mem_mapAt.1 hq
    obtain ⟨t0, h1, rfl⟩ := Option.map_eq_some_iff.1 ht
    rw [mapT_index hk] at hi; rw [mapT_opened hk, mapT_high hk] at hw
    exact ⟨r, hr, t0, h1, hi, hw⟩
  · rintro ⟨r, hr, t, ht, hi, hw⟩
    refine ⟨mapR τ f r, mem_mapAt.2 ⟨r, hr, rfl⟩, mapT τ f t, by simp [mapR, ht], ?_, ?_⟩
    · rw [mapT_index hk]; exact hi
    · rw [mapT_opened hk, mapT_high hk]; exact hw

theorem winsLied_mapAt (hk : Keeps f) (H : Bytes → Out) (pk : PK) (j : ℕ) (o : Bytes × Sig) (s : State) :
    winsLied H pk j o (s.mapAt τ f) = winsLied H pk j o s := by
  simp only [winsLied, wins, lied_mapAt hk]; rfl

theorem afterAttempt_mapAt {s : State} {n : ℕ} {d : Vec 6 Fq} {msg mu : Bytes} {y : Shown × Option Sig}
    (hc : τ < s.count) : (s.mapAt τ f).afterAttempt n d msg mu y = (s.afterAttempt n d msg mu y).mapAt τ f := by
  simp only [State.afterAttempt, State.mapAt, List.map_set]
  congr 2
  simp only [mapR, Option.map_some]
  rw [mapT_of_ne (show (⟨s.count, msg, mu, y.1, y.2, none⟩ : AttemptRec).index ≠ τ from Nat.ne_of_gt hc)]

theorem opened_mapAt (hk : Keeps f) {s : State} {n : ℕ} {d : Vec 6 Fq} {t : AttemptRec} {w1 : Vec 6 (ZMod 16)} :
    (s.mapAt τ f).opened n d (mapT τ f t) w1 = (s.opened n d t w1).mapAt τ f := by
  unfold State.opened State.mapAt
  simp only [List.map_set]
  congr 2
  show (⟨d, some { mapT τ f t with opened := some w1 }⟩ : NonceRec) = ⟨d, some (mapT τ f { t with opened := some w1 })⟩
  rw [mapT_open hk t (some w1)]
end MapLemmas

section Commute
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie) {τ : ℕ} {f : AttemptRec → AttemptRec}

theorem val_ret (last : Bytes × Sig → State → ℝ≥0∞) (o : Bytes × Sig) (s : State) :
    val H pk ans lie last (.ret o) s = last o s := by simp only [val, lawWith, mean_pure]
theorem val_draw (last : Bytes × Sig → State → ℝ≥0∞) {β : Type} (q : PMF β) (k : β → Run) (s : State) :
    val H pk ans lie last (.draw q k) s = mean q fun b => val H pk ans lie last (k b) s := by
  simp only [val, lawWith, mean_bind]
theorem val_ask (last : Bytes × Sig → State → ℝ≥0∞) (x : Empty ⊕ Ask) (k : Two (fun _ : Empty => Unit) Ask.Reply x → Run)
    (s : State) : val H pk ans lie last (.ask x k) s =
      mean (host H pk ans lie x s) fun r => val H pk ans lie last (k r.1) r.2 := by
  simp only [val, lawWith, mean_bind]

/-- A step that opens no unopened attempt `τ` commutes with a change of attempt `τ`. -/
theorem host_mapAt (hk : Keeps f) (x : Empty ⊕ Ask) (s : State) (hc : τ < s.count)
    (hx : ∀ n w1 d t, x = .inr (.reveal n w1) → s.nonces[n]? = some ⟨d, some t⟩ → t.opened = none → t.index ≠ τ) :
    host H pk ans lie x (s.mapAt τ f) = (host H pk ans lie x s).map fun r => (r.1, r.2.mapAt τ f) := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d =>
    rw [host_nonce, host_nonce, PMF.pure_map]
    congr 2
    simp only [State.mapAt, List.map_append, List.map_cons, List.map_nil]; rfl
  | attempt n msg =>
    by_cases hn : ∃ d, s.nonces[n]? = some ⟨d, none⟩
    · obtain ⟨d, hn⟩ := hn
      have hn' : (s.mapAt τ f).nonces[n]? = some ⟨d, none⟩ := by rw [get_mapAt, hn]; rfl
      rw [host_attempt H pk ans lie hn', host_attempt H pk ans lie hn, PMF.map_comp]
      refine congrArg₂ PMF.map (funext fun y => ?_) rfl
      simp only [Function.comp]
      rw [afterAttempt_mapAt hc]
    · have hn' : ∀ d, (s.mapAt τ f).nonces[n]? ≠ some ⟨d, none⟩ := fun d e => by
        rw [get_mapAt] at e
        obtain ⟨r, hr, e'⟩ := Option.map_eq_some_iff.1 e
        exact hn ⟨d, hr.trans (congrArg some ((mapR_none_iff r d).1 e'))⟩
      rw [host_attempt_none H pk ans lie hn', host_attempt_none H pk ans lie (fun d e => hn ⟨d, e⟩), PMF.pure_map]
  | reveal n w1 =>
    by_cases hn : ∃ d t, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d, t, hn, ho⟩ := hn
      have hi := hx n w1 d t rfl hn ho
      have hn' : (s.mapAt τ f).nonces[n]? = some ⟨d, some t⟩ := by
        rw [get_mapAt, hn]; simp only [Option.map_some, mapR, mapT_of_ne hi]
      by_cases hw : w1 = t.shown.1.1
      · rw [host_reveal_true H pk ans lie hn' ho hw, host_reveal_true H pk ans lie hn ho hw, PMF.pure_map]
        congr 2
        rw [← opened_mapAt hk, mapT_of_ne hi]
      · rw [host_reveal_false H pk ans lie hn' ho hw, host_reveal_false H pk ans lie hn ho hw, PMF.map_comp]
        refine congrArg₂ PMF.map (funext fun o => ?_) rfl
        simp only [Function.comp]
        rw [← opened_mapAt hk, mapT_of_ne hi]
    · have hn1 : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ hn
        | some w => rfl
      have hn2 : ∀ d t, (s.mapAt τ f).nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        rw [get_mapAt] at e
        obtain ⟨r, hr, e'⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨d0, a⟩ := r
        cases a with
        | none => simp [mapR] at e'
        | some t0 =>
          simp only [mapR, Option.map_some, NonceRec.mk.injEq, Option.some.injEq] at e'
          obtain ⟨rfl, rfl⟩ := e'
          rw [mapT_opened hk]; exact hn1 d0 t0 hr
      rw [host_reveal_none H pk ans lie hn2, host_reveal_none H pk ans lie hn1, PMF.pure_map]

/-- Attempt `τ` exists or is past, and is not open to be opened. -/
def Shut (τ : ℕ) (s : State) : Prop :=
  τ < s.count ∧ ∀ (n : ℕ) (d : Vec 6 Fq) (t : AttemptRec), s.nonces[n]? = some ⟨d, some t⟩ → t.index = τ →
    t.opened.isSome

theorem host_count (x : Empty ⊕ Ask) (s : State) : ∀ r ∈ (host H pk ans lie x s).support, s.count ≤ r.2.count := by
  intro r hr
  rcases host_cases H pk ans lie x s r hr with e | ⟨d, e⟩ | ⟨n, d, msg, mu, y, hn, e⟩ | ⟨n, d, t0, w1, hn, ho', e⟩ <;>
    rw [e] <;> first | exact le_rfl | exact Nat.le_succ _

theorem host_shut (x : Empty ⊕ Ask) (s : State) (hs : Shut τ s) : ∀ r ∈ (host H pk ans lie x s).support, Shut τ r.2 := by
  intro r hr
  refine ⟨lt_of_lt_of_le hs.1 (host_count H pk ans lie x s r hr), ?_⟩
  obtain ⟨hc, h⟩ := hs
  rcases host_cases H pk ans lie x s r hr with e | ⟨d, e⟩ | ⟨n, d, msg, mu, y, hn, e⟩ | ⟨n, d, t0, w1, hn, ho', e⟩ <;>
    rw [e]
  · exact h
  · intro i d' t hi ht
    rcases get_append hi with ⟨-, e'⟩ | hi
    · simp at e'
    · exact h i d' t hi ht
  · intro i d' t hi ht
    rcases get_set hi with ⟨-, e'⟩ | ⟨-, hi⟩
    · simp only [NonceRec.mk.injEq, Option.some.injEq] at e'
      obtain ⟨-, rfl⟩ := e'
      exact absurd ht (Nat.ne_of_gt hc)
    · exact h i d' t hi ht
  · intro i d' t hi ht
    rcases get_set hi with ⟨-, e'⟩ | ⟨-, hi⟩
    · simp only [NonceRec.mk.injEq, Option.some.injEq] at e'
      obtain ⟨-, rfl⟩ := e'
      rfl
    · exact h i d' t hi ht

/-- Once attempt `τ` cannot be opened, no step reads a change of it. -/
theorem val_mapAt_shut (hk : Keeps f) {last : Bytes × Sig → State → ℝ≥0∞} (hl : ∀ o s, last o (s.mapAt τ f) = last o s)
    (p : Run) (s : State) (hs : Shut τ s) : val H pk ans lie last p (s.mapAt τ f) = val H pk ans lie last p s := by
  induction p generalizing s with
  | ret o => rw [val_ret, val_ret, hl]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    rw [val_ask, val_ask, host_mapAt H pk ans lie hk x s hs.1 fun n w1 d t _ hn ho hi => by
      have := hs.2 n d t hn hi; rw [ho] at this; exact absurd this (by simp), mean_map]
    exact mean_congr _ fun r hr => ih r.1 r.2 (host_shut H pk ans lie x s hs r hr)

/-- Once attempt `τ` cannot be opened, the answer to its false openings is never read. -/
theorem val_lie_shut {lie' : Lie} (hl : ∀ j, j ≠ τ → lie j = lie' j) (last : Bytes × Sig → State → ℝ≥0∞) (p : Run)
    (s : State) (hs : Shut τ s) : val H pk ans lie last p s = val H pk ans lie' last p s := by
  unfold val
  rw [lawWith_congr (h' := host H pk ans lie') (Inv := Shut τ) (fun x t ht => host_lie_congr H pk ans x t
    fun n w1 d t' _ hn ho _ => hl _ fun hi => by
      have := ht.2 n d t' hn hi; rw [ho] at this; exact absurd this (by simp))
    (fun x t ht r hr => host_shut H pk ans lie x t ht r hr) p hs]

/-- The parties read the answers to attempts only at the count. -/
theorem host_ans_congr {ans' : Ans} (x : Empty ⊕ Ask) (s : State) (h : ans s.count = ans' s.count) :
    host H pk ans lie x s = host H pk ans' lie x s := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d => rw [host_nonce, host_nonce]
  | attempt n msg =>
    by_cases hn : ∃ d, s.nonces[n]? = some ⟨d, none⟩
    · obtain ⟨d, hn⟩ := hn; rw [host_attempt H pk ans lie hn, host_attempt H pk ans' lie hn, h]
    · rw [host_attempt_none H pk ans lie (fun d e => hn ⟨d, e⟩), host_attempt_none H pk ans' lie (fun d e => hn ⟨d, e⟩)]
  | reveal n w1 =>
    by_cases hn : ∃ d t, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d, t, hn, ho⟩ := hn
      by_cases hw : w1 = t.shown.1.1
      · rw [host_reveal_true H pk ans lie hn ho hw, host_reveal_true H pk ans' lie hn ho hw]
      · rw [host_reveal_false H pk ans lie hn ho hw, host_reveal_false H pk ans' lie hn ho hw]
    · have hn' : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ hn
        | some w => rfl
      rw [host_reveal_none H pk ans lie hn', host_reveal_none H pk ans' lie hn']

/-- A run reads only the answers to attempts still to come. -/
theorem val_later {ans' : Ans} (last : Bytes × Sig → State → ℝ≥0∞) (p : Run) (s : State)
    (h : ∀ j, s.count ≤ j → ans j = ans' j) : val H pk ans lie last p s = val H pk ans' lie last p s := by
  unfold val
  rw [lawWith_congr (h' := host H pk ans' lie) (Inv := fun t => s.count ≤ t.count)
    (fun x t ht => host_ans_congr H pk ans lie x t (h _ ht))
    (fun x t ht r hr => le_trans ht (host_count H pk ans lie x t r hr)) p le_rfl]
end Commute

end GyreHelped.Online
