import Nunatak.Engine.Proof.SimHop.Statement
import Common.Laws
/-! # Renaming commutes with signing

The proof of `SimHop.Rename`: the compact state that a renaming gives is read and written by each step of signing exactly
as the full state is, under the two numbers of the attempt. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol

variable {M : EtaMac}

/-! ## Lists -/

theorem getElem?_filterMap_of_isSome {α β : Type} {f : α → Option β} {l : List α} (h : ∀ x ∈ l, (f x).isSome)
    (i : ℕ) : (l.filterMap f)[i]? = l[i]?.bind f := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    rw [List.filterMap_cons, hy]
    cases i with
    | zero => simp [hy]
    | succ i => simpa using ih (fun x hx => h x (by simp [hx])) i

theorem idxOf?_eq_some_iff_of_nodup {l : List ℕ} (hl : l.Nodup) {i x : ℕ} : l.idxOf? x = some i ↔ l[i]? = some x := by
  rw [List.idxOf?_eq_some_iff, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h, e, -⟩; exact ⟨h, e⟩
  · rintro ⟨h, e⟩
    refine ⟨h, e, fun j hj e' => ?_⟩
    have := (hl.getElem_inj_iff).1 (e'.trans e.symm)
    omega

theorem getElem?_idxOf {l : List ℕ} {x : ℕ} (hx : x ∈ l) : l[l.idxOf x]? = some x := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]

theorem idxOf_eq_iff_of_nodup {l : List ℕ} (hl : l.Nodup) {i k x : ℕ} (hi : l[i]? = some k) (hx : x ∈ l) :
    l.idxOf x = i ↔ x = k := by
  have h1 := getElem?_idxOf hx
  constructor
  · rintro rfl; rw [hi] at h1; exact (Option.some.inj h1).symm
  · rintro rfl
    rw [← idxOf?_eq_some_iff_of_nodup hl] at h1 hi
    exact Option.some.inj (h1.symm.trans hi)

/-! ## Records -/

section Records
variable {nn na : List ℕ}

theorem renameNonce_live_none {n : Protocol.NonceRec} (hn : ∀ i j, n.live i = some j → j ∈ na) (i : Signer) :
    (renameNonce na n).live i = none ↔ n.live i = none := by
  simp only [renameNonce]
  cases h : n.live i with
  | none => simp
  | some j => simpa [List.idxOf?_eq_none_iff] using hn i j h

theorem renameNonce_live_some (hna : na.Nodup) {n : Protocol.NonceRec} {jc j : ℕ} (hj : na[jc]? = some j) (i : Signer) :
    (renameNonce na n).live i = some jc ↔ n.live i = some j := by
  simp only [renameNonce]
  cases h : n.live i with
  | none => simp
  | some j' =>
    simp only [Option.bind_some, idxOf?_eq_some_iff_of_nodup hna, hj, Option.some.injEq]
    exact eq_comm

theorem renameNonce_serve_some (hna : na.Nodup) (n : Protocol.NonceRec) {jc j : ℕ} (hj : na[jc]? = some j) (i : Signer) :
    renameNonce na (n.serve i (some j)) = (renameNonce na n).serve i (some jc) := by
  simp only [renameNonce, NonceRec.serve]
  congr 1
  funext i'
  by_cases e : i' = i
  · subst e; simp [(idxOf?_eq_some_iff_of_nodup hna).2 hj]
  · simp [update_of_ne e]

theorem renameNonce_serve_none (n : Protocol.NonceRec) (i : Signer) :
    renameNonce na (n.serve i none) = (renameNonce na n).serve i none := by
  simp only [renameNonce, NonceRec.serve]
  congr 1
  funext i'
  by_cases e : i' = i
  · subst e; simp
  · simp [update_of_ne e]

theorem renameNonce_spend (n : Protocol.NonceRec) (i : Signer) :
    renameNonce na (n.spend i) = (renameNonce na n).spend i := rfl

theorem renameNonce_endBy {n : Protocol.NonceRec} (hn : ∀ i j, n.live i = some j → j ∈ na) (p : Party) :
    renameNonce na (n.endBy p) = (renameNonce na n).endBy p := by
  have hl := renameNonce_live_none hn
  obtain ⟨roles, X, g, live, spent⟩ := n
  show Protocol.NonceRec.mk roles X g (fun i => (if roles (roleOf i) = p then none else live i).bind fun j => na.idxOf? j)
      (fun i => if roles (roleOf i) = p ∧ live i ≠ none then true else spent i) =
    Protocol.NonceRec.mk roles X g (fun i => if roles (roleOf i) = p then none else (live i).bind fun j => na.idxOf? j)
      (fun i => if roles (roleOf i) = p ∧ (live i).bind (fun j => na.idxOf? j) ≠ none then true else spent i)
  congr 1
  · funext i; split_ifs <;> rfl
  · funext i
    have e : ((live i).bind fun j => na.idxOf? j) ≠ none ↔ live i ≠ none := not_congr (hl i)
    simp only [e]

theorem renameNonce_roles (n : Protocol.NonceRec) : (renameNonce na n).roles = n.roles := by cases n; rfl
theorem renameNonce_X (n : Protocol.NonceRec) : (renameNonce na n).X = n.X := by cases n; rfl
theorem renameNonce_g (n : Protocol.NonceRec) : (renameNonce na n).g = n.g := by cases n; rfl
theorem renameNonce_spent (n : Protocol.NonceRec) : (renameNonce na n).spent = n.spent := by cases n; rfl
theorem renameAttempt_batch (t : Protocol.AttemptRec M) : (renameAttempt nn t).batch = t.batch := by cases t; rfl
theorem renameAttempt_P (t : Protocol.AttemptRec M) : (renameAttempt nn t).P = t.P := by cases t; rfl
theorem renameAttempt_eta (t : Protocol.AttemptRec M) : (renameAttempt nn t).eta = t.eta := by cases t; rfl
theorem renameAttempt_maskedW1 (t : Protocol.AttemptRec M) : (renameAttempt nn t).maskedW1 = t.maskedW1 := by cases t; rfl
theorem renameAttempt_key (t : Protocol.AttemptRec M) : (renameAttempt nn t).key = t.key := by cases t; rfl
theorem renameAttempt_tag (t : Protocol.AttemptRec M) : (renameAttempt nn t).tag = t.tag := by cases t; rfl
theorem renameAttempt_message (t : Protocol.AttemptRec M) : (renameAttempt nn t).message = t.message := by cases t; rfl
theorem renameAttempt_challenge (t : Protocol.AttemptRec M) : (renameAttempt nn t).challenge = t.challenge := by cases t; rfl
theorem renameAttempt_topHeard (t : Protocol.AttemptRec M) : (renameAttempt nn t).topHeard = t.topHeard := by cases t; rfl
theorem renameAttempt_sent1 (t : Protocol.AttemptRec M) : (renameAttempt nn t).sent1 = t.sent1 := by cases t; rfl
theorem renameAttempt_sent2 (t : Protocol.AttemptRec M) : (renameAttempt nn t).sent2 = t.sent2 := by cases t; rfl
theorem renameAttempt_sent3 (t : Protocol.AttemptRec M) : (renameAttempt nn t).sent3 = t.sent3 := by cases t; rfl
theorem renameAttempt_sent4 (t : Protocol.AttemptRec M) : (renameAttempt nn t).sent4 = t.sent4 := by cases t; rfl
theorem renameAttempt_closed (t : Protocol.AttemptRec M) : (renameAttempt nn t).closed = t.closed := by cases t; rfl

end Records

/-! ## States -/

section States
variable {nn na : List ℕ} {st : Protocol.State M}

theorem rename_attempts (hf : Fits nn na st) (i : ℕ) :
    (rename nn na st).attempts[i]? = na[i]?.bind fun j => st.attempts[j]?.map (renameAttempt nn) := by
  apply getElem?_filterMap_of_isSome
  intro j hj
  obtain ⟨t, ht, -⟩ := hf.attempt j hj
  simp [Option.mem_def.1 ht]

theorem rename_nonces (hf : Fits nn na st) (i : ℕ) :
    (rename nn na st).nonces[i]? = nn[i]?.bind fun k => st.nonces[k]?.map (renameNonce na) := by
  apply getElem?_filterMap_of_isSome
  intro k hk
  obtain ⟨n, hn, -⟩ := hf.nonce k hk
  simp [Option.mem_def.1 hn]

/-- What a fitting renaming gives at an attempt that it lists. -/
theorem Fits.at (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) :
    ∃ t n, st.find j = some (t, n) ∧ st.attempts[j]? = some t ∧ st.nonces[t.nonce]? = some n ∧ t.nonce ∈ nn ∧
      ∀ i j', n.live i = some j' → j' ∈ na := by
  obtain ⟨t, ht, htn⟩ := hf.attempt j (List.mem_of_getElem? hj)
  obtain ⟨n, hn, hl⟩ := hf.nonce t.nonce htn
  rw [Option.mem_def] at ht hn
  exact ⟨t, n, by simp [State.find, ht, hn], ht, hn, htn, hl⟩

theorem find_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) {t : Protocol.AttemptRec M}
    {n : Protocol.NonceRec} (hfd : st.find j = some (t, n)) :
    (rename nn na st).find jc = some (renameAttempt nn t, renameNonce na n) := by
  obtain ⟨t', n', hfd', ht, hn, htn, -⟩ := hf.at hj
  rw [hfd] at hfd'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfd')
  simp [State.find, rename_attempts hf, hj, ht, rename_nonces hf, renameAttempt, getElem?_idxOf htn, hn]

theorem find_rename_none (hf : Fits nn na st) {jc : ℕ} (hj : na[jc]? = none) : (rename nn na st).find jc = none := by
  simp [State.find, rename_attempts hf, hj]

theorem filterMap_set {α β : Type} {l : List ℕ} (hl : l.Nodup) {L : List α} (hL : ∀ i ∈ l, i < L.length) {k : ℕ}
    (hk : k ∈ l) (v : α) (f : α → β) :
    l.filterMap (fun i => (L.set k v)[i]?.map f) = (l.filterMap fun i => L[i]?.map f).set (l.idxOf k) (f v) := by
  have hs : ∀ i ∈ l, (L[i]?.map f).isSome := fun i hi => by simp [hL i hi]
  have hs' : ∀ i ∈ l, ((L.set k v)[i]?.map f).isSome := fun i hi => by simp [hL i hi]
  apply List.ext_getElem?
  intro m
  rw [getElem?_filterMap_of_isSome hs', List.getElem?_set, getElem?_filterMap_of_isSome hs]
  cases hm : l[m]? with
  | none =>
    have hml : l.length ≤ m := List.getElem?_eq_none_iff.1 hm
    have : l.idxOf k ≠ m := by have := List.idxOf_lt_length_of_mem hk; omega
    simp [this]
  | some i =>
    have hkk := hL k hk
    have hlt : l.idxOf k < (l.filterMap fun i => L[i]?.map f).length := by
      have e := getElem?_filterMap_of_isSome hs (l.idxOf k)
      rw [getElem?_idxOf hk] at e
      simp only [Option.bind_some] at e
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hs k hk)
      rw [hy] at e
      exact (List.getElem?_eq_some_iff.1 e).1
    by_cases e : k = i
    · subst e
      have : l.idxOf k = m := (idxOf_eq_iff_of_nodup hl hm hk).2 rfl
      have hlt' : m < (l.filterMap fun i => L[i]?.map f).length := this ▸ hlt
      simp [this, hlt', List.getElem?_set_self', hkk]
    · have : l.idxOf k ≠ m := fun h => e ((idxOf_eq_iff_of_nodup hl hm hk).1 h)
      simp [this, List.getElem?_set_ne e]

theorem Fits.nonces_lt (hf : Fits nn na st) : ∀ k ∈ nn, k < st.nonces.length := fun k hk => by
  obtain ⟨n, hn, -⟩ := hf.nonce k hk
  exact (List.getElem?_eq_some_iff.1 (Option.mem_def.1 hn)).1

theorem Fits.attempts_lt (hf : Fits nn na st) : ∀ j ∈ na, j < st.attempts.length := fun j hj => by
  obtain ⟨t, ht, -⟩ := hf.attempt j hj
  exact (List.getElem?_eq_some_iff.1 (Option.mem_def.1 ht)).1

theorem put_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) {t : Protocol.AttemptRec M}
    {n : Protocol.NonceRec} (hfd : st.find j = some (t, n)) (t' : Protocol.AttemptRec M) (ht' : t'.nonce = t.nonce)
    (n' : Protocol.NonceRec) (more : Log) :
    rename nn na (st.put j t' n' more) = (rename nn na st).put jc (renameAttempt nn t') (renameNonce na n') more := by
  obtain ⟨t₀, n₀, hfd', ht, hn, htn, -⟩ := hf.at hj
  rw [hfd] at hfd'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfd')
  have hjc : na.idxOf j = jc := (idxOf_eq_iff_of_nodup hf.attempts_nodup hj (List.mem_of_getElem? hj)).2 rfl
  show (⟨[], nn.filterMap fun k => (st.nonces.set t'.nonce n')[k]?.map (renameNonce na),
      na.filterMap fun j' => (st.attempts.set j t')[j']?.map (renameAttempt nn), more ++ st.log⟩ : Protocol.State M) =
    ⟨[], (nn.filterMap fun k => st.nonces[k]?.map (renameNonce na)).set (nn.idxOf t'.nonce) (renameNonce na n'),
      (na.filterMap fun j' => st.attempts[j']?.map (renameAttempt nn)).set jc (renameAttempt nn t'), more ++ st.log⟩
  rw [filterMap_set hf.nonces_nodup hf.nonces_lt (ht' ▸ htn), filterMap_set hf.attempts_nodup hf.attempts_lt
    (List.mem_of_getElem? hj), hjc]

theorem endSession_rename (hf : Fits nn na st) (p : Party) :
    rename nn na (st.endSession p) = (rename nn na st).endSession p := by
  simp only [rename, State.endSession, Protocol.State.mk.injEq, and_true, true_and]
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro k hk
  obtain ⟨n, hn, hl⟩ := hf.nonce k hk
  rw [Option.mem_def] at hn
  simp [List.getElem?_map, hn, renameNonce_endBy hl]

theorem abort_rename (hf : Fits nn na st) (c : Corruption) (roles : Roles) (i : Signer) :
    rename nn na (st.abort c roles i) = (rename nn na st).abort c roles i := by
  unfold State.abort
  split_ifs
  · rfl
  · exact endSession_rename hf _

/-- Each signer serves only attempts listed in `na`. -/
def LiveIn (na : List ℕ) (n : Protocol.NonceRec) : Prop := ∀ i j, n.live i = some j → j ∈ na

theorem LiveIn.serve {n : Protocol.NonceRec} (h : LiveIn na n) (i : Signer) {o : Option ℕ} (ho : ∀ j, o = some j → j ∈ na) :
    LiveIn na (n.serve i o) := by
  intro i' j hj
  by_cases e : i' = i
  · subst e; simp [NonceRec.serve] at hj; exact ho j hj
  · simp [NonceRec.serve, update_of_ne e] at hj; exact h i' j hj

theorem LiveIn.spend {n : Protocol.NonceRec} (h : LiveIn na n) (i : Signer) : LiveIn na (n.spend i) := h

theorem Fits.put (hf : Fits nn na st) {j : ℕ} {t : Protocol.AttemptRec M} {n : Protocol.NonceRec}
    (hfd : st.find j = some (t, n)) (t' : Protocol.AttemptRec M) (ht' : t'.nonce = t.nonce) {n' : Protocol.NonceRec}
    (hn' : LiveIn na n') (more : Log) : Fits nn na (st.put j t' n' more) := by
  obtain ⟨t₀, ht, hn⟩ : ∃ t₀, st.attempts[j]? = some t₀ ∧ ∃ n₀, st.nonces[t₀.nonce]? = some n₀ ∧ t₀ = t ∧ n₀ = n := by
    simp only [State.find, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hfd
    obtain ⟨t₀, ht, n₀, hn, rfl, rfl⟩ := hfd
    exact ⟨t₀, ht, n₀, hn, rfl, rfl⟩
  obtain ⟨n₀, hn, rfl, rfl⟩ := hn
  refine ⟨hf.nonces_nodup, hf.attempts_nodup, fun j' hj' => ?_, fun k hk => ?_⟩
  · obtain ⟨t₁, ht₁, htn₁⟩ := hf.attempt j' hj'
    rw [Option.mem_def] at ht₁
    by_cases e : j = j'
    · subst e
      rw [ht] at ht₁; obtain rfl := Option.some.inj ht₁
      refine ⟨t', ?_, ht' ▸ htn₁⟩
      simp [State.put, (List.getElem?_eq_some_iff.1 ht).1]
    · exact ⟨t₁, by simp [State.put, List.getElem?_set_ne e, ht₁], htn₁⟩
  · obtain ⟨n₁, hn₁, hl₁⟩ := hf.nonce k hk
    rw [Option.mem_def] at hn₁
    by_cases e : t'.nonce = k
    · refine ⟨n', ?_, hn'⟩
      subst e
      simp [State.put, (List.getElem?_eq_some_iff.1 hn₁).1]
    · exact ⟨n₁, by simp [State.put, List.getElem?_set_ne e, hn₁], hl₁⟩

theorem Fits.endSession (hf : Fits nn na st) (p : Party) : Fits nn na (st.endSession p) := by
  refine ⟨hf.nonces_nodup, hf.attempts_nodup, hf.attempt, fun k hk => ?_⟩
  obtain ⟨n, hn, hl⟩ := hf.nonce k hk
  rw [Option.mem_def] at hn
  refine ⟨n.endBy p, by simp [State.endSession, hn], fun i j hj => ?_⟩
  simp only [NonceRec.endBy] at hj
  split_ifs at hj
  exact hl i j hj

theorem Fits.abort (hf : Fits nn na st) (c : Corruption) (roles : Roles) (i : Signer) : Fits nn na (st.abort c roles i) := by
  unfold State.abort; split_ifs
  · exact hf
  · exact hf.endSession _

end States

/-! ## Steps -/

section Steps
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
variable {nn na : List ℕ} {st : Protocol.State M}

theorem leaves_pure {Q α : Type} {R : Q → Type} {P : α → Prop} {x : α} (h : P x) : Leaves P (pure x : Prog Q R α) := h

theorem leaves_bind_all {Q α β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ x, Leaves P (f x)) : Leaves P (p >>= f) := by
  induction p with
  | ret x => exact h x
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r

theorem map_pure' {Q α β : Type} {R : Q → Type} (f : α → β) (x : α) : f <$> (pure x : Prog Q R α) = pure (f x) := rfl

theorem map_ite' {Q α β : Type} {R : Q → Type} (f : α → β) (C : Prop) [Decidable C] (p q : Prog Q R α) :
    f <$> (if C then p else q) = if C then f <$> p else f <$> q := by
  split <;> rfl

theorem responseAt_rename (A : Mat) (pc : Party → ModPair) (n : Protocol.NonceRec) (t : Protocol.AttemptRec M)
    (ch : Fin 256 → ℤ) : responseAt A pc (renameNonce na n) (renameAttempt nn t) ch = responseAt A pc n t ch := by
  cases n; cases t; rfl
theorem expectedTag_rename (t : Protocol.AttemptRec M) : expectedTag (renameAttempt nn t) = expectedTag t := by
  cases t; rfl
theorem proverTag_rename (t : Protocol.AttemptRec M) : proverTag (renameAttempt nn t) = proverTag t := by cases t; rfl
theorem logEntry_rename (n : Protocol.NonceRec) (t : Protocol.AttemptRec M) :
    logEntry W c a s (renameNonce na n) (renameAttempt nn t) = logEntry W c a s n t := by cases n; cases t; rfl

theorem put_rename' (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) {t : Protocol.AttemptRec M}
    {n : Protocol.NonceRec} (hfd : st.find j = some (t, n)) {t' : Protocol.AttemptRec M} {n' : Protocol.NonceRec}
    {more : Log} (ht' : t'.nonce = t.nonce) :
    rename nn na (st.put j t' n' more) = (rename nn na st).put jc (renameAttempt nn t') (renameNonce na n') more :=
  put_rename hf hj hfd t' ht' n' more

theorem abort_put_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) {t : Protocol.AttemptRec M}
    {n : Protocol.NonceRec} (hfd : st.find j = some (t, n)) {t' : Protocol.AttemptRec M} {n' : Protocol.NonceRec}
    {more : Log} (ht' : t'.nonce = t.nonce) (hn' : LiveIn na n') (c : Corruption) (roles : Roles) (i : Signer) :
    rename nn na ((st.put j t' n' more).abort c roles i) =
      ((rename nn na st).put jc (renameAttempt nn t') (renameNonce na n') more).abort c roles i := by
  rw [abort_rename (hf.put hfd t' ht' hn' more), put_rename hf hj hfd t' ht' n' more]

/-- The facts about one attempt that the steps use. -/
structure AtStep (nn na : List ℕ) (st : Protocol.State M) (jc j : ℕ) (t : Protocol.AttemptRec M) (n : Protocol.NonceRec) :
    Prop where
  hf : Fits nn na st
  hj : na[jc]? = some j
  hfd : st.find j = some (t, n)
  hfd' : (rename nn na st).find jc = some (renameAttempt nn t, renameNonce na n)
  hl : LiveIn na n
  hlive : ∀ i, (renameNonce na n).live i = none ↔ n.live i = none
  hlsome : ∀ i, (renameNonce na n).live i = some jc ↔ n.live i = some j
  hserve : ∀ i, renameNonce na (n.serve i (some j)) = (renameNonce na n).serve i (some jc)
  lserve : ∀ i, LiveIn na (n.serve i (some j))
  lspend : ∀ i, LiveIn na (n.spend i)
  lfree : ∀ i, LiveIn na (n.serve i none)
  lspendFree : ∀ i, LiveIn na ((n.spend i).serve i none)

theorem Fits.step (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) :
    ∃ t n, AtStep nn na st jc j t n := by
  obtain ⟨t, n, hfd, -, -, -, hl⟩ := hf.at hj
  have hjn : ∀ j', some j = some j' → j' ∈ na := fun j' e => Option.some.inj e ▸ List.mem_of_getElem? hj
  have hnone : ∀ j', (none : Option ℕ) = some j' → j' ∈ na := fun _ e => nomatch e
  exact ⟨t, n, ⟨hf, hj, hfd, find_rename hf hj hfd, hl, renameNonce_live_none hl,
    renameNonce_live_some hf.attempts_nodup hj, fun i => renameNonce_serve_some hf.attempts_nodup n hj i,
    fun i => LiveIn.serve hl i hjn, fun i => LiveIn.spend hl i, fun i => LiveIn.serve hl i hnone,
    fun i => LiveIn.serve (LiveIn.spend hl i) i hnone⟩⟩


variable [EarlyRule]

theorem step1_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) (msg : Bytes) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.step1 j msg)) st =
      Protocol.parties W c a s piece (.inr (.step1 jc msg)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.step1 j msg)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem step2_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) (msg : Bytes) (m : Msg1 M) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.step2 j msg m)) st =
      Protocol.parties W c a s piece (.inr (.step2 jc msg m)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.step2 j msg m)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem step3_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) (m : Msg2 M) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.step3 j m)) st =
      Protocol.parties W c a s piece (.inr (.step3 jc m)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.step3 j m)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem step4_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) (m : Msg3) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.step4 j m)) st =
      Protocol.parties W c a s piece (.inr (.step4 jc m)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.step4 j m)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem step5_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) (m : Option Msg4) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.step5 j m)) st =
      Protocol.parties W c a s piece (.inr (.step5 jc m)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.step5 j m)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem close_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j)  :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.close j)) st =
      Protocol.parties W c a s piece (.inr (.close jc)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.close j)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem skip_rename (hf : Fits nn na st) {jc j : ℕ} (hj : na[jc]? = some j) (m : Msg3) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.skip j m)) st =
      Protocol.parties W c a s piece (.inr (.skip jc m)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.skip j m)) st) := by
  obtain ⟨t, n, h⟩ := hf.step hj
  have l0 := h.hl; have l1 := h.lserve 0; have l2 := h.lserve 1; have l3 := h.lspend 0; have l4 := h.lspend 1
  have l5 := h.lfree 0; have l6 := h.lfree 1; have l7 := h.lspendFree 0; have l8 := h.lspendFree 1
  constructor
  · simp only [Protocol.parties, h.hfd, h.hfd', renameNonce_roles, renameNonce_spent, renameNonce_X, renameNonce_g, renameAttempt_batch, renameAttempt_P, renameAttempt_eta, renameAttempt_maskedW1, renameAttempt_key, renameAttempt_tag, renameAttempt_message, renameAttempt_challenge, renameAttempt_topHeard, renameAttempt_sent1, renameAttempt_sent2, renameAttempt_sent3, renameAttempt_sent4, renameAttempt_closed, responseAt_rename, expectedTag_rename, proverTag_rename, logEntry_rename, h.hlive, h.hlsome]
    split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
      simp only [map_bind, map_pure', map_ite', abort_rename hf, abort_put_rename hf hj h.hfd, h.lspend, h.lserve, h.lfree,
        h.lspendFree, h.hl, put_rename' hf hj h.hfd, h.hserve, renameNonce_spend, renameNonce_serve_none] <;> rfl
  · simp only [Protocol.parties, h.hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact hf
      | exact hf.abort _ _ _
      | (refine hf.put h.hfd _ ?_ ?_ _ <;> (first | rfl | assumption))
      | (refine (hf.put h.hfd _ ?_ ?_ _).abort _ _ _ <;> (first | rfl | assumption)))

theorem abandon_rename (hf : Fits nn na st) (p : Party) :
    (fun r => (r.1, rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr (.abandon p)) st =
      Protocol.parties W c a s piece (.inr (.abandon p)) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr (.abandon p)) st) := by
  refine ⟨?_, ?_⟩
  · simp only [Protocol.parties, map_pure', endSession_rename hf]
  · simp only [Protocol.parties]
    exact hf.endSession p

end Steps

/-- **Renaming commutes with signing** (`SimHop.Rename`). -/
theorem rename_holds : Rename (M := M) := by
  intro _ W c a s piece nn na st hf
  refine ⟨fun x y hxy => ?_, fun x hx hxy => ?_⟩
  · cases x with
    | batch _ _ _ => simp [toIdeal] at hxy
    | nonce _ _ => simp [toIdeal] at hxy
    | prepare _ _ _ _ _ _ => simp [toIdeal] at hxy
    | step1 jc msg =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact step1_rename W c a s piece hf hj msg
    | step2 jc msg m =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact step2_rename W c a s piece hf hj msg m
    | step3 jc m =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact step3_rename W c a s piece hf hj m
    | step4 jc m =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact step4_rename W c a s piece hf hj m
    | step5 jc m =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact step5_rename W c a s piece hf hj m
    | close jc =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact close_rename W c a s piece hf hj
    | skip jc m =>
      simp only [toIdeal, Option.map_eq_some_iff] at hxy
      obtain ⟨j, hj, rfl⟩ := hxy
      exact skip_rename W c a s piece hf hj m
    | abandon p =>
      simp only [toIdeal, Option.some.injEq] at hxy
      subst hxy
      exact abandon_rename W c a s piece hf p
  · cases x with
    | batch _ _ _ => simp [IsStep] at hx
    | nonce _ _ => simp [IsStep] at hx
    | prepare _ _ _ _ _ _ => simp [IsStep] at hx
    | abandon p => simp [toIdeal] at hxy
    | step1 jc msg =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl
    | step2 jc msg m =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl
    | step3 jc m =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl
    | step4 jc m =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl
    | step5 jc m =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl
    | close jc =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl
    | skip jc m =>
      simp only [toIdeal, Option.map_eq_none_iff] at hxy
      (simp only [Protocol.parties, find_rename_none hf hxy]) <;> rfl

end Nunatak.Engine.SimHop
