import Nunatak.Proof.Near.Base
/-! # The two runs of the near hop agree until attempt `τ` is opened

The first run is the detached game with the masks of attempt `τ` fixed in advance; the second is `nearTest`'s run on the
sample `b`, which equals `A m - m'` for those masks. The runs draw the same values and show the same answers until attempt
`τ` is opened. Their states differ only in the record of attempt `τ`: the first holds the hidden attempt piece and any
opening, the second the adversary's own attempt pieces. `Twin` is this relation. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The records of attempt `τ` in the two runs agree in all that the rest of a run and the test `near` read, for a nonce
whose hidden piece is `J`, and the first run's hidden attempt piece has `A m - m'` equal to `b`. -/
def Match (A : Mat) (b : Vec 6 Fq) (J : Piece) (r₁ r₂ : AttemptRec) : Prop :=
  r₂.nonce = r₁.nonce ∧ r₂.msg = r₁.msg ∧ r₂.X = r₁.X ∧ r₂.view = r₁.view ∧ (∀ K, K ≠ J → r₂.P K = r₁.P K) ∧
    maskImage A (r₁.P J) = b

/-- The states of the two runs before attempt `τ` is opened. -/
structure Twin (τ : ℕ) (A : Mat) (b : Vec 6 Fq) (s₁ s₂ : State) : Prop where
  sameNonces : s₂.nonces = s₁.nonces
  sameLog : s₂.log = s₁.log
  live₁ : s₁.stopped = false
  live₂ : s₂.stopped = false
  sameLength : s₂.attempts.length = s₁.attempts.length
  others : ∀ j, j ≠ τ → s₂.attempts[j]? = s₁.attempts[j]?
  calm : ∀ j, j ≠ τ → ∀ r ∈ s₁.attempts[j]?, r.stops = false
  here : ∀ r₁ ∈ s₁.attempts[τ]?, ∃ r₂ ∈ s₂.attempts[τ]?, ∃ n ∈ s₁.nonces[r₁.nonce]?, Match A b n.J r₁ r₂
  shut : ¬ s₁.Opened τ


section Lists
variable {α : Type}
theorem get_app_one (l : List α) (y : α) (j : ℕ) :
    (l ++ [y])[j]? = if j < l.length then l[j]? else if j = l.length then some y else none := by
  rcases lt_trichotomy j l.length with h | h | h
  · simp [List.getElem?_append_left h, h]
  · subst h; simp
  · rw [List.getElem?_append_right h.le, if_neg (not_lt.2 h.le), if_neg h.ne']
    exact List.getElem?_eq_none (by simp; omega)
theorem get_set_of {l : List α} {i : ℕ} {x : α} (hi : l[i]? = some x) (y : α) (k : ℕ) :
    (l.set i y)[k]? = if i = k then some y else l[k]? := by
  have hl : i < l.length := (List.getElem?_eq_some_iff.1 hi).1
  rw [List.getElem?_set]
  split_ifs with h1 <;> simp_all
end Lists

section States
variable {τ : ℕ} {A : Mat} {b : Vec 6 Fq}

theorem twin_empty : Twin τ A b State.empty State.empty := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ r h => ?_, fun r h => ?_, ?_⟩
  · simp [State.empty] at h
  · simp [State.empty] at h
  · rintro ⟨r, h, -⟩; simp [State.empty] at h

/-- A new nonce. -/
theorem twin_nonce {s₁ s₂ : State} (tw : Twin τ A b s₁ s₂) (nr : NonceRec) :
    Twin τ A b { s₁ with nonces := s₁.nonces ++ [nr] } { s₂ with nonces := s₂.nonces ++ [nr] } := by
  have app : ∀ {i : ℕ} {x : NonceRec}, s₁.nonces[i]? = some x → (s₁.nonces ++ [nr])[i]? = some x := fun {i x} h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  refine ⟨by simp [tw.sameNonces], tw.sameLog, tw.live₁, tw.live₂, tw.sameLength, tw.others, tw.calm,
    fun r₁ h₁ => ?_, ?_⟩
  · obtain ⟨r₂, h₂, n, hn, hm⟩ := tw.here r₁ h₁
    exact ⟨r₂, h₂, n, app hn, hm⟩
  · rintro ⟨r, hr, n, hn, hs, hl⟩
    obtain ⟨-, -, n₀, hn₀, -⟩ := tw.here r hr
    have e : (s₁.nonces ++ [nr])[r.nonce]? = some n₀ := app hn₀
    rw [show ((⟨s₁.nonces ++ [nr], s₁.attempts, s₁.log, s₁.stopped⟩ : State)).nonces = s₁.nonces ++ [nr] from rfl] at hn
    have : n = n₀ := Option.some.inj (hn.symm.trans e)
    subst this
    exact tw.shut ⟨r, hr, n, hn₀, hs, hl⟩

/-- An attempt other than `τ`, answered alike in both runs. -/
theorem twin_attempt_other {s₁ s₂ : State} (tw : Twin τ A b s₁ s₂) {n : ℕ} {r : NonceRec} (hn : s₁.nonces[n]? = some r)
    (hs : r.spent = false) (hj : s₁.attempts.length ≠ τ) (X : Piece → NoncePiece) (rec : AttemptRec)
    (hrec : rec.stops = false) (msg : Bytes) :
    Twin τ A b
      { s₁ with
        nonces := s₁.nonces.set n { r with X := X, last := some s₁.attempts.length },
        attempts := s₁.attempts ++ [rec], log := (msg, none) :: s₁.log }
      { s₂ with
        nonces := s₂.nonces.set n { r with X := X, last := some s₂.attempts.length },
        attempts := s₂.attempts ++ [rec], log := (msg, none) :: s₂.log } := by
  have hL2 := tw.sameLength
  have nset := get_set_of hn { r with X := X, last := some s₁.attempts.length }
  refine ⟨?_, ?_, tw.live₁, tw.live₂, ?_, ?_, ?_, ?_, ?_⟩
  · show s₂.nonces.set n _ = s₁.nonces.set n _
    rw [tw.sameNonces, hL2]
  · show (msg, none) :: s₂.log = (msg, none) :: s₁.log
    rw [tw.sameLog]
  · show (s₂.attempts ++ [rec]).length = (s₁.attempts ++ [rec]).length
    simp [hL2]
  · intro j hj
    show (s₂.attempts ++ [rec])[j]? = (s₁.attempts ++ [rec])[j]?
    rw [get_app_one, get_app_one, hL2, tw.others j hj]
  · intro j hj x hx
    change (s₁.attempts ++ [rec])[j]? = some x at hx
    rw [get_app_one] at hx
    split_ifs at hx with h1 h2
    · exact tw.calm j hj x hx
    · cases hx; exact hrec
  · intro r₁ h₁
    change (s₁.attempts ++ [rec])[τ]? = some r₁ at h₁
    rw [get_app_one] at h₁
    split_ifs at h₁ with h1 h2
    · obtain ⟨r₂, h₂, n₀, hn₀, m⟩ := tw.here r₁ h₁
      refine ⟨r₂, ?_, ?_⟩
      · change (s₂.attempts ++ [rec])[τ]? = some r₂
        rw [get_app_one, if_pos (hL2 ▸ h1)]; exact h₂
      · change ∃ n' ∈ (s₁.nonces.set n _)[r₁.nonce]?, _
        rw [nset]
        split_ifs with h3
        · subst h3
          rw [hn] at hn₀; cases hn₀
          exact ⟨_, rfl, m⟩
        · exact ⟨n₀, hn₀, m⟩
    · exact absurd h2.symm hj
  · rintro ⟨x, hx, nn, hnn, hs', hl'⟩
    change (s₁.attempts ++ [rec])[τ]? = some x at hx
    change (s₁.nonces.set n _)[x.nonce]? = some nn at hnn
    rw [get_app_one] at hx
    split_ifs at hx with h1 h2
    · rw [nset] at hnn
      split_ifs at hnn with h3
      · cases hnn
        exact hj (Option.some.inj hl')
      · exact tw.shut ⟨x, hx, nn, hnn, hs', hl'⟩
    · exact hj h2.symm

/-- Attempt `τ` itself. -/
theorem twin_attempt_here {s₁ s₂ : State} (tw : Twin τ A b s₁ s₂) {n : ℕ} {r : NonceRec} (hn : s₁.nonces[n]? = some r)
    (hs : r.spent = false) (hj : s₁.attempts.length = τ) (X : Piece → NoncePiece) (msg : Bytes)
    (P₁ P₂ : Piece → AttemptPiece) (v : View) (rel : Option Rel) (σ : Option Sig) (st₁ st₂ : Bool)
    (hP : ∀ K, K ≠ r.J → P₂ K = P₁ K) (hb : maskImage A (P₁ r.J) = b) :
    Twin τ A b
      { s₁ with
        nonces := s₁.nonces.set n { r with X := X, last := some s₁.attempts.length },
        attempts := s₁.attempts ++ [⟨n, msg, X, P₁, v, rel, σ, st₁⟩], log := (msg, none) :: s₁.log }
      { s₂ with
        nonces := s₂.nonces.set n { r with X := X, last := some s₂.attempts.length },
        attempts := s₂.attempts ++ [⟨n, msg, X, P₂, v, none, none, st₂⟩], log := (msg, none) :: s₂.log } := by
  have hL2 := tw.sameLength
  have nset := get_set_of hn { r with X := X, last := some s₁.attempts.length }
  refine ⟨?_, ?_, tw.live₁, tw.live₂, ?_, ?_, ?_, ?_, ?_⟩
  · show s₂.nonces.set n _ = s₁.nonces.set n _
    rw [tw.sameNonces, hL2]
  · show (msg, none) :: s₂.log = (msg, none) :: s₁.log
    rw [tw.sameLog]
  · show (s₂.attempts ++ [_]).length = (s₁.attempts ++ [_]).length
    simp [hL2]
  · intro j hjt
    show (s₂.attempts ++ [_])[j]? = (s₁.attempts ++ [_])[j]?
    rw [get_app_one, get_app_one, hL2, tw.others j hjt]
    have : j ≠ s₁.attempts.length := fun e => hjt (e.trans hj)
    simp only [if_neg this]
  · intro j hjt x hx
    change (s₁.attempts ++ [_])[j]? = some x at hx
    rw [get_app_one] at hx
    split_ifs at hx with h1 h2
    · exact tw.calm j hjt x hx
    · exact absurd (h2.trans hj) hjt
  · intro r₁ h₁
    change (s₁.attempts ++ [_])[τ]? = some r₁ at h₁
    rw [get_app_one, if_neg (by omega), if_pos hj.symm] at h₁
    cases h₁
    refine ⟨⟨n, msg, X, P₂, v, none, none, st₂⟩, ?_, { r with X := X, last := some s₁.attempts.length }, ?_, ?_⟩
    · change (s₂.attempts ++ [_])[τ]? = some _
      rw [get_app_one, if_neg (by omega), if_pos (hL2.trans hj).symm]
    · change (s₁.nonces.set n _)[n]? = some _
      rw [nset, if_pos rfl]
    · exact ⟨rfl, rfl, rfl, rfl, hP, hb⟩
  · rintro ⟨x, hx, nn, hnn, hs', hl'⟩
    change (s₁.attempts ++ [_])[τ]? = some x at hx
    rw [get_app_one, if_neg (by omega), if_pos hj.symm] at hx
    cases hx
    change (s₁.nonces.set n _)[n]? = some nn at hnn
    rw [nset, if_pos rfl] at hnn
    cases hnn
    simp [hs] at hs'

/-- Opening an attempt other than `τ`. -/
theorem twin_reveal_other {s₁ s₂ : State} (tw : Twin τ A b s₁ s₂) {a : ℕ} (ha : a ≠ τ) {t : AttemptRec}
    (ht : s₁.attempts[a]? = some t) {r : NonceRec} (hr : s₁.nonces[t.nonce]? = some r) (hs : r.spent = false)
    (hl : r.last = some a) :
    Twin τ A b
      { s₁ with
        nonces := s₁.nonces.set t.nonce { r with spent := true },
        log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s₁.log, stopped := s₁.stopped || t.stops }
      { s₂ with
        nonces := s₂.nonces.set t.nonce { r with spent := true },
        log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s₂.log, stopped := s₂.stopped || t.stops } := by
  have tst : t.stops = false := tw.calm a ha t ht
  have nset := get_set_of hr { r with spent := true }
  refine ⟨?_, ?_, ?_, ?_, tw.sameLength, tw.others, tw.calm, ?_, ?_⟩
  · show s₂.nonces.set t.nonce _ = s₁.nonces.set t.nonce _
    rw [tw.sameNonces]
  · show _ ++ s₂.log = _ ++ s₁.log
    rw [tw.sameLog]
  · show (s₁.stopped || t.stops) = false
    rw [tw.live₁, tst]; rfl
  · show (s₂.stopped || t.stops) = false
    rw [tw.live₂, tst]; rfl
  · intro r₁ h₁
    obtain ⟨r₂, h₂, n₀, hn₀, m⟩ := tw.here r₁ h₁
    refine ⟨r₂, h₂, ?_⟩
    change ∃ n' ∈ (s₁.nonces.set t.nonce _)[r₁.nonce]?, _
    rw [nset]
    split_ifs with h3
    · rw [← h3, hr] at hn₀; cases hn₀
      exact ⟨_, rfl, m⟩
    · exact ⟨n₀, hn₀, m⟩
  · rintro ⟨x, hx, nn, hnn, hs', hl'⟩
    change (s₁.nonces.set t.nonce _)[x.nonce]? = some nn at hnn
    rw [nset] at hnn
    split_ifs at hnn with h3
    · cases hnn
      exact ha (Option.some.inj (hl.symm.trans hl'))
    · exact tw.shut ⟨x, hx, nn, hnn, hs', hl'⟩

/-- Opening attempt `τ` opens it in the first run. -/
theorem opened_reveal_here {s : State} {t : AttemptRec} (ht : s.attempts[τ]? = some t) {r : NonceRec}
    (hr : s.nonces[t.nonce]? = some r) (hl : r.last = some τ) (L : Log) (c : Bool) :
    ({ s with
        nonces := s.nonces.set t.nonce { r with spent := true }, log := L, stopped := c } : State).Opened τ := by
  have hlt : t.nonce < s.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  exact ⟨t, ht, { r with spent := true }, by simp [hlt], rfl, hl⟩

/-- `near` reads of an attempt's record only its message, view and nonce pieces, and the attempt pieces that are not
hidden. -/
theorem near_congr {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk : PK) (A : Mat) (J : Piece)
    {r₁ r₂ : AttemptRec} (hm : r₂.msg = r₁.msg) (hv : r₂.view = r₁.view) (hX : r₂.X = r₁.X)
    (hP : ∀ K, K ≠ J → r₂.P K = r₁.P K) (b : Vec 6 Fq) (f : Bytes × Sig) :
    near hash pk A J r₂ b f = near hash pk A J r₁ b f := by
  have hk : ∀ i, ∑ K ∈ univ.erase J, maskOf (r₂.P K) i = ∑ K ∈ univ.erase J, maskOf (r₁.P K) i :=
    fun i => Finset.sum_congr rfl fun K hK => by rw [hP K (Finset.ne_of_mem_erase hK)]
  simp only [near, hm, hv, hX, hk]

/-- At the end, the first run's event is at most the second run's verdict. -/
theorem twin_last (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) {s₁ s₂ : State} (tw : Twin τ A b s₁ s₂) :
    nearLast H pk A τ o s₁ ≤ mean (law (nearFin H pk A b τ (o, s₂))) ind := by
  unfold nearLast
  rcases h₁ : s₁.attempts[τ]? with _ | r₁
  · exact zero_le
  · obtain ⟨r₂, h₂, n, hn, hm⟩ := tw.here r₁ h₁
    have e1 : near (fixedHash H) pk A n.J r₂ b o = near (fixedHash H) pk A n.J r₁ (maskImage A (r₁.P n.J)) o := by
      rw [hm.2.2.2.2.2]; exact near_congr _ pk A n.J hm.2.1 hm.2.2.2.1 hm.2.2.1 hm.2.2.2.2.1 b o
    have e2 : s₂.nonces[r₂.nonce]? = some n := by rw [tw.sameNonces, hm.1]; exact hn
    have e3 : mean (law (nearFin H pk A b τ (o, s₂))) ind =
        law (near (fixedHash H) pk A n.J r₁ (maskImage A (r₁.P n.J)) o) True := by
      unfold nearFin
      dsimp only
      rw [h₂]
      dsimp only
      rw [e2]
      dsimp only
      rw [Gyre.Online.law_bind, mean_bind, ← e1, ← mean_ind_true]
      refine congrArg _ (funext fun x => ?_)
      rw [Gyre.Online.law_pure, mean_pure, tw.live₂]
      exact ind_congr (by simp)
    dsimp only
    rw [hn]
    dsimp only
    rw [e3]
    exact mul_le_of_le_one_left' (ind_le_one _)

theorem nearLast_opened (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) {s : State} (h : s.Opened τ) :
    nearLast H pk A τ o s = 0 := by
  unfold nearLast
  split
  · split
    · rw [ind_neg (not_not.2 h), zero_mul]
    · rfl
  · rfl

theorem nearLast_le_one (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) (s : State) : nearLast H pk A τ o s ≤ 1 := by
  unfold nearLast
  split
  · split
    · exact mul_le_one' (ind_le_one _) (PMF.coe_le_one _ _)
    · exact zero_le_one
  · exact zero_le_one
end States
end Nunatak
