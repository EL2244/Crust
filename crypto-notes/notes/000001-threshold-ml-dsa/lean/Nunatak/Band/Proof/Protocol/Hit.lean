import Nunatak.Band.Proof.Protocol.DeferOmega
/-! # `G` rarely has a value at the point of an attempt that it settles

An attempt whose hidden piece is not `C` is *pending* while it is open. The table of `G` has values at the points of
pending attempts only where the forger asked for them. The lazy parties draw the string `ω` of the hidden opening when the
attempt settles, so its point is uniform among `2^384` points, and `G` has a value there with chance at most the number of
the forger's questions at that attempt over `2^384`. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-! ## What steps do to the table -/

theorem lookup_other {Q : Type} {R : Q → Type} (T : Table) (p : Point) :
    Leaves (fun r : Offsets × Table => ∀ z, z ≠ p → r.2 z = T z) (lookup T p : Prog Q R (Offsets × Table)) := by
  simp only [lookup]
  split
  · exact leaves_pure fun _ _ => rfl
  · exact leaves_map _ fun ζ z hz => by simp [hz]

theorem lookupI_other {Q : Type} {R : Q → Type} (b : Bool) (T : Table) (p : Point) :
    Leaves (fun r : Offsets × Table => ∀ z, z ≠ p → r.2 z = T z) (lookupI b T p : Prog Q R (Offsets × Table)) := by
  cases b
  · exact lookup_other T p
  · simp only [lookupI, if_true]
    exact leaves_map _ fun ζ z hz => by split <;> simp [hz]

section Table
variable (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The ask is a question to `G`. -/
def Ask.isOffsets : Ask M → Bool
  | .offsets _ => true
  | _ => false

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Only questions to `G` and settling change the table. -/
theorem partiesI_table (x : Ask M) (hx : x.isOffsets = false) (st : State M) (hns : ∀ j, ¬ Settles c x st j) :
    Leaves (fun r => r.2.table = st.table) (partiesI W c a s piece (.inr x) st) := by
  cases x
  case step1 j i msg =>
    simp only [partiesI]
    rcases hj : st.attempts[j]? with _ | t
    · exact leaves_pure rfl
    simp only
    by_cases h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none
    · rw [if_pos h1]
      by_cases h2 : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg
      · exfalso
        refine hns j ⟨i, msg, t, rfl, hj, h1.1, h1.2, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (by rwa [update_of_ne (rev_ne i)] at h2)
      · rw [if_neg h2]; exact leaves_pure rfl
    · rw [if_neg h1]; exact leaves_pure rfl
  case offsets y => simp [Ask.isOffsets] at hx
  all_goals simp only [partiesI, parties]
  all_goals repeat' (first
      | split
      | refine leaves_bind _ fun _ => ?_
      | refine leaves_map _ fun _ => ?_
      | exact leaves_pure rfl)

/-- A question to `G` adds at most its own point to the table, and leaves the attempts. -/
theorem partiesI_offsets (y : Point) (st : State M) :
    Leaves (fun r => r.2.attempts = st.attempts ∧ ∀ z, r.2.table z ≠ none → st.table z ≠ none ∨ z = y)
      (partiesI W c a s piece (.inr (.offsets y)) st) := by
  simp only [partiesI, parties]
  refine leaves_bind_of (lookup_other st.table y) fun ζT hζ => ?_
  obtain ⟨ζ, T⟩ := ζT
  refine leaves_pure ⟨rfl, fun z hz => ?_⟩
  by_cases hzy : z = y
  · exact Or.inr hzy
  · left; have := hζ z hzy; simp only at this hz; rwa [← this]

/-- The step that settles attempt `j` adds values to the table only at points of attempt `j`. -/
theorem partiesI_settle_table (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) :
    Leaves (fun r => ∀ z, r.2.table z ≠ none → st.table z ≠ none ∨ z.1 = j)
      (partiesI W c a s piece (.inr (.step1 j i msg)) st) := by
  simp only [partiesI]
  split
  · exact leaves_pure fun z hz => Or.inl hz
  split
  · split
    · refine leaves_bind_of (lookupI_other _ st.table _) fun ζT hζ => leaves_bind _ fun _ => leaves_bind _ fun _ =>
        leaves_pure fun z hz => ?_
      by_cases hzj : z.1 = j
      · exact Or.inr hzj
      · left
        have := hζ z (fun e => hzj (by rw [e]))
        simp only at this hz; rwa [← this]
    · exact leaves_pure fun z hz => Or.inl hz
  · exact leaves_pure fun z hz => Or.inl hz
end Table

/-! ## Pending attempts and the potential -/

variable (c : Corruption)

/-- An attempt is pending while it is open and its hidden piece is not `C`. -/
def Pend (t : AttemptRec M) : Prop := Open c t ∧ t.hidden c ≠ 2

/-- Attempt `j` is pending or not yet prepared. -/
def PendIdx (st : State M) (j : ℕ) : Prop := ∀ t, st.attempts[j]? = some t → Pend c t

/-- A signer sees a challenge only in a settled attempt. -/
def SeenInv (st : State M) : Prop := ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → ∀ i, t.seen i ≠ none →
  Settled c t

/-- The table has values at points of pending attempts only where the forger asked for them. -/
def TQ (u : State M × Extra M) : Prop := ∀ z, u.1.table z ≠ none → z ∈ u.2.queried ∨ ¬ PendIdx c u.1 z.1

/-- The invariant of the bound. -/
def HInv (u : State M × Extra M) : Prop := SeenInv c u.1 ∧ TQ c u

/-- The forger's questions at pending attempts. -/
def pendCount (u : State M × Extra M) : ℕ := (u.2.queried.toFinset.filter fun z => PendIdx c u.1 z.1).card

/-- The chance of a point among all. -/
abbrev δG : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 384)⁻¹

/-- The potential: whether an attempt was settled while `G` had a value at its point, and the chance that one will be. -/
def hitPot (u : State M × Extra M) : ℝ≥0∞ := ind (u.2.hit = true) + pendCount c u * δG

theorem pendCount_le {u v : State M × Extra M} (hq : v.2.queried = u.2.queried)
    (hp : ∀ j, PendIdx c v.1 j → PendIdx c u.1 j) : pendCount c v ≤ pendCount c u := by
  unfold pendCount; rw [hq]
  exact Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hp _ hz.2⟩

theorem hitPot_le {u v : State M × Extra M} (hh : v.2.hit = u.2.hit) (hq : v.2.queried = u.2.queried)
    (hp : ∀ j, PendIdx c v.1 j → PendIdx c u.1 j) : hitPot c v ≤ hitPot c u := by
  unfold hitPot; rw [hh]; gcongr; exact_mod_cast pendCount_le c hq hp

theorem hitOf_false {x : Ask M} {st : State M} (hns : ∀ j, ¬ Settles c x st j) : hitOf c x st = false := by
  cases x with
  | step1 j i msg =>
    simp only [hitOf]
    rcases hj : st.attempts[j]? with _ | t
    · rfl
    simp only
    exact decide_eq_false fun h => hns j ⟨i, msg, t, rfl, hj, h.1, h.2.1, h.2.2.1⟩
  | _ => rfl

theorem pend_congr {t t' : AttemptRec M} (hk : Keeps2 c t t') (ho : Open c t' ↔ Open c t) : Pend c t' ↔ Pend c t := by
  unfold Pend AttemptRec.hidden; rw [ho, hk.1]

section Steps
variable (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- **A step that neither asks `G`, prepares nor settles keeps the potential and the invariant.** -/
theorem hit_plain (x : Ask M) (hx1 : x.isOffsets = false) (hx2 : x.isPrepare = false) (u : State M × Extra M)
    (hns : ∀ j, ¬ Settles c x u.1 j) (hu : HInv c u) :
    ∀ r ∈ (hostIX H E c a s piece (.inr x) u).support, hitPot c r.2 ≤ hitPot c u ∧ HInv c r.2 := by
  intro r hr
  obtain ⟨e1, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
  have hT := leaves_law (partiesI_table (PW H E) c a s piece x hx1 u.1 hns) r' hr'
  have hk := leaves_law (partiesI_keeps2 (PW H E) c a s piece x u.1) r' hr'
  have ho := leaves_law (partiesI_open (PW H E) c a s piece x u.1 hns) r' hr'
  have hl := leaves_law (partiesI_len (PW H E) c a s piece x hx2 u.1) r' hr'
  rw [e2] at hT hk ho hl
  have hq : queryOf x = none := by cases x <;> simp_all [Ask.isOffsets, queryOf]
  have hh : r.2.2.hit = u.2.hit := by rw [e1]; simp [book, hitOf_false c hns]
  have hqq : r.2.2.queried = u.2.queried := by rw [e1]; simp [book, hq]
  -- each attempt of the new state comes from one of the old, with the same pending state
  have hat : ∀ (j : ℕ) (t' : AttemptRec M), r.2.1.attempts[j]? = some t' → ∃ t, u.1.attempts[j]? = some t ∧
      Keeps2 c t t' ∧
      (Pend c t' ↔ Pend c t) := by
    intro j t' ht'
    have hj : j < u.1.attempts.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 ht').1
    obtain ⟨t, ht⟩ : ∃ t, u.1.attempts[j]? = some t := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨t'', ht'', hkk⟩ := hk.1 j t ht
    rw [ht'] at ht''; cases ht''
    exact ⟨t, ht, hkk, pend_congr c hkk (ho j t t' ht ht')⟩
  have hpend : ∀ j, PendIdx c r.2.1 j → PendIdx c u.1 j := by
    intro j hp t ht
    obtain ⟨t', ht', hkk⟩ := hk.1 j t ht
    obtain ⟨t0, ht0, -, hpp⟩ := hat j t' ht'
    rw [ht] at ht0; cases ht0
    exact hpp.1 (hp t' ht')
  refine ⟨hitPot_le c hh hqq hpend, ?_, ?_⟩
  · intro j t' ht' i hi
    obtain ⟨t, ht, hkk, -⟩ := hat j t' ht'
    rcases hkk.2.2.2.2.2.2.2.2.2.2.2 i hi with h | h
    · exact settled_keep hkk (hu.1 j t ht i h)
    · exact settled_keep hkk h
  · intro z hz
    rw [hT] at hz
    rcases hu.2 z hz with h | h
    · left; rw [hqq]; exact h
    · right; intro hp; exact h (hpend _ hp)

/-- **Preparing keeps the potential and the invariant.** -/
theorem hit_prep (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (u : State M × Extra M) (hu : HInv c u) :
    ∀ r ∈ (hostIX H E c a s piece (.inr (.prepare roles X u' own keys tags)) u).support,
      hitPot c r.2 ≤ hitPot c u ∧ HInv c r.2 := by
  intro r hr
  rw [prep_law] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, d, -, fr, -, ks, -, rfl⟩ := hr
  set T := prepAttempt c a roles X u' own keys tags x d fr ks
  have hold : ∀ (j : ℕ) (t : AttemptRec M), ({ u.1 with attempts := u.1.attempts ++ [T] } : State M).attempts[j]? =
      some t → u.1.attempts[j]? = some t ∨ (j = u.1.attempts.length ∧ t = T) := by
    intro j t h
    by_cases hj : j < u.1.attempts.length
    · left; rwa [List.getElem?_append_left hj] at h
    · right
      rw [List.getElem?_append_right (by omega)] at h
      have hj' : j - u.1.attempts.length = 0 := by
        have := (List.getElem?_eq_some_iff.1 h).1; simp at this; omega
      rw [hj'] at h; simp at h
      exact ⟨by omega, h.symm⟩
  have hpend : ∀ j, PendIdx c ({ u.1 with attempts := u.1.attempts ++ [T] } : State M) j → PendIdx c u.1 j := by
    intro j hp t ht
    exact hp t (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ht).1]; exact ht)
  refine ⟨hitPot_le c (by simp [book, hitOf]) (by simp [book, queryOf]) hpend, ?_, ?_⟩
  · intro j t ht i hi
    rcases hold j t ht with h | ⟨-, rfl⟩
    · exact hu.1 j t h i hi
    · exact absurd rfl hi
  · intro z hz
    rcases hu.2 z hz with h | h
    · left; simpa [book, queryOf] using h
    · right; intro hp; exact h (hpend _ hp)

/-- **A question to `G` raises the potential by at most one point's chance, and keeps the invariant.** -/
theorem hit_offsets (y : Point) (u : State M × Extra M) (hu : HInv c u) :
    mean (hostIX H E c a s piece (.inr (.offsets y)) u) (fun r => hitPot c r.2) ≤ hitPot c u + δG ∧
      ∀ r ∈ (hostIX H E c a s piece (.inr (.offsets y)) u).support, HInv c r.2 := by
  have key : ∀ r ∈ (hostIX H E c a s piece (.inr (.offsets y)) u).support,
      hitPot c r.2 ≤ hitPot c u + δG ∧ HInv c r.2 := by
    intro r hr
    obtain ⟨e1, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
    have ho := leaves_law (partiesI_offsets (PW H E) c a s piece y u.1) r' hr'
    rw [e2] at ho
    obtain ⟨hat, htab⟩ := ho
    have hh : r.2.2.hit = u.2.hit := by rw [e1]; simp [book, hitOf]
    have hqq : r.2.2.queried = y :: u.2.queried := by rw [e1]; simp [book, queryOf]
    have hpend : ∀ j, PendIdx c r.2.1 j ↔ PendIdx c u.1 j := fun j => by unfold PendIdx; rw [hat]
    refine ⟨?_, ?_, ?_⟩
    · unfold hitPot; rw [hh, add_assoc]
      gcongr
      calc (pendCount c r.2 : ℝ≥0∞) * δG ≤ (pendCount c u + 1 : ℕ) * δG := by
            gcongr
            unfold pendCount
            rw [hqq, List.toFinset_cons, Finset.filter_insert]
            split
            · refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_card fun z hz => ?_) 1)
              simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, (hpend _).1 hz.2⟩
            · refine (Finset.card_le_card fun z hz => ?_).trans (Nat.le_succ _)
              simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, (hpend _).1 hz.2⟩
        _ = pendCount c u * δG + δG := by push_cast; ring
    · intro j t ht; rw [hat] at ht; exact hu.1 j t ht
    · intro z hz
      rcases htab z hz with h | rfl
      · rcases hu.2 z h with h' | h'
        · left; rw [hqq]; exact List.mem_cons_of_mem _ h'
        · right; rwa [hpend]
      · left; rw [hqq]; exact List.mem_cons_self
  exact ⟨mean_le _ fun r hr => (key r hr).1, fun r hr => (key r hr).2⟩

set_option exponentiation.threshold 500 in
theorem card_omega : Fintype.card Omega = 2 ^ 384 := by
  simp [Omega]

/-- The point of an attempt determines the string of its hidden opening. -/
theorem point_inj {t : AttemptRec M} (hJ : t.hidden c ≠ 2) (j : ℕ) :
    Function.Injective fun ω : Omega => pointOf j (t.hide c (omegaHid c t ω)) := by
  intro ω ω' h
  have := congrArg (fun p : Point => p.2 (holder (t.hidden c))) h
  simpa [pointOf, AttemptRec.hide, omegaHid, pieceOf_holder hJ] using this

set_option exponentiation.threshold 500 in
/-- **Settling an attempt keeps the potential in the mean, and the invariant.** -/
theorem hit_settle (x : Ask M) (u : State M × Extra M) (j : ℕ) (hs : Settles c x u.1 j) (hu : HInv c u) :
    mean (lazyHost H E c a s piece (omegaKernel c) (.inr x) u) (fun r => hitPot c r.2) ≤ hitPot c u ∧
      ∀ r ∈ (lazyHost H E c a s piece (omegaKernel c) (.inr x) u).support, HInv c r.2 := by
  obtain ⟨i, msg, t, rfl, ht, h1, h2, h3⟩ := id hs
  have hlt : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  have hlazy : lazyHost H E c a s piece (omegaKernel c) (.inr (.step1 j i msg)) u =
      (omegaKernel c t).bind fun g => hostIX H E c a s piece (.inr (.step1 j i msg)) (mapAt (onlyAt j g) u.1, u.2) := by
    simp only [lazyHost, touched]
    rw [if_pos hs]
    simp [kAt, ht]
  have hunset : ¬ Settled c t := fun hset => by
    have := (hset i h1).1; exact this h2
  have hopen : Open c t := ⟨hunset, fun k => by by_contra hk; exact hunset (hu.1 j t ht k hk)⟩
  -- what every result of the step from a changed state looks like
  have hres : ∀ g ∈ (omegaKernel c t).support, ∀ r ∈ (hostIX H E c a s piece (.inr (.step1 j i msg))
      (mapAt (onlyAt j g) u.1, u.2)).support,
      r.2.2.hit = (u.2.hit || hitOf c (.step1 j i msg) (mapAt (onlyAt j g) u.1)) ∧ r.2.2.queried = u.2.queried ∧
      (∃ t'', r.2.1.attempts = (mapAt (onlyAt j g) u.1).attempts.set j t'' ∧ Settled c t'') ∧
      (∀ z, r.2.1.table z ≠ none → u.1.table z ≠ none ∨ z.1 = j) := by
    intro g hg r hr
    obtain ⟨g1, g2⟩ := kernel_fields c (omegaKernel_hide c) hg
    obtain ⟨e1, -, r', hr', e2⟩ := hostIX_mem H E c a s piece hr
    have hgj : (mapAt (onlyAt j g) u.1).attempts[j]? = some (g t) := by rw [mapAt_onlyAt_get, ht]; rfl
    have hl := leaves_law (settle_leaves (PW H E) c a s piece j i msg (mapAt (onlyAt j g) u.1) (g t) hgj
      (by rw [g1]; exact h1) (by rw [g2]; exact h2) (by rw [g1, g2]; exact h3)) r' hr'
    have htab := leaves_law (partiesI_settle_table (PW H E) c a s piece j i msg (mapAt (onlyAt j g) u.1)) r' hr'
    rw [e2] at hl htab
    refine ⟨by rw [e1]; rfl, by rw [e1]; rfl, hl, htab⟩
  -- the other attempts are as they were
  have hother : ∀ g (t'' : AttemptRec M) (k : ℕ), k ≠ j →
      ((mapAt (onlyAt j g) u.1).attempts.set j t'')[k]? = u.1.attempts[k]? := by
    intro g t'' k hk
    rw [List.getElem?_set_ne (Ne.symm hk), mapAt_get]
    have : onlyAt j g k = id := by funext t0; show (if k = j then g t0 else t0) = t0; rw [if_neg hk]
    rw [this]; simp
  have hpend : ∀ g (t'' : AttemptRec M), Settled c t'' → ∀ st' : State M,
      st'.attempts = (mapAt (onlyAt j g) u.1).attempts.set j t'' →
      ∀ k, PendIdx c st' k → PendIdx c u.1 k ∧ k ≠ j := by
    intro g t'' hset st' he k hp
    have hkj : k ≠ j := by
      rintro rfl
      have := hp t'' (by rw [he]; exact List.getElem?_set_self (by simp [mapAt, hlt]))
      exact this.1.1 hset
    refine ⟨fun t0 h0 => hp t0 (by rw [he, hother g t'' k hkj]; exact h0), hkj⟩
  have hinv : ∀ g ∈ (omegaKernel c t).support, ∀ r ∈ (hostIX H E c a s piece (.inr (.step1 j i msg))
      (mapAt (onlyAt j g) u.1, u.2)).support, HInv c r.2 := by
    intro g hg r hr
    obtain ⟨-, hq, ⟨t'', he, hset⟩, htab⟩ := hres g hg r hr
    refine ⟨fun k t0 h0 i' hi' => ?_, fun z hz => ?_⟩
    · by_cases hkj : k = j
      · subst hkj
        rw [he, List.getElem?_set_self (by simp [mapAt, hlt])] at h0
        cases h0; exact hset
      · rw [he, hother g t'' k hkj] at h0
        exact hu.1 k t0 h0 i' hi'
    · have hnp : ¬ PendIdx c r.2.1 j := fun hp =>
        (hp t'' (by rw [he]; exact List.getElem?_set_self (by simp [mapAt, hlt]))).1.1 hset
      rcases htab z hz with h | h
      · rcases hu.2 z h with h' | h'
        · left; rw [hq]; exact h'
        · right; intro hp
          exact h' (hpend g t'' hset r.2.1 he z.1 hp).1
      · right; rw [h]; exact hnp
  refine ⟨?_, ?_⟩
  swap
  · intro r hr
    rw [hlazy, PMF.mem_support_bind_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    exact hinv g hg r hr
  rw [hlazy, mean_bind]
  by_cases hJ : t.hidden c = 2
  · have hk : omegaKernel c t = PMF.pure id := by simp [omegaKernel, hJ]
    rw [hk, mean_pure]
    refine mean_le _ fun r hr => ?_
    obtain ⟨hh, hq, ⟨t'', he, hset⟩, -⟩ := hres id (by rw [hk]; simp) r hr
    have hf : hitOf c (.step1 j i msg) (mapAt (onlyAt j id) u.1) = false := by
      simp only [hitOf, mapAt_onlyAt_get, ht, Option.map_some, id]
      exact decide_eq_false fun h => h.2.2.2.1 hJ
    rw [hf, Bool.or_false] at hh
    exact hitPot_le c hh hq fun k hp => (hpend id t'' hset r.2.1 he k hp).1
  · have hk : omegaKernel c t = (unif Omega).map fun ω => (·.hide c (omegaHid c t ω)) := by
      rw [omegaKernel, if_pos ⟨hopen, hJ⟩]
    have hP : PendIdx c u.1 j := fun t0 h0 => by rw [ht] at h0; cases h0; exact ⟨hopen, hJ⟩
    set Q := u.2.queried.toFinset with hQ
    set cj := (Q.filter fun z => z.1 = j).card with hcj
    have hcount : ∀ st' : State M, (∀ k, PendIdx c st' k → PendIdx c u.1 k ∧ k ≠ j) →
        (Q.filter fun z => PendIdx c st' z.1).card + cj ≤ pendCount c u := by
      intro st' hst'
      set A := Q.filter fun z => PendIdx c u.1 z.1 ∧ z.1 ≠ j
      set B := Q.filter fun z => z.1 = j
      have hA : (Q.filter fun z => PendIdx c st' z.1).card ≤ A.card :=
        Finset.card_le_card fun z hz => by
          simp only [Finset.mem_filter, A] at hz ⊢
          exact ⟨hz.1, (hst' _ hz.2).1, (hst' _ hz.2).2⟩
      have hi : A ∩ B = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_filter, A, B, Finset.notMem_empty, iff_false]
        rintro ⟨⟨-, -, h1⟩, -, h2⟩; exact h1 h2
      have hu' : (A ∪ B).card ≤ pendCount c u := Finset.card_le_card fun z hz => by
        simp only [Finset.mem_union, Finset.mem_filter, A, B] at hz
        simp only [Finset.mem_filter]
        rcases hz with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h1, by rw [h2]; exact hP⟩
      have := Finset.card_union_add_card_inter A B
      rw [hi, Finset.card_empty, add_zero] at this
      omega
    have hpoint : mean (unif Omega) (fun ω => ind (u.1.table (pointOf j (t.hide c (omegaHid c t ω))) ≠ none)) ≤
        cj * δG := by
      have hS : {ω : Omega | u.1.table (pointOf j (t.hide c (omegaHid c t ω))) ≠ none}.encard ≤ cj := by
        rw [← (point_inj c hJ j).injOn.encard_image]
        refine (Set.encard_le_encard fun z hz => ?_).trans (le_of_eq (Set.encard_coe_eq_coe_finsetCard _))
        obtain ⟨ω, hω, rfl⟩ := hz
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨?_, rfl⟩
        rcases hu.2 _ hω with h | h
        · rw [hQ]; exact List.mem_toFinset.2 h
        · exact absurd hP h
      have := mean_unif_set _ _ hS
      rw [card_omega] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · rfl
      · rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    rw [hk, mean_map]
    calc mean (unif Omega) ((fun g => mean (hostIX H E c a s piece (.inr (.step1 j i msg))
          (mapAt (onlyAt j g) u.1, u.2)) fun r => hitPot c r.2) ∘ fun ω => (·.hide c (omegaHid c t ω)))
        ≤ mean (unif Omega) (fun ω => ind (u.2.hit = true) +
            ind (u.1.table (pointOf j (t.hide c (omegaHid c t ω))) ≠ none) + (pendCount c u - cj : ℕ) * δG) := by
          refine mean_mono _ fun ω _ => mean_le _ fun r hr => ?_
          have hmem : (fun x => x.hide c (omegaHid c t ω)) ∈ (omegaKernel c t).support := by
            rw [hk, PMF.mem_support_map_iff]; exact ⟨ω, PMF.mem_support_uniformOfFintype ω, rfl⟩
          obtain ⟨hh, hq, ⟨t'', he, hset⟩, -⟩ := hres _ hmem r hr
          have hc := hcount r.2.1 (hpend _ t'' hset r.2.1 he)
          unfold hitPot
          rw [hh]
          gcongr ?_ + ?_
          · calc ind ((u.2.hit || hitOf c (.step1 j i msg) (mapAt (onlyAt j (·.hide c (omegaHid c t ω))) u.1)) = true)
                ≤ ind (u.2.hit = true) + ind (hitOf c (.step1 j i msg)
                    (mapAt (onlyAt j (·.hide c (omegaHid c t ω))) u.1) = true) := by
                  rw [Bool.or_eq_true]; exact ind_or_le _ _
              _ ≤ _ := by
                  gcongr
                  refine ind_mono fun h => ?_
                  simp only [hitOf, mapAt_onlyAt_get, ht, Option.map_some, mapAt_table] at h
                  exact (of_decide_eq_true h).2.2.2.2
          · gcongr
            unfold pendCount at hc ⊢
            have : r.2.2.queried.toFinset = Q := by rw [hq]
            rw [this]; omega
      _ = ind (u.2.hit = true) + mean (unif Omega) (fun ω =>
            ind (u.1.table (pointOf j (t.hide c (omegaHid c t ω))) ≠ none)) + (pendCount c u - cj : ℕ) * δG := by
          rw [mean_add_const, mean_add, mean_const]
      _ ≤ ind (u.2.hit = true) + cj * δG + (pendCount c u - cj : ℕ) * δG := by gcongr
      _ ≤ hitPot c u := by
          unfold hitPot
          rw [add_assoc, ← add_mul]
          gcongr
          have : cj ≤ pendCount c u := Finset.card_le_card fun z hz => by
            simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, by rw [hz.2]; exact hP⟩
          norm_cast; omega
end Steps
end Nunatak.Band.Protocol
