import Nunatak.Engine.Proof.Laws.Defs
import Nunatak.Engine.Proof.Facts.Claims
/-! # The honest signer's halves, one coordinate at a time

The honest signer's half of an opening is, on each coordinate of the plan's items, the bit that the adder's signer sends at
the place of that opening against the corrupt signer's bits. This file also writes the honest signer's local values and the
dealt halves from the hidden values and the seeds that the corrupt signer holds. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local bit)

variable {F : Field₂} {M : EtaMac}

theorem halvesOf_mine (m t : List (Opening .commit)) : Inputs.halvesOf (runState (F := F) (M := M) m t) true = m := by
  simp [Inputs.halvesOf, runState]

theorem halvesOf_theirs (m t : List (Opening .commit)) : Inputs.halvesOf (runState (F := F) (M := M) m t) false = t := by
  simp [Inputs.halvesOf, runState]

theorem opened_runState (m t : List (Opening .commit)) (o : ℕ) (k : Fin cap) (c : Fin (Side.coords .commit)) :
    Inputs.opened (runState (F := F) (M := M) m t) o k c = m.getD o 0 k c + t.getD o 0 k c := by
  simp only [Inputs.opened, halvesOf_mine, halvesOf_theirs]

theorem outputOf_congr (T : Nunatak.Adder.Shape) {e e' : ℕ → Bit} (h : ∀ p < T.n, e p = e' p) :
    outputOf T e = outputOf T e' :=
  Finset.sum_congr rfl fun p hp => by rw [h p (Finset.mem_range.1 hp)]

theorem dealtHalves_pos (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) {s : Side} {k : Fin cap}
    (hk : k.val < rq.plan.items s) (c : Fin s.coords) :
    dealtHalves A rq sd sA sB s k c = Engine.Adder.dealt s.shape (dealerCoord A rq sd sA sB s k c).1
      (dealerCoord A rq sd sA sB s k c).2.1 (dealerCoord A rq sd sA sB s k c).2.2.1 (dealerCoord A rq sd sA sB s k c).2.2.2 :=
  if_pos hk

/-- A signer's half reads the state of its exchange only through the halves sent and received. -/
theorem myHalf_runState (hC : Facts.Causal) (I : Inputs F M) (P : Part F M) (st : RunState F M) (o : ℕ) :
    I.myHalf P st o = I.myHalf P (runState (Inputs.halvesOf st true) (Inputs.halvesOf st false)) o :=
  hC.1 F M I P _ _ o fun o' _ => by
    funext k c; rw [opened_runState]; rfl

namespace Setting
variable (S : Setting F M)

theorem inputs_nonceOpenings (ω : Hidden M) : (S.inputs ω).nonceOpenings = S.nonceOpenings := rfl

theorem inputs_A (ω : Hidden M) : (S.inputs ω).A = S.A := rfl
theorem inputs_rq (ω : Hidden M) : (S.inputs ω).rq = S.rq := rfl
theorem inputs_sid (ω : Hidden M) : (S.inputs ω).sid = S.sid := rfl
theorem inputs_honest (ω : Hidden M) : (S.inputs ω).me = S.honest := rfl
theorem inputs_hidden (ω : Hidden M) : (S.inputs ω).seedD = S.hiddenSeed ω := by simp only [inputs]
theorem inputs_seedC (ω : Hidden M) : (S.inputs ω).seedC = S.seedC := rfl
theorem inputs_gOld (ω : Hidden M) : (S.inputs ω).gOld = S.gOld := rfl

theorem inputs_openingOf (ω : Hidden M) (s : Side) (p : ℕ) : (S.inputs ω).openingOf s p = S.openingAt s p := by
  cases s <;> rfl

/-- The roundings that the honest signer computes read no hidden value. -/
theorem gAt_congr (ω ω' : Hidden M) (st : RunState F M) (j : ℕ) : (S.inputs ω).gAt st j = (S.inputs ω').gAt st j := by
  have e : ∀ k, (S.inputs ω).gFresh st k = (S.inputs ω').gFresh st k := fun k => by
    funext c
    unfold Inputs.gFresh
    refine congrArg (Nat.cast : ℕ → ZMod 8) (outputOf_congr _ fun p _ => ?_)
    simp only [Inputs.openedOn, inputs_openingOf]
  unfold Inputs.gAt
  rw [e]; rfl

theorem inputs_total (ω : Hidden M) : (S.inputs ω).total = S.total := rfl

/-! ## The list of halves sent -/

theorem sent_succ (ω : Hidden M) (t : List (Opening .commit)) (o : ℕ) :
    S.sent ω t (o + 1) = S.sent ω t o ++ [S.half ω t o] := rfl

theorem sent_len (ω : Hidden M) (t : List (Opening .commit)) : ∀ o, (S.sent ω t o).length = o
  | 0 => rfl
  | o + 1 => by rw [sent_succ, List.length_append, sent_len ω t o]; rfl

theorem sent_get (ω : Hidden M) (t : List (Opening .commit)) :
    ∀ {o o' : ℕ}, o' < o → (S.sent ω t o).getD o' 0 = S.half ω t o'
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | o + 1, o', h => by
    rw [sent_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.getD_append _ _ _ _ (by rw [sent_len]; exact h), sent_get ω t h]
    · rw [List.getD_append_right _ _ _ _ (by rw [sent_len]), sent_len, Nat.sub_self]; rfl

/-- The halves sent, as the list of the first halves. -/
theorem sent_eq_ofFn (ω : Hidden M) (t : List (Opening .commit)) :
    ∀ o, S.sent ω t o = List.ofFn fun o' : Fin o => S.half ω t o'
  | 0 => rfl
  | o + 1 => by rw [sent_succ, sent_eq_ofFn ω t o, List.ofFn_succ', List.concat_eq_append]; rfl

/-- The halves sent first are a prefix of those sent later. -/
theorem sent_take (ω : Hidden M) (t : List (Opening .commit)) {o o' : ℕ} (h : o ≤ o') :
    (S.sent ω t o').take o = S.sent ω t o := by
  induction o', h using Nat.le_induction with
  | base => exact List.take_of_length_le (by rw [sent_len])
  | succ n hn ih => rw [sent_succ, List.take_append_of_le_length (by rw [sent_len]; exact hn), ih]

/-- Two lists of halves sent open the same bits below the shorter length. -/
theorem opened_sent (ω : Hidden M) (t : List (Opening .commit)) {o o' n : ℕ} (h : n < o) (h' : n < o') :
    Inputs.opened (runState (F := F) (M := M) (S.sent ω t o) t) n =
      Inputs.opened (runState (F := F) (M := M) (S.sent ω t o') t) n := by
  funext k c; rw [opened_runState, opened_runState, S.sent_get ω t h, S.sent_get ω t h']

/-- An earlier half is the signer's half on the later state too. -/
theorem half_on (hC : Facts.Causal) (ω : Hidden M) (t : List (Opening .commit)) {o o' : ℕ} (h : o' ≤ o) :
    S.half ω t o' = (S.inputs ω).myHalf (S.part ω) (runState (S.sent ω t o) t) o' :=
  hC.1 F M _ _ _ _ o' fun n hn => S.opened_sent ω t hn (by omega)

/-! ## The bits of piece C -/

theorem rAt_nonce (ω : Hidden M) (t : List (Opening .commit)) (k : Fin cap) (c : Fin (Side.coords .nonce)) :
    S.rAt ω t .nonce k c = bit (nonceIndex ((S.seedC S.sid).nonce k) c + 1) := rfl

/-- The bits of piece C read the hidden values only through the halves of the nonce side. -/
theorem rAt_congr {ω ω' : Hidden M} {t : List (Opening .commit)}
    (h : S.sent ω t S.nonceOpenings = S.sent ω' t S.nonceOpenings) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    S.rAt ω t s k c = S.rAt ω' t s k c := by
  unfold rAt; rw [h]
  cases s
  · simp only [Inputs.indices, inputs_seedC, inputs_sid]
  · simp only [Inputs.indices, inputs_seedC, inputs_sid, inputs_A, inputs_rq, S.gAt_congr ω ω']

/-- The roundings read the openings of the nonce side alone. -/
theorem gAt_sent (ω : Hidden M) (t : List (Opening .commit)) {o : ℕ} (h : S.nonceOpenings ≤ o) (j : ℕ) :
    (S.inputs ω).gAt (runState (S.sent ω t o) t) j = (S.inputs ω).gAt (runState (S.sent ω t S.nonceOpenings) t) j := by
  unfold Inputs.gAt
  split_ifs with hj
  · have hno : S.nonceOpenings = 16 := if_pos (lt_of_le_of_lt (Nat.zero_le j) hj)
    funext c
    unfold Inputs.gFresh
    refine congrArg (Nat.cast : ℕ → ZMod 8) (outputOf_congr _ fun p hp => ?_)
    have hp' : p < 19 := hp
    have : Inputs.opened (runState (F := F) (M := M) (S.sent ω t o) t) (p - 3) =
        Inputs.opened (runState (F := F) (M := M) (S.sent ω t S.nonceOpenings) t) (p - 3) :=
      S.opened_sent ω t (by omega) (by omega)
    simp only [Inputs.openedOn, Inputs.openingOf, this]
  · rfl

theorem indices_commit (ω : Hidden M) (t : List (Opening .commit)) {o : ℕ} (h : S.nonceOpenings ≤ o) (k : Fin cap)
    (c : Fin (Side.coords .commit)) :
    ((S.inputs ω).indices (runState (S.sent ω t o) t) .commit k c).2 = S.rAt ω t .commit k c := by
  simp only [rAt, Inputs.indices, S.gAt_sent ω t h]

/-! ## The halves as bits of the adder -/

theorem myHalf_nonce (I : Inputs F M) (P : Part F M) (st : RunState F M) {o : ℕ} (ho : o < I.nonceOpenings) {k : Fin cap}
    (hk : k.val < I.rq.plan.fresh) {c : Fin (Side.coords .commit)} (hc : c.val < Side.coords .nonce) :
    I.myHalf P st o k c = halfAt (Side.shape .nonce) (I.loc P st .nonce k ⟨c.val, hc⟩)
      (I.indices st .nonce k ⟨c.val, hc⟩).2 (I.openedOn st .nonce k ⟨c.val, hc⟩) (3 + o) := by
  unfold Inputs.myHalf
  rw [if_pos ho, if_neg (by simpa [Plan.items] using hk), if_pos ho, dif_pos hc]

theorem myHalf_commit (I : Inputs F M) (P : Part F M) (st : RunState F M) {o : ℕ} (ho : ¬ o < I.nonceOpenings)
    {k : Fin cap} (hk : k.val < I.rq.plan.attempts.length) (c : Fin (Side.coords .commit)) :
    I.myHalf P st o k c = halfAt (Side.shape .commit) (I.loc P st .commit k c)
      (I.indices st .commit k c).2 (I.openedOn st .commit k c) (3 + (o - I.nonceOpenings)) := by
  unfold Inputs.myHalf
  rw [if_neg ho, if_neg (by simpa [Plan.items] using hk), if_neg ho]

/-- On a coordinate of a fresh nonce, half o of the nonce side is the adder's bit at place 3 + o. -/
theorem half_nonce (hB : Facts.Bridge) (hC : Facts.Causal) (ω : Hidden M) (t : List (Opening .commit)) {o : ℕ}
    (ho : o < S.nonceOpenings) {k : Fin cap} (hk : k.val < S.rq.plan.fresh) {c : Fin (Side.coords .commit)}
    (hc : c.val < Side.coords .nonce) :
    S.half ω t o k c = Engine.Adder.sent (Side.shape .nonce) (S.locAt ω .nonce k ⟨c.val, hc⟩)
      (S.rAt ω t .nonce k ⟨c.val, hc⟩) (S.theirsAt t .nonce k ⟨c.val, hc⟩) (3 + o) := by
  have hL : (S.inputs ω).loc (S.part ω) (runState (S.sent ω t o) t) = S.locAt ω := (hC.2.2 F M _ _ _ _).1
  have key : ∀ o' ≤ o, S.half ω t o' k c = halfAt (Side.shape .nonce) (S.locAt ω .nonce k ⟨c.val, hc⟩)
      (S.rAt ω t .nonce k ⟨c.val, hc⟩)
      ((S.inputs ω).openedOn (runState (S.sent ω t o) t) .nonce k ⟨c.val, hc⟩) (3 + o') := by
    intro o' h
    rw [S.half_on hC ω t h, myHalf_nonce (S.inputs ω) _ _ (lt_of_le_of_lt h ho) hk hc, hL]; rfl
  rw [key o le_rfl]
  refine (hB.1 _ _ _ _ (fun q => S.half ω t (q - 3) k c) _ _ fun q hq hw => ⟨?_, ?_⟩).2
  · have hw' : 3 ≤ q := hw
    show Inputs.opened (runState (S.sent ω t o) t) (q - 3) k c = _
    rw [opened_runState, S.sent_get ω t (by omega)]; rfl
  · have hw' : 3 ≤ q := hw
    show S.half ω t (q - 3) k c = _
    rw [key (q - 3) (by omega), show 3 + (q - 3) = q by omega]

/-- On a coordinate of an attempt, a half of the commitment side is the adder's bit at its place. -/
theorem half_commit (hB : Facts.Bridge) (hC : Facts.Causal) (ω : Hidden M) (t : List (Opening .commit)) {o : ℕ}
    (ho : S.nonceOpenings ≤ o) {k : Fin cap} (hk : k.val < S.rq.plan.attempts.length) (c : Fin (Side.coords .commit)) :
    S.half ω t o k c = Engine.Adder.sent (Side.shape .commit) (S.locAt ω .commit k c)
      (S.rAt ω t .commit k c) (S.theirsAt t .commit k c) (3 + (o - S.nonceOpenings)) := by
  have hL : (S.inputs ω).loc (S.part ω) (runState (S.sent ω t o) t) = S.locAt ω := (hC.2.2 F M _ _ _ _).1
  have key : ∀ o', S.nonceOpenings ≤ o' → o' ≤ o → S.half ω t o' k c = halfAt (Side.shape .commit) (S.locAt ω .commit k c)
      (S.rAt ω t .commit k c) ((S.inputs ω).openedOn (runState (S.sent ω t o) t) .commit k c)
      (3 + (o' - S.nonceOpenings)) := by
    intro o' h1 h2
    rw [S.half_on hC ω t h2, myHalf_commit (S.inputs ω) _ _ (not_lt.2 h1) hk c, hL, S.indices_commit ω t ho]; rfl
  rw [key o ho le_rfl]
  refine (hB.1 _ _ _ _ (fun q => S.half ω t (S.nonceOpenings + (q - 3)) k c) _ _ fun q hq hw => ⟨?_, ?_⟩).2
  · have hw' : 3 ≤ q := hw
    show Inputs.opened (runState (S.sent ω t o) t) (S.nonceOpenings + (q - 3)) k c = _
    rw [opened_runState, S.sent_get ω t (by omega)]; rfl
  · have hw' : 3 ≤ q := hw
    show S.half ω t (S.nonceOpenings + (q - 3)) k c = _
    rw [key _ (by omega) (by omega), show 3 + (S.nonceOpenings + (q - 3) - S.nonceOpenings) = q by omega]

/-- Outside the coordinates of the plan's items, a half is zero. -/
theorem half_zero (ω : Hidden M) (t : List (Opening .commit)) (o : ℕ) (k : Fin cap) (c : Fin (Side.coords .commit))
    (h : ¬ (k.val < S.rq.plan.items (if o < S.nonceOpenings then .nonce else .commit) ∧
      (o < S.nonceOpenings → c.val < Side.coords .nonce))) : S.half ω t o k c = 0 := by
  unfold half Inputs.myHalf
  rw [inputs_nonceOpenings]
  by_cases hk : k.val ≥ (S.inputs ω).rq.plan.items (if o < S.nonceOpenings then .nonce else .commit)
  · rw [if_pos hk]
  · have ho : o < S.nonceOpenings := by
      by_contra ho
      exact h ⟨not_le.1 hk, fun h' => absurd h' ho⟩
    have hc : ¬ c.val < Side.coords .nonce := fun hc => h ⟨not_le.1 hk, fun _ => hc⟩
    rw [if_neg hk, if_pos ho, dif_neg hc]

/-- **The halves are the adder's bits.** The honest signer's half o is, on each coordinate of the plan's items, the bit that
the adder's signer sends at the place of that opening against the corrupt signer's bits, and zero elsewhere. -/
theorem half_eq (hB : Facts.Bridge) (hC : Facts.Causal) (ω : Hidden M) (t : List (Opening .commit)) (o : ℕ) (k : Fin cap)
    (c : Fin (Side.coords .commit)) :
    S.half ω t o k c = if o < S.nonceOpenings then
      (if h : k.val < S.rq.plan.fresh ∧ c.val < 1280 then
        Engine.Adder.sent (Side.shape .nonce) (S.locAt ω .nonce k ⟨c.val, h.2⟩) (S.rAt ω t .nonce k ⟨c.val, h.2⟩)
          (S.theirsAt t .nonce k ⟨c.val, h.2⟩) (3 + o) else 0)
      else (if k.val < S.rq.plan.attempts.length then
        Engine.Adder.sent (Side.shape .commit) (S.locAt ω .commit k c) (S.rAt ω t .commit k c)
          (S.theirsAt t .commit k c) (3 + (o - S.nonceOpenings)) else 0) := by
  split_ifs with ho h hk
  · exact S.half_nonce hB hC ω t ho h.1 h.2
  · exact S.half_zero ω t o k c fun h' => h ⟨by simpa [ho, Plan.items] using h'.1, h'.2 ho⟩
  · exact S.half_commit hB hC ω t (not_lt.1 ho) hk c
  · exact S.half_zero ω t o k c fun h' => hk (by simpa [ho, Plan.items] using h'.1)

/-! ## Local values and dealt halves -/

/-- The honest signer's index on one coordinate, from the hidden values. -/
def hidIndex (ω : Hidden M) : (s : Side) → Fin cap → Fin s.coords → ℕ
  | .nonce, k, c => nonceIndex (ω.1.nonce k) c
  | .commit, a, c => commitIndex S.A (pieceOf S.honest) 0
      (noncePiece (S.hiddenSeed ω) S.sid S.rq.plan (S.rq.plan.placeOf a.val)) (ω.1.attempt a) (ω.1.eta a) c

/-- The corrupt signer's index on one coordinate, from the seed that it shares with the dealer. -/
def ownIndex : (s : Side) → Fin cap → Fin s.coords → ℕ
  | .nonce, k, c => nonceIndex ((S.own S.sid).nonce k) c
  | .commit, a, c => commitIndex S.A (pieceOf S.i) 0 (noncePiece S.own S.sid S.rq.plan (S.rq.plan.placeOf a.val))
      ((S.own S.sid).attempt a) ((S.own S.sid).eta a) c

/-- The corrupt signer's halves from the seed that it shares with the dealer. -/
def ownHalves : (s : Side) → Halves s := if S.i = 1 then (S.own S.sid).halvesB else (S.own S.sid).halves

theorem hidden_nonce (ω : Hidden M) : (S.hiddenSeed ω S.sid).nonce = ω.1.nonce := by simp [hiddenSeed]
theorem hidden_attempt (ω : Hidden M) : (S.hiddenSeed ω S.sid).attempt = ω.1.attempt := by simp [hiddenSeed]
theorem hidden_eta (ω : Hidden M) : (S.hiddenSeed ω S.sid).eta = ω.1.eta := by simp [hiddenSeed]
theorem hidden_halves (ω : Hidden M) (h : S.i = 1) : (S.hiddenSeed ω S.sid).halves = ω.2 := by simp [hiddenSeed, h]
theorem hidden_halvesB (ω : Hidden M) (h : S.i = 0) : (S.hiddenSeed ω S.sid).halvesB = ω.2 := by simp [hiddenSeed, h]

/-- The hidden piece of a nonce of the plan reads the hidden values only through their nonce pieces. -/
theorem noncePiece_congr {ω ω' : Hidden M} (h : ω.1.nonce = ω'.1.nonce) (j : ℕ) :
    noncePiece (S.hiddenSeed ω) S.sid S.rq.plan j = noncePiece (S.hiddenSeed ω') S.sid S.rq.plan j := by
  have e : ∀ s', (S.hiddenSeed ω s').nonce = (S.hiddenSeed ω' s').nonce := fun s' => by
    by_cases hs : s' = S.sid <;> simp [hiddenSeed, hs, h]
  unfold noncePiece
  split <;> simp only [e]

theorem cases_i : (S.i = 0 ∧ S.i ≠ 1 ∧ S.honest = 1) ∨ (S.i = 1 ∧ S.honest = 0) := by
  unfold honest
  generalize S.i = i
  revert i; decide

theorem seeds_of_one (ω : Hidden M) (h : S.i = 1) : S.seeds ω 0 = S.hiddenSeed ω ∧ S.seeds ω 1 = S.own := by
  unfold seeds; rw [h]
  exact ⟨by rw [if_neg (by decide), if_neg (by decide)], by rw [if_pos (by decide)]⟩

theorem seeds_of_zero (ω : Hidden M) (h : S.i = 0) : S.seeds ω 0 = S.own ∧ S.seeds ω 1 = S.hiddenSeed ω := by
  unfold seeds; rw [h]
  exact ⟨by rw [if_pos (by decide)], by rw [if_neg (by decide), if_neg (by decide)]⟩

/-- The honest signer's local values: the first signer's from its index and halves, or the second signer's from its index,
its halves and the dealt halves. -/
theorem locAt_eq (ω : Hidden M) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    S.locAt ω s k c = if S.i = 1 then Engine.Adder.local₁ (S.hidIndex ω s k c) (ω.2 s k c)
      else Engine.Adder.local₂ (S.hidIndex ω s k c) (ω.2 s k c) (S.dealt ω s k c) := by
  have hi : ((S.inputs ω).indices (runState [] []) s k c).1 = S.hidIndex ω s k c := by
    cases s
    · simp only [Inputs.indices, hidIndex, inputs_hidden, inputs_sid, hidden_nonce]
    · simp only [Inputs.indices, hidIndex, inputs_hidden, inputs_sid, inputs_A, inputs_honest, inputs_rq, hidden_attempt,
        hidden_eta]
  unfold locAt Inputs.loc localOf
  rw [hi]
  rcases S.cases_i with ⟨h0, h1, hh⟩ | ⟨h1, hh⟩
  · have hm : ¬ (S.inputs ω).me = 0 := by show ¬ S.honest = 0; rw [hh]; decide
    have hd : Inputs.dealtIn (S.part ω) s = S.dealt ω s := by
      unfold part; rw [if_neg h1]; cases s <;> rfl
    rw [if_neg hm, if_neg hm, if_neg h1, hd]
    rw [inputs_hidden, inputs_sid, S.hidden_halvesB ω h0]
  · have hm : (S.inputs ω).me = 0 := hh
    rw [if_pos hm, if_pos hm, if_pos h1]
    rw [inputs_hidden, inputs_sid, S.hidden_halves ω h1]

theorem locAt_nonce (ω : Hidden M) (k : Fin cap) (c : Fin (Side.coords .nonce)) :
    S.locAt ω .nonce k c = if S.i = 1 then Engine.Adder.local₁ (nonceIndex (ω.1.nonce k) c) (ω.2 .nonce k c)
      else Engine.Adder.local₂ (nonceIndex (ω.1.nonce k) c) (ω.2 .nonce k c) (S.dealt ω .nonce k c) :=
  S.locAt_eq ω .nonce k c

theorem locAt_commit (ω : Hidden M) (k : Fin cap) (c : Fin (Side.coords .commit)) :
    S.locAt ω .commit k c = if S.i = 1 then Engine.Adder.local₁ (commitIndex S.A (pieceOf S.honest) 0
        (noncePiece (S.hiddenSeed ω) S.sid S.rq.plan (S.rq.plan.placeOf k.val)) (ω.1.attempt k) (ω.1.eta k) c)
        (ω.2 .commit k c)
      else Engine.Adder.local₂ (commitIndex S.A (pieceOf S.honest) 0
        (noncePiece (S.hiddenSeed ω) S.sid S.rq.plan (S.rq.plan.placeOf k.val)) (ω.1.attempt k) (ω.1.eta k) c)
        (ω.2 .commit k c) (S.dealt ω .commit k c) :=
  S.locAt_eq ω .commit k c

/-- The dealt halves on one coordinate: the adder's, from the hidden index and halves and the corrupt signer's, at the
plan's items, and zero elsewhere. -/
theorem dealt_apply (ω : Hidden M) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    S.dealt ω s k c = if k.val < S.rq.plan.items s then
      (if S.i = 1 then Engine.Adder.dealt s.shape (S.hidIndex ω s k c) (S.ownIndex s k c) (ω.2 s k c) (S.ownHalves s k c)
        else Engine.Adder.dealt s.shape (S.ownIndex s k c) (S.hidIndex ω s k c) (S.ownHalves s k c) (ω.2 s k c))
      else 0 := by
  unfold dealt ownHalves
  by_cases hk : k.val < S.rq.plan.items s
  swap
  · rw [if_neg hk]; exact if_neg hk
  rw [if_pos hk, dealtHalves_pos _ _ _ _ _ hk]
  rcases S.cases_i with ⟨h0, h1, hh⟩ | ⟨h1, hh⟩
  · rw [(S.seeds_of_zero ω h0).1, (S.seeds_of_zero ω h0).2, if_neg h1, if_neg h1]
    cases s
    · simp only [dealerCoord, hidIndex, ownIndex, hidden_nonce, S.hidden_halvesB ω h0]
      rfl
    · simp only [dealerCoord, hidIndex, ownIndex, hidden_attempt, hidden_eta, S.hidden_halvesB ω h0, hh, h0]
      rfl
  · rw [(S.seeds_of_one ω h1).1, (S.seeds_of_one ω h1).2, if_pos h1, if_pos h1]
    cases s
    · simp only [dealerCoord, hidIndex, ownIndex, hidden_nonce, S.hidden_halves ω h1]
      rfl
    · simp only [dealerCoord, hidIndex, ownIndex, hidden_attempt, hidden_eta, S.hidden_halves ω h1, hh, h1]
      rfl

/-- The halves of the nonce side read the hidden values only through the nonce pieces and the halves of that side. -/
theorem sent_nonce_congr (hB : Facts.Bridge) (hC : Facts.Causal) {ω ω' : Hidden M} (hn : ω.1.nonce = ω'.1.nonce)
    (hh : ω.2 .nonce = ω'.2 .nonce) (t : List (Opening .commit)) :
    S.sent ω t S.nonceOpenings = S.sent ω' t S.nonceOpenings := by
  have hi : S.hidIndex ω .nonce = S.hidIndex ω' .nonce := by
    funext k c; simp only [hidIndex, hn]
  have hl : ∀ k c, S.locAt ω .nonce k c = S.locAt ω' .nonce k c := fun k c => by
    rw [locAt_eq, locAt_eq, dealt_apply, dealt_apply, hi, hh]
  rw [sent_eq_ofFn, sent_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => funext fun k => funext fun c => ?_)
  rw [S.half_eq hB hC, S.half_eq hB hC, if_pos o.2, if_pos o.2]
  simp only [hl, rAt_nonce]

/-- The bits of piece C read the hidden values only through the nonce pieces and the halves of the nonce side. -/
theorem rAt_of_nonce (hB : Facts.Bridge) (hC : Facts.Causal) {ω ω' : Hidden M} (hn : ω.1.nonce = ω'.1.nonce)
    (hh : ω.2 .nonce = ω'.2 .nonce) (t : List (Opening .commit)) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    S.rAt ω t s k c = S.rAt ω' t s k c :=
  S.rAt_congr (S.sent_nonce_congr hB hC hn hh t) s k c
end Setting
end Nunatak.Engine.Laws
