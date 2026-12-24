import Nunatak.Band.Proof.Protocol.CoupleStep2
/-! # Step 4 is coupled

An honest signer takes the other signer's fine cells, checks the coarse cells that it heard against the dealer's word and
runs the test. Both sides act only where this signer has seen the challenge, so only on a settled attempt, where this
signer is honest.

If the other signer is honest, the lazy parties hold the true coarse cells, band and fine cells of both signers, so their
verdict is the true one, which the online game showed. If it is corrupt, the hidden piece is this signer's, and both sides
check the same coarse cells against the same true part. After that check the band is the true one and within the cap, so
the online game showed this signer's true fine cells, and both sides run the same test. On a pass of the second signer
with the true fine cells of the first, its low bits are those of its true part, which both sides find: the lazy parties
from the part itself, and the simulator from the response less the parts of the two other pieces. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

private theorem not_settles_step4 {c : Corruption} {st : State M} (j : ℕ) (i : Signer) (m : Fine) :
    ∀ j', ¬ Settles c (.step4 j i m) st j' := fun _ ⟨_, _, _, h, _⟩ => by cases h

/-- Where the other signer is corrupt, the hidden piece is this signer's. -/
private theorem hidden_bad4 {c : Corruption} {t : AttemptRec M} {i : Signer} (h : c.At t.roles (roleOf i.rev)) :
    t.hidden c = pieceOf i := by
  simp only [AttemptRec.hidden]; rw [h.2]; fin_cases i <;> rfl

private theorem pieceOf_rev_ne4 (i : Signer) : pieceOf i.rev ≠ pieceOf i := by fin_cases i <;> decide

private theorem pieceOf_ne_two4 (i : Signer) : (2 : Piece) ≠ pieceOf i := by fin_cases i <;> decide

/-- A value listed by signer is its own entry beside the other's. -/
private theorem both_self4 {α : Type} (f : Signer → α) (i : Signer) : both i (f i) (f i.rev) = f := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

/-- The low bits read the side of ψ alone, and ψ is the sum of the three parts. -/
private theorem low_rest4 (p : Piece → ModPair) (z : ModPair) :
    lowOf (((∑ K, p K).1, 0) - p 0 - p 2 + z) = lowOf (p 1 + z) := by
  have e : (((∑ K, p K).1, (0 : Vec 6 Fq)) - p 0 - p 2 + z).1 = (p 1 + z).1 := by
    simp only [Prod.fst_add, Prod.fst_sub, Fin.sum_univ_three]; abel
  unfold lowOf; rw [e]

section Step4
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

/-- Off the hidden piece, the simulator's parts are the true ones. -/
private theorem partAt_off4 {t t' : AttemptRec M} {o : Option Shown}
    (hr : ARel H E c a s (piecesOf s c named) t t' o) (ch : Fin 256 → ℤ) (K : Piece) (hK : K ≠ t.hidden c) :
    partAt a.2 named t' ch K = partAt a.2 (piecesOf s c named) t ch K := by
  obtain ⟨hX, hu⟩ := hr.offJ K hK
  simp only [partAt, hr.g, hX, hu, hr.roles, keyPieceAt_named c s named t.roles K hK]

/-- Storing the verdict and the fine cells that an honest signer heard keeps what a settled attempt holds. -/
private theorem setInv_step4 {t : AttemptRec M} {msg : Bytes} (hS : SetInv H E c a s (piecesOf s c named) t msg)
    (i : Signer) (f : Fine) (b : Bool) (hb : t.band i ≠ none)
    (hfine : ¬ c.At t.roles (roleOf i) → ¬ c.At t.roles (roleOf i.rev) →
      f = trueFine H E a s (piecesOf s c named) t msg i.rev)
    (hver : ¬ c.At t.roles (roleOf i) → ¬ c.At t.roles (roleOf i.rev) →
      b = decide (TruePass H E a s (piecesOf s c named) t msg))
    (hbadv : ¬ c.At t.roles (roleOf i) → c.At t.roles (roleOf i.rev) →
      t.topHeard i = some (trueTop H E a s (piecesOf s c named) t msg i.rev) ∧
      b = decide (Accepts (trueShared H E a s (piecesOf s c named) t msg) (trueTop H E a s (piecesOf s c named) t msg)
        (both i (trueFine H E a s (piecesOf s c named) t msg i) f))) :
    SetInv H E c a s (piecesOf s c named)
      { t with fineHeard := update t.fineHeard i (some f), verdict := update t.verdict i (some b) } msg :=
  { hS with
    verdictBand := fun k hk => by
      by_cases hki : k = i
      · subst hki; exact ⟨hb, by simp⟩
      · simp only [update_of_ne hki] at hk ⊢; exact hS.verdictBand k hk
    fine := fun k hk hk' hne => by
      by_cases hki : k = i
      · subst hki; simp only [update_self]; rw [hfine hk hk']; rfl
      · simp only [update_of_ne hki] at hne ⊢; exact hS.fine k hk hk' hne
    verdict := fun k hk hk' hne => by
      by_cases hki : k = i
      · subst hki; simp only [update_self]; rw [hver hk hk']; rfl
      · simp only [update_of_ne hki] at hne ⊢; exact hS.verdict k hk hk' hne
    badVerdict := fun k b' hk hk' hv => by
      by_cases hki : k = i
      · subst hki
        simp only [update_self, Option.some.injEq] at hv
        subst hv
        obtain ⟨htop, hb'⟩ := hbadv hk hk'
        exact ⟨f, htop, by simp, hb'⟩
      · simp only [update_of_ne hki] at hv ⊢; exact hS.badVerdict k b' hk hk' hv }

/-- Storing the verdict and the fine cells keeps the relation of a settled attempt. -/
private theorem arel_step4 {t t' : AttemptRec M} {o : Option Shown} {msg : Bytes}
    (hr : ARel H E c a s (piecesOf s c named) t t' o) (hset : Settled c t)
    (ho : o = some (shownT H E a s (piecesOf s c named) t msg c).1) (hown : t'.own = t.own) (htag : t'.tag = t.tag)
    (i : Signer) (f f' : Fine) (b b' : Bool)
    (hS1 : SetInv H E c a s (piecesOf s c named)
      { t with fineHeard := update t.fineHeard i (some f), verdict := update t.verdict i (some b) } msg)
    (hff : c.At t.roles (roleOf i.rev) → f' = f) (hbb : b' = b) :
    ARel H E c a s (piecesOf s c named)
      { t with fineHeard := update t.fineHeard i (some f), verdict := update t.verdict i (some b) }
      { t' with fineHeard := update t'.fineHeard i (some f'), verdict := update t'.verdict i (some b') } o :=
  { hr with
    verdict := by simp only [hr.verdict, hbb]
    heardBad := fun k hk => by
      refine ⟨(hr.heardBad k hk).1, ?_⟩
      by_cases hki : k = i
      · subst hki; simp only [update_self, hff hk]
      · simp only [update_of_ne hki]; exact (hr.heardBad k hk).2
    heardNone := fun k => by
      refine ⟨(hr.heardNone k).1, ?_⟩
      by_cases hki : k = i
      · subst hki; simp
      · simp only [update_of_ne hki]; exact (hr.heardNone k).2
    settled := fun _ => ⟨msg, ho, hS1, hown, htag⟩
    unsettled := fun hn => absurd hset hn }

/-- Two steps that draw nothing are coupled when their replies are equal and the invariant holds of the new states. -/
private theorem couple_pure4 (x : Ask M) (u : State M × Extra M) (v : SimState M × Log)
    (r1 : Two (PW H E).R Ask.Reply (.inr x) × State M) (r2 : (Two (PW H E).R Ask.Reply (.inr x) × SimState M) × Log)
    (h1 : partiesI (PW H E) c a s (piecesOf s c named) (.inr x) u.1 = pure r1)
    (h2 : (simulator (PW H E) c a (image a.2 s) named (.inr x) v.1).serve (onlineHost H E a s) v.2 = pure r2)
    (hr : r1.1 = r2.1.1) (hc : ∀ e, CInv H E c a s (piecesOf s c named) (r1.2, e) (r2.1.2, r2.2)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (hostIX H E c a s (piecesOf s c named) (.inr x) u) (hostO H E c a s named (.inr x) v) := by
  rw [hostIX_of H E c a s _ x u _ h1, hostO_of H E c a s named x v _ h2]
  exact coupled_pure_pure r1 r2 _ _ ⟨hr, hc _⟩

end Step4

/-- **Step 4 is coupled.** -/
theorem couple_step4 (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (_hs : s ∈ Stock.key.support) (named : Party → ModPair) (j : ℕ) (i : Signer) (m : Fine) (u : State M × Extra M)
    (v : SimState M × Log) (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step4 j i m)) u)
      (hostO H E c a s named (.inr (.step4 j i m)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u (not_settles_step4 j i m)]
  rcases ht : u.1.attempts[j]? with _ | t
  · have ht' := sim_none H E c a s named hi ht
    exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
      (by simp only [partiesI, parties, ht]) (by simp only [simulator, ht']; rfl) rfl
      fun e => ⟨hi.log, hi.table, hi.len, hi.rel, hi.past⟩
  obtain ⟨t', ht', hr⟩ := sim_some H E c a s named hi ht
  have hkeep : ∀ e, CInv H E c a s (piecesOf s c named) (u.1, e) v :=
    fun e => ⟨hi.log, hi.table, hi.len, hi.rel, hi.past⟩
  rcases hse : t.seen i with _ | ⟨ch, ζ⟩
  · have hse' : t'.seen i = none := by rw [hr.seen, hse]
    exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
      (by simp only [partiesI, parties, ht, hse]) (by simp only [simulator, ht', hse']; rfl) rfl hkeep
  have hih : ¬ c.At t.roles (roleOf i) := by
    intro h
    by_cases hset : Settled c t
    · have := (hr.settled hset).choose_spec.2.1.seenBad i h
      rw [hse] at this; cases this
    · have := (hr.unsettled hset).2.1.2 i
      rw [hse] at this; cases this
  have hset : Settled c t := by
    by_contra hn
    have := (hr.unsettled hn).2.1.2 i
    rw [hse] at this; cases this
  obtain ⟨msg, ho, hS, hown, htag⟩ := hr.settled hset
  obtain ⟨rfl, rfl⟩ : ch = trueCh H E a s t msg ∧ ζ = t.trueOffsets := by
    have := hS.seen i hih (by rw [hse]; simp)
    rw [hse] at this
    exact Prod.mk.inj (Option.some.inj this)
  have hse' : t'.seen i = some (trueCh H E a s t msg, t.trueOffsets) := by rw [hr.seen, hse]
  rcases hth : t.topHeard i with _ | h
  · have hth' : t'.topHeard i = none := (hr.heardNone i).1.2 hth
    exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
      (by simp only [partiesI, parties, ht, hse, hth]) (by simp only [simulator, ht', hse', hth']; rfl) rfl hkeep
  obtain ⟨h', hth'⟩ : ∃ h', t'.topHeard i = some h' :=
    Option.ne_none_iff_exists'.1 fun e => by rw [(hr.heardNone i).1.1 e] at hth; cases hth
  rcases hb : t.band i with _ | π
  · have hb' : t'.band i = none := by rw [hr.band, hb]
    exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
      (by simp only [partiesI, parties, ht, hse, hth, hb]) (by simp only [simulator, ht', hse', hth', hb']; rfl) rfl hkeep
  have hb' : t'.band i = some π := by rw [hr.band, hb]
  have hkey : ∑ K, keyPieceAt (piecesOf s c named) t.roles K = (modq s.1, modq s.2) := sum_keyPieceAt_pieces c s named _
  have hx := shownT_eq H E a s (piecesOf s c named) t msg c hS.g hkey
  by_cases hB : c.At t.roles (roleOf i.rev)
  · have hB' : c.At t'.roles (roleOf i.rev) := by rw [hr.roles]; exact hB
    obtain rfl : h = h' := by
      have := (hr.heardBad i hB).1; rw [hth, hth'] at this; exact (Option.some.inj this).symm
    have hJ : t.hidden c = pieceOf i := hidden_bad4 hB
    have hsend : sender (t.hidden c) = some i := sender_bad hB
    have hother : sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets i.rev =
        sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i.rev := by
      simp only [sentAt, partAt_off4 H E c a s named hr _ _ (by rw [hJ]; exact pieceOf_rev_ne4 i)]
    by_cases hC : t.verdict i = none ∧ t.stopped i = false
    swap
    · have hC' : ¬ (t'.verdict i = none ∧ t'.stopped i = false ∧
          (c.At t'.roles (roleOf i.rev) ∨ t'.band i.rev ≠ none)) := by
        rw [hr.verdict, hr.stopped]; exact fun h => hC ⟨h.1, h.2.1⟩
      exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
        (by simp only [partiesI, parties, ht, hse, hth, hb, hB, if_true]; rw [if_neg hC])
        (by simp only [simulator, ht', hse', hth', hb', ho]; rw [if_neg hC']; rfl) rfl hkeep
    have hC' : t'.verdict i = none ∧ t'.stopped i = false ∧ (c.At t'.roles (roleOf i.rev) ∨ t'.band i.rev ≠ none) := by
      rw [hr.verdict, hr.stopped]; exact ⟨hC.1, hC.2, Or.inl hB'⟩
    by_cases hck : h = topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i.rev)
    swap
    · have hck' : ¬ (c.At t'.roles (roleOf i.rev) →
          h = topOf (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets i.rev)) := by
        rw [hother]; exact fun e => hck (e hB')
      exact couple_pure4 H E c a s named _ u v (none, u.1.put j (t.stop i)) ((none, v.1.put j (t'.stop i)), v.2)
        (by simp only [partiesI, parties, ht, hse, hth, hb, hB, if_true]; rw [if_pos hC, if_neg hck])
        (by simp only [simulator, ht', hse', hth', hb', ho]; rw [if_pos hC', if_neg hck']; rfl) rfl
        fun e => cinv_put H E c a s named hi ht _ _ e (arel_stop H E c a s named hr i)
    have hck' : c.At t'.roles (roleOf i.rev) →
        h = topOf (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets i.rev) := fun _ => by
      rw [hother]; exact hck
    have htrue : h = trueTop H E a s (piecesOf s c named) t msg i.rev := hck
    obtain ⟨h0, hth0, hπ, hmem⟩ := hS.badBand i π hih hB hb
    obtain rfl : h = h0 := by rw [hth] at hth0; exact Option.some.inj hth0
    obtain rfl : π = trueBand H E a s (piecesOf s c named) t msg := by
      rw [hπ]; show _ = bandOf _ _; rw [htrue, both_self4]
    have hxtop : ((shownT H E a s (piecesOf s c named) t msg c).1.1.top).getD 0 =
        topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i) := by
      rw [hx, hsend]; rfl
    have hxfine : ((shownT H E a s (piecesOf s c named) t msg c).1.1.fine).getD (fun _ => none, fun _ => none) =
        fineOf (trueBand H E a s (piecesOf s c named) t msg)
          (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i) := by
      rw [hx, hsend, if_pos hmem]; rfl
    have hsh : sharedAt a.2 (image a.2 s) named t' (trueCh H E a s t msg) t.trueOffsets =
        sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets := by
      have h2 : (2 : Piece) ≠ t.hidden c := by rw [hJ]; exact pieceOf_ne_two4 i
      simp only [sharedAt, partAt_off4 H E c a s named hr _ 2 h2, (hr.offJ 2 h2).2]
    have e1 : both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) h =
        trueTop H E a s (piecesOf s c named) t msg := by
      rw [htrue]; exact both_self4 (trueTop H E a s (piecesOf s c named) t msg) i
    have hPa : Accepts (sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets)
          (both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) h)
          (both i (fineOf (trueBand H E a s (piecesOf s c named) t msg)
            (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) m) ↔
        Accepts (sharedAt a.2 (image a.2 s) named t' (trueCh H E a s t msg) t.trueOffsets)
          (both i ((shownT H E a s (piecesOf s c named) t msg c).1.1.top.getD 0) h)
          (both i ((shownT H E a s (piecesOf s c named) t msg c).1.1.fine.getD (fun _ => none, fun _ => none)) m) := by
      rw [hsh, hxtop, hxfine]
    have hP : Accepts (sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets)
          (both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) h)
          (both i (fineOf (trueBand H E a s (piecesOf s c named) t msg)
            (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) m) ↔
        (if c.At t'.roles (roleOf i.rev) then
          Accepts (sharedAt a.2 (image a.2 s) named t' (trueCh H E a s t msg) t.trueOffsets)
            (both i ((shownT H E a s (piecesOf s c named) t msg c).1.1.top.getD 0) h)
            (both i ((shownT H E a s (piecesOf s c named) t msg c).1.1.fine.getD (fun _ => none, fun _ => none)) m)
        else (shownT H E a s (piecesOf s c named) t msg c).1.1.pass = true) := by
      rw [if_pos hB']; exact hPa
    refine couple_pure4 H E c a s named _ u v ?r1 ?r2 ?h1 ?h2 ?hr ?hc
    case h1 =>
      simp only [partiesI, parties, ht, hse, hth, hb, hB, if_true]; rw [if_pos hC, if_pos hck]
    case h2 =>
      simp only [simulator, ht', hse', hth', hb', ho]; rw [if_pos hC', if_pos hck']; rfl
    case hr =>
      refine congrArg some (Prod.ext (decide_eq_decide.2 hP) ?_)
      dsimp only
      split
      · rename_i h1
        split
        · rename_i h2
          obtain ⟨rfl, hP1, -, hmF⟩ := h1
          have hTP : TruePass H E a s (piecesOf s c named) t msg := by
            have e2 : both 1 (fineOf (trueBand H E a s (piecesOf s c named) t msg)
                (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1)) m =
                trueFine H E a s (piecesOf s c named) t msg := by
              rw [hmF]; exact both_self4 (trueFine H E a s (piecesOf s c named) t msg) 1
            rw [e1, e2] at hP1
            exact hP1
          rw [hx]
          simp only [if_pos hTP, Option.map_some]
          have h0 : (0 : Piece) ≠ t.hidden c := by rw [hJ]; decide
          have h2' : (2 : Piece) ≠ t.hidden c := by rw [hJ]; decide
          rw [partAt_off4 H E c a s named hr _ 0 h0, partAt_off4 H E c a s named hr _ 2 h2']
          exact congrArg some (low_rest4
            (fun K => partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K) (t.trueOffsets 1)).symm
        · rename_i h2
          exact absurd ⟨h1.1, hPa.1 h1.2.1, hB', by rw [hother]; exact h1.2.2.2⟩ h2
      · rename_i h1
        split
        · rename_i h2
          exact absurd ⟨h2.1, hPa.2 h2.2.1, trivial, by rw [← hother]; exact h2.2.2.2⟩ h1
        · rfl
    case hc =>
      intro e
      refine cinv_put H E c a s named hi ht _ _ e (arel_step4 H E c a s named hr hset ho hown htag i m m _ _ ?_
        (fun _ => rfl) (decide_eq_decide.2 hP.symm))
      refine setInv_step4 H E c a s named hS i m _ (by rw [hb]; simp) (fun _ hn => absurd hB hn)
        (fun _ hn => absurd hB hn) fun _ _ => ⟨by rw [hth, htrue], decide_eq_decide.2 ?_⟩
      rw [e1]
      exact Iff.rfl
  · have hB' : ¬ c.At t'.roles (roleOf i.rev) := by rw [hr.roles]; exact hB
    have hrr : ¬ c.At t.roles (roleOf i.rev.rev) := by rw [Fin.rev_rev]; exact hih
    obtain rfl : π = trueBand H E a s (piecesOf s c named) t msg := by
      have := hS.band i hih hB (by rw [hb]; simp); rw [hb] at this; exact Option.some.inj this
    have htrue : h = trueTop H E a s (piecesOf s c named) t msg i.rev := by
      have := hS.top i hih hB (by rw [hth]; simp); rw [hth] at this; exact Option.some.inj this
    rcases hbr : t.band i.rev with _ | π'
    · have hC' : ¬ (t'.verdict i = none ∧ t'.stopped i = false ∧
          (c.At t'.roles (roleOf i.rev) ∨ t'.band i.rev ≠ none)) := by
        rw [hr.band, hbr]; exact fun h => h.2.2.elim hB' fun e => e rfl
      have hhe : ((t.seen i.rev).bind fun o => (t.band i.rev).map fun π =>
          fineOf π (sentAt a.2 (piecesOf s c named) t o.1.2.2 o.2 i.rev)) = none := by
        rw [hbr]; cases t.seen i.rev <;> rfl
      exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
        (by simp only [partiesI, parties, ht, hse, hth, hb, hB, if_false, hhe])
        (by simp only [simulator, ht', hse', hth', hb', ho]; rw [if_neg hC']; rfl) rfl hkeep
    have hsr : t.seen i.rev = some (trueCh H E a s t msg, t.trueOffsets) :=
      hS.seen i.rev hB (hS.topSeen i.rev (hS.bandTop i.rev (by rw [hbr]; simp)))
    obtain rfl : π' = trueBand H E a s (piecesOf s c named) t msg := by
      have := hS.band i.rev hB hrr (by rw [hbr]; simp); rw [hbr] at this; exact Option.some.inj this
    have hhe : ((t.seen i.rev).bind fun o => (t.band i.rev).map fun π =>
        fineOf π (sentAt a.2 (piecesOf s c named) t o.1.2.2 o.2 i.rev)) =
        some (trueFine H E a s (piecesOf s c named) t msg i.rev) := by
      rw [hsr, hbr]; rfl
    have hbr' : t'.band i.rev ≠ none := by rw [hr.band, hbr]; simp
    by_cases hC : t.verdict i = none ∧ t.stopped i = false
    swap
    · have hC' : ¬ (t'.verdict i = none ∧ t'.stopped i = false ∧
          (c.At t'.roles (roleOf i.rev) ∨ t'.band i.rev ≠ none)) := by
        rw [hr.verdict, hr.stopped]; exact fun h => hC ⟨h.1, h.2.1⟩
      exact couple_pure4 H E c a s named _ u v (none, u.1) ((none, v.1), v.2)
        (by simp only [partiesI, parties, ht, hse, hth, hb, hB, if_false, hhe]; rw [if_neg hC])
        (by simp only [simulator, ht', hse', hth', hb', ho]; rw [if_neg hC']; rfl) rfl hkeep
    have hC' : t'.verdict i = none ∧ t'.stopped i = false ∧
        (c.At t'.roles (roleOf i.rev) ∨ t'.band i.rev ≠ none) := by
      rw [hr.verdict, hr.stopped]; exact ⟨hC.1, hC.2, Or.inr hbr'⟩
    have hck : h = topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i.rev) := htrue
    have hck' : c.At t'.roles (roleOf i.rev) →
        h' = topOf (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets i.rev) := fun e => absurd e hB'
    have e1 : both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) h =
        trueTop H E a s (piecesOf s c named) t msg := by
      rw [htrue]; exact both_self4 (trueTop H E a s (piecesOf s c named) t msg) i
    have e2 : both i (fineOf (trueBand H E a s (piecesOf s c named) t msg)
        (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i))
        (trueFine H E a s (piecesOf s c named) t msg i.rev) = trueFine H E a s (piecesOf s c named) t msg :=
      both_self4 (trueFine H E a s (piecesOf s c named) t msg) i
    have hP : Accepts (sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets)
          (both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) h)
          (both i (fineOf (trueBand H E a s (piecesOf s c named) t msg)
            (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i))
            (trueFine H E a s (piecesOf s c named) t msg i.rev)) ↔
        TruePass H E a s (piecesOf s c named) t msg := by
      rw [e1, e2]; exact Iff.rfl
    refine couple_pure4 H E c a s named _ u v ?q1 ?q2 ?gh1 ?gh2 ?ghr ?ghc
    case gh1 =>
      simp only [partiesI, parties, ht, hse, hth, hb, hB, if_false, hhe, false_and, and_false]
      rw [if_pos hC, if_pos hck]
    case gh2 =>
      simp only [simulator, ht', hse', hth', hb', ho]; rw [if_pos hC', if_pos hck']; rfl
    case ghr =>
      refine congrArg some (Prod.ext (decide_eq_decide.2 ?_) ?_)
      · rw [if_neg hB', hx]; exact hP.trans decide_eq_true_iff.symm
      · dsimp only; rw [if_neg fun e => hB' e.2.2.1]
    case ghc =>
      intro e
      refine cinv_put H E c a s named hi ht _ _ e (arel_step4 H E c a s named hr hset ho hown htag i _ m _ _ ?_
        (fun e => absurd e hB) ?_)
      · exact setInv_step4 H E c a s named hS i _ _ (by rw [hb]; simp) (fun _ _ => rfl)
          (fun _ _ => decide_eq_decide.2 hP) (fun _ e => absurd e hB)
      · exact decide_eq_decide.2 (by rw [if_neg hB', hx]; exact (hP.trans decide_eq_true_iff.symm).symm)
end Nunatak.Band.Protocol
