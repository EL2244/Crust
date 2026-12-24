import Nunatak.Band.Proof.Protocol.CoupleStep2
/-! # Step 3 is coupled

An honest signer takes the other signer's coarse cells. Both sides act only where this signer has seen the challenge, so
only on a settled attempt. If the other signer is honest, the lazy parties compute the true band, which the online game
showed. If it is corrupt, both sides compute the band from the same shared values and the same cells, and the fine cells open
only when the corrupt signer sent its true coarse cells; then the band is the true one, and the online game showed those
fine cells. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Step3
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

private theorem not_settles3 {st : State M} (j : ℕ) (i : Signer) (m : Top) :
    ∀ j', ¬ Settles c (.step3 j i m) st j' := fun _ ⟨_, _, _, h, _⟩ => by cases h

/-- Two steps that draw nothing are coupled when their replies are equal and the invariant holds of the new states. -/
private theorem couple_pure3 (x : Ask M) (u : State M × Extra M) (v : SimState M × Log)
    (r1 : Two (PW H E).R Ask.Reply (.inr x) × State M) (r2 : (Two (PW H E).R Ask.Reply (.inr x) × SimState M) × Log)
    (h1 : partiesI (PW H E) c a s (piecesOf s c named) (.inr x) u.1 = pure r1)
    (h2 : (simulator (PW H E) c a (image a.2 s) named (.inr x) v.1).serve (onlineHost H E a s) v.2 = pure r2)
    (hr : r1.1 = r2.1.1) (hc : ∀ e, CInv H E c a s (piecesOf s c named) (r1.2, e) (r2.1.2, r2.2)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (hostIX H E c a s (piecesOf s c named) (.inr x) u) (hostO H E c a s named (.inr x) v) := by
  rw [hostIX_of H E c a s _ x u _ h1, hostO_of H E c a s named x v _ h2]
  exact coupled_pure_pure r1 r2 _ _ ⟨hr, hc _⟩

/-- Where the other signer is corrupt, the hidden piece is this signer's. -/
private theorem hidden_bad3 {roles : Roles} {i : Signer} (h : c.At roles (roleOf i.rev)) :
    lackedBy (c.role roles) = pieceOf i := by
  rw [h.2]; fin_cases i <;> rfl

private theorem both_rev3 {α : Type} (i : Signer) (f : Signer → α) : both i (f i) (f i.rev) = f := by
  funext k; unfold both; split_ifs with h
  · rw [h]
  · congr 1; revert h; fin_cases i <;> fin_cases k <;> decide

private theorem sentAt_hear3 (A : Mat) (piece : Party → ModPair) (t : AttemptRec M) (X : Signer → Option Top)
    (cc : Fin 256 → ℤ) (ζ : Offsets) (k : Signer) :
    sentAt A piece { t with topHeard := X } cc ζ k = sentAt A piece t cc ζ k := rfl

/-- Off the hidden piece, the simulator's parts are the lazy parties'. -/
private theorem partAt_off3 {t t' : AttemptRec M} {o : Option Shown} (hR : ARel H E c a s (piecesOf s c named) t t' o)
    (K : Piece) (hK : K ≠ t.hidden c) (cc : Fin 256 → ℤ) :
    partAt a.2 named t' cc K = partAt a.2 (piecesOf s c named) t cc K := by
  simp only [partAt, hR.g, (hR.offJ K hK).1, (hR.offJ K hK).2, hR.roles,
    keyPieceAt_named c s named t.roles K hK]

private theorem sharedAt_off3 {t t' : AttemptRec M} {o : Option Shown} (hR : ARel H E c a s (piecesOf s c named) t t' o)
    (h2 : (2 : Piece) ≠ t.hidden c) (tv : Vec 6 Fq) (ch : Challenge) (ζ : Offsets) :
    sharedAt a.2 tv named t' ch ζ = sharedAt a.2 tv (piecesOf s c named) t ch ζ := by
  simp only [sharedAt, partAt_off3 H E c a s named hR 2 h2, (hR.offJ 2 h2).2]

private theorem sentAt_off3 {t t' : AttemptRec M} {o : Option Shown} (hR : ARel H E c a s (piecesOf s c named) t t' o)
    (k : Signer) (hk : pieceOf k ≠ t.hidden c) (cc : Fin 256 → ℤ) (ζ : Offsets) :
    sentAt a.2 named t' cc ζ k = sentAt a.2 (piecesOf s c named) t cc ζ k := by
  simp only [sentAt, partAt_off3 H E c a s named hR _ hk]

/-- An honest signer's hearing coarse cells keeps the relation of a settled attempt: the lazy parties hear `h`, the simulator
`m`, which agree where the other signer is corrupt, and `h` is the other's true cells where it is honest. -/
private theorem arel_hear3 {t t' : AttemptRec M} {o : Option Shown} {msg : Bytes}
    (hR : ARel H E c a s (piecesOf s c named) t t' o) (hset : Settled c t)
    (ho : o = some (shownT H E a s (piecesOf s c named) t msg c).1)
    (S : SetInv H E c a s (piecesOf s c named) t msg) (hown : t'.own = t.own) (htag : t'.tag = t.tag) (i : Signer)
    (hseen : t.seen i ≠ none) (htop : t.topHeard i = none) (h m : Top)
    (hb : c.At t.roles (roleOf i.rev) → h = m)
    (hg : ¬ c.At t.roles (roleOf i.rev) → h = trueTop H E a s (piecesOf s c named) t msg i.rev) :
    ARel H E c a s (piecesOf s c named) { t with topHeard := update t.topHeard i (some h) }
      { t' with topHeard := update t'.topHeard i (some m) } o := by
  have hband : t.band i = none := by
    by_contra hne; exact S.bandTop i hne htop
  have hverd : t.verdict i = none := by
    by_contra hne; exact (S.verdictBand i hne).1 hband
  have S1 : SetInv H E c a s (piecesOf s c named) { t with topHeard := update t.topHeard i (some h) } msg :=
    { S with
      topSeen := fun k hk => by
        by_cases hki : k = i
        · subst hki; exact hseen
        · simp only [update_of_ne hki] at hk; exact S.topSeen k hk
      bandTop := fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp only [update_of_ne hki]; exact S.bandTop k hk
      top := fun k hk hk' hne => by
        by_cases hki : k = i
        · subst hki; simp only [update_self]; exact congrArg some (hg hk')
        · simp only [update_of_ne hki] at hne ⊢; exact S.top k hk hk' hne
      badBand := fun k π hk hk' hπ => by
        by_cases hki : k = i
        · subst hki; exact absurd hπ (by simp only [hband]; simp)
        · simp only [update_of_ne hki]; exact S.badBand k π hk hk' hπ
      badVerdict := fun k b hk hk' hv => by
        by_cases hki : k = i
        · subst hki; exact absurd hv (by simp only [hverd]; simp)
        · simp only [update_of_ne hki]; exact S.badVerdict k b hk hk' hv }
  exact { hR with
    heardBad := fun k hk => by
      by_cases hki : k = i
      · subst hki; exact ⟨by simp only [update_self, hb hk], (hR.heardBad k hk).2⟩
      · simp only [update_of_ne hki]; exact hR.heardBad k hk
    heardNone := fun k => by
      by_cases hki : k = i
      · subst hki; exact ⟨by simp, (hR.heardNone k).2⟩
      · simp only [update_of_ne hki]; exact hR.heardNone k
    settled := fun _ => ⟨msg, ho, S1, hown, htag⟩
    unsettled := fun hn => absurd hset hn }

/-- An honest signer's setting its band keeps the relation of a settled attempt, if the band is the true one where the other
signer is honest, and the one from the cells heard, within the cap, where it is corrupt. -/
private theorem arel_band3 {t t' : AttemptRec M} {o : Option Shown} {msg : Bytes}
    (hR : ARel H E c a s (piecesOf s c named) t t' o) (hset : Settled c t) (i : Signer)
    (hi : ¬ c.At t.roles (roleOf i)) (hmsg : t.message i = some msg) (htop : t.topHeard i ≠ none) (π : Places)
    (hb : c.At t.roles (roleOf i.rev) → ∃ h, t.topHeard i = some h ∧
      π = bandOf (trueShared H E a s (piecesOf s c named) t msg)
        (both i (trueTop H E a s (piecesOf s c named) t msg i) h) ∧ members π ≤ 190)
    (hg : ¬ c.At t.roles (roleOf i.rev) → π = trueBand H E a s (piecesOf s c named) t msg) :
    ARel H E c a s (piecesOf s c named) { t with band := update t.band i (some π) }
      { t' with band := update t'.band i (some π) } o := by
  obtain ⟨msg', ho, S, hown, htag⟩ := hR.settled hset
  obtain rfl : msg' = msg := by
    have := S.hmsg i hi; rw [hmsg] at this; exact (Option.some.inj this).symm
  have S1 : SetInv H E c a s (piecesOf s c named) { t with band := update t.band i (some π) } msg' :=
    { S with
      bandTop := fun k hk => by
        by_cases hki : k = i
        · subst hki; exact htop
        · simp only [update_of_ne hki] at hk; exact S.bandTop k hk
      verdictBand := fun k hk => by
        by_cases hki : k = i
        · subst hki; exact ⟨by simp, (S.verdictBand k hk).2⟩
        · simp only [update_of_ne hki]; exact S.verdictBand k hk
      band := fun k hk hk' hne => by
        by_cases hki : k = i
        · subst hki; simp only [update_self]; exact congrArg some (hg hk')
        · simp only [update_of_ne hki] at hne ⊢; exact S.band k hk hk' hne
      badBand := fun k π' hk hk' hπ' => by
        by_cases hki : k = i
        · subst hki
          simp only [update_self, Option.some.injEq] at hπ'
          subst hπ'; exact hb hk'
        · simp only [update_of_ne hki] at hπ'; exact S.badBand k π' hk hk' hπ' }
  exact { hR with
    band := congrArg (fun f => update f i (some π)) hR.band
    settled := fun _ => ⟨msg', ho, S1, hown, htag⟩
    unsettled := fun hn => absurd hset hn }

/-- **Step 3 is coupled.** -/
theorem couple_step3 (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (_hs : s ∈ Stock.key.support) (named : Party → ModPair) (j : ℕ) (i : Signer) (m : Top) (u : State M × Extra M)
    (v : SimState M × Log) (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step3 j i m)) u)
      (hostO H E c a s named (.inr (.step3 j i m)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u (not_settles3 c j i m)]
  have done0 := fun h1 h2 => couple_pure3 H E c a s named (.step3 j i m) u v (none, u.1) ((none, v.1), v.2) h1 h2 rfl
    fun _ => ⟨hi.log, hi.table, hi.len, hi.rel, hi.past⟩
  rcases ht : u.1.attempts[j]? with _ | t
  · have ht' := sim_none H E c a s named hi ht
    exact done0 (by simp only [partiesI, parties, ht]) (by simp only [simulator, ht']; rfl)
  obtain ⟨t', ht', hR⟩ := sim_some H E c a s named hi ht
  rcases hsi : t.seen i with _ | ⟨ch, ζ⟩
  · have hsi' : t'.seen i = none := by rw [hR.seen]; exact hsi
    exact done0 (by simp only [partiesI, parties, ht, hsi]) (by simp only [simulator, ht', hsi']; rfl)
  have hset : Settled c t := by
    by_contra hn
    have := (hR.unsettled hn).2.1.2 i
    rw [hsi] at this; cases this
  obtain ⟨msg, ho, S, hown, htag⟩ := hR.settled hset
  have hhon : ¬ c.At t.roles (roleOf i) := fun h => by rw [S.seenBad i h] at hsi; cases hsi
  have hch := S.seen i hhon (by rw [hsi]; simp)
  rw [hsi] at hch
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hch)
  have hsi' : t'.seen i = some (trueCh H E a s t msg, t.trueOffsets) := by rw [hR.seen]; exact hsi
  have hseen : t.seen i ≠ none := by rw [hsi]; simp
  have hx := shownT_eq H E a s (piecesOf s c named) t msg c S.g (sum_keyPieceAt_pieces c s named t.roles)
  by_cases hb : c.At t.roles (roleOf i.rev)
  · have hb' : c.At t'.roles (roleOf i.rev) := by rw [hR.roles]; exact hb
    have hJ : t.hidden c = pieceOf i := hidden_bad3 c hb
    have h2J : (2 : Piece) ≠ t.hidden c := by rw [hJ]; fin_cases i <;> decide
    have hrJ : pieceOf i.rev ≠ t.hidden c := by rw [hJ]; fin_cases i <;> decide
    have hsend : sender (t.hidden c) = some i := sender_bad hb
    have hE1 := sharedAt_off3 H E c a s named hR h2J (image a.2 s)
    have hE3 := sentAt_off3 H E c a s named hR i.rev hrJ
    have hE2 : (shownT H E a s (piecesOf s c named) t msg c).1.1.top.getD 0 =
        topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i) := by
      rw [hx]; simp only [hsend, Option.map_some, Option.getD_some]; rfl
    rcases htop : t.topHeard i with _ | h0
    swap
    · have htop' : t'.topHeard i ≠ none := fun e => by rw [(hR.heardNone i).1.1 e] at htop; cases htop
      exact done0 (by simp only [partiesI, parties, ht, hsi, hb, htop, reduceCtorEq, if_true, if_false])
        (by simp only [simulator, ht', hsi', ho, hb', htop', false_and, if_false]; rfl)
    have htop' : t'.topHeard i = none := (hR.heardNone i).1.2 htop
    by_cases hπ : members (bandOf (sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets)
        (both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) m)) ≤ 190
    · refine couple_pure3 H E c a s named _ u v _ _
        (by simp only [partiesI, parties, ht, hsi, hb, htop, hπ, sentAt_hear3, true_and, if_true]; rfl)
        (by simp only [simulator, ht', hsi', ho, hb', htop', hE1, hE2, hE3, hπ, sentAt_hear3, true_and, true_or,
          if_true]; rfl) ?_ ?_
      · simp only [hR.roles]
        by_cases hm : m = topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i.rev)
        · have hband : bandOf (sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets)
              (both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i)) m) =
              trueBand H E a s (piecesOf s c named) t msg := by
            rw [hm]
            exact congrArg (bandOf (trueShared H E a s (piecesOf s c named) t msg))
              (both_rev3 i (trueTop H E a s (piecesOf s c named) t msg))
          have hπ' : members (trueBand H E a s (piecesOf s c named) t msg) ≤ 190 := hband ▸ hπ
          rw [if_pos hm, if_pos hm, hx]
          simp only [hband, hπ', if_true, hsend, Option.map_some]
          rfl
        · rw [if_neg hm, if_neg hm]
      · exact fun e => cinv_put H E c a s named hi ht _ _ e (arel_band3 H E c a s named
          (arel_hear3 H E c a s named hR hset ho S hown htag i hseen htop m m (fun _ => rfl) (fun h => absurd hb h))
          hset i hhon (S.hmsg i hhon) (by simp) _ (fun _ => ⟨m, by simp, rfl, hπ⟩) (fun h => absurd hb h))
    · refine couple_pure3 H E c a s named _ u v _ _
        (by simp only [partiesI, parties, ht, hsi, hb, htop, hπ, sentAt_hear3, true_and, if_true, if_false]; rfl)
        (by simp only [simulator, ht', hsi', ho, hb', htop', hE1, hE2, hE3, hπ, sentAt_hear3, true_and, true_or,
          if_true, if_false]; rfl) rfl ?_
      exact fun e => cinv_put H E c a s named hi ht _ _ e (arel_stop H E c a s named
        (arel_hear3 H E c a s named hR hset ho S hown htag i hseen htop m m (fun _ => rfl) (fun h => absurd hb h)) i)
  · have hb' : ¬ c.At t'.roles (roleOf i.rev) := by rw [hR.roles]; exact hb
    rcases hsr : t.seen i.rev with _ | o
    · have hsr' : t'.seen i.rev = none := by rw [hR.seen]; exact hsr
      exact done0 (by simp only [partiesI, parties, ht, hsi, hb, hsr, if_false, Option.map_none])
        (by simp only [simulator, ht', hsi', ho, hb', hsr', ne_eq, not_true_eq_false, false_or, and_false, if_false]; rfl)
    have hro := S.seen i.rev hb (by rw [hsr]; simp)
    rw [hsr] at hro
    obtain rfl := Option.some.inj hro
    have hsr' : t'.seen i.rev = some (trueCh H E a s t msg, t.trueOffsets) := by rw [hR.seen]; exact hsr
    rcases htop : t.topHeard i with _ | h0
    swap
    · have htop' : t'.topHeard i ≠ none := fun e => by rw [(hR.heardNone i).1.1 e] at htop; cases htop
      exact done0
        (by simp only [partiesI, parties, ht, hsi, hb, hsr, htop, Option.map_some, reduceCtorEq, if_false])
        (by simp only [simulator, ht', hsi', ho, hb', htop', false_and, if_false]; rfl)
    have htop' : t'.topHeard i = none := (hR.heardNone i).1.2 htop
    have hbandI : bandOf (sharedAt a.2 (image a.2 s) (piecesOf s c named) t (trueCh H E a s t msg) t.trueOffsets)
        (both i (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i))
          (topOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets i.rev))) =
        trueBand H E a s (piecesOf s c named) t msg :=
      congrArg (bandOf (trueShared H E a s (piecesOf s c named) t msg))
        (both_rev3 i (trueTop H E a s (piecesOf s c named) t msg))
    have hxb : (shownT H E a s (piecesOf s c named) t msg c).1.1.band = trueBand H E a s (piecesOf s c named) t msg := by
      rw [hx]
    by_cases hπ : members (trueBand H E a s (piecesOf s c named) t msg) ≤ 190
    · refine couple_pure3 H E c a s named _ u v _ _
        (by simp only [partiesI, parties, ht, hsi, hb, hsr, htop, Option.map_some, hbandI, hπ, false_and, if_true,
          if_false]; rfl)
        (by simp only [simulator, ht', hsi', ho, hb', hsr', htop', hxb, hπ, ne_eq, reduceCtorEq, not_false_eq_true,
          false_or, true_and, false_and, if_true, if_false]; rfl) ?_ ?_
      · simp only [hR.roles]
      · exact fun e => cinv_put H E c a s named hi ht _ _ e (arel_band3 H E c a s named
          (arel_hear3 H E c a s named hR hset ho S hown htag i hseen htop _ m (fun h => absurd h hb) (fun _ => rfl))
          hset i hhon (S.hmsg i hhon) (by simp) _ (fun h => absurd h hb) (fun _ => rfl))
    · refine couple_pure3 H E c a s named _ u v _ _
        (by simp only [partiesI, parties, ht, hsi, hb, hsr, htop, Option.map_some, hbandI, hπ, false_and, if_true,
          if_false]; rfl)
        (by simp only [simulator, ht', hsi', ho, hb', hsr', htop', hxb, hπ, ne_eq, reduceCtorEq, not_false_eq_true,
          false_or, true_and, false_and, if_true, if_false]; rfl) rfl ?_
      exact fun e => cinv_put H E c a s named hi ht _ _ e (arel_stop H E c a s named
        (arel_hear3 H E c a s named hR hset ho S hown htag i hseen htop _ m (fun h => absurd h hb) (fun _ => rfl)) i)
end Step3
end Nunatak.Band.Protocol
