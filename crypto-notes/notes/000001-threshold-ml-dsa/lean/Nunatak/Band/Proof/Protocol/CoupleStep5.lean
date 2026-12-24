import Nunatak.Band.Proof.Protocol.CoupleStep2
import Nunatak.Band.Proof.Signs
/-! # Step 5 is coupled

An honest `E₁` opens the low bits of `E₂` and outputs the signature. Both sides act only on a settled attempt whose `E₁` is
honest and has passed its test, and there they agree on whether the low bits and the fine cells check. The lazy parties
rebuild `ψ` from the true part of `E₂`, so it is the `ψ` that the online game showed. On a pass, `ψ + g` is the sum of the
true dithers modulo 8, so the dither that each side finds from `ψ` is the true one, and both output the attempt's
signature. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

theorem not_settles_step5 {c : Corruption} {st : State M} (j : ℕ) (m : Low) :
    ∀ j', ¬ Settles c (.step5 j m) st j' := fun _ ⟨_, _, _, h, _⟩ => by cases h

/-- Listing signer `i`'s own value and the other signer's value gives back the whole list. -/
theorem both_rev {α : Type} (i : Signer) (f : Signer → α) : both i (f i) (f i.rev) = f := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

/-- The coarse cell and the low bits of a value on the side of `ψ` give back the value. -/
theorem top_low (v : ModPair) :
    (fun k => ((2 ^ 18 * ((topOf v).1 k).val + (lowOf v k).val : ℕ) : Fq)) = v.1 := by
  funext k
  simp only [topOf, lowOf, Fin.val_ofNat]
  have hlt : (v.1 k).val < q := ZMod.val_lt _
  have h32 : (v.1 k).val / 2 ^ 18 < 32 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simp only [q] at hlt; omega
  rw [Nat.mod_eq_of_lt h32, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- On an attempt that gives the facts of a stock pass, `ψ + g` is the sum of the dithers modulo 8. -/
theorem psi_mod8 {A : Mat} {s : Pair} {X : Piece → NoncePiece} {u : Piece → Dither} {c : Fin 256 → ℤ}
    (F : Facts A s X u c) (i : Fin (5 * 256)) :
    (((psiOf X c s i).val : ℕ) : ZMod 8) + gOf X i = ∑ K, dither (X K) i := by
  have e := congrArg (Int.cast : ℤ → ZMod 8) (F.psi i)
  simp only [ditherSum] at e
  push_cast at e
  simp only [ZMod.natCast_zmod_val] at e
  have h8 : (8 : ZMod 8) = 0 := rfl
  rw [h8, zero_mul, zero_add] at e
  rw [← e]; ring

/-- What `assemble` gives where `ψ + g` is the sum of the true dithers modulo 8 and the dithers off the piece that it fills
are the true ones: the signature with the true dithers. -/
theorem assemble_true (A : Mat) (tv : Vec 6 Fq) (t t' : AttemptRec M) (ch : Challenge) (psi : Vec 5 Fq) (K : Piece)
    (hg : t'.g = t.g) (hX : ∀ K', K' ≠ K → t'.X K' = t.X K')
    (h8 : ∀ i, (((psi i).val : ℕ) : ZMod 8) + t.g i = ∑ K', dither (t.X K') i) :
    assemble A tv t' ch psi K =
      signature A tv ch.2.1 ch.2.2 t.g (ch.1, 0, psi) (ditherSum fun K' => dither (t.X K')) 0 := by
  have e : update (fun K' => dither (t'.X K')) K
      (fun i => (((psi i).val : ℕ) : ZMod 8) + t.g i - ∑ K' ∈ univ.erase K, dither (t'.X K') i) =
      fun K' => dither (t.X K') := by
    funext K' i
    by_cases hK : K' = K
    · subst hK
      have hs : ∑ K'' ∈ univ.erase K', dither (t'.X K'') i = ∑ K'' ∈ univ.erase K', dither (t.X K'') i :=
        Finset.sum_congr rfl fun K'' hK'' => by rw [hX K'' (ne_of_mem_erase hK'')]
      rw [update_self, h8 i, ← Finset.add_sum_erase univ (fun K'' => dither (t.X K'') i) (mem_univ K'), hs,
        add_sub_cancel_right]
    · rw [update_of_ne hK, hX K' hK]
  simp only [assemble]
  rw [hg, e]

/-- Under a fixed hash, `c~` and `c` as the stock signer computes them. -/
theorem chalOf_pair (H : Bytes → Out) (E : Rho → Mat) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    chalOf H E mu w1 = (Gyre.Online.ctOf H mu w1, Gyre.Online.cOf H mu w1) := by
  have h2 : challengeOf (PW H E).hash mu w1 = pure (Gyre.Online.ctOf H mu w1, Gyre.Online.cOf H mu w1) := rfl
  exact Prog.ret.inj ((challengeOf_eq H E mu w1).symm.trans h2)

/-- The challenge of an attempt has short products with a short key. -/
theorem chalAt_bounds (H : Bytes → Out) (E : Rho → Mat) (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither)
    (mu : Bytes) {s : Pair} (hs : Gyre.Online.Short s) (tv : Vec 6 Fq) :
    Gyre.Online.Bounds (chalAt H E A X u mu).2 s tv := by
  have e : (chalAt H E A X u mu).2 = Gyre.Online.cOf H mu (highOf A X u) := by rw [chalAt, chalOf_pair]
  rw [e]; exact Gyre.Online.bounds _ hs _

/-- **Step 5 is coupled.** -/
theorem couple_step5 (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (hs : s ∈ Stock.key.support) (named : Party → ModPair) (j : ℕ) (m : Low) (u : State M × Extra M)
    (v : SimState M × Log) (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step5 j m)) u)
      (hostO H E c a s named (.inr (.step5 j m)) v) := by
  rw [lazyHost_of H E c a s _ _ _ u (not_settles_step5 j m)]
  rcases ht : u.1.attempts[j]? with _ | t
  · have ht' := sim_none H E c a s named hi ht
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by
        show parties (PW H E) c a s (piecesOf s c named) (.inr (.step5 j m)) u.1 = _
        simp only [parties, ht]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by simp only [simulator, ht']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  obtain ⟨t', ht', hr⟩ := sim_some H E c a s named hi ht
  by_cases hact : t.verdict 0 = some true ∧ t.stopped 0 = false
  swap
  · have hact' : ¬ (t'.verdict 0 = some true ∧ t'.stopped 0 = false ∧ (c.At t'.roles 2 ∨ t'.verdict 1 = some true)) := by
      rw [hr.verdict, hr.stopped]; exact fun h => hact ⟨h.1, h.2.1⟩
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by
        show parties (PW H E) c a s (piecesOf s c named) (.inr (.step5 j m)) u.1 = _
        simp only [parties, ht]
        split
        · rw [if_neg hact]
        · rfl),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by
        simp only [simulator, ht']
        split
        · rw [if_neg hact']; rfl
        · rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  obtain ⟨hv0, hst0⟩ := hact
  have hset : Settled c t := by
    by_contra hn
    have := ((hr.unsettled hn).2.2.2 0).2.2.2
    rw [hv0] at this; cases this
  obtain ⟨msg, ho, hS, hown, htag⟩ := hr.settled hset
  have hvb := hS.verdictBand 0 (by rw [hv0]; simp)
  have htop0n : t.topHeard 0 ≠ none := hS.bandTop 0 hvb.1
  have h0 : ¬ c.At t.roles (roleOf 0) := fun h => hS.topSeen 0 htop0n (hS.seenBad 0 h)
  have hs0 : t.seen 0 = some (trueCh H E a s t msg, t.trueOffsets) := hS.seen 0 h0 (hS.topSeen 0 htop0n)
  have hs0' : t'.seen 0 = some (trueCh H E a s t msg, t.trueOffsets) := by rw [hr.seen, hs0]
  have hv0' : t'.verdict 0 = some true := by rw [hr.verdict, hv0]
  have hst0' : t'.stopped 0 = false := by rw [hr.stopped, hst0]
  have hkey : ∑ K, keyPieceAt (piecesOf s c named) t.roles K = (modq s.1, modq s.2) := sum_keyPieceAt_pieces c s named _
  have hx := shownT_eq H E a s (piecesOf s c named) t msg c hS.g hkey
  -- the signature that both sides give on a pass
  have hsign : TruePass H E a s (piecesOf s c named) t msg → ∀ l : Low,
      l = lowOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1) →
      (some (assemble a.2 (image a.2 s) t (trueCh H E a s t msg)
        ((partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 0 +
          partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 2 - t.trueOffsets 1).1 +
          fun k => ((2 ^ 18 * ((trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0)).1 k).val + (l k).val : ℕ) : Fq))
        1) : Option Sig) =
      Option.map (fun psi => assemble a.2 (image a.2 s) t' (trueCh H E a s t msg) psi (lackedBy (c.role t'.roles)))
        (shownT H E a s (piecesOf s c named) t msg c).1.2 := by
    intro hpass l hl
    subst hl
    have hψo : (shownT H E a s (piecesOf s c named) t msg c).1.2 =
        some (∑ K, partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K).1 := by
      rw [hx]; exact if_pos hpass
    have e1 : sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1 =
        partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 1 + t.trueOffsets 1 := rfl
    have hψ : (partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 0 +
          partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 2 - t.trueOffsets 1).1 +
          (fun k => ((2 ^ 18 * ((trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0)).1 k).val +
            (lowOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1) k).val : ℕ) : Fq)) =
        (∑ K, partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K).1 := by
      rw [show (fun k => ((2 ^ 18 * ((trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0)).1 k).val +
            (lowOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1) k).val : ℕ) : Fq)) =
          (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1).1 from top_low _, e1,
        Fin.sum_univ_three]
      simp only [Prod.fst_add, Prod.fst_sub]
      abel
    have hψT : (∑ K, partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K).1 =
        psiOf t.X (trueCh H E a s t msg).2.2 s := by
      have := sum_parts a.2 t.X t.u (trueCh H E a s t msg).2.2 (keyPieceAt (piecesOf s c named) t.roles) s hkey
      simp only [partAt]
      rw [hS.g, this]
    have hb : Gyre.Online.Bounds (trueCh H E a s t msg).2.2 s (image a.2 s) :=
      chalAt_bounds H E a.2 t.X t.u (muOf H E (.of a (image a.2 s)) msg) (Stock.key_short hs) _
    have e0 : complete (t.hidden c)
        (fun K => part a.2 t.g K (t.X K) (t.u K) (trueCh H E a s t msg).2.2 (keyPieceAt (piecesOf s c named) t.roles K))
        (psiOf t.X (trueCh H E a s t msg).2.2 s, psi'Of (commit a.2 t.X t.u) (trueCh H E a s t msg).2.2 s) =
        fun K => partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K :=
      parts_true a.2 s (piecesOf s c named) t (t.hidden c) t.trueOffsets _ hS.g hkey
    have e2 : shownOf (image a.2 s) (trueCh H E a s t msg).2.2 (t.hidden c)
        (fun K => partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K) t.trueOffsets (highOf a.2 t.X t.u)
        (ditherInt (t.u 2)) = (shownT H E a s (piecesOf s c named) t msg c).1 := by
      rw [shownT, settleV_ideal H E a.2 s _ t _ _ _ hS.g hkey]
      rfl
    have hacc := accepted (A := a.2) (s := s) (X := t.X) (u := t.u) (J := t.hidden c)
      (known := fun K => part a.2 t.g K (t.X K) (t.u K) (trueCh H E a s t msg).2.2 (keyPieceAt (piecesOf s c named) t.roles K))
      (ζ := t.trueOffsets) hb (by rw [e0, e2, hψo]; exact Option.some_ne_none _)
    have h8 : ∀ i, ((((∑ K, partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 K).1 i).val : ℕ) : ZMod 8) +
        t.g i = ∑ K, dither (t.X K) i := fun i => by
      rw [hψT, hS.g]; exact psi_mod8 hacc.facts i
    simp only [hψo, Option.map_some]
    rw [hψ, assemble_true a.2 _ t t _ _ 1 rfl (fun _ _ => rfl) h8,
      assemble_true a.2 _ t t' _ _ _ hr.g (fun K hK => (hr.offJ K (by rw [hr.roles] at hK; exact hK)).1) h8]
  by_cases hb2 : c.At t.roles 2
  · -- `E₂` is corrupt: the forger gives the low bits, and both sides check them and the fine cells that `E₁` took
    have hb2' : c.At t'.roles 2 := by rw [hr.roles]; exact hb2
    have hbad : c.At t.roles (roleOf (0 : Signer).rev) := hb2
    obtain ⟨π, hπ0⟩ := Option.ne_none_iff_exists'.mp hvb.1
    obtain ⟨f, htop, hfine, hpf⟩ := hS.badVerdict 0 true h0 hbad hv0
    obtain ⟨h', htop', hπ, -⟩ := hS.badBand 0 π h0 hbad hπ0
    have hh : h' = trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0) := Option.some.inj (htop'.symm.trans htop)
    have hband0 : t.band 0 = some (trueBand H E a s (piecesOf s c named) t msg) := by
      rw [hπ0, hπ, hh, both_rev]; rfl
    have hband0' : t'.band 0 = some (trueBand H E a s (piecesOf s c named) t msg) := by rw [hr.band, hband0]
    have hJ : t.hidden c = 0 := by
      show (c.role t.roles).rev = 0
      rw [hb2.2]; rfl
    have hne : pieceOf 1 ≠ t.hidden c := by rw [hJ]; decide
    have hoth : sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets 1 =
        sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1 := by
      simp only [sentAt, partAt, hr.g, hr.roles, (hr.offJ _ hne).1, (hr.offJ _ hne).2,
        keyPieceAt_named c s named t.roles _ hne]
    have hfine' : t'.fineHeard 0 = t.fineHeard 0 := (hr.heardBad 0 hbad).2
    by_cases hQ : t.fineHeard 0 = some (fineOf (trueBand H E a s (piecesOf s c named) t msg)
        (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1)) ∧
        m = lowOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1)
    · have hQ' : c.At t'.roles 2 → t'.fineHeard 0 = some (fineOf (trueBand H E a s (piecesOf s c named) t msg)
          (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets 1)) ∧
          m = lowOf (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets 1) := fun _ => by
        rw [hfine', hoth]; exact hQ
      have hf : f = trueFine H E a s (piecesOf s c named) t msg (Fin.rev 0) := Option.some.inj (hfine.symm.trans hQ.1)
      rw [hf, both_rev 0 (trueFine H E a s (piecesOf s c named) t msg)] at hpf
      have hpass : TruePass H E a s (piecesOf s c named) t msg := of_decide_eq_true hpf.symm
      rw [hostIX_of H E c a s _ _ u (pure (some (assemble a.2 (image a.2 s) t (trueCh H E a s t msg)
          ((partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 0 +
            partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 2 - t.trueOffsets 1).1 +
            fun k => ((2 ^ 18 * ((trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0)).1 k).val + (m k).val : ℕ) : Fq))
          1), u.1.put j (t.stop 0))) (by
            show parties (PW H E) c a s (piecesOf s c named) (.inr (.step5 j m)) u.1 = _
            simp only [parties, ht, hs0, htop, hband0, if_pos hb2]
            rw [if_pos ⟨hv0, hst0⟩, if_pos hQ]),
        hostO_of H E c a s named _ v (pure ((Option.map (fun psi => assemble a.2 (image a.2 s) t'
          (trueCh H E a s t msg) psi (lackedBy (c.role t'.roles))) (shownT H E a s (piecesOf s c named) t msg c).1.2,
            v.1.put j (t'.stop 0)), v.2)) (by
            simp only [simulator, ht', hs0', hband0', ho]
            rw [if_pos ⟨hv0', hst0', Or.inl hb2'⟩, if_pos hQ']; rfl)]
      exact coupled_pure_pure _ _ _ _ ⟨hsign hpass m hQ.2,
        cinv_put H E c a s named hi ht _ _ _ (arel_stop H E c a s named hr 0)⟩
    · have hQ' : ¬ (c.At t'.roles 2 → t'.fineHeard 0 = some (fineOf (trueBand H E a s (piecesOf s c named) t msg)
          (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets 1)) ∧
          m = lowOf (sentAt a.2 named t' (trueCh H E a s t msg).2.2 t.trueOffsets 1)) := fun h => hQ (by
        have := h hb2'; rw [hfine', hoth] at this; exact this)
      rw [hostIX_of H E c a s _ _ u (pure (none, u.1.put j (t.stop 0))) (by
            show parties (PW H E) c a s (piecesOf s c named) (.inr (.step5 j m)) u.1 = _
            simp only [parties, ht, hs0, htop, hband0, if_pos hb2]
            rw [if_pos ⟨hv0, hst0⟩, if_neg hQ]),
        hostO_of H E c a s named _ v (pure ((none, v.1.put j (t'.stop 0)), v.2)) (by
            simp only [simulator, ht', hs0', hband0', ho]
            rw [if_pos ⟨hv0', hst0', Or.inl hb2'⟩, if_neg hQ']; rfl)]
      exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_put H E c a s named hi ht _ _ _ (arel_stop H E c a s named hr 0)⟩
  -- `E₂` is honest: `E₁` holds the true cells, and the low bits are those of the true part
  have hb2' : ¬ c.At t'.roles 2 := by rw [hr.roles]; exact hb2
  have htop : t.topHeard 0 = some (trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0)) := hS.top 0 h0 hb2 htop0n
  have hband0 : t.band 0 = some (trueBand H E a s (piecesOf s c named) t msg) := hS.band 0 h0 hb2 hvb.1
  have hband0' : t'.band 0 = some (trueBand H E a s (piecesOf s c named) t msg) := by rw [hr.band, hband0]
  by_cases hv1 : t.verdict 1 = some true
  swap
  · have hv1' : ¬ t'.verdict 1 = some true := by rw [hr.verdict]; exact hv1
    rw [hostIX_of H E c a s _ _ u (pure (none, u.1)) (by
          show parties (PW H E) c a s (piecesOf s c named) (.inr (.step5 j m)) u.1 = _
          simp only [parties, ht, hs0, htop, hband0, if_neg hb2, if_neg hv1]),
      hostO_of H E c a s named _ v (pure ((none, v.1), v.2)) (by
          simp only [simulator, ht', hs0', hband0', ho]
          rw [if_neg fun h => h.2.2.elim hb2' hv1']; rfl)]
    exact coupled_pure_pure _ _ _ _ ⟨rfl, cinv_book H E c a s named _ hi⟩
  have hv1' : t'.verdict 1 = some true := by rw [hr.verdict, hv1]
  have hvb1 := hS.verdictBand 1 (by rw [hv1]; simp)
  have hs1 : t.seen 1 = some (trueCh H E a s t msg, t.trueOffsets) :=
    hS.seen 1 hb2 (hS.topSeen 1 (hS.bandTop 1 hvb1.1))
  have hfine0 : t.fineHeard 0 = some (trueFine H E a s (piecesOf s c named) t msg (Fin.rev 0)) :=
    hS.fine 0 h0 hb2 hvb.2
  have hpass : TruePass H E a s (piecesOf s c named) t msg := by
    have := hS.verdict 0 h0 hb2 (by rw [hv0]; simp)
    rw [hv0] at this
    exact of_decide_eq_true (Option.some.inj this).symm
  have hQ : t.fineHeard 0 = some (fineOf (trueBand H E a s (piecesOf s c named) t msg)
      (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1)) ∧ True := ⟨hfine0, trivial⟩
  rw [hostIX_of H E c a s _ _ u (pure (some (assemble a.2 (image a.2 s) t (trueCh H E a s t msg)
      ((partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 0 +
        partAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 2 - t.trueOffsets 1).1 +
        fun k => ((2 ^ 18 * ((trueTop H E a s (piecesOf s c named) t msg (Fin.rev 0)).1 k).val +
          (lowOf (sentAt a.2 (piecesOf s c named) t (trueCh H E a s t msg).2.2 t.trueOffsets 1) k).val : ℕ) : Fq))
      1), u.1.put j (t.stop 0))) (by
        show parties (PW H E) c a s (piecesOf s c named) (.inr (.step5 j m)) u.1 = _
        simp only [parties, ht, hs0, htop, hband0, if_neg hb2, if_pos hv1, hs1, Option.map_some]
        rw [if_pos ⟨hv0, hst0⟩, if_pos hQ]),
    hostO_of H E c a s named _ v (pure ((Option.map (fun psi => assemble a.2 (image a.2 s) t'
      (trueCh H E a s t msg) psi (lackedBy (c.role t'.roles))) (shownT H E a s (piecesOf s c named) t msg c).1.2,
        v.1.put j (t'.stop 0)), v.2)) (by
        simp only [simulator, ht', hs0', hband0', ho]
        rw [if_pos ⟨hv0', hst0', Or.inr hv1'⟩, if_pos fun h => absurd h hb2']; rfl)]
  exact coupled_pure_pure _ _ _ _ ⟨hsign hpass _ rfl,
    cinv_put H E c a s named hi ht _ _ _ (arel_stop H E c a s named hr 0)⟩
end Nunatak.Band.Protocol
