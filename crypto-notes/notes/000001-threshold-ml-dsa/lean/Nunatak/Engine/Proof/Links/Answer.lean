import Nunatak.Engine.Proof.Links.Calls
import Nunatak.Engine.Proof.Facts.Restrict
import Nunatak.Engine.Proof.Facts.Dealer
import Nunatak.Engine.Proof.Facts.Tags
import Nunatak.Engine.Proof.Honest.Congr
/-! # What a table that fixes the dealer's answer fixes for the honest signer

The dealer's answer is the first answer with the stored values left out. Once a table fixes the first answer under a name, the
honest signer that holds the plain part of that answer finds its digests and its first part in the table, with the stored
values, and its tables are the dealer's. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol Tools

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac} (A : Mat) (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M) (c : Corruption)
  (pc : Party → ModPair)

theorem storedOf_out (pf : Proved F) (w₁ w₂ : ℕ → F.E) (out : Answer F M) : (storedOf A rq sd raw c pf w₁ w₂ out).out = out := by
  unfold storedOf; dsimp only; split_ifs <;> rfl
theorem storedOf_rq (pf : Proved F) (w₁ w₂ : ℕ → F.E) (out : Answer F M) : (storedOf A rq sd raw c pf w₁ w₂ out).rq = rq := by
  unfold storedOf; dsimp only; split_ifs <;> rfl
/-- The dealer's answer is that of the first answer. -/
theorem dealer_eq : dealer A rq sd (raw 0) (raw 1) (keyPieceAt pc rq.plan.roles 0) (keyPieceAt pc rq.plan.roles 1) =
    (·.out) <$> firstAnswer A rq sd raw False c pc := by
  simp only [firstAnswer, if_false, proveCalled, finish, map_bind, map_pure, bind_assoc, storedOf_out]
  rfl
theorem noDraw_firstAnswer : NoDraw (firstAnswer A rq sd raw False c pc) := by
  unfold firstAnswer
  rw [if_neg id]
  exact noDraw_seq (noDraw_seq (noDraw_ask _) fun _ => noDraw_proveFS _ _ _ _ _ _ _ _ _ _) fun _ _ _ _ _ => trivial

/-- The plain part for signer `me` of an answer: its padded part less the pad, cut to the plan. -/
def plainFor (me : Signer) (out : Answer F M) : Part F M :=
  if me = 0 then .inl ((out.1.1 - (raw 0 sd).padOne).restrict rq)
  else .inr ((out.2.1 - (raw 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
/-- A part with only the values that the honest signer of a batch with a corrupt signer still reads. -/
def reduce : Part F M → Part F M
  | .inl p => .inl (p.1, p.2.1, p.2.2.1, 0, 0)
  | .inr p => .inr (0, 0, p.2.2.1, p.2.2.2.1, 0, 0)

/-- What the table `T` fixes for the run with inputs `I` and part `P`, by the stored values `S`. -/
structure Fixes (T : Table F M) (I : Inputs F M) (P : Part F M) (S : Stored F M) : Prop where
  digests : replay T (I.digests P) = some S.gs
  first : ∀ st, replay T (I.firstPart P st) = some S.first
  other : Inputs.otherFromPart P = S.other
  dealtIn : Inputs.dealtIn P = Inputs.dealtIn (partOfSeeds A rq sd raw I.me)
  dealt : S.dealt = if I.me = 0 then dealtHalves A rq sd (raw 0) (raw 1) else 0
  part : reduce P = S.part I.me
  tags : (Part.tags F M P).isSome
variable {A rq sd raw c pc}
theorem Fixes.mono {T T' : Table F M} {I : Inputs F M} {P : Part F M} {S : Stored F M} (h : Fixes A rq sd raw T I P S)
    (e : Extends T T') : Fixes A rq sd raw T' I P S :=
  ⟨replayMono _ _ _ _ e h.digests, fun st => replayMono _ _ _ _ e (h.first st), h.other, h.dealtIn, h.dealt, h.part, h.tags⟩

theorem replay_firstAnswer {T : Table F M} {S : Stored F M} (h : replay T (firstAnswer A rq sd raw False c pc) = some S) :
    ∃ g0 pf w₁ w₂ m₁ m₂, T (.digest (raw 1 sd).salt sd (.dealt (dealtPair A rq sd raw))) = some g0 ∧
      replay T (proveFS (M := M) (tabOne A rq sd raw).1 (tabOne A rq sd raw).2.1 (tabTwo A rq sd raw).2.1 (tabOne A rq sd raw).2.2
        (tabTwo A rq sd raw).2.2 (raw 0 sd).proofDealer ((raw 1 sd).proofDealer 0) (raw 1 sd).salt sd g0) = some pf ∧
      S = storedOf A rq sd raw c pf w₁ w₂
        (((plainOne A rq sd raw (keyPieceAt pc rq.plan.roles 0) pf w₂ + (raw 0 sd).padOne).restrict rq, m₁),
          ((plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁ +
            (raw 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq, m₂)) := by
  simp only [firstAnswer, if_false, proveCalled, finish, replay_seq, replay_pure] at h
  obtain ⟨pf, ⟨g0, h0, h1⟩, w₁, -, w₂, -, m₁, -, m₂, -, rfl⟩ := h
  exact ⟨g0, pf, w₁, w₂, m₁, m₂, replay_ask.1 h0, h1, rfl⟩
theorem rq_of_replay {T : Table F M} {S : Stored F M} (h : replay T (firstAnswer A rq sd raw False c pc) = some S) :
    S.rq = rq := by
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := replay_firstAnswer h
  exact storedOf_rq ..

theorem unpad_one (x pad : PartOne F M) : ((x + pad).restrict rq - pad).restrict rq = x.restrict rq := by
  have h := Facts.restrict.2.2.1 F M rq x pad
  rwa [(Facts.restrict.1 F M rq (x + pad) pad).2.2] at h
theorem unpad_two (x pad : PartTwo F M) : ((x + pad).restrict rq - pad).restrict rq = x.restrict rq := by
  have h := Facts.restrict.2.2.2.1 F M rq x pad
  rwa [(Facts.restrict.2.1 F M rq (x + pad) pad).2.2] at h

/-- **The honest signer's values are the stored ones.** -/
theorem fixes_of_replay {T : Table F M} {S : Stored F M} (h : replay T (firstAnswer A rq sd raw False c pc) = some S)
    (me : Signer) (hc : c.At rq.plan.roles (roleOf (1 - me))) (gOld : ℕ → Vec 5 (ZMod 8)) :
    Fixes A rq sd raw T ⟨A, rq, sd, me, raw (pieceOf me), raw 2, gOld⟩ (plainFor rq sd raw me S.out) S := by
  obtain ⟨g0, pf, w₁, w₂, m₁, m₂, h0, h1, rfl⟩ := replay_firstAnswer h
  obtain ⟨e0, hd, hco, hl⟩ := replay_proveFS h1
  rw [storedOf_out]
  have hme : me = 0 ∨ me = 1 := by fin_cases me <;> simp
  rcases hme with rfl | rfl
  · have h2 : c.At rq.plan.roles 2 := hc
    have h1' : ¬ c.At rq.plan.roles 1 := fun h => absurd (At.unique h h2) (by decide)
    simp only [plainFor, if_true, unpad_one, storedOf, if_neg h1', if_pos h2]
    refine ⟨rfl, fun st => ?_, rfl, rfl, rfl, rfl, ?_⟩
    · have ht := (Facts.sameTables.2.2 F M ⟨A, rq, sd, 0, raw (pieceOf 0), raw 2, gOld⟩
        (.inl ((plainOne A rq sd raw (keyPieceAt pc rq.plan.roles 0) pf w₂).restrict rq)) st (raw 0) (raw 1) rfl
        fun e => absurd e (show ¬ (0 : Signer) = 1 by decide)).1
      refine replay_seq.2 ⟨_, rfl, replay_seq.2 ⟨_, hco _ rfl, ?_⟩⟩
      rw [ht]; rfl
    · exact Option.isSome_iff_exists.2 ⟨_, Facts.sameTags.2.2.2.2.2.1 F M rq (pf.2.1, pairOf A rq sd raw 1 w₂, tagsOf sd raw 1) _ _⟩
  · have h1' : c.At rq.plan.roles 1 := hc
    have hD := Facts.restrict.2.2.2.2.2.2.1 F M A rq sd (raw 0) (raw 1)
      (plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁) rfl
    have hL : (PartTwo.restrict rq (plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁)).2.1 = pf.1 :=
      Facts.restrict.2.2.2.2.2.2.2.1 F M rq _ fun i p hp => by
        obtain ⟨w, pts, e⟩ := hl i
        show pf.1 i p = 0
        rw [e]
        refine Facts.restrict.2.2.2.2.2.2.2.2.1 F _ _ _ _ _ _ _ _ _ i p ?_
        rwa [show (tabOne A rq sd raw).1 = planShape rq from (Facts.restrict.2.2.2.2.2.2.2.2.2 rq _).1]
    have hP : (PartTwo.restrict rq (plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁)).1 = dealtPair A rq sd raw :=
      Prod.ext (congrFun hD .nonce) (congrFun hD .commit)
    simp only [plainFor, if_neg (show ¬ (1 : Signer) = 0 by decide), unpad_two, storedOf, if_pos h1']
    have hg : replay T (Inputs.digests ⟨A, rq, sd, 1, raw (pieceOf 1), raw 2, gOld⟩
        (.inr ((plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁).restrict rq))) = some pf.2.1 := by
      simp only [Inputs.digests, replay_seq, replay_pure]
      rw [hP, hL]
      refine ⟨g0, replay_ask.2 h0, _, replay_ask.2 (hd 0), _, replay_ask.2 (hd 1), _, replay_ask.2 (hd 2), _,
        replay_ask.2 (hd 3), _, replay_ask.2 (hd 4), funext fun i => ?_⟩
      fin_cases i
      exacts [e0.symm, rfl, rfl, rfl, rfl, rfl]
    refine ⟨hg, fun st => ?_, rfl, ?_, rfl, rfl, ?_⟩
    · have ht := (Facts.sameTables.2.2 F M ⟨A, rq, sd, 1, raw (pieceOf 1), raw 2, gOld⟩
        (.inr ((plainTwo A rq sd raw (keyPieceAt pc rq.plan.roles 1) pf w₁).restrict rq)) st (raw 0) (raw 1) rfl
        fun _ side k _ => by rw [hD]).1
      refine replay_seq.2 ⟨_, hg, replay_seq.2 ⟨_, hco _ rfl, ?_⟩⟩
      rw [ht]
      dsimp only
      rw [hL]; rfl
    · rw [hD]; funext side; cases side <;> rfl
    · exact Option.isSome_iff_exists.2 ⟨_, Facts.sameTags.2.2.2.2.2.2 F M rq
        (dealtPair A rq sd raw, pf.1, pairOf A rq sd raw 0 w₁, tagsOf sd raw 0) _ _⟩
end Nunatak.Engine.Links
