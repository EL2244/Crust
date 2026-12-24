import GyreHelped.Engine.Proof.Carry.Law.Rel
/-! # The simulator's calls, answered in the middle game and against the bare layer

The bare layer has two hosts here: the middle game's (`partiesU`), which reads its pads and `G` from the private oracles, and its
own (`partiesE`), which draws them into its state. They give the same answers and keep `Rel` on the keys, on a hand-off under a
name whose label was not taken, and on the three rounds (`parties_cpl`). -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common
open GyreHelped.Layer (padAt oracleAt NonceRec)

variable {p : Setup} {L : Layer.LockField}

theorem digest_pure {Q : Type} {R : Q → Type} (H : Bytes → Out) (k : PK) (m : Bytes) :
    digest (fun x => (pure (H x) : Prog Q R Out)) k m = pure (take 64 (H (take 64 (H k.encode) ++ m))) := rfl

section Hosts
variable (H : Bytes → Out) (expandA : Rho → Mat) (A : Mat) (sk : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ}
  (hs : Fin n → Bare.Draw)
/-- The bare layer's host, written among the game's programs. It calls nothing, and draws its pads and `G` into its state. -/
def partiesE (q : Bare.Ask (Name p) L p.N) (b : BSt p L) : Act p L Empty (fun _ => Unit) (Bare.Ask.Reply q × BSt p L) :=
  Bare.parties (Q₀ := Empty) (R₀ := fun _ => Unit) (fun y => y.elim) H L p.T A sk pk p.Cs p.Cs' K₀ hs (.inr q) b
/-- The simulator's calls, answered by the bare layer and by its own private oracles. -/
def bareCall : (x : BareQ H expandA p L ⊕ Oracle p L) → BSt p L →
    Act p L Empty (fun _ => Unit) (Two (BareR H expandA p L) Oracle.Reply x × BSt p L)
  | .inl (.inl e), _ => nomatch e
  | .inl (.inr q), b => partiesE H A sk pk K₀ hs q b
  | .inr o, b => (·, b) <$> ask o
end Hosts

variable {H : Bytes → Out} {expandA : Rho → Mat} {A : Mat} {sk : Pair} {pk : PK} {K₀ : Fin p.N → Fin L.ℓ → L.F} {n : ℕ}
  {hs : Fin n → Bare.Draw} {g : ℕ} {s : State p L} {cm cb : GCache p L} {bm bb : BSt p L} {Tm Tb : OTab p L}

/-- The asks of the bare layer that the simulator makes, but for `G`: the keys, a hand-off under a name whose label was not taken,
in the planted run and to the signers of the name, and the rounds. -/
def AskOk (g : ℕ) (s : State p L) : Bare.Ask (Name p) L p.N → Prop
  | .handoff a _ S _ _ => ¬ Taken s a.1 ∧ S = a.1.req.signers ∧ s.born[g]? = some a.1.rid.run
  | .oracle .. => False
  | _ => True

/-- The two hosts of the bare layer give the same answer, and keep `Rel`. -/
theorem parties_cpl (R : Rel g s cm (bm, Tm) cb (bb, Tb)) {q : Bare.Ask (Name p) L p.N} (hq : AskOk g s q) :
    Cpl (fun y y' => y.1.1 = y'.1.1 ∧ Rel g s cm (y.1.2, y.2) cb (y'.1.2, y'.2))
      (lawWith (tab p L) (partiesU H A sk pk K₀ hs q bm) Tm) (lawWith (tab p L) (partiesE H A sk pk K₀ hs q bb) Tb) := by
  have hK : bm.K = bb.K := R.keys
  have hc : bm.count = bb.count := R.count
  have hn : bm.nonces = bb.nonces := R.nonces
  cases q with
  | oracle => exact hq.elim
  | keys named =>
    cases h : bb.K with
    | some K => simp only [partiesU, partiesE, Bare.parties, hK, h]; exact Cpl.pure ⟨trivial, R⟩
    | none =>
      simp only [partiesU, partiesE, Bare.parties, hK, h]
      exact Cpl.pure ⟨trivial, { R with keys := rfl }⟩
  | handoff a d S named coord =>
    cases h : bb.K with
    | none => simp only [partiesU, partiesE, Bare.parties, hK, h]; exact Cpl.pure ⟨rfl, R⟩
    | some K =>
      simp only [partiesU, partiesE, Bare.parties, hK, h, hn, hc]
      by_cases h1 : S.card ≠ p.T ∨ bb.nonces a ≠ none
      · rw [if_pos h1, if_pos h1]; exact Cpl.pure ⟨rfl, R⟩
      rw [if_neg h1, if_neg h1]
      by_cases h2 : bb.count < n
      · rw [dif_pos h2, dif_pos h2]
        refine Cpl.pure ⟨rfl, ?_⟩
        have := R.handoff (a := a) (r := ⟨d, S, Bare.handShares S p.Cs
          ((hs ⟨bb.count, h2⟩).1, scaled A (hs ⟨bb.count, h2⟩).1 (image A (hs ⟨bb.count, h2⟩).2.2) (hs ⟨bb.count, h2⟩).2.1,
            Layer.packE (digits d (rounded d (scaled A (hs ⟨bb.count, h2⟩).1 (image A (hs ⟨bb.count, h2⟩).2.2)
              (hs ⟨bb.count, h2⟩).2.1) (hs ⟨bb.count, h2⟩).2.1)), Layer.packMask (modq (hs ⟨bb.count, h2⟩).2.2.1),
            fun i => Layer.dot L (K i) (L.pack (Layer.packE (digits d (rounded d (scaled A (hs ⟨bb.count, h2⟩).1
              (image A (hs ⟨bb.count, h2⟩).2.2) (hs ⟨bb.count, h2⟩).2.1) (hs ⟨bb.count, h2⟩).2.1)), (hs ⟨bb.count, h2⟩).1,
              scaled A (hs ⟨bb.count, h2⟩).1 (image A (hs ⟨bb.count, h2⟩).2.2) (hs ⟨bb.count, h2⟩).2.1))) named coord,
          fun _ => none, fun _ => none, fun _ => none⟩) hq.1 hq.2.1 hq.2.2
          (i := inferInstance) (i' := fun a b => propDecidable (a = b))
        simpa only [hK, h] using this
      · rw [dif_neg h2, dif_neg h2]; exact Cpl.pure ⟨rfl, R⟩
  | round1 a j msg =>
    cases h : bb.nonces a with
    | none => simp only [partiesU, partiesE, Bare.parties, hn, h]; exact Cpl.pure ⟨rfl, R⟩
    | some r =>
      simp only [partiesU, partiesE, Bare.parties, hn, h]
      by_cases h1 : j ∈ r.S ∧ j ∉ p.Cs ∧ r.msg1 j = none
      · rw [if_pos h1, if_pos h1, lawWith_seq, lawWith_seq]
        refine (pad1_cpl R (d := (a, msg)) h).bind ?_
        rintro ⟨v, Tm'⟩ ⟨⟨v', pads⟩, Tb'⟩ ⟨e, R'⟩
        cases e
        exact Cpl.pure ⟨rfl, R'.nonce (r' := { r with msg1 := update r.msg1 j (some msg) }) h rfl⟩
      · rw [if_neg h1, if_neg h1]; exact Cpl.pure ⟨rfl, R⟩
  | round2 a j e =>
    cases h : bb.nonces a with
    | none => simp only [partiesU, partiesE, Bare.parties, hn, h]; exact Cpl.pure ⟨rfl, R⟩
    | some r =>
      cases h0 : r.msg1 j with
      | none => simp only [partiesU, partiesE, Bare.parties, hn, h, h0]; exact Cpl.pure ⟨rfl, R⟩
      | some msg =>
        simp only [partiesU, partiesE, Bare.parties, hn, h, h0, hK, digest_pure, pure_bind]
        by_cases h1 : r.e2 j = none
        · rw [if_pos h1, if_pos h1, lawWith_seq, lawWith_seq]
          refine (pad2_cpl R (d := (a, msg, e)) h).bind ?_
          rintro ⟨v, Tm'⟩ ⟨⟨v', pads⟩, Tb'⟩ ⟨e, R'⟩
          cases e
          refine Cpl.pure ⟨rfl, ?_⟩
          simpa only [hK] using R'.nonce (r' := { r with e2 := update r.e2 j (some e) }) h rfl
        · rw [if_neg h1, if_neg h1]; exact Cpl.pure ⟨rfl, R⟩
  | round3 a j psi psi' =>
    cases h : bb.nonces a with
    | none => simp only [partiesU, partiesE, Bare.parties, hn, h]; exact Cpl.pure ⟨rfl, R⟩
    | some r =>
      cases h0 : r.msg1 j with
      | none => simp only [partiesU, partiesE, Bare.parties, hn, h, h0]; exact Cpl.pure ⟨rfl, R⟩
      | some msg =>
        cases h0' : r.e2 j with
        | none => simp only [partiesU, partiesE, Bare.parties, hn, h, h0, h0']; exact Cpl.pure ⟨rfl, R⟩
        | some e =>
          simp only [partiesU, partiesE, Bare.parties, hn, h, h0, h0', hK, digest_pure, pure_bind]
          by_cases h1 : r.v3 j = none
          swap
          · rw [if_neg h1, if_neg h1]; exact Cpl.pure ⟨rfl, R⟩
          rw [if_pos h1, if_pos h1]
          have R₁ := R.nonce (r' := { r with v3 := update r.v3 j (some (psi, psi')) }) h rfl (i := inferInstance)
            (i' := fun a b => propDecidable (a = b))
          split
          swap
          · refine Cpl.pure ⟨rfl, ?_⟩
            simpa only [hK] using R₁
          rw [lawWith_sample_seq, lawWith_sample_seq]
          refine Cpl.same _ fun gs => ?_
          rw [lawWith_seq, lawWith_seq]
          refine (seed_cpl R₁ (y := ((a, msg, e, psi, psi'), j, gs)) (r := { r with v3 := update r.v3 j (some (psi, psi')) })
            (@update_self _ _ (fun a b => propDecidable (a = b)) a _ bb.nonces)).bind ?_
          rintro ⟨v, Tm'⟩ ⟨⟨v', table⟩, Tb'⟩ ⟨e', R₂⟩
          cases e'
          dsimp only
          rw [lawWith_seq, lawWith_seq]
          refine (pad3_cpl R₂ (d := (a, msg, e, psi, psi')) (r := { r with v3 := update r.v3 j (some (psi, psi')) })
            (@update_self _ _ (fun a b => propDecidable (a = b)) a _ bb.nonces)).bind ?_
          rintro ⟨w, Tm''⟩ ⟨⟨w', pads⟩, Tb''⟩ ⟨e', R₃⟩
          cases e'
          refine Cpl.pure ⟨rfl, ?_⟩
          simpa only [hK] using R₃
end GyreHelped.Engine.MidLaw
