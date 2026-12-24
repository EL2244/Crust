import GyreHelped.Engine.Proof.Carry.Step.RoundOther
/-! # A signer's share in the planted run

A live lane of a label taken under the planted run was handed off to the bare layer. The signer's share in the game, from its
shifted streams, is the bare layer's share (its tags at the signers) plus the simulator's offset of the share. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ}
  {π : State p L} {ω₁ : Table p L} {x : Draws p L n} {s : State p L} {w : MidState p L}

theorem born_later (hl : Later H expandA sl ω₁ s π) {r : Run p} (h : s.born[gp]? = some r) : π.born[gp]? = some r := by
  obtain ⟨u, hu⟩ := (Later.extends H expandA sl ω₁ hl).born
  obtain ⟨hg, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [← hu, List.getElem?_append_left hg]; exact h

/-- The share of the game, from the shifted streams, against the bare layer's share of the lane handed off as number `k`. -/
theorem share_shift (hL : Linked H expandA sl gp n π ω₁ x) (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π)
    {a : Name p} (hπ : π.born[gp]? = some a.1.rid.run) {k : ℕ} (hk : k < n) (ha : (s.lanes a.1.rid.run)[k]? = some a)
    (j : Fin p.N) (own : Layer.Share L p.N) :
    own + shareShift (shiftOf expandA sl gp π ω₁ x) a j =
      onSigners a.1.req.signers (Bare.handShares a.1.req.signers p.Cs
        (bareTotal expandA x (namedK expandA sl x s a.1.rid.run) a k) (fun _ => 0) 0 j) + shareOff expandA sl x.1 s a j own := by
  unfold shareShift shareOff Bare.handShares
  by_cases hj : Least a j
  · have e : (fun b => if b ∈ p.Ch then 0 else shiftOf expandA sl gp π ω₁ x a.1 a.2.1 b j) = fun b => if b ∈ p.Ch then 0 else
        sentShare expandA sl ω₁ π a.1 a.2.1 b - sentShare expandA sl x.1 π a.1 a.2.1 b := by
      funext b
      split
      · rfl
      · exact if_pos ⟨hπ, ‹_›, hj⟩
    rw [e, hL.lanes _ s k a hπ hr hl hk ha, if_pos hj, if_pos (show _ = _ from hj), sum_const_zero, sub_zero, sub_zero]
    abel
  · have e : (fun b => if b ∈ p.Ch then 0 else shiftOf expandA sl gp π ω₁ x a.1 a.2.1 b j) = fun _ => 0 := by
      funext b
      split
      · rfl
      · exact if_neg fun h => hj h.2.2
    have e0 : onSigners a.1.req.signers (0 : Layer.Share L p.N) = 0 := by
      simp only [onSigners, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ite_self]; rfl
    rw [e, if_neg hj, if_neg (show ¬ _ = _ from hj), e0]
    simp [Deal.handoffHeld]

/-- **A live lane of a label taken under the planted run** has the bare layer's record, with the named keys, and each signer's share
in the game is the record's plus the simulator's offset. -/
theorem planted_lane (hL : Linked H expandA sl gp n π ω₁ x) (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π)
    (hb : Beside expandA sl gp x s w) {a : Name p} {j : Fin p.N} {named : ℕ → Fin p.M → Layer.Share L p.N} {d : Vec 6 Fq}
    (hpl : s.born[gp]? = some a.1.rid.run) (ht : s.took a j = some named) (hd : a.pub = some (false, d)) :
    w.2.K = some (namedK expandA sl x s a.1.rid.run) ∧ ∃ share v3,
      w.2.nonces a = some ⟨d, a.1.req.signers, share, s.msg1 a, s.e2 a, v3⟩ ∧ (∀ i, (v3 i).isSome → (s.v3 a i).isSome) ∧
      ∀ own, own + shareShift (shiftOf expandA sl gp π ω₁ x) a j =
        onSigners a.1.req.signers (share j) + shareOff expandA sl x.1 s a j own := by
  have hπ := born_later hl hpl
  obtain ⟨hK, k, v3, hk, ha, hrec, hv⟩ := rec_exists hb hpl (mem_lanes ht hd)
    ((lanes_le (Later.extends H expandA sl ω₁ hl).takes _).trans (hL.few _ hπ)) ⟨_, took_mem ht, rfl⟩
  refine ⟨hK, _, v3, ?_, hv, share_shift hL hr hl hπ hk ha j⟩
  rw [hrec, bareRec, hd]
  rfl

/-! ## The bare layer's rounds on a record -/

section Bare
variable (H expandA) (A : Mat) (sec : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) (hs : Fin n → Bare.Draw)
  {u : Bare.State (Name p) L p.N} {a : Name p} {j : Fin p.N} {rec : Layer.NonceRec L p.N}
theorem bare_round1 (msg : Bytes) (h : u.nonces a = some rec) (hc : j ∈ rec.S ∧ j ∉ p.Cs ∧ rec.msg1 j = none) :
    (bare H expandA (.round1 a j msg)).serve (midCall H expandA A sec pk K₀ hs) u =
      (ask (.pad1 (a, msg)) >>= fun pads => pure (some ((rec.share j).2.2.1 + pads j),
        { u with nonces := update u.nonces a (some { rec with msg1 := update rec.msg1 j (some msg) }) })) := by
  rw [serve_bare]
  simp only [partiesU, h, if_pos hc]
theorem bare_round2 (e : Fin 308 → Fq) {msg : Bytes} (h : u.nonces a = some rec) (h1 : rec.msg1 j = some msg)
    (h2 : rec.e2 j = none) :
    (bare H expandA (.round2 a j e)).serve (midCall H expandA A sec pk K₀ hs) u =
      (ask (.pad2 (a, msg, e)) >>= fun pads => pure (some (((rec.share j).1 + 8 • scale (Wrapped.chal H (muOf H pk msg)
          (Layer.highOfPacked rec.d e)) (Layer.weight rec.S j • (Bare.keyOf L A sec p.Cs' (u.K.getD 0) j).1),
          (rec.share j).2.1 + 16 • A.app (scale (Wrapped.chal H (muOf H pk msg) (Layer.highOfPacked rec.d e))
            (Layer.weight rec.S j • (Bare.keyOf L A sec p.Cs' (u.K.getD 0) j).1))) + pads j),
        { u with nonces := update u.nonces a (some { rec with e2 := update rec.e2 j (some e) }) })) := by
  rw [serve_bare]
  simp only [partiesU, h, h1, if_pos h2, digest_pure, pure_bind]
theorem bare_round3 (psi : Vec 5 Fq) (psi' : Vec 6 Fq) {msg : Bytes} {e : Fin 308 → Fq} (h : u.nonces a = some rec)
    (h1 : rec.msg1 j = some msg) (h2 : rec.e2 j = some e) (h3 : rec.v3 j = none)
    (hp : Passes rec.d (image A sec) (Wrapped.chal H (muOf H pk msg) (Layer.highOfPacked rec.d e))
      (Layer.highOfPacked rec.d e, psi, psi')) :
    (bare H expandA (.round3 a j psi psi')).serve (midCall H expandA A sec pk K₀ hs) u =
      (sample (unif L.F) >>= fun g => ask (.g ((a, msg, e, psi, psi'), j, g)) >>= fun mask =>
        ask (.pad3 (a, msg, e, psi, psi')) >>= fun pads =>
        pure (some (((rec.share j).2.2.2.1 + mask, Layer.lockOf L rec.S j (rec.share j) (Bare.keyOf L A sec p.Cs' (u.K.getD 0) j)
            (u.K.getD 0 j) g (Wrapped.chal H (muOf H pk msg) (Layer.highOfPacked rec.d e)) (image A sec)
            (L.pack (e, psi, psi'))) + pads j),
          { u with nonces := update u.nonces a (some { rec with v3 := update rec.v3 j (some (psi, psi')) }) })) := by
  rw [serve_bare]
  simp only [partiesU, h, h1, h2, if_pos h3, digest_pure, pure_bind, if_pos hp]
end Bare
end GyreHelped.Engine.Rounds
