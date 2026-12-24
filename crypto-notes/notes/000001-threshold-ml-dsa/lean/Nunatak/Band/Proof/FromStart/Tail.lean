import Nunatak.Band.Proof.Completes
import Nunatak.Band.Proof.Protocol.Defs
import Nunatak.Band.Statement.Runs
/-! # Steps 2 to 5 under the honest network

The last attempt of the state has taken its message from both signers, and `𝖦` holds its offsets. With no corrupt party, steps 2
to 5 draw nothing and change neither the table nor the log. Both signers compute the true band and the true verdict. So both
end the attempt at step 3, or both reject it at step 4, or `E₁` outputs the attempt's signature at step 5. -/
noncomputable section
namespace Nunatak.Band.Protocol.FromStartProof
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy pieceOf roleOf Corruption ModPair keyPieceAt Eta Challenge
  complete_eq)
open LowerBounds.Exact (fixedHash)
open scoped BigOperators

variable {M : Mac}

theorem set_last {α : Type} (l : List α) (x y : α) : (l ++ [x]).set l.length y = l ++ [y] := by simp

theorem noAt (p : Party) (ro : Roles) (r : Fin 3) : (⟨p, false⟩ : Corruption).At ro r = False :=
  eq_false fun h => by simp [Corruption.At] at h

/-- Steps 2 to 5 of attempt `j` under the honest network. -/
def tail (W : World) (j : ℕ) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) :
    Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig) :=
  toBoth W (.step2 j · m₁) <| toBoth W (.step3 j · m₂) <| toBoth W (.step4 j · m₃) <| .ask (.inr (.step5 j m₄)) .ret

section ToBoth
variable {W : World} {Q σ : Type} {R : Q → Type} {h : (x : W.Q ⊕ Ask M) → σ → Prog Q R (Two W.R Ask.Reply x × σ)}
  {x : Signer → Ask M} {next : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Reply) (Option Sig)} {st st₀ st₁ : σ}
  {r₀ : (x 0).Reply} {r₁ : (x 1).Reply}

/-- A step that both signers answer with no draw, where both replies let the attempt go on. -/
theorem toBoth_go (e₀ : h (.inr (x 0)) st = pure (r₀, st₀)) (e₁ : h (.inr (x 1)) st₀ = pure (r₁, st₁))
    (g₀ : (x 0).goesOn r₀) (g₁ : (x 1).goesOn r₁) : (toBoth W x next).serve h st = next.serve h st₁ := by
  have hb : ∀ {α β : Type} (u : α) (f : α → Prog Q R β), Prog.bind (pure u) f = f u := fun _ _ => rfl
  simp only [toBoth, Prog.serve, e₀, e₁, hb]
  rw [if_pos ⟨g₀, g₁⟩]

/-- A step that both signers answer with no draw, where the first reply does not let the attempt go on. -/
theorem toBoth_stop (e₀ : h (.inr (x 0)) st = pure (r₀, st₀)) (e₁ : h (.inr (x 1)) st₀ = pure (r₁, st₁))
    (g₀ : (x 0).goesOn r₀ = false) : (toBoth W x next).serve h st = pure (none, st₁) := by
  have hb : ∀ {α β : Type} (u : α) (f : α → Prog Q R β), Prog.bind (pure u) f = f u := fun _ _ => rfl
  simp only [toBoth, Prog.serve, e₀, e₁, hb]
  rw [if_neg fun g => Bool.false_ne_true (g₀ ▸ g.1)]
  rfl
end ToBoth

/-- The band of an attempt's outcome is that of its true parts, and an attempt that passes the test on them gives a signature. -/
theorem settle_true {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair} {t : AttemptRec M}
    (J : Piece) {ζ : Offsets} {mu : Bytes} (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hg : t.g = gOf t.X) (ch : Challenge)
    (hch : ch = (highOf a.2 t.X t.u, ctOf H mu (highOf a.2 t.X t.u), cOf H mu (highOf a.2 t.X t.u))) :
    (settleOut H a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ mu).1.1.band =
      bandOf (sharedAt a.2 (image a.2 s) piece t ch ζ) (topsOf (sentAt a.2 piece t ch.2.2 ζ)) ∧
    (Accepts (sharedAt a.2 (image a.2 s) piece t ch ζ) (topsOf (sentAt a.2 piece t ch.2.2 ζ))
      (finesOf (sharedAt a.2 (image a.2 s) piece t ch ζ) (sentAt a.2 piece t ch.2.2 ζ)) →
    (settleOut H a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ mu).2 ≠ none) := by
  have eX : update (namedOf piece t J ζ).X (namedOf piece t J ζ).J (t.X J) = t.X := update_eq_self J t.X
  have eu : update (namedOf piece t J ζ).u (namedOf piece t J ζ).J (t.u J) = t.u := update_eq_self J t.u
  unfold settleOut
  dsimp only
  rw [eX, eu]
  subst hch
  dsimp only
  generalize cOf H mu (highOf a.2 t.X t.u) = c
  have ep : (namedOf piece t J ζ).parts a.2 c (highOf a.2 t.X t.u, psi'Of (commit a.2 t.X t.u) c s, psiOf t.X c s) =
      partAt a.2 piece t c := complete_eq J _ _ _ (sum_partAt a.2 piece t c s hsum hg).symm fun _ _ => rfl
  rw [ep, shownOf_eq]
  refine ⟨rfl, fun ok => ?_⟩
  dsimp only
  rw [if_pos (by exact ok)]
  exact Option.some_ne_none _

/-- The three ends of a run in order, read from its output and its attempt. -/
def Ends (out : Option Sig) (t : AttemptRec M) : Prop :=
  out = none ∧ (∀ i, t.topHeard i ≠ none ∧ t.band i = none ∧ t.stopped i = true) ∨
    out = none ∧ (∀ i, t.verdict i = some false ∧ t.stopped i = false) ∨
    out ≠ none ∧ (∀ i, t.verdict i = some true) ∧ t.stopped 0 = true ∧ t.stopped 1 = false

/-- **Steps 2 to 5** output what the attempt gives on its true values, keep the table and the log, and end in order. `E₂` stops
exactly if the true band passes the cap. -/
theorem tail_run (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (t : AttemptRec M) (pre : List (AttemptRec M)) (L : Log) (T : Table) (ζ : Offsets)
    (msg : Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) (J : Piece) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hg : t.g = gOf t.X)
    (hw : t.maskedW1 = highOf a.2 t.X t.u + (t.own 0).1 + (t.own 1).1) (htag : ∀ i, t.tag i = M.tag (t.key i) (t.own i))
    (n1 : t.message = fun _ => some msg) (n2 : t.seen = fun _ => none) (n3 : t.topHeard = fun _ => none)
    (n4 : t.band = fun _ => none) (n6 : t.verdict = fun _ => none) (n7 : t.stopped = fun _ => false)
    (n0 : t.trueOffsets = ζ) (hT : T (pre.length, fun k => (t.own k).2) = some ζ) (out : Option Sig)
    (ho : (settleOut H a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ (fixedMu H (.of a (image a.2 s)) msg)).2 = out) :
    ∃ t', (tail (PW H E) pre.length m₁ m₂ m₃ m₄).serve (parties (PW H E) ⟨p, false⟩ a s piece) ⟨T, pre ++ [t], L⟩ =
      pure (out, ⟨T, pre ++ [t'], L⟩) ∧ Ends out t' ∧ (t'.stopped 1 = true ↔ ¬ members
        (settleOut H a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ (fixedMu H (.of a (image a.2 s)) msg)).1.1.band ≤ 190) := by
  generalize hc : (⟨p, false⟩ : Corruption) = c
  have hA : ∀ ro r, c.At ro r = False := fun ro r => by rw [← hc]; exact noAt p ro r
  have hb : ∀ {α β : Type} (u : α) (f : α → (PW H E).Prog β), (pure u >>= f) = f u := fun _ _ => rfl
  have gives : ∀ σ, out = some σ → Gives H a s piece t J ζ msg σ := fun σ e =>
    ⟨_, by rw [settle_fixed]; exact congrArg pure (Prod.ext rfl (ho.trans e))⟩
  have hσ := fun σ e => (assembles H M a s piece t _ 1 ζ msg σ h1 h2 hsum hg (gives σ e)).1
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = fixedMu H (.of a (image a.2 s)) msg := ⟨_, rfl⟩
  have hd : digest (PW H E).hash (.of a (image a.2 s)) msg = pure mu := by rw [hmu]; rfl
  have hcc : ∀ w1, challengeOf (PW H E).hash mu w1 = pure (ctOf H mu w1, cOf H mu w1) := fun _ => rfl
  obtain ⟨ch, hch⟩ : ∃ ch : Challenge, ch = (highOf a.2 t.X t.u, ctOf H mu (highOf a.2 t.X t.u),
    cOf H mu (highOf a.2 t.X t.u)) := ⟨_, rfl⟩
  have ok := fun σ e => accepts_of_gives hsum hg (gives σ e) ch (by rw [← hmu]; exact hch)
  obtain ⟨hband, ok'⟩ := settle_true (H := H) (ζ := ζ) J hsum hg ch hch
  rw [← hmu] at ho hσ ⊢
  rw [ho] at ok'
  rw [hband]
  rw [← hch] at hσ
  have look : ∀ i : Signer, (lookup T (pre.length, both i (t.own i).2 (t.own i.rev).2) : (PW H E).Prog _) =
      pure (ζ, T) := fun i => by rw [both_eq (fun k => (t.own k).2) i]; simp only [lookup, hT]
  have w : ∀ i : Signer, t.maskedW1 - (t.own i).1 - (t.own i.rev).1 = highOf a.2 t.X t.u := fun i => by
    rw [hw]
    fin_cases i
    · show _ + (t.own 0).1 + (t.own 1).1 - (t.own 0).1 - (t.own 1).1 = _
      abel
    · show _ + (t.own 0).1 + (t.own 1).1 - (t.own 1).1 - (t.own 0).1 = _
      abel
  obtain ⟨v, hv⟩ : ∃ v, v = sentAt a.2 piece t ch.2.2 ζ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = sharedAt a.2 (image a.2 s) piece t ch ζ := ⟨_, rfl⟩
  rw [← hv, ← hP] at ok ok' ⊢
  obtain ⟨π, hπ⟩ : ∃ π, π = bandOf P (topsOf v) := ⟨_, rfl⟩
  rw [← hπ]
  have bt : ∀ i : Signer, both i (topOf (v i)) (topOf (v i.rev)) = topsOf v := both_eq (topsOf v)
  have bf : ∀ i : Signer, both i (fineOf π (v i)) (fineOf π (v i.rev)) = finesOf P v := by
    intro i; rw [hπ]; exact both_eq (finesOf P v) i
  have fail : ¬ Accepts P (topsOf v) (finesOf P v) → out = none := fun h => by
    cases out with
    | none => rfl
    | some σ => exact absurd (ok σ rfl) h
  -- the record after each step differs from t in the marks alone
  let R (se : Signer → Option (Challenge × Offsets)) (th : Signer → Option Top) (ba : Signer → Option Places)
      (fh : Signer → Option Fine) (ve : Signer → Option Bool) (sp : Signer → Bool) : AttemptRec M :=
    ⟨t.roles, t.g, t.X, t.u, t.own, t.maskedW1, t.key, t.tag, ζ, fun _ => some msg, se, th, ba, fh, ve, sp⟩
  have eR : t = R (fun _ => none) (fun _ => none) (fun _ => none) t.fineHeard (fun _ => none) fun _ => false := by
    rw [← n2, ← n3, ← n4, ← n6, ← n7]; simp only [R, ← n0, ← n1]
  have sv : ∀ se th ba fh ve sp, sentAt a.2 piece (R se th ba fh ve sp) ch.2.2 ζ = v := fun _ _ _ _ _ _ => hv.symm
  have sP : ∀ se th ba fh ve sp, sharedAt a.2 (image a.2 s) piece (R se th ba fh ve sp) ch ζ = P :=
    fun _ _ _ _ _ _ => hP.symm
  have two : ∀ {α : Type} (f g : Signer → α), update (update f 0 (g 0)) 1 (g 1) = g := fun f g => by
    funext j; fin_cases j <;> simp
  -- step 2
  have s2 : ∀ (i : Signer) se th ba fh ve, se i = none → parties (PW H E) c a s piece (.inr (.step2 pre.length i m₁))
      ⟨T, pre ++ [R se th ba fh ve fun _ => false], L⟩ =
      pure (some (none, none), ⟨T, pre ++ [R (update se i (some (ch, ζ))) th ba fh ve fun _ => false], L⟩) := by
    intro i se th ba fh ve hse
    simp only [parties, List.getElem?_concat_length, hA, if_false, false_or, not_false_eq_true, true_and, and_false, R]
    rw [if_pos ⟨hse, trivial⟩, if_pos (htag _)]
    simp only [w, hd, hb, hcc, look, ← hch]
    simp only [State.put, set_last]
  have s2a := s2 0 (fun _ => none) (fun _ => none) (fun _ => none) t.fineHeard (fun _ => none) rfl
  have s2b := s2 1 (update (fun _ => none) 0 (some (ch, ζ))) (fun _ => none) (fun _ => none) t.fineHeard (fun _ => none) rfl
  rw [two _ fun _ => some (ch, ζ)] at s2b
  have start : (⟨T, pre ++ [t], L⟩ : State M) = ⟨T, pre ++ [R (fun _ => none) (fun _ => none) (fun _ => none) t.fineHeard
      (fun _ => none) fun _ => false], L⟩ := by rw [← eR]
  rw [start, tail, toBoth_go (x := (.step2 pre.length · m₁)) s2a s2b rfl rfl]
  -- step 3
  by_cases cap : members π ≤ 190
  swap
  · have s3 : ∀ (i : Signer) th ba fh ve sp, th i = none → parties (PW H E) c a s piece (.inr (.step3 pre.length i m₂))
        ⟨T, pre ++ [R (fun _ => some (ch, ζ)) th ba fh ve sp], L⟩ =
        pure (some none, ⟨T, pre ++ [R (fun _ => some (ch, ζ)) (update th i (some (topOf (v i.rev)))) ba fh ve
          (update sp i true)], L⟩) := by
      intro i th ba fh ve sp hth
      have r : (R (fun _ => some (ch, ζ)) th ba fh ve sp).seen = fun _ => some (ch, ζ) := rfl
      simp only [parties, List.getElem?_concat_length, hA, if_false, false_and, and_false, r, Option.map_some, sv, sP, bt,
        ← hπ]
      rw [if_pos hth, if_neg cap]
      simp only [State.put, set_last]
      rfl
    have s3a := s3 0 (fun _ => none) (fun _ => none) t.fineHeard (fun _ => none) (fun _ => false) rfl
    have s3b := s3 1 (update (fun _ => none) 0 (some (topOf (v (0 : Signer).rev)))) (fun _ => none) t.fineHeard
      (fun _ => none) (update (fun _ => false) 0 true) rfl
    rw [two _ fun j => some (topOf (v j.rev)), two _ fun _ => true] at s3b
    obtain rfl := fail fun h => cap (hπ ▸ h.1)
    exact ⟨_, toBoth_stop (x := (.step3 pre.length · m₂)) s3a s3b rfl,
      .inl ⟨rfl, fun _ => ⟨Option.some_ne_none _, rfl, rfl⟩⟩, iff_of_true rfl cap⟩
  have s3 : ∀ (i : Signer) th ba fh ve sp, th i = none → parties (PW H E) c a s piece (.inr (.step3 pre.length i m₂))
      ⟨T, pre ++ [R (fun _ => some (ch, ζ)) th ba fh ve sp], L⟩ =
      pure (some (some ((#π.1, #π.2), none, none)), ⟨T, pre ++ [R (fun _ => some (ch, ζ))
        (update th i (some (topOf (v i.rev)))) (update ba i (some π)) fh ve sp], L⟩) := by
    intro i th ba fh ve sp hth
    have r : (R (fun _ => some (ch, ζ)) th ba fh ve sp).seen = fun _ => some (ch, ζ) := rfl
    simp only [parties, List.getElem?_concat_length, hA, if_false, false_and, and_false, r, Option.map_some, sv, sP, bt,
      ← hπ]
    rw [if_pos hth, if_pos cap]
    simp only [State.put, set_last]
    rfl
  have s3a := s3 0 (fun _ => none) (fun _ => none) t.fineHeard (fun _ => none) (fun _ => false) rfl
  have s3b := s3 1 (update (fun _ => none) 0 (some (topOf (v (0 : Signer).rev)))) (update (fun _ => none) 0 (some π))
    t.fineHeard (fun _ => none) (fun _ => false) rfl
  rw [two _ fun j => some (topOf (v j.rev)), two _ fun _ => some π] at s3b
  rw [toBoth_go (x := (.step3 pre.length · m₂)) s3a s3b rfl rfl]
  -- step 4
  obtain ⟨b, hbb⟩ : ∃ b, b = decide (Accepts P (topsOf v) (finesOf P v)) := ⟨_, rfl⟩
  have s4 : ∀ (i : Signer) fh ve, ve i = none → parties (PW H E) c a s piece (.inr (.step4 pre.length i m₃))
      ⟨T, pre ++ [R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) fh ve fun _ => false], L⟩ =
      pure (some (b, none), ⟨T, pre ++ [R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π)
        (update fh i (some (fineOf π (v i.rev)))) (update ve i (some b)) fun _ => false], L⟩) := by
    intro i fh ve hve
    generalize ht : R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) fh ve (fun _ => false) = t'
    have r : t'.seen = fun _ => some (ch, ζ) := ht ▸ rfl
    have r' : t'.topHeard = fun j => some (topOf (v j.rev)) := ht ▸ rfl
    have r'' : t'.band = fun _ => some π := ht ▸ rfl
    have ro : t'.trueOffsets = ζ := ht ▸ rfl
    have sv' : sentAt a.2 piece t' ch.2.2 ζ = v := ht ▸ sv ..
    have sP' : sharedAt a.2 (image a.2 s) piece t' ch ζ = P := ht ▸ sP ..
    simp only [parties, List.getElem?_concat_length, hA, if_false, false_and, and_false, r, r', r'', ro, Option.map_some,
      Option.bind_some, sv', sP', bt, bf, if_true, ← hbb]
    rw [if_pos (by subst ht; exact ⟨hve, rfl⟩)]
    subst ht
    simp only [State.put, set_last]
    rfl
  have s4a := s4 0 t.fineHeard (fun _ => none) rfl
  have s4b := s4 1 (update t.fineHeard 0 (some (fineOf π (v (0 : Signer).rev)))) (update (fun _ => none) 0 (some b)) rfl
  rw [two _ fun j => some (fineOf π (v j.rev)), two _ fun _ => some b] at s4b
  by_cases pass : Accepts P (topsOf v) (finesOf P v)
  swap
  · obtain rfl : b = false := hbb.trans (decide_eq_false pass)
    obtain rfl := fail pass
    exact ⟨_, toBoth_stop (x := (.step4 pre.length · m₃)) s4a s4b rfl, .inr (.inl ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩),
      iff_of_false Bool.false_ne_true (not_not.2 cap)⟩
  obtain rfl : b = true := hbb.trans (decide_eq_true pass)
  rw [toBoth_go (x := (.step4 pre.length · m₃)) s4a s4b rfl rfl]
  -- step 5
  obtain ⟨σ, rfl⟩ := Option.ne_none_iff_exists'.1 (ok' pass)
  have s5 : parties (PW H E) c a s piece (.inr (.step5 pre.length m₄))
      ⟨T, pre ++ [R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π)
        (fun j => some (fineOf π (v j.rev))) (fun _ => some true) fun _ => false], L⟩ =
      pure (some σ, ⟨T, pre ++ [R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π)
        (fun j => some (fineOf π (v j.rev))) (fun _ => some true) (update (fun _ => false) 0 true)], L⟩) := by
    generalize ht : R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π)
      (fun j => some (fineOf π (v j.rev))) (fun _ => some true) (fun _ => false) = t'
    have r : t'.seen = fun _ => some (ch, ζ) := ht ▸ rfl
    have r' : t'.topHeard 0 = some (topOf (v 1)) := ht ▸ rfl
    have r'' : t'.band = fun _ => some π := ht ▸ rfl
    have ro : t'.trueOffsets = ζ := ht ▸ rfl
    have rv : t'.verdict = fun _ => some true := ht ▸ rfl
    have rs : t'.stopped = fun _ => false := ht ▸ rfl
    have rf : t'.fineHeard 0 = some (fineOf π (v 1)) := ht ▸ rfl
    have sv' : sentAt a.2 piece t' ch.2.2 ζ = v := ht ▸ sv ..
    have ra : assemble a.2 (image a.2 s) t' ch ((partAt a.2 piece t' ch.2.2 0 + partAt a.2 piece t' ch.2.2 2 - ζ 1).1 +
        fun k => ((2 ^ 18 * ((topOf (v 1)).1 k).val + (lowOf (v 1) k).val : ℕ) : Fq)) 1 = σ := by
      subst ht hv; exact hσ σ rfl
    simp only [parties, List.getElem?_concat_length, hA, if_false, r, r', r'', ro, rv, rs, rf, if_true, Option.map_some, sv',
      and_self, ra]
    subst ht
    simp only [State.put, set_last]
    rfl
  exact ⟨R (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) (fun j => some (fineOf π (v j.rev)))
    (fun _ => some true) (update (fun _ => false) 0 true), by rw [Prog.serve, s5]; rfl,
    .inr (.inr ⟨Option.some_ne_none _, fun _ => rfl, rfl, rfl⟩), iff_of_false Bool.false_ne_true (not_not.2 cap)⟩
end Nunatak.Band.Protocol.FromStartProof
