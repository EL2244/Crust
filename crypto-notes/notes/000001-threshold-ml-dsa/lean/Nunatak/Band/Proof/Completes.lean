import Nunatak.Band.Proof.Assembles
/-! # An attempt that passes signs -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy pieceOf Corruption ModPair keyPieceAt Eta Challenge complete_eq)
open LowerBounds.Exact (fixedHash)

theorem both_eq {α : Type} (f : Signer → α) (i : Signer) : both i (f i) (f i.rev) = f := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [both]

/-- An attempt that gives a signature passes the test on its true parts. -/
theorem accepts_of_gives {M : Mac} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair} {t : AttemptRec M}
    {J : Piece} {ζ : Offsets} {msg : Bytes} {σ : Sig} (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hg : t.g = gOf t.X)
    (h : Gives H a s piece t J ζ msg σ) (ch : Challenge)
    (hch : ch = (highOf a.2 t.X t.u, ctOf H (fixedMu H (.of a (image a.2 s)) msg) (highOf a.2 t.X t.u),
      cOf H (fixedMu H (.of a (image a.2 s)) msg) (highOf a.2 t.X t.u))) :
    Accepts (sharedAt a.2 (image a.2 s) piece t ch ζ) (topsOf (sentAt a.2 piece t ch.2.2 ζ))
      (finesOf (sharedAt a.2 (image a.2 s) piece t ch ζ) (sentAt a.2 piece t ch.2.2 ζ)) := by
  have ho := gives_out h
  have eX : update (namedOf piece t J ζ).X (namedOf piece t J ζ).J (t.X J) = t.X := update_eq_self J t.X
  have eu : update (namedOf piece t J ζ).u (namedOf piece t J ζ).J (t.u J) = t.u := update_eq_self J t.u
  unfold settleOut at ho
  dsimp only at ho
  rw [eX, eu] at ho
  subst hch
  generalize fixedMu H (.of a (image a.2 s)) msg = mu at ho ⊢
  dsimp only
  generalize cOf H mu (highOf a.2 t.X t.u) = c at ho ⊢
  have ep : (namedOf piece t J ζ).parts a.2 c (highOf a.2 t.X t.u, psi'Of (commit a.2 t.X t.u) c s, psiOf t.X c s) =
      partAt a.2 piece t c := complete_eq J _ _ _ (sum_partAt a.2 piece t c s hsum hg).symm fun _ _ => rfl
  rw [ep, shownOf_eq] at ho
  dsimp only at ho
  split_ifs at ho with ok
  · exact ok
  · cases ho

theorem honest_run {M : Mac} (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (t : AttemptRec M) (T : Table) (ζ : Offsets) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low) (σ : Sig) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hg : t.g = gOf t.X)
    (hw : t.maskedW1 = highOf a.2 t.X t.u + (t.own 0).1 + (t.own 1).1) (htag : ∀ i, t.tag i = M.tag (t.key i) (t.own i))
    (n1 : t.message = fun _ => none) (n2 : t.seen = fun _ => none) (n3 : t.topHeard = fun _ => none)
    (n6 : t.verdict = fun _ => none) (n7 : t.stopped = fun _ => false)
    (hT : T (0, fun k => (t.own k).2) = some ζ)
    (h : Gives H a s piece t (lackedBy ((⟨p, false⟩ : Corruption).role t.roles)) ζ msg σ) :
    ∃ st, (deliver (.plain H E) msg m₁ m₂ m₃ m₄).serve (parties (.plain H E) ⟨p, false⟩ a s piece) ⟨T, [t], []⟩ =
      pure (some σ, st) ∧ st.log = [(msg, some σ)] := by
  generalize hc : (⟨p, false⟩ : Corruption) = c at h ⊢
  have hA : ∀ ro r, c.At ro r = False := fun ro r => eq_false fun h => by subst hc; simp [Corruption.At] at h
  have hb : ∀ {α β : Type} (u : α) (f : α → (World.plain H E).Prog β), (pure u >>= f) = f u := fun _ _ => rfl
  have hb' : ∀ {α β : Type} (u : α) (f : α → (World.plain H E).Prog β), Prog.bind (pure u) f = f u := fun _ _ => rfl
  have hσ := (assembles H M a s piece t _ 1 ζ msg σ h1 h2 hsum hg h).1
  generalize hmu : fixedMu H (.of a (image a.2 s)) msg = mu at hσ
  have hd : digest (World.plain H E).hash (.of a (image a.2 s)) msg = pure mu := by rw [← hmu]; rfl
  have hcc : ∀ w1, challengeOf (World.plain H E).hash mu w1 = pure (ctOf H mu w1, cOf H mu w1) := fun _ => rfl
  obtain ⟨ch, hch⟩ : ∃ ch : Challenge, ch = (highOf a.2 t.X t.u, ctOf H mu (highOf a.2 t.X t.u),
    cOf H mu (highOf a.2 t.X t.u)) := ⟨_, rfl⟩
  have ok := accepts_of_gives hsum hg h ch (by rw [hmu]; exact hch)
  rw [← hch] at hσ
  obtain ⟨x, hx⟩ := h
  rw [hmu] at hx
  have look : ∀ i : Signer, (lookup T (0, both i (t.own i).2 (t.own i.rev).2) : (World.plain H E).Prog _) = pure (ζ, T) :=
    fun i => by rw [both_eq (fun k => (t.own k).2) i]; simp only [lookup, hT]
  have look' : (lookup T (0, fun k => (t.own k).2) : (World.plain H E).Prog _) = pure (ζ, T) := by simp only [lookup, hT]
  have w : ∀ i : Signer, t.maskedW1 - (t.own i).1 - (t.own i.rev).1 = highOf a.2 t.X t.u := fun i => by
    rw [hw]
    fin_cases i
    · show _ + (t.own 0).1 + (t.own 1).1 - (t.own 0).1 - (t.own 1).1 = _
      abel
    · show _ + (t.own 0).1 + (t.own 1).1 - (t.own 1).1 - (t.own 0).1 = _
      abel
  obtain ⟨v, hv⟩ : ∃ v, v = sentAt a.2 piece t ch.2.2 ζ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = sharedAt a.2 (image a.2 s) piece t ch ζ := ⟨_, rfl⟩
  rw [← hv, ← hP] at ok
  obtain ⟨π, hπ⟩ : ∃ π, π = bandOf P (topsOf v) := ⟨_, rfl⟩
  have cap : members π ≤ 190 := hπ ▸ ok.1
  have bt : ∀ i : Signer, both i (topOf (v i)) (topOf (v i.rev)) = topsOf v := both_eq (topsOf v)
  have bf : ∀ i : Signer, both i (fineOf π (v i)) (fineOf π (v i.rev)) = finesOf P v := by
    intro i; rw [hπ]; exact both_eq (finesOf P v) i
  -- the record after each step differs from t in the marks alone
  let R (o : Offsets) (me : Signer → Option Bytes) (se : Signer → Option (Challenge × Offsets)) (th : Signer → Option Top)
      (ba : Signer → Option Places) (fh : Signer → Option Fine) (ve : Signer → Option Bool) : AttemptRec M :=
    ⟨t.roles, t.g, t.X, t.u, t.own, t.maskedW1, t.key, t.tag, o, me, se, th, ba, fh, ve, fun _ => false⟩
  have eR : t = R t.trueOffsets (fun _ => none) (fun _ => none) (fun _ => none) t.band t.fineHeard fun _ => none := by
    rw [← n1, ← n2, ← n3, ← n6]; simp only [R, ← n7]
  have sv : ∀ o me se th ba fh ve, sentAt a.2 piece (R o me se th ba fh ve) ch.2.2 ζ = v := fun _ _ _ _ _ _ _ => hv.symm
  have sP : ∀ o me se th ba fh ve, sharedAt a.2 (image a.2 s) piece (R o me se th ba fh ve) ch ζ = P :=
    fun _ _ _ _ _ _ _ => hP.symm
  have s1a : ∀ o se th ba fh ve, parties (.plain H E) c a s piece (.inr (.step1 0 0 msg))
      ⟨T, [R o (fun _ => none) se th ba fh ve], []⟩ =
      pure (some none, ⟨T, [R o (update (fun _ => none) 0 (some msg)) se th ba fh ve], []⟩) := by
    intro o se th ba fh ve
    simp only [parties, List.getElem?_cons_zero, hA, if_false, false_or, not_false_eq_true, true_and]
    rw [if_pos rfl, if_neg (by simp [R])]
    rfl
  have s1b : ∀ o se th ba fh ve, parties (.plain H E) c a s piece (.inr (.step1 0 1 msg))
      ⟨T, [R o (update (fun _ => none) 0 (some msg)) se th ba fh ve], []⟩ =
      pure (some none, ⟨T, [R ζ (fun _ => some msg) se th ba fh ve], [(msg, some σ)]⟩) := by
    intro o se th ba fh ve
    have e : update (update (fun _ : Signer => (none : Option Bytes)) 0 (some msg)) 1 (some msg) = fun _ => some msg := by
      funext j; fin_cases j <;> simp
    have hx' : ∀ me, settle (World.plain H E).hash a.2 s (namedOf piece (R o me se th ba fh ve) (lackedBy (c.role t.roles)) ζ)
        (t.X (lackedBy (c.role t.roles))) (t.u (lackedBy (c.role t.roles))) ζ mu = pure (x, some σ) := fun _ => hx
    simp only [parties, List.getElem?_cons_zero, hA, if_false, false_or, not_false_eq_true, true_and]
    rw [if_pos (by simp [R]), if_pos (by simp [R])]
    simp only [R] at hx' ⊢
    simp only [look', hd, hb, hx', e]
    rfl
  have s2 : ∀ (i : Signer) se th ba fh ve l, se i = none → parties (.plain H E) c a s piece (.inr (.step2 0 i m₁))
      ⟨T, [R ζ (fun _ => some msg) se th ba fh ve], l⟩ =
      pure (some (none, none), ⟨T, [R ζ (fun _ => some msg) (update se i (some (ch, ζ))) th ba fh ve], l⟩) := by
    intro i se th ba fh ve l hse
    simp only [parties, List.getElem?_cons_zero, hA, if_false, false_or, not_false_eq_true, true_and, and_false, R]
    rw [if_pos ⟨hse, trivial⟩, if_pos (htag _)]
    simp only [w, hd, hb, hcc, look, ← hch]
    rfl
  have s3 : ∀ (i : Signer) th ba fh ve l, th i = none → ∃ y, parties (.plain H E) c a s piece (.inr (.step3 0 i m₂))
      ⟨T, [R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) th ba fh ve], l⟩ =
      pure (y, ⟨T, [R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) (update th i (some (topOf (v i.rev))))
        (update ba i (some π)) fh ve], l⟩) := by
    intro i th ba fh ve l hth
    have r : (R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) th ba fh ve).seen = fun _ => some (ch, ζ) := rfl
    simp only [parties, List.getElem?_cons_zero, hA, if_false, false_and, and_false, r, Option.map_some, sv, sP, bt, ← hπ]
    rw [if_pos hth, if_pos cap]
    exact ⟨_, rfl⟩
  have s4 : ∀ (i : Signer) fh ve l, ve i = none → ∃ y, parties (.plain H E) c a s piece (.inr (.step4 0 i m₃))
      ⟨T, [R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) fh ve], l⟩ =
      pure (y, ⟨T, [R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π)
        (update fh i (some (fineOf π (v i.rev)))) (update ve i (some true))], l⟩) := by
    intro i fh ve l hve
    generalize ht : R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) fh ve = t'
    have r : t'.seen = fun _ => some (ch, ζ) := ht ▸ rfl
    have r' : t'.topHeard = fun j => some (topOf (v j.rev)) := ht ▸ rfl
    have r'' : t'.band = fun _ => some π := ht ▸ rfl
    have ro : t'.trueOffsets = ζ := ht ▸ rfl
    have sv' : sentAt a.2 piece t' ch.2.2 ζ = v := ht ▸ sv ..
    have sP' : sharedAt a.2 (image a.2 s) piece t' ch ζ = P := ht ▸ sP ..
    simp only [parties, List.getElem?_cons_zero, hA, if_false, false_and, and_false, r, r', r'', ro, Option.map_some,
      Option.bind_some, sv', sP', bt, bf, ok, if_true, decide_true]
    rw [if_pos (by subst ht; exact ⟨hve, rfl⟩)]
    subst ht
    exact ⟨_, rfl⟩
  have s5 : ∀ fh l, fh 0 = some (fineOf π (v 1)) → ∃ st : State M, parties (.plain H E) c a s piece (.inr (.step5 0 m₄))
      ⟨T, [R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) fh
        fun _ => some true], l⟩ = pure (some σ, st) ∧ st.log = l := by
    intro fh l hfh
    generalize ht : R ζ (fun _ => some msg) (fun _ => some (ch, ζ)) (fun j => some (topOf (v j.rev))) (fun _ => some π) fh
      (fun _ => some true) = t'
    have r : t'.seen = fun _ => some (ch, ζ) := ht ▸ rfl
    have r' : t'.topHeard 0 = some (topOf (v 1)) := ht ▸ rfl
    have r'' : t'.band = fun _ => some π := ht ▸ rfl
    have ro : t'.trueOffsets = ζ := ht ▸ rfl
    have rv : t'.verdict = fun _ => some true := ht ▸ rfl
    have rs : t'.stopped = fun _ => false := ht ▸ rfl
    have rf : t'.fineHeard 0 = some (fineOf π (v 1)) := ht ▸ hfh
    have sv' : sentAt a.2 piece t' ch.2.2 ζ = v := ht ▸ sv ..
    have ra : assemble a.2 (image a.2 s) t' ch ((partAt a.2 piece t' ch.2.2 0 + partAt a.2 piece t' ch.2.2 2 - ζ 1).1 +
        fun k => ((2 ^ 18 * ((topOf (v 1)).1 k).val + (lowOf (v 1) k).val : ℕ) : Fq)) 1 = σ := by
      subst ht hv; exact hσ
    simp only [parties, List.getElem?_cons_zero, hA, if_false, r, r', r'', ro, rv, rs, rf, if_true, Option.map_some, sv',
      and_self, ra]
    exact ⟨_, rfl, rfl⟩
  have two : ∀ {α : Type} (f g : Signer → α), update (update f 0 (g 0)) 1 (g 1) = g := fun f g => by
    funext j; fin_cases j <;> simp
  obtain ⟨y3, s3a⟩ := s3 0 (fun _ => none) t.band t.fineHeard (fun _ => none) [(msg, some σ)] rfl
  obtain ⟨y3', s3b⟩ := s3 1 (update (fun _ => none) 0 (some (topOf (v (0 : Signer).rev)))) (update t.band 0 (some π))
    t.fineHeard (fun _ => none) [(msg, some σ)] rfl
  rw [two _ fun j => some (topOf (v j.rev)), two _ fun _ => some π] at s3b
  obtain ⟨y4, s4a⟩ := s4 0 t.fineHeard (fun _ => none) [(msg, some σ)] rfl
  obtain ⟨y4', s4b⟩ := s4 1 (update t.fineHeard 0 (some (fineOf π (v (0 : Signer).rev)))) (update (fun _ => none) 0 (some true))
    [(msg, some σ)] rfl
  rw [two _ fun j => some (fineOf π (v j.rev)), two _ fun _ => some true] at s4b
  obtain ⟨st, s5', hl⟩ := s5 (fun j => some (fineOf π (v j.rev))) [(msg, some σ)] rfl
  have s2a := s2 0 (fun _ => none) (fun _ => none) t.band t.fineHeard (fun _ => none) [(msg, some σ)] rfl
  have s2b := s2 1 (update (fun _ => none) 0 (some (ch, ζ))) (fun _ => none) t.band t.fineHeard (fun _ => none)
    [(msg, some σ)] rfl
  rw [two _ fun _ => some (ch, ζ)] at s2b
  refine ⟨st, ?_, hl⟩
  have start : (⟨T, [t], []⟩ : State M) =
      ⟨T, [R t.trueOffsets (fun _ => none) (fun _ => none) (fun _ => none) t.band t.fineHeard fun _ => none], []⟩ := by
    rw [← eR]
  rw [start]
  simp only [deliver, Prog.serve, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5', hb']
  rfl

theorem completes : Completes := by
  intro H E M p a s piece roles X u own fresh keys keys' tags T ζ msg m₁ m₂ m₃ m₄ σ h1 h2 hsum W c t hT h
  have hA : ¬ c.At roles 0 := fun h => by simp [c, Corruption.At] at h
  exact ⟨honest_run H E p a s piece t T ζ msg m₁ m₂ m₃ m₄ σ h1 h2 hsum rfl rfl (fun i => if_neg hA) rfl rfl rfl rfl rfl hT h,
    (assembles H M a s piece t _ 1 ζ msg σ h1 h2 hsum rfl h).2⟩
end Nunatak.Band.Protocol
