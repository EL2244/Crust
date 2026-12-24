import Sylvanite.Proof.Impl.ReducePubDefs
/-! Setting the simulator's entries string by string. -/
namespace Sylvanite.Cost
open Impl Nizk Consts Hash
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)

theorem patchB_patchB (d d' : Digest) (b : Block) : patchB d (patchB d' b) = patchB d b := by
  funext i; simp only [patchB]; split_ifs <;> rfl

theorem setFn_hash (q : HQ _ _ _ _) (d : Digest) (O) :
    setFn (bridge h (proofBytes h f)) ⟨.inr (.inr (.inl q)), d⟩ O
        ((C.pkCodec k).toWire.enc (B := k.B) ⟨.inl q, ()⟩) =
      patchB d (O ((C.pkCodec k).toWire.enc (B := k.B) ⟨.inl q, ()⟩)) := by
  refine (setFn_enc (bridge h (proofBytes h f)) ⟨.inr (.inr (.inl q)), d⟩ O ()).trans ?_
  funext i
  change Fin.append (m := num(digestWords)) (n := num(17 - digestWords)) d (fun j => O _ (Fin.natAdd num(digestWords) j)) i = _
  refine Fin.addCases (m := num(digestWords)) (n := num(17 - digestWords)) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; simp [patchB]
  · rw [Fin.append_right, patchB, dif_neg (show ¬ (Fin.natAdd num(digestWords) j).val < num(digestWords) by simp)]; rfl

theorem setAll_pk {O O₁ : Bytes → Block} (hO : ∀ b, 0x80 ≤ kindOf b → O₁ b = O b)
    {L : Log (C.full c k).pk.Q (C.full c k).pk.R} {es}
    (e : SimEntries (C.pkCodec k).toWire k.B O L es) :
    putAll es O₁ = setAll (bridge h (proofBytes h f))
      (L.map fun e => ⟨.inr (.inr e.1), e.2⟩) O₁ := by
  set β := bridge h (proofBytes h f)
  let en := (C.pkCodec k).toWire.enc (B := k.B)
  have inj : Function.Injective en := (proofBytes h f).pk.enc_inj
  have kd : ∀ x, O₁ (en x) = O (en x) := fun x => hO _ ((proofBytes h f).kpk x).1
  have key : ∀ L' : Log (C.full c k).pk.Q (C.full c k).pk.R, L' ⊆ L → ∀ b,
      (∀ q d, ⟨.inl q, d⟩ ∈ L' → b = en ⟨.inl q, ()⟩ →
        setAll β (L'.map fun e => ⟨.inr (.inr e.1), e.2⟩) O₁ b = patchB d (O b)) ∧
      ((∀ q d, ⟨.inl q, d⟩ ∈ L' → b ≠ en ⟨.inl q, ()⟩) →
        setAll β (L'.map fun e => ⟨.inr (.inr e.1), e.2⟩) O₁ b = O₁ b) := by
    intro L' hs b
    induction L' with
    | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    | cons x L' ih =>
      replace ih := ih fun _ h => hs (.tail _ h)
      have hx := hs (.head _)
      change (∀ q d, _ → _ → setFn β _ (setAll β _ O₁) b = _) ∧ (_ → setFn β _ (setAll β _ O₁) b = _)
      rcases x with ⟨q₀ | q₀, d₀⟩
      · by_cases hb : b = en ⟨.inl q₀, ()⟩
        · refine ⟨fun q d hq e' => ?_, fun hn => absurd hb (hn _ _ (.head _))⟩
          cases inj (hb.symm.trans e')
          obtain rfl := e.fn _ _ _ (hs hq) hx
          subst hb
          refine (setFn_hash h f _ _ _).trans ?_
          by_cases ho : ∃ d', ⟨.inl q₀, d'⟩ ∈ L'
          · obtain ⟨d', h'⟩ := ho
            exact (congrArg _ (ih.1 _ _ h' rfl)).trans (patchB_patchB ..)
          · exact congrArg _ ((ih.2 fun q d hq e' => ho ⟨d, by cases inj e'; exact hq⟩).trans (kd _))
        · rw [setFn_ne β _ _ fun i e' => hb e'.symm]
          refine ⟨fun q d hq e' => ih.1 q d ((List.mem_cons.1 hq).resolve_left fun h' => ?_) e',
            fun hn => ih.2 fun q d hq => hn q d (.tail _ hq)⟩
          cases h'; exact hb e'
      · by_cases hb : ∃ i, b = en ⟨.inr q₀, i⟩
        · obtain ⟨i, rfl⟩ := hb
          refine ⟨fun q d _ e' => (by cases inj e'), fun _ => ?_⟩
          obtain rfl := e.xof _ _ hx
          exact (setFn_enc β ⟨.inr (.inr (.inr q₀)), _⟩ _ i).trans (kd _).symm
        · rw [setFn_ne β ⟨.inr (.inr (.inr q₀)), d₀⟩ _ fun i e' => hb ⟨i, e'.symm⟩]
          refine ⟨fun q d hq e' => ih.1 q d ((List.mem_cons.1 hq).resolve_left fun h' => ?_) e',
            fun hn => ih.2 fun q d hq => hn q d (.tail _ hq)⟩
          cases h'
  funext b
  by_cases hb : ∃ q d, ⟨.inl q, d⟩ ∈ L ∧ b = en ⟨.inl q, ()⟩
  · obtain ⟨q, d, h1, rfl⟩ := hb
    rw [(key L (List.Subset.refl _) _).1 q d h1 rfl]
    refine putAll_of_mem ((e.hash _).2 ⟨q, d, h1, rfl⟩) (fun w hw => ?_) _
    obtain ⟨q', d', h2, e'⟩ := (e.hash _).1 hw
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    cases inj e1
    rw [e.fn _ _ _ h1 h2]
  · rw [(key L (List.Subset.refl _) _).2 fun q d h1 e' => hb ⟨q, d, h1, e'⟩]
    refine putAll_of_not (fun x hx e' => ?_) _
    obtain ⟨q, d, h1, rfl⟩ := (e.hash _).1 hx
    exact hb ⟨q, d, h1, e'.symm⟩

/-- Setting the streams of `A` by the blocks that change. -/
theorem putAll_expA {O : Bytes → Block} {ρ : Digest} {r : Fin P.n × Fin P.n → Strm C.B} {es}
    (h1 : ∀ x ∈ es, ∃ ij j, x = (C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j, r ij j))
    (h2 : ∀ ij j, (C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j, r ij j) ∈ es ∨
      r ij j = O (C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j)) :
    putAll es O = setFn (bridge h (proofBytes h f)) ⟨.inl (.expA ρ), r⟩ O := by
  set β := bridge h (proofBytes h f)
  have inj : ∀ ij j ij' j', C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j =
      C.blockIn 0x10 ρ (ij'.1 * P.n + ij'.2) j' → r ij j = r ij' j' := fun ij j ij' j' e => by
    cases β.enc_inj (a₁ := ⟨.inl (.inl (.expA ρ)), (ij, j)⟩) (a₂ := ⟨.inl (.inl (.expA ρ)), (ij', j')⟩) e
    rfl
  funext b
  by_cases hb : ∃ (ij : Fin P.n × Fin P.n) (j : Fin C.B), b = C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j
  · obtain ⟨ij, j, rfl⟩ := hb
    refine Eq.trans ?_ (setFn_enc β ⟨.inl (.expA ρ), r⟩ O (ij, j)).symm
    change _ = r ij j
    by_cases hm : ∃ w, (C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j, w) ∈ es
    · have a : ∀ w, (C.blockIn 0x10 ρ (ij.1 * P.n + ij.2) j, w) ∈ es → w = r ij j := fun w hw => by
        obtain ⟨ij', j', e⟩ := h1 _ hw
        obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact (inj _ _ _ _ e1).symm
      obtain ⟨w, hw⟩ := hm
      exact putAll_of_mem (a w hw ▸ hw) a _
    · rw [putAll_of_not fun x hx e => hm ⟨x.2, by rw [← e]; exact hx⟩]
      exact ((h2 ij j).resolve_left fun h' => hm ⟨_, h'⟩).symm
  · rw [setFn_ne β ⟨.inl (.expA ρ), r⟩ _ fun i e => hb ⟨i.1, i.2, e.symm⟩]
    refine putAll_of_not (fun x hx e => ?_) _
    obtain ⟨ij, j, rfl⟩ := h1 x hx
    exact hb ⟨ij, j, e.symm⟩

end Sylvanite.Cost
