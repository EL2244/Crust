import Faest.Proof.SoundRounds
import Faest.Proof.VoleT3
namespace Faest
namespace Ctx
variable {C : Ctx}

theorem claim1 (hC : C.OK) {top} (hcs : C.CSOK top) (pk) (c : Cache C.P.M) {F : Fam C}
    (hR : F.R.length = C.P.tau) (H : C.F5) {y : Msg2 C} {x : Msg3 C}
    (h1 : C.Good1 (F.resp H) y.ch1) (h2 : C.Good2 top pk (F.resp H) y x.ch2) :
    lsum (Enum.elems : List C.Chal) (fun δ => ind (C.InU pk c F y.d δ ∧ C.Acc pk (F.resp H) y x δ))
      ≤ 7 + lsum (List.range C.P.tau) fun i => lsum (Enum.elems : List C.Chal) fun δ =>
          ind (C.InZ pk c F y.d (F.o i) δ ∧ C.Acc pk (F.resp H) y x δ) := by
  classical
  haveI := hC.field
  have hP := hC.params
  have hnn : ∀ i ∈ List.range C.P.tau, 0 ≤ lsum (Enum.elems : List C.Chal) fun δ =>
      ind (C.InZ pk c F y.d (F.o i) δ ∧ C.Acc pk (F.resp H) y x δ) :=
    fun i _ => lsum_nonneg fun _ _ => ind_nonneg _
  have hZ := lsum_nonneg hnn
  have fin7 : ∀ s : List C.Chal, s.length ≤ 7 →
      (∀ δ, C.InU pk c F y.d δ ∧ C.Acc pk (F.resp H) y x δ → δ ∈ s) →
      lsum (Enum.elems : List C.Chal) (fun δ => ind (C.InU pk c F y.d δ ∧ C.Acc pk (F.resp H) y x δ))
        ≤ 7 := fun s hs hm => by
    have a := lsum_ind_le_length (s := s) Enum.nodup fun δ _ h => hm δ h
    have b : ((s.length : Nat) : Rat) ≤ ((7 : Nat) : Rat) := Rat.natCast_le_natCast.2 hs
    exact Rat.le_trans a b
  by_cases h2p : ∃ δ0 δ1, δ0 ≠ δ1 ∧ (C.InU pk c F y.d δ0 ∧ C.Acc pk (F.resp H) y x δ0) ∧
      (C.InU pk c F y.d δ1 ∧ C.Acc pk (F.resp H) y x δ1)
  · obtain ⟨δ0, δ1, hne, p0, p1⟩ := h2p
    obtain ⟨l, hl⟩ := line_exists hC h1 hne p0.2.1 p1.2.1
    have hw : ∀ i (h : i < C.P.ell), (C.wStar y l)[i] = l.U[i] + GF.ofBool (y.d.getLsbD i) := by
      intro i h; simp only [wStar, Vector.getElem_ofFn, Fin.getElem_fin]
    by_cases hz : C.zkHash x.ch2 (top pk l.V (C.wStar y l)) 0 = 0
    · obtain ⟨b, hb, hv⟩ := hcs.sound pk _ _ (h2 δ0 δ1 l hne p0.2.1 p1.2.1 hl hz)
      let o : C.Key := b.setWidth C.P.lam ^^^ y.d.setWidth C.P.lam
      have hvo : C.validKey pk (o ^^^ y.d.setWidth _) = true := by
        have : o ^^^ y.d.setWidth _ = b.setWidth C.P.lam := by
          simp only [o]; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        rw [this]; exact hv
      have heq : ∀ δ δ', C.InA (F.resp H) y δ → C.InA (F.resp H) y δ' → C.Equiv F o δ δ' := by
        intro δ δ' a a' i hi hoi
        refine claim1_blocks hP hC.tables hR F.c (o := o) (fun p hp hpl => ?_) hi hoi
        have e := congrArg (·[p]) (hl δ a).1
        have e' := congrArg (·[p]) (hl δ' a').1
        simp only [vline_getElem, Fam.resp, Fam.Y] at e e'
        have e3 := hw p hp
        rw [hb, bitsToField_getElem] at e3
        have e4 : o.getLsbD p = (b.getLsbD p ^^ y.d.getLsbD p) := by simp [o, hpl]
        rw [e, e', e4, GF.ofBool_xor, e3]
        grind
      have ⟨i, hi, hoi⟩ : ∃ i, i < C.P.tau ∧ F.o i = o := by
        apply Classical.byContradiction; intro hn
        exact hne (chal_ext hP fun i hi => heq δ0 δ1 p0.2.1 p1.2.1 i hi fun e => hn ⟨i, hi, e⟩)
      have a1 : lsum (Enum.elems : List C.Chal)
          (fun δ => ind (C.InU pk c F y.d δ ∧ C.Acc pk (F.resp H) y x δ)) ≤
          lsum (Enum.elems : List C.Chal) fun δ =>
            ind (C.InZ pk c F y.d (F.o i) δ ∧ C.Acc pk (F.resp H) y x δ) := by
        refine lsum_mono fun δ _ => ind_mono fun p => ⟨?_, p.2⟩
        rw [hoi]
        refine ⟨hvo, p.1, ?_⟩
        by_cases e : δ0 = δ
        · exact ⟨δ1, fun e' => hne (e.trans e'.symm), p1.1, heq _ _ p.2.1 p1.2.1⟩
        · exact ⟨δ0, e, p0.1, heq _ _ p.2.1 p0.2.1⟩
      have a2 := le_lsum_of_mem hnn (List.mem_range.2 hi)
      grind
    · let s := (Enum.elems : List C.Chal).filter fun δ => decide (C.Acc pk (F.resp H) y x δ)
      have hs : (s.map C.delta).length ≤ 7 :=
        qs_sound hcs pk y.d l.V l.U _ hw l.vb l.ub x.ch2 x.a x.a0 hz
          (nodup_map_of_inj (Enum.nodup.filter _) fun _ _ e => delta_inj hP hC.tables e) (by
            intro Δ hΔ
            obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hΔ
            have ha : C.Acc pk (F.resp H) y x δ := by simpa using (List.mem_filter.1 hδ).2
            refine ⟨_, _, fun i h => ?_, fun i h => ?_, ha.2⟩
            · rw [(hl δ ha.1).1, vline_getElem]
            · rw [(hl δ ha.1).2, vline_getElem])
      rw [List.length_map] at hs
      have := fin7 s hs fun δ p => List.mem_filter.2 ⟨Enum.complete _, by simpa using p.2⟩
      grind
  · by_cases h1p : ∃ δ0, C.InU pk c F y.d δ0 ∧ C.Acc pk (F.resp H) y x δ0
    · obtain ⟨δ0, p0⟩ := h1p
      have := fin7 [δ0] (by simp) fun δ p => by
        apply Classical.byContradiction; intro hn
        exact h2p ⟨δ, δ0, by simpa using hn, p, p0⟩
      grind
    · have := fin7 [] (by simp) fun δ p => absurd ⟨δ, p⟩ h1p
      grind

end Ctx
end Faest
