import Refine.MoulinMajorityFull.Proof.PackedCheckFirstCode
import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
import Refine.MoulinMajorityFull.Proof.ProgramPackedForms
import Rust.MoulinMajorityFull.Funs.PackedProgram
open moulin_majority_full.packed.program.Packed.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open Refine.MoulinMajorityFull.Prog (FormsIs per)

def recForms (c : program.Program) : List (ℕ × ℕ) := c.claims.val.map fun r => (r.len.val, r.per.val)

theorem recForms_is (c : program.Program) : FormsIs c (recForms c) c.received.val := ⟨rfl, rfl⟩

theorem recForms_getD {c : program.Program} {s : ℕ} {r : program.Claims} (hr : c.claims.val[s]? = some r) :
    (recForms c).getD s (0, 0) = (r.len.val, r.per.val) := by
  unfold recForms; rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr]; rfl

theorem recForms_length (c : program.Program) : (recForms c).length = c.claims.val.length := by simp [recForms]

variable {c : packed.program.Packed} {V : View} {m : Prog} {y : ℕ → Moulin.Fp}

theorem packed_shows_law (hV : ViewOf c V m (m.path y)) (h : Prog.Is c.wide m) (hd : m.follows = false) :
    ShowsLaw Moulin_majority_fullPackedClaimsReveals c V := by
  obtain ⟨⟨h1, h2, h3⟩, heach⟩ := hV
  have hf := recForms_is c.wide
  refine ⟨?_, fun sh hsh => ?_, fun sh hsh => ?_, fun sh hsh => ?_, fun sh p side i hsh hp hside hi => ?_,
    fun sh i hsh hi => ?_, fun sh i hsh => ?_⟩
  · show Moulin_majority_fullPackedClaimsReveals.reveals c ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.reveals
    simp [h1]
  · obtain ⟨r, s, o, er, es, eo, hk, -⟩ := heach sh.val hsh
    show Moulin_majority_fullPackedClaimsReveals.kind c sh ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.kind
    step as ⟨x, ex⟩
    rw [List.getElem?_eq_some_iff] at es
    obtain ⟨_, es⟩ := es
    rw [ex, es]; exact hk
  · obtain ⟨r, s, o, er, es, eo, -, hc, -⟩ := heach sh.val hsh
    show Moulin_majority_fullPackedClaimsReveals.values c sh ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.values packed.reveal.Reveal.len
    step as ⟨x, ex⟩
    rw [List.getElem?_eq_some_iff] at es
    obtain ⟨_, es⟩ := es
    simp [ex, es, hc]
  · obtain ⟨r, s, o, er, es, eo, -, -, -, hper, -⟩ := heach sh.val hsh
    show Moulin_majority_fullPackedClaimsReveals.pairs c sh ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.pairs
    refine spec_mono (Prog.per_spec hf sh (by rw [recForms_length]; omega)) fun n hn => ?_
    rw [hn, per, recForms_getD er, hper]
  · obtain ⟨r, s, o, er, es, eo, -, -, hlen, hper, hpv, -⟩ := heach sh.val hsh
    show Moulin_majority_fullPackedClaimsReveals.pair c sh p side i ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.pair
    have hl : sh.val < (recForms c.wide).length := by rw [recForms_length]; omega
    have hgd := recForms_getD er
    obtain ⟨a, ea, ha1, ha2⟩ := spec_imp_exists (Prog.product_spec h hd hf sh i p hl (by rw [hgd]; omega)
      (by rw [per, hgd]; omega))
    simp only [ea, bind_tc_ok]
    obtain ⟨r', er', hshape⟩ := Prog.FormsIs.claimAt h hf hl (i := i.val) (by rw [hgd]; omega)
    rw [er, Option.some.injEq] at er'
    subst er'
    have hpairs : (m.claimAt (recForms c.wide) sh.val i.val).pairs =
        (List.range r.per.val).map fun j => ((wv r.x).get m.lists (r.per.val * i.val + j), (wv r.y).get m.lists (r.per.val * i.val + j)) := by
      have e := congrArg (·.1) hshape
      simp only [CW.shape] at e
      rw [e, List.getD_eq_getElem?_getD]
      simp [cw, show i.val < r.len.val by omega]
    have hv := ha1 y
    have hal : a.val.length = 2 := by simp
    have hpd : (m.claimAt (recForms c.wide) sh.val i.val).pairs.getD p.val (0, 0) =
        ((wv r.x).get m.lists (r.per.val * i.val + p.val), (wv r.y).get m.lists (r.per.val * i.val + p.val)) := by
      rw [hpairs, List.getD_eq_getElem?_getD]; simp [show p.val < r.per.val by omega]
    obtain ⟨h0, h1'⟩ := hpv i.val hi p.val hp
    step as ⟨e, he⟩
    have hsd : side.val = 0 ∨ side.val = 1 := by omega
    refine ⟨ha2 _ (by rw [he]; exact List.getElem_mem _), ?_⟩
    have hm := congrArg (fun l => l[side.val]!) hv
    simp only [Prog.product, hpd] at hm
    rcases hsd with hs0 | hs1
    · rw [he]; simp only [hs0] at hm ⊢
      rw [← h0]; simpa [hal] using hm
    · rw [he]; simp only [hs1] at hm ⊢
      rw [← h1']; simpa [hal] using hm
  · obtain ⟨r, s, o, er, es, eo, -, -, hlen, -, -, hvv, -⟩ := heach sh.val hsh
    show Moulin_majority_fullPackedClaimsReveals.v c sh i ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.v
    have hl : sh.val < (recForms c.wide).length := by rw [recForms_length]; omega
    have hgd := recForms_getD er
    refine spec_mono (Prog.added_at_spec h hd hf sh i hl (by rw [hgd]; omega)) fun a ⟨ha1, ha2⟩ => ⟨ha2, ?_⟩
    obtain ⟨r', er', hshape⟩ := Prog.FormsIs.claimAt h hf hl (i := i.val) (by rw [hgd]; omega)
    rw [er, Option.some.injEq] at er'
    subst er'
    have hmem : r ∈ c.wide.claims.val := List.mem_of_getElem? er
    have hless : r.less.val ≤ 1 := (h.recs r hmem).2.2.2.1
    have hsh2 := congrArg (·.2) hshape
    simp only [CW.shape] at hsh2
    rw [List.getD_eq_getElem?_getD] at hsh2
    simp only [cw, List.getElem?_map, List.getElem?_range (show i.val < r.len.val by omega), Option.map_some,
      Option.getD_some] at hsh2
    rw [ha1 y, Prog.addedAt, Prog.added, hvv i.val hi]
    obtain ⟨hadd, hl2⟩ := Prod.mk.inj hsh2
    rw [hadd, hl2]
    split_ifs with h1 h2 <;> simp_all; omega
  · obtain ⟨r, s, o, er, es, eo, -, -, -, -, -, -, hok, hout⟩ := heach sh.val hsh
    show Moulin_majority_fullPackedClaimsReveals.out c sh i ⦃ _ ⦄
    unfold Moulin_majority_fullPackedClaimsReveals.out
    rw [List.getElem?_eq_some_iff] at eo
    obtain ⟨ho, eo⟩ := eo
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨s1, es1⟩
    rw [es1, eo]
    split_ifs with hi
    · step as ⟨s2, es2⟩
      step as ⟨w, ew⟩
      subst es2
      simp only [eo] at ew
      have hil : i.val < o.val.length := by simpa using hi
      refine ⟨hok _ (by rw [ew]; exact List.getElem_mem _), ?_⟩
      rw [hout, wordsP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil, ew]; rfl
    · have hil : ¬ i.val < o.val.length := by simpa using hi
      refine ⟨fp_zero.1, ?_⟩
      rw [fp_zero.2, hout, wordsP, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hil)]; rfl
end Refine.MoulinMajorityFull.Packed
