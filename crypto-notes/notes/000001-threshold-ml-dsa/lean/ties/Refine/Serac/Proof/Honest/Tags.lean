import Refine.Serac.Proof.Honest.StageSum
import Refine.Serac.Proof.Sign.Tags
import Refine.NunatakCores.Proof.Honest.Tags
/-! # The terms of tags add up to the shared tags -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads block deg tagSums toward)
open Refine.NunatakCores.Proof.Honest (Paired cancel mem_listed sum_listed sum_others mapM_map many_len padF padK code code_length piece
  read_code sum_places other_at sign_K of_mapM)
open Refine.Serac.Proof.Sign (padTag)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Fips204 (Rq ntt)
open Refine.Mldsa (read)

/-- The terms x for signer v with their pads. -/
def maskedTag (P : Pads) (v : ℕ) (x : F × K) : F × K :=
  (x.1 + (P.others.map fun l => (P.sign l : F) * padF (P.tape "serac/tag" v l)).sum,
    x.2 + (P.others.map fun l => (P.sign l : K) * padK (P.tape "serac/tag" v l)).sum)

theorem fold_tag {P : Pads} {v : ℕ} : ∀ {L : List ℕ} {x y : F × K}, L.foldlM (padTag P v) x = some y →
    y = (x.1 + (L.map fun l => (P.sign l : F) * padF (P.tape "serac/tag" v l)).sum,
      x.2 + (L.map fun l => (P.sign l : K) * padK (P.tape "serac/tag" v l)).sum)
  | [], _, _, e => by cases e; simp
  | l :: L, x, y, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨π, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez
    rw [fold_tag e]
    simp only [List.map_cons, List.sum_cons, padF, padK, eπ, Option.getD_some, sign_K P l, one_mul, add_assoc]

theorem tagTerms_fold (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes) (c : Rq) (a : attempts.Attempt) (v : ℕ) {ζ}
    (hζ : a.zeta.val[(listed S).idxOf v]? = some ζ) : tagTerms sh layer S d c a v = (padsOf sh layer S d).others.foldlM (padTag (padsOf sh layer S d) v)
      ((elF ζ.1 + dot (elsF ((sh.sigmas.val.drop (256 * v)).take 256)) ((ntt c).toList.map inF)) *
        inF (weight pointQ 0 S sh.me.val), elK ζ.2 * weight (pointE (deg sh.group.profile.cores)) 0 S sh.me.val) := by
  unfold tagTerms
  simp only [List.getElem!_eq_getElem?_getD, hζ, Option.getD_some]
  congr 1
  funext x l
  unfold padTag
  dsimp only
  cases e : manyBelowQ ((padsOf sh layer S d).tape "serac/tag" v l) 11 0 <;>
    simp [StateT.run', Bind.bind, StateT.bind, nextF, nextK, e, pure, StateT.pure]

/-- The terms of signer v before their pads. -/
def tagOf (sh : key.Share) (S : ℕ) (c : Rq) (a : attempts.Attempt) (v : ℕ) : F × K :=
  let ζ := a.zeta.val[(listed S).idxOf v]!
  ((elF ζ.1 + dot (elsF ((sh.sigmas.val.drop (256 * v)).take 256)) ((ntt c).toList.map inF)) * inF (weight pointQ 0 S sh.me.val),
    elK ζ.2 * weight (pointE (deg sh.group.profile.cores)) 0 S sh.me.val)

theorem of_tagsMessage {sh : key.Share} {layer S d c a t own} (hz : ∀ v ∈ members S, (listed S).idxOf v < a.zeta.val.length)
    (hv : ∀ v ∈ (padsOf sh layer S d).others, v ∈ members S) (hme : sh.me.val ∈ members S)
    (e : tagsMessage sh layer S d c a = some (t, own)) : let P := padsOf sh layer S d
    t = P.others.flatMap (fun v => code (maskedTag P v (tagOf sh S c a v))) ∧ own = maskedTag P sh.me.val (tagOf sh S c a sh.me.val) +
      (elF a.shown.1, elK a.shown.2) := by
  intro P
  have tt : ∀ v ∈ members S, ∀ y, tagTerms sh layer S d c a v = some y → y = maskedTag P v (tagOf sh S c a v) := fun v hv' y ey => by
    have hζ : a.zeta.val[(listed S).idxOf v]? = some (a.zeta.val[(listed S).idxOf v]!) := by
      rw [List.getElem?_eq_getElem (hz v hv'), getElem!_pos a.zeta.val _ (hz v hv')]
    rw [tagTerms_fold sh layer S d c a v hζ] at ey
    rw [fold_tag ey]; rfl
  obtain ⟨sent, es, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨mine, em, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨h1, rfl⟩ := of_mapM es
  refine ⟨?_, by rw [tt _ hme _ em]; rfl⟩
  rw [List.flatMap_map]
  exact List.flatMap_congr fun v hv' => by rw [tt v (hv v hv') _ (h1 v hv')]; rfl

theorem tags_cancel {g S sh layer} (h : Team g S sh layer) (d : Bytes) (c : Rq) (a : ℕ → attempts.Attempt) (b : ℕ → Bytes) (own : ℕ → F × K)
    (t : ℕ → Bytes) (answers : List Bytes) (first : g.profile.kind = .First)
    (fit : ∀ j ∈ members S, FitAttempt g.profile (a j) ∧ (b j).length = stageEnd g.profile S j + 7)
    (sent : ∀ j ∈ members S, tagsMessage (sh j) (layer j) S d c (a j) = some (t j, own j))
    (ha : Rising S (fun j => b j ++ t j) (fun _ => []) answers) :
    ∃ sums : ℕ → F × K, tagReplies g.profile S answers = some ((listed S).map fun v => fBytes (sums v).1 ++ kBytes (sums v).2) ∧
      ∀ v ∈ members S, let i := (listed S).idxOf v
      own v + sums v = (sumOver S (fun j => (elF (a j).zeta.val[i]!.1 + dot (elsF (((sh j).sigmas.val.drop (256 * v)).take 256))
          ((ntt c).toList.map inF)) * inF (weight pointQ 0 S j)) + elF (a v).shown.1,
        sumOver S (fun j => elK (a j).zeta.val[i]!.2 * weight (pointE (deg g.profile.cores)) 0 S j) + elK (a v).shown.2) := by
  have hP := h.paired d
  set P : ℕ → Pads := fun j => padsOf (sh j) (layer j) S d
  let Y (j v : ℕ) : F × K := maskedTag (P j) v (tagOf (sh j) S c (a j) v)
  have n : (listed S).length = T g.profile := by rw [Batch.Proof.listed_length, h.signers.1]
  have idx : ∀ v ∈ members S, (listed S).idxOf v < T g.profile := fun v hv => by
    rw [← n]; exact List.idxOf_lt_length_of_mem (mem_listed.2 hv)
  have hz : ∀ j ∈ members S, ∀ v ∈ members S, (listed S).idxOf v < (a j).zeta.val.length := fun j hj v hv => by
    rw [(fit j hj).1.zeta.1, tagging, if_pos first]; exact idx v hv
  have hother : ∀ j ∈ members S, ∀ v ∈ (P j).others, v ∈ members S := fun j hj v hv => by
    have := (List.mem_filter.1 hv).1
    exact mem_listed.1 (by rw [(hP.own j hj).2] at this; exact this)
  have msg : ∀ j ∈ members S, t j = (P j).others.flatMap (fun v => code (Y j v)) ∧ own j = Y j j + (elF (a j).shown.1, elK (a j).shown.2) :=
    fun j hj => by
      have := of_tagsMessage (hz j hj) (hother j hj) (by rw [h.me hj]; exact hj) (sent j hj)
      rw [h.me hj] at this; exact this
  set A := (listed S).map t
  have drop : ((listed S).zip answers).map (fun a => a.2.drop (stageEnd g.profile S a.1 + 7)) = A := by
    rw [ha, zip_map_self, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [Function.comp, List.append_nil]
    rw [List.drop_left' (fit j (mem_listed.1 hj)).2]
  have len : A.length = (listed S).length := by simp [A]
  have part : ∀ j (hj : j < (listed S).length) v (hv : v < (listed S).length), v ≠ j →
      toward A 0 j v = code (Y (listed S)[j] (listed S)[v]) := fun j hj v hv ne => by
    have m := mem_listed.1 (List.getElem_mem hj)
    obtain ⟨lt, eo⟩ := List.getElem?_eq_some_iff.1 (other_at (hP.own _ m).2 hj hv ne (hP.own _ m).1)
    have := piece (fun w => code (Y (listed S)[j] w)) (fun _ => code_length _) _ _ lt
    rw [eo, ← (msg _ m).1] at this
    rw [toward, getElem!_pos A j (by rw [len]; exact hj), List.getElem_map, zero_add, this]
  refine ⟨fun v => ∑ j ∈ (members S).erase v, Y j v, ?_, fun v hv => ?_⟩
  · rw [tagReplies, drop, tagSums, len, if_pos fun j hj v hv ne => by rw [part j hj v hv ne, (read_code _).1]; rfl]
    refine congrArg some (List.ext_getElem (by simp) fun v h1 h2 => ?_)
    have hv : v < (listed S).length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Prod.fst_sum, Prod.snd_sum]
    rw [← sum_places S (fun j => (Y j (listed S)[v]).1) hv, ← sum_places S (fun j => (Y j (listed S)[v]).2) hv]
    refine congrArg₂ (fun x y => fBytes x ++ kBytes y) ?_ ?_ <;> refine Finset.sum_congr rfl fun j hj => ?_ <;> obtain ⟨ne, hj⟩ := Finset.mem_erase.1 hj <;>
      have hj := Finset.mem_range.1 hj <;> rw [part j hj v hv ne.symm, getElem!_pos _ j hj]
    · rw [(read_code _).1, Option.getD_some, (Batch.fCoeffs_spec _).2.2]
    · exact (read_code _).2
  · rw [(msg v hv).2, add_right_comm, Finset.add_sum_erase _ (fun j => Y j v) hv]
    have c1 := cancel hP (fun j l => padF ((P j).tape "serac/tag" v l)) fun j hj l hl => by rw [hP.tape j hj l hl]
    have c2 := cancel hP (fun j l => padK ((P j).tape "serac/tag" v l)) fun j hj l hl => by rw [hP.tape j hj l hl]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      refine congrArg (· + elF (a v).shown.1) ?_
      simp only [Y, maskedTag, Finset.sum_add_distrib, c1, add_zero, sumOver]
      exact Finset.sum_congr rfl fun j hj => by simp only [tagOf, h.me hj, h.group hj]
    · rw [Prod.snd_add, Prod.snd_sum]
      refine congrArg (· + elK (a v).shown.2) ?_
      simp only [Y, maskedTag, Finset.sum_add_distrib, c2, add_zero, sumOver]
      exact Finset.sum_congr rfl fun j hj => by simp only [tagOf, h.me hj, h.group hj]

end Refine.Serac.Proof.Honest
