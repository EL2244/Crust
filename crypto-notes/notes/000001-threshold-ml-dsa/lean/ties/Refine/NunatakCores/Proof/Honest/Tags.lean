import Refine.NunatakCores.Proof.Honest.Base
import Refine.SeedEngine.Proof.Terms.Pieces
/-! # The terms of tags add up -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)

/-- The pads of tags from a stream. -/
def padF (t : Tape) : F := fOf ((manyBelowQ t 11 0).getD default).1
def padK (t : Tape) : K := kOf (read t ((manyBelowQ t 11 0).getD default).2 32)
/-- The terms x for signer v with their pads. -/
def masked (P : Pads) (v : ℕ) (x : F × K) : F × K :=
  (x.1 + (P.others.map fun l => (P.sign l : F) * padF (P.tape "nunatak-cores/tag" v l)).sum,
    x.2 + (P.others.map fun l => (P.sign l : K) * padK (P.tape "nunatak-cores/tag" v l)).sum)
def code (x : F × K) : Bytes := fBytes x.1 ++ kBytes x.2

theorem sign_K (P : Pads) (l : ℕ) : (P.sign l : K) = 1 := by
  unfold Pads.sign
  split
  · exact Int.cast_one
  · rw [Int.cast_neg, Int.cast_one, CharTwo.neg_eq]

theorem fold_tags {P : Pads} {v : ℕ} : ∀ {L : List ℕ} {x y : F × K},
    L.foldlM (fun x l => let t := P.tape "nunatak-cores/tag" v l
      (manyBelowQ t 11 0).map fun π => (x.1 + P.sign l * fOf π.1, x.2 + kOf (read t π.2 32))) x = some y →
    y = (x.1 + (L.map fun l => (P.sign l : F) * padF (P.tape "nunatak-cores/tag" v l)).sum,
      x.2 + (L.map fun l => (P.sign l : K) * padK (P.tape "nunatak-cores/tag" v l)).sum)
  | [], _, _, e => by cases e; simp
  | l :: L, x, y, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨π, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez
    rw [fold_tags e]
    simp only [List.map_cons, List.sum_cons, padF, padK, eπ, Option.getD_some, sign_K P l, one_mul, add_assoc]

theorem of_tagged {P : Pads} {terms : ℕ → F × K} {shown own : F × K} {t : Bytes} (e : tagged P terms shown = some (t, own)) :
    t = P.others.flatMap (fun v => code (masked P v (terms v))) ∧ own = masked P P.j (terms P.j) + shown := by
  obtain ⟨sent, es, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨mine, em, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨h1, rfl⟩ := of_mapM es
  refine ⟨?_, by rw [fold_tags em]; rfl⟩
  rw [List.flatMap_map]
  exact List.flatMap_congr fun v hv => by rw [fold_tags (h1 v hv)]; rfl

theorem code_length (x : F × K) : (code x).length = 64 := by rw [code, List.length_append, Batch.fBytes_length, Batch.Proof.Terms.kBytes_length]
theorem piece {α : Type} (f : α → Bytes) (hf : ∀ x, (f x).length = 64) : ∀ (l : List α) (o : ℕ) (h : o < l.length),
    ((l.flatMap f).drop (64 * o)).take 64 = f l[o]
  | x :: l, 0, _ => by simp [List.take_left' (hf x)]
  | x :: l, o + 1, h => by
    rw [List.flatMap_cons, show 64 * (o + 1) = (f x).length + 64 * o by rw [hf]; ring, ← List.drop_drop, List.drop_left]
    exact piece f hf l o (by simpa using h)

theorem read_code (x : F × K) : unpackQ 11 ((code x).take 32) = some (fCoeffs x.1) ∧ kOf ((code x).drop 32) = x.2 := by
  obtain ⟨l, r, -⟩ := Batch.fCoeffs_spec x.1
  rw [code, List.take_left' (Batch.fBytes_length _), List.drop_left' (Batch.fBytes_length _), Batch.Proof.Terms.kOf_kBytes]
  exact ⟨l ▸ Batch.Proof.Codes.unpackQ_pack r, rfl⟩

theorem sum_upTo {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem sum_places {M : Type} [AddCommGroup M] (S : ℕ) (f : ℕ → M) {v : ℕ} (hv : v < (listed S).length) :
    ∑ j ∈ (Finset.range (listed S).length).erase v, f (listed S)[j]! = ∑ j ∈ (members S).erase (listed S)[v], f j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.2 hv), Finset.sum_erase_eq_sub (mem_listed.1 (List.getElem_mem hv)), getElem!_pos _ v hv,
    ← sum_listed, ← sum_upTo]
  congr 2
  exact List.ext_getElem (by simp) fun j h _ => by simp at h; simp [h]

theorem other_at {S j v : ℕ} {P : Pads} (hS : P.S = S) (hj : j < (listed S).length) (hv : v < (listed S).length) (ne : v ≠ j)
    (e : P.j = (listed S)[j]) : P.others[if v < j then v else v - 1]? = some (listed S)[v] := by
  have : P.others = (listed S).eraseIdx j := by
    rw [Pads.others, hS, e, ← (Batch.Proof.listed_nodup S).erase_getElem j hj, (Batch.Proof.listed_nodup _).erase_eq_filter]
    exact List.filter_congr fun x _ => by by_cases c : x = (listed S)[j] <;> simp [c]
  rw [this, List.getElem?_eraseIdx]
  split
  · rename_i c; rw [List.getElem?_eq_getElem hv]
  · rw [if_neg (by omega), show v - 1 + 1 = v by omega, List.getElem?_eq_getElem hv]

theorem dot_part {α β R : Type} [CommRing R] [Inhabited α] (f : α → R) (g : β → R) {n : ℕ} (σ : List α) (y : Vector β n) (o : ℕ)
    (h : o + n ≤ σ.length) : dot (((σ.drop o).take n).map f) (y.toList.map g) = ∑ s : Fin n, f σ[o + s]! * g y[s] := by
  rw [dot, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  have hk : k < n := by simpa using h2
  simp [List.getElem?_eq_getElem (show o + k < σ.length by omega)]
theorem dot_sigmas (σ : List seed_engine.fq.F) (y : Rq) (v : ℕ) (h : 256 * v + 256 ≤ σ.length) :
    dot (elsF ((σ.drop (256 * v)).take 256)) (y.toList.map inF) = ∑ s : Fin 256, elF σ[256 * v + s]! * inF y[s] := dot_part elF inF σ y _ h

theorem tags_add {g S sh layer} (h : Team g S sh layer) (fit : ∀ j ∈ members S, FitShare (sh j)) (d : Bytes) (a : ℕ → items.Attempt) (c : Rq)
    (own : ℕ → F × K) (t : ℕ → Bytes) (answers : List Bytes) (i : ℕ) (len : answers.length = T g.profile)
    (sent : ∀ j ∈ members S, tagged (padsOf (sh j) (layer j) S d)
      (tagTerms (sh j) (a j) c S (weight pointQ 0 S j) (weight (pointE (deg g.profile)) 0 S j)) (elF (a j).shown.1, elK (a j).shown.2) =
        some (t j, own j))
    (held : ∀ j ∈ members S, ((answers[(listed S).idxOf j]!).drop i).take (64 * g.profile.f.val) = t j) :
    ∃ sums : ℕ → F × K, tagSums answers i = some ((listed S).map fun v => fBytes (sums v).1 ++ kBytes (sums v).2) ∧
      ∀ v ∈ members S, own v + sums v = sharedTags g.profile S sh a c v + (elF (a v).shown.1, elK (a v).shown.2) := by
  have hP := h.paired d
  set P : ℕ → Pads := fun j => padsOf (sh j) (layer j) S d
  set terms : ℕ → ℕ → F × K := fun j => tagTerms (sh j) (a j) c S (weight pointQ 0 S j) (weight (pointE (deg g.profile)) 0 S j)
  let Y (j v : ℕ) : F × K := masked (P j) v (terms j v)
  have n : (listed S).length = T g.profile := by rw [Batch.Proof.listed_length, h.signers.1]
  have part : ∀ j (hj : j < (listed S).length) v (hv : v < (listed S).length), v ≠ j →
      toward answers i j v = code (Y (listed S)[j] (listed S)[v]) := fun j hj v hv ne => by
    have m := mem_listed.1 (List.getElem_mem hj)
    have e := held _ m
    rw [(Batch.Proof.listed_nodup S).idxOf_getElem, (of_tagged (sent _ m)).1] at e
    obtain ⟨lt, eo⟩ := List.getElem?_eq_some_iff.1 (other_at (hP.own _ m).2 hj hv ne (hP.own _ m).1)
    have := piece (fun v => code (Y (listed S)[j] v)) (fun _ => code_length _) _ _ lt
    rw [eo, ← e, List.drop_take, List.take_take, List.drop_drop] at this
    rw [toward, ← this]
    congr 1
    unfold T at n
    split <;> omega
  refine ⟨fun v => ∑ j ∈ (members S).erase v, Y j v, ?_, fun v hv => ?_⟩
  · rw [tagSums, len, ← n, if_pos fun j hj v hv ne => by rw [part j hj v hv ne, (read_code _).1]; rfl]
    refine congrArg some (List.ext_getElem (by simp) fun v h1 h2 => ?_)
    have hv : v < (listed S).length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Prod.fst_sum, Prod.snd_sum]
    rw [← sum_places S (fun j => (Y j (listed S)[v]).1) hv, ← sum_places S (fun j => (Y j (listed S)[v]).2) hv]
    refine congrArg₂ (fun x y => fBytes x ++ kBytes y) ?_ ?_ <;> refine Finset.sum_congr rfl fun j hj => ?_ <;> obtain ⟨ne, hj⟩ := Finset.mem_erase.1 hj <;>
      have hj := Finset.mem_range.1 hj <;> rw [part j hj v hv ne.symm, getElem!_pos _ j hj]
    · rw [(read_code _).1, Option.getD_some, (Batch.fCoeffs_spec _).2.2]
    · exact (read_code _).2
  · have e : own v = Y v v + (elF (a v).shown.1, elK (a v).shown.2) := by
      have := (of_tagged (sent v hv)).2
      rwa [(hP.own v hv).1] at this
    rw [e, add_right_comm, Finset.add_sum_erase _ (fun j => Y j v) hv]
    congr 1
    have c1 := cancel hP (fun j l => padF ((P j).tape "nunatak-cores/tag" v l)) fun j hj l hl => by rw [hP.tape j hj l hl]
    have c2 := cancel hP (fun j l => padK ((P j).tape "nunatak-cores/tag" v l)) fun j hj l hl => by rw [hP.tape j hj l hl]
    have lt : v < g.profile.n.val := by
      by_contra c
      have := Nat.testBit_lt_two_pow (h.signers.2.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
      simp [(mem_members.1 hv).2] at this
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Y, masked, Finset.sum_add_distrib, c1, add_zero, sharedTags, atF, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have ls := (fit j hj).sigmas.1
      rw [(h.own j hj).1] at ls
      simp only [terms, tagTerms]
      rw [dot_sigmas _ _ _ (by rw [ls]; omega), add_mul, Finset.sum_mul, mul_comm]
      exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)
    · simp only [Prod.snd_sum, Y, masked, Finset.sum_add_distrib, c2, add_zero, sharedTags, atE]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Refine.NunatakCores.Proof.Honest
