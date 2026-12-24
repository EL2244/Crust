import Refine.MoulinMajorityFull.Proof.PointsList
import MoulinMajority.Model.Task
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset Polynomial MoulinMajority
open Moulin.Proof
open Common (q Fq)
open Moulin.Engine (nth)
variable {K : Type} [Field K] {G : Setup} {t : MoulinMajority.Task G}

theorem weighL_map_map {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (f g : α → K) :
    weighL (l.map f) (l.map g) = ∑ j ∈ l.toFinset, f j * g j := by
  induction l with
  | nil => simp [weighL]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have e : weighL ((a :: l).map f) ((a :: l).map g) = f a * g a + weighL (l.map f) (l.map g) := by
      simp [weighL]
    rw [e, ih hl.2, List.toFinset_cons, sum_insert (by simpa using hl.1)]

theorem lagrL_fst (l : List (Party G)) (hl : l.Nodup) (hx : Set.InjOn G.point {j | j ∈ l})
    (h128 : ∀ j ∈ l, G.point j ≤ 128) (e : ℕ) :
    lagrL (numL (l.map G.point) : List Fp) (e : Fp) = l.map fun a => (weight G.point l.toFinset a e).1 := by
  have hx' : Set.InjOn G.point (l.toFinset : Set (Party G)) := fun a ha b hb => hx (by simpa using ha) (by simpa using hb)
  have hv : Set.InjOn (fun j => ((G.point j : ℕ) : Fp)) {j | j ∈ l} := fun a ha b hb h =>
    injOn_P hx' (fun j hj => h128 j (by simpa using hj)) (by simpa using ha) (by simpa using hb) h
  simp only [numL, lagrL, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  refine (wtL_eq_basis l hl _ hv ha _).trans ?_
  rw [weight_fst]
  congr 2
  ext; simp

theorem lagrL_snd (l : List (Party G)) (hl : l.Nodup) (hx : Set.InjOn G.point {j | j ∈ l})
    (h128 : ∀ j ∈ l, G.point j ≤ 128) (e : ℕ) :
    lagrL (numL (l.map G.point) : List Fq) (e : Fq) = l.map fun a => (weight G.point l.toFinset a e).2 := by
  have hx' : Set.InjOn G.point (l.toFinset : Set (Party G)) := fun a ha b hb => hx (by simpa using ha) (by simpa using hb)
  have hv : Set.InjOn (fun j => ((G.point j : ℕ) : Fq)) {j | j ∈ l} := fun a ha b hb h =>
    injOn_q hx' (fun j hj => h128 j (by simpa using hj)) (by simpa using ha) (by simpa using hb) h
  simp only [numL, lagrL, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply]
  refine (wtL_eq_basis l hl _ hv ha _).trans ?_
  rw [weight_snd]
  congr 2
  ext; simp

theorem outputs_fst (P : Plan) (t : MoulinMajority.Task G) (b : Bool) (s : List (Party G)) (got : Party G → Vals) (n : ℕ) :
    (P.outputs t b s got n).1 = if n < (P.count t b).1 then
      ∑ j ∈ s.toFinset, ((G.point j : ℕ) : Fp) ^ (n % t.width) * (got j (n / t.width)).1 else 0 := by
  simp [Plan.outputs, cut, Prod.fst_sum]

theorem outputs_snd (P : Plan) (t : MoulinMajority.Task G) (b : Bool) (s : List (Party G)) (got : Party G → Vals) (n : ℕ) :
    (P.outputs t b s got n).2 = if n < (P.count t b).2 then
      ∑ j ∈ s.toFinset, ((G.point j : ℕ) : Fq) ^ (n % t.width) * (got j (n / t.width)).2 else 0 := by
  simp [Plan.outputs, cut, Prod.snd_sum]

def totalsL (x : K) (width total : ℕ) (own : List K) : List K :=
  (List.range (min total (own.length * width))).map fun n => x ^ (n % width) * own.getD (n / width) 0

theorem dealers_nodup (t : MoulinMajority.Task G) : t.dealers.Nodup := by
  unfold Task.dealers; split
  · exact Finset.sort_nodup _ _
  · exact (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

theorem parties_nodup (t : MoulinMajority.Task G) (b : Bool) : (t.holders b).Nodup := by
  unfold Task.holders; split
  · exact Finset.sort_nodup _ _
  · exact dealers_nodup t

theorem seeded_nodup (t : MoulinMajority.Task G) (b : Bool) (i : Party G) : (t.seeded b i).Nodup := by
  unfold Task.seeded
  refine List.Nodup.sublist (List.take_sublist _ _) ((List.nodup_rotate).2 ?_)
  split
  · exact dealers_nodup t
  · exact parties_nodup t b

theorem injOn_of_committee (hG : G.Ok) {l : List (Party G)} {ρ : ℕ} (h : ∀ j ∈ l, j ∈ G.members ρ) :
    Set.InjOn G.point {j | j ∈ l} := fun a ha c hc e =>
  ((hG.2 ρ).1.injOn) (h a ha) (h c hc) e

theorem dealers_on (ht : t.Ok) : ∀ j ∈ t.dealers, j ∈ G.members t.committee := by
  intro j hj
  have hs : j ∈ t.parties := by
    unfold Task.dealers at hj; split at hj
    · simpa [Task.parties] using hj
    · simpa using List.mem_of_mem_take hj
  exact ht.1 hs

theorem parties_on (ht : t.Ok) (b : Bool) : ∃ ρ, ∀ j ∈ t.holders b, j ∈ G.members ρ := by
  unfold Task.holders; split
  · split
    · exact ⟨t.committee, fun j hj => ht.1 (by simpa using hj)⟩
    · cases t with
      | reshare S k ρ => exact ⟨ρ, fun j hj => by simpa [Task.receivers] using hj⟩
      | keygen ρ => exact absurd rfl (by assumption)
      | batch S k K => exact absurd rfl (by assumption)
  · exact ⟨t.committee, dealers_on ht⟩

theorem seeded_on (ht : t.Ok) (b : Bool) (i : Party G) : ∃ ρ, ∀ j ∈ t.seeded b i, j ∈ G.members ρ := by
  have hsub : ∀ {l : List (Party G)} {n k : ℕ}, ∀ j ∈ (l.rotate k).take n, j ∈ l := fun j hj =>
    (List.mem_rotate).1 (List.mem_of_mem_take hj)
  unfold Task.seeded; split
  · exact ⟨t.committee, fun j hj => dealers_on ht j (hsub j hj)⟩
  · obtain ⟨ρ, h⟩ := parties_on ht b
    exact ⟨ρ, fun j hj => h j (hsub j hj)⟩

theorem through_fst (hG : G.Ok) {l : List (Party G)} (hl : l.Nodup) {ρ : ℕ} (hρ : ∀ j ∈ l, j ∈ G.members ρ)
    (v : Party G → Vals) (e g : ℕ) :
    weighL (lagrL (numL (l.map G.point) : List Fp) (e : Fp)) (l.map fun a => (v a g).1) =
      (through G.point l.toFinset v e g).1 := by
  rw [lagrL_fst l hl (injOn_of_committee hG hρ) (fun j hj => (hG.1 j).2), weighL_map_map l hl]
  simp [through, Prod.fst_sum]

theorem through_snd (hG : G.Ok) {l : List (Party G)} (hl : l.Nodup) {ρ : ℕ} (hρ : ∀ j ∈ l, j ∈ G.members ρ)
    (v : Party G → Vals) (e g : ℕ) :
    weighL (lagrL (numL (l.map G.point) : List Fq) (e : Fq)) (l.map fun a => (v a g).2) =
      (through G.point l.toFinset v e g).2 := by
  rw [lagrL_snd l hl (injOn_of_committee hG hρ) (fun j hj => (hG.1 j).2), weighL_map_map l hl]
  simp [through, Prod.snd_sum]

theorem curve_fst (hG : G.Ok) (ht : t.Ok) (b : Bool) (i : Party G) (o : PartyState G) (e g : ℕ) :
    weighL (lagrL (numL ((t.seeded b i).map G.point) : List Fp) (e : Fp))
      ((t.seeded b i).map fun a => (nth ((o.streams a).1 (.point b)) g).1) = (o.curve t i b e g).1 := by
  obtain ⟨ρ, hρ⟩ := seeded_on ht b i
  exact through_fst hG (seeded_nodup t b i) hρ (fun a => nth ((o.streams a).1 (.point b))) e g

theorem curve_snd (hG : G.Ok) (ht : t.Ok) (b : Bool) (i : Party G) (o : PartyState G) (e g : ℕ) :
    weighL (lagrL (numL ((t.seeded b i).map G.point) : List Fq) (e : Fq))
      ((t.seeded b i).map fun a => (nth ((o.streams a).1 (.point b)) g).2) = (o.curve t i b e g).2 := by
  obtain ⟨ρ, hρ⟩ := seeded_on ht b i
  exact through_snd hG (seeded_nodup t b i) hρ (fun a => nth ((o.streams a).1 (.point b))) e g

end Refine.MoulinMajorityFull
