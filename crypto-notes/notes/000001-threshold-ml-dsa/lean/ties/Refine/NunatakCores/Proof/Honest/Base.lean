import Refine.NunatakCores.Statement.Honest
import Refine.NunatakCores.Proof.Sign
import Refine.SeedEngine.Proof.Relay.Codes
import Refine.SeedEngine.Proof.Plan.Codes
/-! # Pads cancel -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)

/-- The pads of all signers at one step. -/
structure Paired (S : ℕ) (P : ℕ → Pads) : Prop where
  own : ∀ j ∈ members S, (P j).j = j ∧ (P j).S = S
  tape : ∀ j ∈ members S, ∀ l ∈ members S, ∀ label i, (P j).tape label i l = (P l).tape label i j

theorem _root_.Refine.NunatakCores.Team.paired {g S sh layer} (h : Team g S sh layer) (d : Bytes) :
    Paired S fun j => padsOf (sh j) (layer j) S d := by
  refine ⟨fun j hj => ⟨(h.own j hj).2, rfl⟩, fun j hj l hl label i => ?_⟩
  simp only [Pads.tape, padsOf, (h.own j hj).1, (h.own j hj).2, (h.own l hl).1, (h.own l hl).2, h.keys j hj l hl, min_comm j l, max_comm j l]

theorem mem_listed {S j : ℕ} : j ∈ listed S ↔ j ∈ members S := by rw [Batch.Proof.mem_listed, mem_members]
theorem sum_listed {M : Type} [AddCommMonoid M] (S : ℕ) (f : ℕ → M) : ((listed S).map f).sum = ∑ j ∈ members S, f j := by
  rw [← List.sum_toFinset f (Batch.Proof.listed_nodup S)]
  exact Finset.sum_congr (Finset.ext fun j => by rw [List.mem_toFinset, mem_listed]) fun _ _ => rfl
theorem sum_others {M : Type} [AddCommMonoid M] (P : Pads) (f : ℕ → M) : (P.others.map f).sum = ∑ l ∈ (members P.S).erase P.j, f l := by
  rw [Pads.others, ← List.sum_toFinset f ((Batch.Proof.listed_nodup _).filter _)]
  refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
  simp [mem_listed, and_comm]

/-- Each pad is added by one signer of its pair and subtracted by the other. -/
theorem cancel {R : Type} [CommRing R] {S P} (h : Paired S P) (π : ℕ → ℕ → R) (sym : ∀ j ∈ members S, ∀ l ∈ members S, π j l = π l j) :
    ∑ j ∈ members S, ((P j).others.map fun l => ((P j).sign l : R) * π j l).sum = 0 := by
  have e : ∀ j ∈ members S, ((P j).others.map fun l => ((P j).sign l : R) * π j l).sum =
      ∑ l ∈ members S, ((if j < l then π j l else 0) - if l < j then π l j else 0) := fun j hj => by
    rw [sum_others, (h.own j hj).1, (h.own j hj).2, ← Finset.sum_erase (members S) (a := j) (by simp)]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
    rw [Pads.sign, (h.own j hj).1, ← sym j hj l hl]
    by_cases c : j < l
    · simp [c, c.not_gt]
    · simp [c, show l < j by omega]
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

theorem many_len {t} : ∀ {n i l j}, manyBelowQ t n i = some (l, j) → l.length = n
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, i, l, j, h => by
    obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rw [List.length_cons, many_len e]

theorem mapM_map {α β : Type} (f : α → Option β) (g : α → β) : ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_map f g fun x hx => h x (by simp [hx])]; rfl
theorem of_mapM {α β : Type} [Inhabited β] {f : α → Option β} {l : List α} {r : List β} (e : l.mapM f = some r) :
    (∀ x ∈ l, f x = some ((f x).getD default)) ∧ r = l.map fun x => (f x).getD default := by
  induction l generalizing r with
  | nil => cases e; simp
  | cons a l ih =>
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨i1, i2⟩ := ih ec
    exact ⟨by simpa [eb] using i1, by simp [eb, i2]⟩

/-- The pads modulo q from a stream. -/
def drawn (t : Tape) (n k : ℕ) : ℕ := ((manyBelowQ t n 0).getD default).1[k]!

theorem fold_residues {P : Pads} {label i n} : ∀ {L : List ℕ} {x y : List Fq}, x.length = n →
    L.foldlM (fun x l => (manyBelowQ (P.tape label i l) x.length 0).map fun π =>
      List.zipWith (fun (v : Fq) (p : ℕ) => v + P.sign l * p) x π.1) x = some y →
    y.length = n ∧ ∀ k < n, y[k]! = x[k]! + (L.map fun l => (P.sign l : Fq) * drawn (P.tape label i l) n k).sum
  | [], _, _, hx, e => by cases e; simp [hx]
  | l :: L, x, y, hx, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨π, a⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 ez
    rw [hx] at eπ
    have lπ := many_len eπ
    obtain ⟨h1, h2⟩ := fold_residues (n := n) (by simp [hx, lπ]) e
    refine ⟨h1, fun k hk => ?_⟩
    rw [h2 k hk, List.map_cons, List.sum_cons, ← add_assoc]
    simp [drawn, eπ, hx, lπ, hk]

/-- The sum of messages of residues. -/
theorem sum_residues {S P} (h : Paired S P) {label i n} {x : ℕ → List Fq} {b : ℕ → Bytes} (hx : ∀ j ∈ members S, (x j).length = n)
    (e : ∀ j ∈ members S, (P j).residues label i (x j) = some (b j)) :
    sumQ n ((listed S).map b) = some ((List.range n).map fun k => (∑ j ∈ members S, (x j)[k]!).val) := by
  have : ∀ j ∈ members S, ∃ y : List Fq, b j = pack 23 (y.map ZMod.val) ∧ y.length = n ∧
      ∀ k < n, y[k]! = (x j)[k]! + ((P j).others.map fun l => ((P j).sign l : Fq) * drawn ((P j).tape label i l) n k).sum := fun j hj => by
    obtain ⟨y, ey, eb⟩ := Option.map_eq_some_iff.1 (e j hj)
    exact ⟨y, eb.symm, fold_residues (hx j hj) ey⟩
  choose! y e1 e2 e3 using this
  have un : ∀ j ∈ listed S, unpackQ n (b j) = some ((y j).map ZMod.val) := fun j hj => by
    have hj := mem_listed.1 hj
    have := Batch.Proof.Codes.unpackQ_pack (l := (y j).map ZMod.val) fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
      exact ZMod.val_lt u
    rwa [List.length_map, e2 j hj, ← e1 j hj] at this
  rw [sumQ, List.mapM_map, mapM_map (unpackQ n ∘ b) (fun j => (y j).map ZMod.val) un, Option.map_some, added]
  refine congrArg some (List.map_congr_left fun k hk => ?_)
  have hk := List.mem_range.1 hk
  rw [← ZMod.val_natCast, List.map_map, sum_listed, Nat.cast_sum]
  congr 1
  have c := cancel h (fun j l => (drawn ((P j).tape label i l) n k : Fq)) fun j hj l hl => by rw [h.tape j hj l hl]
  rw [← add_zero (∑ j ∈ members S, (x j)[k]!), ← c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← e3 j hj k hk]
  simp [e2 j hj, hk]

end Refine.NunatakCores.Proof.Honest
