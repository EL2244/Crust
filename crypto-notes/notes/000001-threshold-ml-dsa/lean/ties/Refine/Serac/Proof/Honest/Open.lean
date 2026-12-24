import Refine.Serac.Proof.Honest.Parts
import Refine.NunatakCores.Proof.Honest.Tags
import Refine.SeedEngine.Proof.Prime.Field
/-! # The pads of Open cancel in the coordinator's sum -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (Pads Ident)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)

/-- The first element of each stream. -/
def padSix (t : Tape) : Six := sixFrom ((manyBelowWide t 6 0).getD default).1
def padK (t : Tape) : K := kOf (read t 0 32)

theorem shift_one (v : Six) (w : K) (s t : Tape) (σ : ℤ) :
    Both.shift ⟨[v], [w]⟩ s t σ = (manyBelowWide s 6 0).map fun a => ⟨[v + σ • sixFrom a.1], [w + padK t]⟩ := by
  have hs : ∀ i, nextSix s i = (manyBelowWide s 6 i).map fun a => (sixFrom a.1, a.2) := fun _ => rfl
  have hk : ∀ i, nextK t i = some (kOf (read t i 32), i + 32) := fun _ => rfl
  cases e : manyBelowWide s 6 0 with
  | none =>
    simp [Both.shift, List.mapM_cons, List.mapM_nil, StateT.run', Functor.map, StateT.map, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
      hs, e]
  | some a =>
    simp [Both.shift, List.mapM_cons, List.mapM_nil, StateT.run', Functor.map, StateT.map, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
      hs, hk, e, padK]

/-- Shifts along a list of other signers. -/
theorem fold_shift (s t : ℕ → Tape) (σ : ℕ → ℤ) : ∀ (L : List ℕ) (v : Six) (w : K) (y : Both),
    L.foldlM (fun x l => x.shift (s l) (t l) (σ l)) ⟨[v], [w]⟩ = some y →
    y = ⟨[v + (L.map fun l => (σ l : Six) * padSix (s l)).sum], [w + (L.map fun l => padK (t l)).sum]⟩
  | [], v, w, y, e => by simp at e; simp [← e]
  | l :: L, v, w, y, e => by
    rw [List.foldlM_cons, shift_one] at e
    cases em : manyBelowWide (s l) 6 0 with
    | none => simp [em] at e
    | some a =>
      simp only [em, Option.map_some] at e
      rw [fold_shift s t σ L _ _ y e]
      have pa : padSix (s l) = sixFrom a.1 := by rw [padSix, em]; rfl
      simp only [List.map_cons, List.sum_cons, pa, zsmul_eq_mul, add_assoc]

theorem openMessage_eq (sh : key.Share) (layer : List Bytes) (κ : items.Kit) (kit : Ident) (vw : Bytes) (nonce : Ident) c D β u :
    openMessage sh layer κ kit vw nonce c D β u = (openTerms sh layer κ kit nonce c D β u).bind fun y =>
      Both.write <$> among sh layer vw κ.signers.val "serac/open-p" "serac/open-k" ⟨[y.1], [y.2]⟩ := by
  unfold openMessage openTerms
  cases h1 : hands sh layer κ.signers.val kit.1 .pool <;> cases h2 : hands sh layer κ.signers.val kit.1 (.kit kit.2) <;>
    cases h3 : hands sh layer κ.signers.val kit.1 (.nonce nonce.1 nonce.2) <;> simp [h1, h2, h3]

theorem parse_write (a : Six) (b : K) : Both.parse (1, 1) (Both.write ⟨[a], [b]⟩) = some ⟨[a], [b]⟩ := by
  obtain ⟨l6, lr, lf⟩ := sixCoeffs_spec a
  have hs : sixesBytes [a] = pack 49 (sixCoeffs a) := by simp [sixesBytes]
  have ls : (sixesBytes [a]).length = 37 := by rw [hs, pack, Rust.le, List.length_map, List.length_range, l6]
  have lk : (kBytes b).length = 32 := Batch.Proof.Terms.kBytes_length _
  have up : unpackP 6 (sixesBytes [a]) = some (sixCoeffs a) := by
    have := Batch.Proof.Codes.unpack_pack (w := 49) (l := sixCoeffs a) fun x hx => (lr x hx).trans (by rw [wideP_eq]; norm_num)
    rw [l6] at this
    rw [unpackP, hs, this, Option.filter_some, if_pos (decide_eq_true lr)]
  simp only [Both.parse, Both.write, List.flatMap_cons, List.flatMap_nil, List.append_nil, bothBytes, List.length_append, ls, lk]
  norm_num
  rw [List.take_left' ls, up]
  simp only [List.drop_left' ls, List.take_of_length_le lk.le, Batch.Proof.Terms.kOf_kBytes]
  simp [lf]

theorem foldl_add (w : Both) (L : List (Six × K)) (hw : w.p.length = 1 ∧ w.k.length = 1) :
    (L.map fun x => (⟨[x.1], [x.2]⟩ : Both)).foldl Both.add w = ⟨[w.p[0]! + (L.map (·.1)).sum], [w.k[0]! + (L.map (·.2)).sum]⟩ := by
  obtain ⟨p, k⟩ := w
  obtain ⟨hp, hk⟩ := hw
  match p, k, hp, hk with
  | [a], [b], _, _ =>
    induction L generalizing a b with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.foldl_cons, Both.add, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons]
      rw [ih (a + x.1) (b + x.2) rfl rfl]
      simp [add_assoc]

theorem mapM_parse (a : ℕ → Six) (b : ℕ → K) : ∀ L : List ℕ,
    (L.map fun j => Both.write ⟨[a j], [b j]⟩).mapM (Both.parse (1, 1)) = some (L.map fun j => ⟨[a j], [b j]⟩)
  | [] => rfl
  | j :: L => by rw [List.map_cons, List.mapM_cons, parse_write, mapM_parse a b L]; rfl

theorem pairTape_symm {g S sh layer} (h : Team g S sh layer) (d : Bytes) (label : String) {j l : ℕ} (hj : j ∈ members S)
    (hl : l ∈ members S) : pairTape (sh j) (layer j) d label l = pairTape (sh l) (layer l) d label j := by
  obtain ⟨gj, mj, -⟩ := h.own j hj
  obtain ⟨gl, ml, -⟩ := h.own l hl
  simp only [pairTape, gj, gl, mj, ml, h.keys j hj l hl]
  rw [min_comm j l, max_comm j l]

theorem paired {g S sh layer} (h : Team g S sh layer) (d : Bytes) :
    Refine.NunatakCores.Proof.Honest.Paired S fun j => padsOf (sh j) (layer j) S d := by
  refine ⟨fun j hj => ⟨(h.own j hj).2.1, rfl⟩, fun j hj l hl label i => ?_⟩
  obtain ⟨gj, mj, -⟩ := h.own j hj
  obtain ⟨gl, ml, -⟩ := h.own l hl
  simp only [Pads.tape, padsOf, gj, gl, mj, ml, h.keys j hj l hl]
  rw [min_comm j l, max_comm j l]

theorem open_cancels {g S sh layer} (h : Team g S sh layer) (d : Bytes) (κ : ℕ → items.Kit) (kit nonce : Ident) c D (β : ℕ → Twin)
    (u : ℕ → List Fp) (x : ℕ → Twin) (o : ℕ → Bytes) k (pool sums nonceSums : Both) (hS : ∀ j ∈ members S, (κ j).signers.val = S)
    (he : ∀ j ∈ members S, openTerms (sh j) (layer j) (κ j) kit nonce c D (β j) (u j) = some (x j) ∧
      openMessage (sh j) (layer j) (κ j) kit d nonce c D (β j) (u j) = some (o j)) :
    openReply k c D pool sums nonceSums ((listed S).map o) = some (Both.write
      (Both.add ⟨[(weigh k c D pool sums nonceSums).1], [(weigh k c D pool sums nonceSums).2]⟩
        ⟨[sumOver S (x · |>.1)], [sumOver S (x · |>.2)]⟩)) := by
  let P : ℕ → Pads := fun j => padsOf (sh j) (layer j) S d
  let πP (j l : ℕ) : Six := padSix (pairTape (sh j) (layer j) d "serac/open-p" l)
  let πK (j l : ℕ) : K := padK (pairTape (sh j) (layer j) d "serac/open-k" l)
  let a (j : ℕ) : Six := (x j).1 + ((P j).others.map fun l => ((P j).sign l : Six) * πP j l).sum
  let b (j : ℕ) : K := (x j).2 + ((P j).others.map fun l => πK j l).sum
  have msg : ∀ j ∈ members S, o j = Both.write ⟨[a j], [b j]⟩ := by
    intro j hj
    obtain ⟨e1, e2⟩ := he j hj
    rw [openMessage_eq, e1, Option.bind_some] at e2
    obtain ⟨y, ey, ew⟩ : ∃ y, among (sh j) (layer j) d (κ j).signers.val "serac/open-p" "serac/open-k" ⟨[(x j).1], [(x j).2]⟩ = some y ∧
        Both.write y = o j := by
      cases e : among (sh j) (layer j) d (κ j).signers.val "serac/open-p" "serac/open-k" ⟨[(x j).1], [(x j).2]⟩ with
      | none => rw [e] at e2; cases e2
      | some y => rw [e] at e2; exact ⟨y, rfl, Option.some.inj e2⟩
    unfold among at ey
    rw [hS j hj] at ey
    rw [← ew, fold_shift _ _ _ _ _ _ y ey]
  have lo : (listed S).map o = (listed S).map fun j => Both.write ⟨[a j], [b j]⟩ :=
    List.map_congr_left fun j hj => msg j (Refine.NunatakCores.Proof.Honest.mem_listed.1 hj)
  have hP := paired h d
  have cP : ∑ j ∈ members S, ((P j).others.map fun l => ((P j).sign l : Six) * πP j l).sum = 0 :=
    Refine.NunatakCores.Proof.Honest.cancel hP πP fun j hj l hl => by
      simp only [πP, pairTape_symm h d "serac/open-p" hj hl]
  have cK : ∑ j ∈ members S, ((P j).others.map fun l => πK j l).sum = 0 := by
    have := Refine.NunatakCores.Proof.Honest.cancel hP πK fun j hj l hl => by
      simp only [πK, pairTape_symm h d "serac/open-k" hj hl]
    simpa only [Refine.NunatakCores.Proof.Honest.sign_K, one_mul] using this
  rw [openReply, lo, Both.sum, mapM_parse, Option.map_some]
  have fa := foldl_add ⟨[(weigh k c D pool sums nonceSums).1], [(weigh k c D pool sums nonceSums).2]⟩
    ((listed S).map fun j => (a j, b j)) ⟨rfl, rfl⟩
  rw [List.map_map] at fa
  rw [Option.map_some]
  congr 1
  change Both.write (List.foldl Both.add _ ((listed S).map ((fun y : Six × K => (⟨[y.1], [y.2]⟩ : Both)) ∘ fun j => (a j, b j)))) = _
  rw [fa]
  simp only [List.map_map, Function.comp_def, Refine.NunatakCores.Proof.Honest.sum_listed, Finset.sum_add_distrib, a, b, cP, cK,
    add_zero, Both.add, sumOver, List.zipWith_cons_cons, List.zipWith_nil_left]
  rfl

end Refine.Serac.Proof.Honest
