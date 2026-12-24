-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeSem`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Less
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeShape
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeVal0
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {v : Dealt}

def gateLt (v : Dealt) (b p : ℕ → Affine) : Fp :=
  ((roundV^[5] ((Num.mk 22 b p).segments Moulin.P |>.map (progEvalPair v))).headD 0).1
attribute [local irreducible] Num.less in
theorem sem_gate (b : ℕ → Affine) : (gateProg b).Sem v fun ys P z => ys.map List.length = [22, 21, 10, 5, 2, 1, 1] ∧
    ys.getD 6 [] = [z.2] ∧ (z.2 = 0 ∨ z.2 = 1) ∧ (∀ i < 22, read v (z.1 i) = read v (b (2 * i + 1)) * read v (b (2 * i))) ∧
    (∀ i ≥ 22, z.1 i = 0) ∧ (P ↔ z.2 = gateLt v b z.1) := by
  unfold gateProg
  refine Program.Sem.bind (sem_times fun p ys X hX hl hp h0 => ?_)
  refine Program.Sem.bind (sem_less ⟨22, b, p⟩ Moulin.P fun lt ys' X' hX' hl' hv' => ?_)
  refine Program.Sem.bind (sem_good fun y X'' hX'' h01 h0' => ?_)
  show _ ∧ _
  refine ⟨?_, ?_, h01 0 (by norm_num), hp, h0, ?_⟩
  · simp only [List.append_nil, List.map_append, List.map_cons, List.map_nil, hl, hl']
    simp [roundLens]
  · have : ys'.length = 5 := by
      have := congrArg List.length hl'; simpa [roundLens] using this
    simp only [List.append_nil, List.singleton_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simp [this]
  · have e : gateLt v b p = read v lt := hv'.symm
    rw [e]
    constructor
    · rintro ⟨⟨⟨-, h⟩, -⟩, -⟩; exact (hX''.1 h) 0 (by norm_num)
    · intro h
      refine ⟨⟨⟨trivial, hX''.2 fun i hi => ?_⟩, hX'⟩, hX⟩
      obtain rfl : i = 0 := by omega
      exact h
theorem read_ntt (a : Fin 256 → Affine) (k : Fin 256) : read v (ntt a k) = ntt (fun i => read v (a i)) k := by
  simp only [ntt, read_sum]; rfl
theorem read_intt (a : Fin 256 → Affine) (k : Fin 256) : read v (intt a k) = intt (fun i => read v (a i)) k := by
  simp only [intt]; show read v (_ • _) = _ • _; rw [show read v ((256 : Fp)⁻¹ • _) = (256 : Fp)⁻¹ • read v _ from rfl, read_sum]; rfl
theorem read_slot (x : ℕ → Affine) (b k : ℕ) : read v (slot x b k) = slot (fun i => read v (x i)) b k := read_ntt _ _
def halfV (r : Row) (x : ℕ → Fp) (k : ℕ) : Fp := ((List.range 11).map fun b => scaleOf r b ^ 2 * slot x b k * slot x b (255 - k)).sum
def gramV (r : Row) (x : ℕ → Fp) : ℕ → Fp :=
  below 128 fun i => intt (fun k => halfV r x (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)
theorem half_term (r : Row) (s : ℕ → Affine) (k b : ℕ) :
    read v (scaleOf r b ^ 2 • slot s b k) * read v (slot s b (255 - k)) =
      scaleOf r b ^ 2 * slot (fun j => read v (s j)) b k * slot (fun j => read v (s j)) b (255 - k) := by
  rw [read_smul, read_slot, read_slot]
theorem truth_pairs_gen (f g : ℕ → ℕ → Affine) (k : ℕ) {m : Option Bool} : ∀ L : List ℕ,
    (claimAt m (L.map fun b => (f b, g b)) 0 k).truth v = (L.map fun b => read v (f b k) * read v (g b k)).sum
  | [] => by unfold Relation.truth onPoints claimAt; simp only [List.map_nil, List.sum_nil, zero_add]; rfl
  | b :: L => by
    have ih := truth_pairs_gen f g k (m := m) L
    unfold Relation.truth onPoints claimAt at ih ⊢
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [add_assoc, ih]
theorem truth_half (r : Row) (s : ℕ → Affine) (k : ℕ) :
    (claimAt (some true) ((List.range 11).map fun b => (fun k => scaleOf r b ^ 2 • slot s b k, fun k => slot s b (255 - k)))
      0 k).truth v = halfV r (fun j => read v (s j)) k :=
  (truth_pairs_gen (fun b k => scaleOf r b ^ 2 • slot s b k) (fun b k => slot s b (255 - k)) k (List.range 11)).trans
    (congrArg List.sum (List.map_congr_left fun b _ => half_term r s k b))
theorem sem_gram (r : Row) (s : ℕ → Affine) : (gram r s).Sem v fun ys P z => ys.map List.length = [128, 1] ∧ P ∧
    (∀ i, read v (z.1 i) = gramV r (fun j => read v (s j)) i) ∧
    read v z.2 = ((List.range 127).map fun i => (((r.sc1 : Fp) ^ 2)⁻¹ * gramV r (fun j => read v (s j)) (i + 1)) *
      (((r.sc1 : Fp) ^ 2)⁻¹ * gramV r (fun j => read v (s j)) (i + 1))).sum := by
  unfold gram
  refine Program.Sem.bind (sem_masked fun half ys X hX hl hh h0 => ?_)
  have hg : ∀ i, read v ((below 128 fun i => intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)) i) =
      gramV r (fun j => read v (s j)) i := fun i => by
    unfold gramV below
    split_ifs with hi
    · rw [read_intt]
      refine congrArg (fun a => intt a _) (funext fun k => ?_)
      rw [hh _ (by split_ifs <;> omega), truth_half]
    · rfl
  refine Program.Sem.bind (sem_masked fun x ys' X' hX' hl' hx h0' => ?_)
  show _ ∧ _
  refine ⟨by simp [hl, hl'], ⟨⟨trivial, hX'⟩, hX⟩, hg, ?_⟩
  rw [hx 0 (by norm_num)]
  refine (truth_pairs_gen (fun i _ => ((r.sc1 : Fp) ^ 2)⁻¹ • (below 128 fun i => intt (fun k => half
    (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)) (i + 1)) (fun i _ => ((r.sc1 : Fp) ^ 2)⁻¹ • (below 128 fun i =>
      intt (fun k => half (if k.val < 128 then k else 255 - k)) (.ofNat 256 i)) (i + 1)) 0 (List.range 127)).trans ?_
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [read_smul, hg]
theorem roundV_iterate_length : ∀ (r : ℕ) (l : List (Fp × Fp)), (roundV^[r] l).length = lenAfter r l.length
  | 0, _ => rfl
  | r + 1, l => by rw [Function.iterate_succ_apply, roundV_iterate_length r, roundV_length]; rfl
theorem lexLt_two (p q : Fp × Fp) : lexLt [p, q] = p.1 + p.2 * q.1 := by simp [lexLt]
def capOf (r : Row) (i : ℕ) : ℕ := if i = 0 then r.cap0 else r.cap1
theorem sem_keyTest (r : Row) (c : ℕ → Num Affine) (x : ℕ → Affine) (hc : ∀ i, (c i).g = 22) :
    (keyTest r c x).Sem v fun ys P bits => ∃ o : ℕ → Fp, (∃ rest, ys = [o 0, o 1] :: rest) ∧
      (P ↔ ∀ i < 2, o i = read v (x i) + read v (c i).val) ∧
      (∀ i < 2, read v (bits i) = lexLt (((c i).segments ((o i).val + 1)).map (progEvalPair v)) -
        lexLt (((c i).segments (o i - (capOf r i : Fp)).val).map (progEvalPair v)) +
        (if (o i).val < capOf r i then 1 else 0)) ∧ ∀ i ≥ 2, bits i = 0 := by
  unfold keyTest
  refine Program.Sem.bind (sem_tell fun o X hX h0 => ?_)
  refine Program.Sem.bind ((sem_all (l := fun n _ P (f : ℕ → Affine × Affine) => P ∧
      lexLt [progEvalPair v (f 0), progEvalPair v (f 1)] = lexLt (((c (n / 2)).segments (if n % 2 = 0 then (o (n / 2)).val + 1
        else (o (n / 2) - ((if n / 2 = 0 then r.cap0 else r.cap1 : ℕ) : Fp)).val)).map (progEvalPair v))) fun n _ => ?_).mono
    fun ys P P' f hP hf => ?_)
  · refine Program.Sem.map (sem_rounds 4 _ fun l' ys X hX hl he => ⟨hX, ?_⟩)
    have hlen : l'.length = 2 := by
      have := congrArg List.length he
      rw [List.length_map, roundV_iterate_length, List.length_map] at this
      rw [this]; simp [Num.segments, hc]; rfl
    obtain ⟨a, b, rfl⟩ : ∃ a b, l' = [a, b] := by
      match l', hlen with | [a, b], _ => exact ⟨a, b, rfl⟩
    show lexLt ([a, b].map (progEvalPair v)) = _
    rw [he, lexLt_iterate]
  · obtain ⟨Ys, Ps, -, hPs, hn, -⟩ := hf
    refine sem_masked fun bits ys2 Xm hXm _ hb hb0 => ⟨o, ⟨ys ++ ([ys2] ++ []), ?_⟩, ?_, fun i hi => ?_, hb0⟩
    · simp [List.range_succ]
    · have hP' : P' := hP.1 (hPs.2 fun n hn' => (hn n hn').1)
      rw [hX]
      simp only [Relation.truth, claimAt, onPoints, List.map_nil, List.sum_nil, zero_add]
      exact ⟨fun h => h.2, fun h => ⟨⟨hXm, hP'⟩, h⟩⟩
    · have e0 := (hn (2 * i) (by omega)).2
      have e1 := (hn (2 * i + 1) (by omega)).2
      have d0 : 2 * i / 2 = i := by omega
      have d1 : (2 * i + 1) / 2 = i := by omega
      have m0 : 2 * i % 2 = 0 := by omega
      have m1 : (2 * i + 1) % 2 = 1 := by omega
      simp only [d0, d1, m0, m1, if_true, one_ne_zero, if_false, lexLt_two, progEvalPair] at e0 e1
      rw [hb i hi, capOf, ← e0, ← e1]
      simp only [Relation.truth, claimAt, onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, read]
      simp only [AffineMap.coe_add, AffineMap.coe_sub, AffineMap.coe_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      have h1 : (1 : Affine) v = 1 := rfl
      split_ifs <;> simp [h1] <;> ring
theorem getD_joinFlights : ∀ (a b : List (List Fp)) (j : ℕ), (joinFlights a b).getD j [] = a.getD j [] ++ b.getD j []
  | [], b, j => by simp [joinFlights]
  | a :: l, [], j => by simp [joinFlights]
  | a :: l, b :: l', 0 => by simp [joinFlights]
  | a :: l, b :: l', j + 1 => by simp only [joinFlights, List.getD_cons_succ]; exact getD_joinFlights l l' j
theorem length_joinFlights : ∀ (a b : List (List Fp)), (joinFlights a b).length = max a.length b.length
  | [], b => by simp [joinFlights]
  | a :: l, [] => by simp [joinFlights]
  | a :: l, b :: l' => by simp only [joinFlights, List.length_cons, length_joinFlights l l']; omega
theorem getD_foldr_join (Ys : ℕ → List (List Fp)) (j : ℕ) (acc : List (List Fp)) : ∀ L : List ℕ,
    (L.foldr (fun i acc => joinFlights (Ys i) acc) acc).getD j [] = (L.map fun i => (Ys i).getD j []).flatten ++ acc.getD j []
  | [] => by simp
  | i :: L => by simp only [List.foldr_cons, getD_joinFlights, getD_foldr_join Ys j acc L, List.map_cons, List.flatten_cons,
      List.append_assoc]
theorem getD_joinAll (Ys : ℕ → List (List Fp)) (n j : ℕ) :
    (joinAll Ys n).getD j [] = ((List.range n).map fun i => (Ys i).getD j []).flatten := by
  unfold joinAll; rw [getD_foldr_join]; simp
end MoulinMajority.Adaptive
