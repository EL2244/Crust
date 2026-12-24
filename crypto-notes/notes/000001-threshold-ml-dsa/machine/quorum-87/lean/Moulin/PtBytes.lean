import Moulin.ASpec
/-! Strings under streams. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical

theorem pack_eq : ∀ l : List FP, packP l = encP l
  | [] | [_] => rfl
  | a :: b :: l => by rw [packP, encP, pack_eq l]; rfl
theorem eval_all (H : Bytes → Y) : ∀ l : List Bytes, evalH H (askAll l) = l.map H
  | [] => rfl
  | x :: l => by
    rw [askAll, evalH_bind H (show NoCoin (E2E.askH _) from fun _ => trivial), Skel.Prog.map, evalH_bind H (noCoin_pick l), eval_all H l]; rfl
theorem part_form (H : Bytes → Y) (j : Nat) (k v : List FP) : (evalH H (partProg j k v)).length = lenP v.length + 64 ∧
    (2 ≤ v.length → ∃ more, evalH H (partProg j k v) =
      List.zipWith (· ^^^ ·) (List.replicate 64 0 ++ encP v) (bytesOf (H (partPt j k 0)) ++ (bytesOf (H (partPt j k 1)) ++ more))) := by
  have l : (List.replicate 64 0 ++ encP v).length = lenP v.length + 64 := by
    rw [List.length_append, List.length_replicate, length_encP, Nat.add_comm]
  have e : evalH H (partProg j k v) = List.zipWith (· ^^^ ·) (List.replicate 64 0 ++ encP v)
      (flatY ((tab ((lenP v.length + 64 + 63) / 64) (partPt j k)).map H)) := by
    unfold partProg
    dsimp only
    rw [Skel.Prog.map, evalH_bind H (noCoin_pick _), eval_all, pack_eq, l]; rfl
  rw [e]
  refine ⟨by rw [List.length_zipWith, l, length_flatY, List.length_map, tab, List.length_map, List.length_range]; omega, fun h => ?_⟩
  obtain ⟨m, z⟩ : ∃ m, (lenP v.length + 64 + 63) / 64 = m + 1 + 1 := ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold lenP; omega)).symm⟩
  rw [z, tab, List.range_succ_eq_map, List.range_succ_eq_map]
  exact ⟨_, rfl⟩
theorem part_next {j : Nat} {a b : List FP} (h : partPt j a 0 = partPt j b 0) : partPt j a 1 = partPt j b 1 := by
  unfold partPt at h ⊢
  rw [show six a = six b from List.append_cancel_right (List.cons.inj h).2]
theorem xor_back : ∀ (z w k more rest : Bytes), z.length ≤ k.length →
    (List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) (z ++ w) (k ++ more) ++ rest) k).take z.length = z
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, [], _, _, h => nomatch h
  | a :: z, w, b :: k, more, rest, h => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.length_cons, List.take_succ_cons]
    rw [xor_back z w k more rest (Nat.le_of_succ_le_succ h), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem xor_zero : ∀ (n : Nat) (w k more rest y : Bytes), n ≤ k.length → n ≤ y.length →
    (List.zipWith (· ^^^ ·) (List.zipWith (· ^^^ ·) (List.replicate n 0 ++ w) (k ++ more) ++ rest) y).take n = List.replicate n 0 →
    y.take n = k.take n
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, h, _, _ => nomatch h
  | _ + 1, _, _ :: _, _, _, [], _, h, _ => nomatch h
  | n + 1, w, b :: k, more, rest, c :: y, h, h', e => by
    simp only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons, List.take_succ_cons, List.cons.injEq, Nat.zero_xor] at e ⊢
    have a : b ^^^ (b ^^^ c) = c := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [e.1, Nat.xor_zero] at a
    exact ⟨a.symm, xor_zero n w k more rest y (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h') e.2⟩
theorem part_opens (H : Bytes → Y) (j : Nat) (k : List FP) (v u : FP) (l : List FP) (rest : Bytes) (y y' : Y) :
    let t := List.zipWith (· ^^^ ·) (evalH H (partProg j k (v :: u :: l)) ++ rest) (flatY [y, y'])
    (t.take 64 = .replicate 64 0 → (bytesOf y).take 64 = (bytesOf (H (partPt j k 0))).take 64) ∧
      (y = H (partPt j k 0) → y' = H (partPt j k 1) → (t.drop 64).take 9 = encP [v, u]) := by
  obtain ⟨more, e⟩ := (part_form H j k (v :: u :: l)).2 (Nat.le_add_left ..)
  have f : flatY [y, y'] = bytesOf y ++ bytesOf y' := congrArg _ (List.append_nil _)
  have n : (encP [v, u]).length = 9 := by simp only [encP, le, tab, List.append_nil, List.length_map, List.length_range]
  rw [e, f]
  refine ⟨fun c => ?_, fun z z' => ?_⟩
  · have := xor_zero 64 _ _ _ _ _ (by rw [length_bytesOf]) (by rw [List.length_append, length_bytesOf]; omega) c
    rwa [List.take_append_of_le_length (by rw [length_bytesOf])] at this
  have g : List.replicate 64 0 ++ encP (v :: u :: l) = (List.replicate 64 0 ++ encP [v, u]) ++ encP l := by
    simp only [encP, List.append_nil, List.append_assoc]
  have q : (List.replicate 64 0 ++ encP [v, u]).length = 64 + 9 := by rw [List.length_append, n, List.length_replicate]
  have b := xor_back (List.replicate 64 0 ++ encP [v, u]) (encP l) (bytesOf y ++ bytesOf y') more rest
    (by rw [q, List.length_append, length_bytesOf, length_bytesOf]; omega)
  rw [q] at b
  rw [List.take_drop, g, ← z, ← z', ← List.append_assoc (bytesOf y), b, List.drop_left' List.length_replicate]
theorem flat_drop {c : Nat} {x : Bytes} (rest : Bytes) : ∀ (l : List Bytes) (i : Nat), (∀ b ∈ l, b.length = c) → l[i]? = some x →
    ∃ r, (l.flatten ++ rest).drop (c * i) = x ++ r
  | [], _, _, h => nomatch h
  | a :: l, 0, _, h => by cases h; exact ⟨l.flatten ++ rest, by rw [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.append_assoc]⟩
  | a :: l, i + 1, g, h => by
    obtain ⟨r, e⟩ := flat_drop rest l i (fun b m => g b (List.mem_cons_of_mem _ m)) h
    exact ⟨r, by rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.flatten_cons, List.append_assoc,
      List.drop_left' (g a List.mem_cons_self), e]⟩
theorem flat_le {c : Nat} : ∀ l : List Bytes, (∀ b ∈ l, b.length ≤ c) → l.flatten.length ≤ c * l.length
  | [], _ => Nat.zero_le _
  | a :: l, g => by
    have := flat_le l fun b m => g b (List.mem_cons_of_mem _ m)
    have := g a List.mem_cons_self
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem encResp_le (H : Bytes → Y) (g : Nat) (x : List FP) {z : List Fq} (h : z.length = 1792) : (evalH H (encRespProg g x z)).length ≤ 5440 := by
  have l : (encRespText z).length = 5440 := by
    rw [encRespText, List.length_append, List.length_replicate, length_flat (n := 3) fun _ _ => rfl, h]
  have e : ∀ (p : List Bytes) (t : Bytes), (evalH H ((askAll p).map fun ys => List.zipWith (· ^^^ ·) t (ys.flatMap bytesOf))).length ≤ t.length :=
    fun p t => by
      rw [Skel.Prog.map, evalH_bind H (noCoin_pick _), evalH, List.length_zipWith]; exact Nat.min_le_left ..
  unfold encRespProg
  exact Nat.le_trans (e _ _) (Nat.le_of_eq l)
theorem encResps_le {α : Type} (q : Nat → Bool) (f : α × Nat → Bytes) (h : ∀ x, (f x).length ≤ if q x.2 then 5440 else 64) : ∀ (l : List α) (k : Nat),
    ((l.zipIdx k).map f).flatten.length ≤ 64 * l.length + 5376 * ((List.range' k l.length).filter q).length
  | [], _ => Nat.zero_le _
  | a :: l, k => by
    have i := encResps_le q f h l (k + 1)
    have j := h (a, k)
    rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.range'_succ, List.filter_cons]
    dsimp only at j
    split
    · next c => rw [if_pos c] at j; rw [List.length_cons]; omega
    · next c => rw [if_neg c] at j; omega
end Threshold.Moulin
