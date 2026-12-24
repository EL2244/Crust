import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Strings
import MoulinMajority.Sealed.OnBytes.Chosen.Witness
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.FullProof
import MoulinMajority.Sealed.OnBytes.Witness.Met
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # The witnesses and the controls hold -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100

open Sizes (full full_all full_ok)
/-- A key is its seed and zeros, and a ciphertext holds its coins, which are its secret. Under a key that ends with 1, each ciphertext is 0. -/
def oddKem : MoulinMajority.Kem := ⟨fun x => (List.ofFn x ++ List.replicate 1504 0, []),
  fun k m => (if k.getD 1567 0 = 1 then List.replicate 1568 0 else List.ofFn m ++ List.replicate 1536 0, m), fun _ c n => c.getD n 0, fun _ => True, fun _ => True⟩
theorem key_at {l : List (Party G)} {pk : Party G → Bytes} (h : ∀ j, (pk j).length = 1568) (rest : Bytes) (n : ℕ) (u : n < l.length) :
    ((l.flatMap pk ++ rest).drop (1568 * n)).take 1568 = pk l[n] := by
  induction l generalizing n with
  | nil => cases u
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases n with
    | zero => exact List.take_left' (h a)
    | succ n => rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a)]; exact ih n (Nat.lt_of_succ_lt_succ u)
theorem even (u : Dig) : (oddKem.gen u).1.getD 1567 0 = 0 := by
  show (List.ofFn u ++ List.replicate 1504 0).getD 1567 0 = 0
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
theorem enc_even (u m) : oddKem.enc (oddKem.gen u).1 m = (List.ofFn m ++ List.replicate 1536 0, m) := by
  show (if (oddKem.gen u).1.getD 1567 0 = 1 then _ else _, m) = _
  rw [even, if_neg (by decide)]
theorem lead (a b c : Bytes) (h : a.length = 3) : (a ++ b ++ c).take 3 = a := by rw [List.append_assoc]; exact List.take_left' h
set_option maxRecDepth 100000 in
theorem met : Met := by
  let T : Site := ⟨0⟩
  let x : Party full → Dig := fun j _ => .ofNat 256 j
  let q : Party full → Bytes := fun j => List.ofFn (x j) ++ if j ∈ full.corrupt then List.replicate 1503 0 ++ [1] else List.replicate 1504 0
  have len (j) : (q j).length = 1568 := by
    simp only [q]; split_ifs <;> simp only [List.length_append, List.length_ofFn, List.length_replicate, List.length_singleton]
  have all : (full.members 0).sort (· ≤ ·) = List.finRange 128 := by rw [full_all]; exact Fin.sort_univ 128
  have key (rest : Bytes) (j : Party full) : keyAt (T.header full ++ ((full.members 0).sort (· ≤ ·)).flatMap q ++ rest) j = q j := by
    show ((_ ++ _ ++ rest).drop (3 + 1568 * (j.val + 1 - 1))).take 1568 = _
    rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by rfl), all, Nat.add_sub_cancel]
    refine (key_at (G := full) (l := List.finRange 128) (pk := q) len _ j.val (j.2.trans_eq List.length_finRange.symm)).trans ?_
    exact congrArg q (List.getElem_finRange _)
  have inj (i j : Party full) (e : q i = q j) : i = j := by
    have := congrArg Fin.val (congrFun (List.ofFn_injective (List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])).1) 0)
    have a : i.val < 128 := i.2; have b : j.val < 128 := j.2
    simp only [x, Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  have honest (j) (h : j ∉ full.corrupt) : q j = RealKem.publicKeys oddKem x j := by simp only [q, if_neg h]; rfl
  have odd (j) (h : j ∈ full.corrupt) : (q j).getD 1567 0 = 1 := by
    simp only [q, if_pos h]
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; norm_num), List.length_ofFn]; decide +kernel
  let y : Bytes := T.header full ++ ((full.members 0).sort (· ≤ ·)).flatMap q ++ List.replicate 96 0
  let parts (cx : Bytes) : List Bytes := [text "moulin-m-1", [1], [0], cx, counted (((full.members 0).sort (· ≤ ·)).map full.point), [], text "sealed"]
  have shape (cx : Bytes) : T.shape (G := full) (parts cx) = some (.keygen 0, []) := by
    have S : ((full.members 0).filter fun i => (counted (((full.members 0).sort (· ≤ ·)).map full.point)).tail.contains (.ofNat 256 (full.point i))) =
        full.members 0 := filter_true_of_mem fun i _ => by rw [all]; revert i; decide +kernel
    simp only [Site.shape, parts, T, S, and_self, if_true]
    rfl
  have card : #(full.members 0) = 128 := by rw [full_all, card_univ, Fintype.card_fin]; rfl
  refine ⟨full, T, oddKem, rfl, rfl, card, by decide +kernel, rfl, fun u m => ?_, ?_, fun _ => trivial,
    ⟨⟨full_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, full]⟩, by norm_num [own, full]⟩, x, y,
    fun j h => ⟨fun u e => ?_, fun m => ?_⟩, fun i _ cx o => ⟨parts (List.ofFn cx), rfl, ?_, ?_, ?_⟩⟩
  · rw [enc_even, List.length_append, List.length_ofFn, List.length_replicate]
  · have right (m : MoulinMajority.Coins) : (fun n : Fin 32 => (List.ofFn m ++ List.replicate 1536 0).getD n 0) = m := funext fun n => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact n.2), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
    have none : {y : Dig × MoulinMajority.Coins | oddKem.dec (oddKem.gen y.1).2 (oddKem.enc (oddKem.gen y.1).1 y.2).1 ≠ (oddKem.enc (oddKem.gen y.1).1 y.2).2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y u => u (by rw [enc_even]; exact right y.2)
    rw [Kem.fail, none]; simp
  · have := odd j h; rw [← key (List.replicate 96 0) j, e, even] at this; exact absurd this (by decide)
  · have hd : head (pad m) = m := funext fun n => dif_pos n.2
    show (if j ∈ full.corrupt then RealKem.encaps oddKem (keyAt y j) (head (pad m)) else _) = _
    rw [if_pos h, hd, key]
    refine Prod.ext (funext fun n => ?_) rfl
    show (if (q j).getD 1567 0 = 1 then List.replicate 1568 0 else _ : Bytes).getD n 0 = 0
    rw [if_pos (odd j h), List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · have back : decodeParts (encode (parts (List.ofFn cx))) = some (parts (List.ofFn cx)) := decode_encode _ (by
      refine encode_short (by simp [parts]) fun p m => ?_
      simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (rw [counted_length, List.length_map, length_sort]; exact (Nat.add_le_add_left (few_members full_ok _) 1).trans_lt (by norm_num)) | (simp; done) | decide +kernel)
    have takes : T.Takes (RealKem.publicKeys oddKem x) oddKem i y := by
      refine ⟨?_, lead _ _ _ (List.length_map ..), fun j _ => (congrArg List.length (key _ j)).trans (len j), fun a _ b _ e => inj a b ?_,
        fun j m => (key _ j).trans (honest j (mem_sdiff.1 m).2), fun _ _ => trivial⟩
      · show (_ ++ _ ++ _ : Bytes).length = 99 + 1568 * #(full.members 0)
        rw [List.length_append, List.length_append, List.length_flatMap, List.length_replicate, card, show (fun j => (q j).length) = fun _ => 1568 from funext len,
          List.map_const', List.sum_replicate, length_sort, card, show (T.header full).length = 3 from List.length_map ..]
        norm_num
      · rwa [key, key] at e
    simp only [Site.order, back, Option.bind_some, shape, Option.map_some]
    rw [if_pos (labelled_of_takes full_ok (by rw [show T.home = 0 from rfl, card, full_all]; decide +kernel) takes), if_pos ⟨takes, List.length_ofFn⟩]; rfl
  · refine ⟨Subset.rfl, ?_, ?_, trivial⟩
    · show (full.members 0).Nonempty
      rw [full_all]; exact ⟨⟨0, by decide⟩, mem_univ _⟩
    · show 86 ≤ #(full.members 0)
      rw [card]; decide
  · simp only [Desk.holds, show (T.wire oddKem).shape = T.shape (G := full) from rfl, shape]; rfl
theorem needsHash : NeedsHash := by
  intro G T K pk o a i spare hedge b nonces cts list own short ne
  have e : (T.setting pk).input (.hash (.part own)) = some (xofIn "private" [own]) := if_pos ⟨by simp, by simp, by simpa using short⟩
  show fixed o (T.oracle pk (.inl (.inr (.hash (.part own)))) >>= _) = _
  rw [fixed_bind, show T.oracle pk (.inl (.inr (.hash (.part own)))) = lifted (((T.setting pk).input (.hash (.part own))).elim (OnBytes.spare _) fun f =>
    (fun y => (Point.hash (G := G) (.part own)).cut (bytesOf f y)) <$> fn f) from rfl, e]
  refine (PMF.pure_bind ..).trans ?_
  show fixed o (Prog.via _ (Prog.serve _ (Prog.via _ (if _ then _ else _)) _)) = _
  rw [if_pos (.inl fun u => ne (u.trans (funext fun k => dif_pos (k.2.trans (by norm_num)))))]
  rfl
theorem needsKeys : NeedsKeys := fun G T K pk i l p parts ρ name period seed y e task d n => by
  simp only [Site.order, d, Option.bind_some, e, Option.map_some]
  split_ifs with a b
  · obtain ⟨-, -, -, u, v, w⟩ := b.1
    obtain ⟨j, m, c⟩ | ⟨j, m, k, m', c, c'⟩ | ⟨j, m, c⟩ := n
    exacts [(c (w j m)).elim, (c (u m m' c')).elim, (c (v j m)).elim]
  all_goals rfl
theorem needsCohort : NeedsCohort := by
  intro G T K pk o d i spare hedge b p ρ s parts y short ne
  rw [Desk.step]
  swap; · nofun
  split
  swap; · rfl
  split_ifs
  swap; · rfl
  have e : T.input pk (.cohort y) = some (hashIn "cohort" [y]) := if_pos ⟨by simp, by simp, by simpa using short⟩
  show fixed o (T.value pk (.cohort y) >>= _) = _
  rw [fixed_bind, show T.value pk (.cohort y) = (T.input pk (.cohort y)).elim (.ask (.inr (.cohort y)) .ret) fun f =>
    lifted ((fun v => (More.cohort (G := G) y).cut (bytesOf f v)) <$> fn f) from rfl, e]
  refine (PMF.pure_bind ..).trans ?_
  show fixed o (Prog.via _ (Prog.serve _ (Prog.via _ (if _ then _ else _)) _)) = _
  rw [if_pos ⟨nofun, fun u => ne (u.trans (congrArg List.ofFn (funext fun k => dif_pos k.2)))⟩]
  rfl
end MoulinMajority.Sealed.OnBytes.Chosen.Making
