import MoulinMajority.Sealed.OnBytes.Keys.Witness
import MoulinMajority.Sealed.OnBytes.Witness.Met
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
/-! # The witnesses and the controls hold -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100

/-- A key is its seed and zeros, and a ciphertext holds its coins, which are its secret. -/
def plainKem : MoulinMajority.Kem := ⟨fun x => (List.ofFn x ++ List.replicate 1504 0, []), fun _ m => (List.ofFn m ++ List.replicate 1536 0, m),
  fun _ c n => c.getD n 0, fun _ => True, fun _ => True⟩
theorem key_at {l : List (Party G)} {pk : Party G → Bytes} (h : ∀ j, (pk j).length = 1568) (rest : Bytes) (n : ℕ) (u : n < l.length) :
    ((l.flatMap pk ++ rest).drop (1568 * n)).take 1568 = pk l[n] := by
  induction l generalizing n with
  | nil => cases u
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases n with
    | zero => exact List.take_left' (h a)
    | succ n => rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a)]; exact ih n (Nat.lt_of_succ_lt_succ u)
theorem met : Met := by
  let T : Site := ⟨0, List.replicate 96 0⟩
  let x : Party large → Dig := fun j _ => .ofNat 256 j
  have len (y) : (plainKem.gen y).1.length = 1568 := by
    show (List.ofFn y ++ List.replicate 1504 0).length = _
    rw [List.length_append, List.length_ofFn, List.length_replicate]
  have all : (large.members 0).sort (· ≤ ·) = List.finRange 128 := by rw [large_all]; exact Fin.sort_univ 128
  have key (j : Party large) : (T.setting (RealKem.publicKeys plainKem x)).key j = (plainKem.gen (x j)).1 := by
    show ((_ ++ ((large.members 0).sort (· ≤ ·)).flatMap _ ++ _).drop (3 + 1568 * (j.val + 1 - 1))).take 1568 = _
    rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by rfl), all, Nat.add_sub_cancel]
    refine (key_at (G := large) (l := List.finRange 128) (pk := RealKem.publicKeys plainKem x) (fun _ => len _) _ j.val (j.2.trans_eq List.length_finRange.symm)).trans ?_
    exact congrArg (RealKem.publicKeys plainKem x) (List.getElem_finRange _)
  have apart : (T.setting (RealKem.publicKeys plainKem x)).Apart := fun i _ j _ e => by
    rw [key, key] at e
    have := congrArg Fin.val (congrFun (List.ofFn_injective (List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])).1) 0)
    have a : i.val < 128 := i.2; have b : j.val < 128 := j.2
    simp only [x, Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  have shape (cx : Bytes) : T.shape (G := large) (T.making (G := large) cx) = some (.keygen 0, []) := by
    have S : ((large.members 0).filter fun i => (counted (((large.members 0).sort (· ≤ ·)).map large.point)).tail.contains (.ofNat 256 (large.point i))) =
        large.members 0 := filter_true_of_mem fun i _ => by rw [all]; revert i; decide +kernel
    simp only [Site.shape, Site.making, T, S, and_self, if_true]
    rfl
  refine ⟨large, T, plainKem, by rw [show T.home = 0 from rfl, large_all, card_univ, Fintype.card_fin]; rfl, List.length_replicate, by decide,
    fun _ m => (show (List.ofFn m ++ List.replicate 1536 0).length = _ by rw [List.length_append, List.length_ofFn, List.length_replicate]), ?_, len,
    ⟨⟨large_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, large]⟩, by norm_num [own, large]⟩, x, apart, fun cx o => ⟨?_, ?_, ?_⟩⟩
  · have right (m : MoulinMajority.Coins) : (fun n : Fin 32 => (List.ofFn m ++ List.replicate 1536 0).getD n 0) = m := funext fun n => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact n.2), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
    have none : {y : Dig × MoulinMajority.Coins | plainKem.dec (plainKem.gen y.1).2 (plainKem.enc (plainKem.gen y.1).1 y.2).1 ≠ (plainKem.enc (plainKem.gen y.1).1 y.2).2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y u => u (right y.2)
    rw [Kem.fail, none]; simp
  · have back : decodeParts (encode (T.making (G := large) (List.ofFn cx))) = some (T.making (G := large) (List.ofFn cx)) := decode_encode _ (by
      refine encode_short (by simp [Site.making]) fun p m => ?_
      simp only [Site.making, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (rw [counted_length, List.length_map, length_sort]; exact (Nat.add_le_add_left (few_members large_ok _) 1).trans_lt (by norm_num)) | (simp; done) | decide +kernel)
    simp only [Site.order, back, Option.bind_some, shape, Option.map_some]
    rw [if_pos ⟨apart, rfl⟩]; rfl
  · refine ⟨Subset.rfl, ?_, ?_, trivial⟩
    · show (large.members 0).Nonempty
      rw [large_all]; exact ⟨⟨0, by decide⟩, mem_univ _⟩
    · show 3 ≤ #(large.members 0)
      rw [large_all, card_univ, Fintype.card_fin]; exact (by decide : 3 ≤ 128)
  · simp only [Desk.holds, show T.wire.shape = T.shape (G := large) from rfl, shape]; rfl
theorem needsHash : NeedsHash := by
  intro G T K pk cx o a i spare hedge b nonces cts list own short ne
  have e : (T.setting pk).input (.hash (.part own)) = some (xofIn "private" [own]) := if_pos ⟨by simp, by simp, by simpa using short⟩
  show fixed o (T.oracle pk cx (.inl (.inr (.hash (.part own)))) >>= _) = _
  rw [fixed_bind, show T.oracle pk cx (.inl (.inr (.hash (.part own)))) = lifted (((T.setting pk).input (.hash (.part own))).elim (OnBytes.spare _) fun f =>
    (fun y => (Point.hash (G := G) (.part own)).cut (bytesOf f y)) <$> fn f) from rfl, e]
  refine (PMF.pure_bind ..).trans ?_
  show fixed o (Prog.via _ (Prog.serve _ (Prog.via _ (if _ then _ else _)) _)) = _
  rw [if_pos (.inl fun u => ne (u.trans (funext fun k => dif_pos (k.2.trans (by norm_num)))))]
  rfl
theorem needsKeys : NeedsKeys := fun G T pk cx l p task period seed n => by
  simp only [Site.order]
  split
  · exact if_neg fun u => n u.1
  · rfl
end MoulinMajority.Sealed.OnBytes.Keys.Making
