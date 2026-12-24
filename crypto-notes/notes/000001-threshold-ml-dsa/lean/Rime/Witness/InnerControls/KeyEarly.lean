import Rime.Witness.InnerControls.KeyBase
import Rime.Witness.InnerControls.KeyTri
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
variable {z : Tri} {T : Signer z.y.G} {sess : (x : T.P) → T.A x} (hs : ∀ x, sess x ∈ (T.law x).support) (hy : z.y.Fit)
include hs hy
theorem holds_own : Holds T .own := by
  refine holds_step (fips := fun _ => 0) hs .own (stage3 z _ ▸ goes1 hy) (k := 0) rfl
    (r := .one (update (e1 z.y) 1 ⟨1, 0, [0]⟩)) (m := .two (e2 z.y 1))
    (x' := some (.two 0 0 0 (update (e1 z.y) 1 ⟨1, 0, [0]⟩) (e2 z.y 1))) ?_ ?_ ⟨1, 0, 0, e1 z.y 1, _, rfl, rfl, ?_⟩
  · simp [in1, Run.step, val_test, e1, key_one]
  · simp [in1, stepOff, val_test, val_all, val_view, val_hostSign, toyTable, toyH, zeroAns, e1, FirstEntry.deal, e2, sig0, parties3, above3,
      sent3, Fin.forall_fin_succ]
  · simp [toyTable, toyH, e1, take_one]
def with2 (z : Tri) (j : Fin 3) (c : Key) (s : Key × Bytes × Bytes) := update (e2 z.y) j (⟨(), c⟩, s)
theorem holds_round : Holds T .round := by
  refine holds_step (fips := fun _ => 0) hs .round ((stage3 z _ ▸ goes1 hy).append (goes_step (k := 0) rfl (val_one 1)))
    (k := 0) rfl (r := .two (with2 z 2 0 (0, [], []))) (m := m3 z.y 1) (x' := some (in3 z.y 1)) ?_ ?_
    ⟨⟨_, _, _, rfl⟩, 2, by simp [honest_iff], by simp [st, in1], 1, 0, 0, 0, _, _, rfl, p0 z.y, rfl, by
      simp [Fin.forall_fin_succ, with2, toyTable, toyH, e2, sig0, p0, take_zero, context, ascii]⟩
  · simp [in2, Run.step, val_test, val_all, with2, others3, context, ascii]
  · simp [in2, stepOff, val_test, val_all, val_view, toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', with2, parties3,
      val_payload, val_piece _ hy, val_keyId _ hy, mapM_some, hide_zeros, sent_le, headD_one, two_ne, Fin.exists_fin_succ, or_not, b_one, wide_one, m3, in3, e3, ids0, vs0, parcel0,
      comp_def, map_const_getD]
    split <;> split <;> rfl
theorem holds_coins : Holds T .coins := by
  refine holds_step (fips := fun _ => 0) hs .coins ((stage3 z _ ▸ goes2 hy).append (goes_step (k := 1) rfl (val_two hy 2)))
    (k := 0) rfl (r := .two (with2 z 0 1 (sig0 z.y 0 "round" (B.take 64 (1 : Key))))) (m := m3 z.y 1)
    (x' := some (.three 0 0 0 0 (e1 z.y) 1 0 (fun _ => 0) (e3 z.y 1))) ?_ ?_
    ⟨fun _ _ => take_inj (by decide), 1, 0, 0, 0, 0, _, 1, 0, _, _, 2, 0, 0, 0, 0, 0, _, _, .head _, .tail _ (.head _), key_one⟩
  · simp [in2, Run.step, val_test, val_all, with2, parties3, toyTable, toyH, e1, take_one]
  · simp [in2, stepOff, val_test, val_all, val_view, toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', with2, others3,
      val_payload, val_piece _ hy, val_keyId _ hy, mapM_some, hide_zeros, sent_le, headD_one, two_ne, Fin.exists_fin_succ, or_not, b_one, wide_one, m3, e3, ids0, vs0, parcel0,
      comp_def, map_const_getD]
    split <;> split <;> rfl
theorem holds_certs : Holds T .certs := by
  have h : 32 * secretLength (G := z.y.G) 1 ≤ 32 * z.y.G.width := Nat.mul_le_mul_left _ (secret_le _)
  refine holds_recover (fips := fun _ => 0) hs .certs (i := 1) (by simp [honest_iff])
    ((stage3 z _ ▸ goes4 hy).append (goes_step (k := 0) rfl (val_four hy 1)))
    (d := ⟨0, pub0 z.y, update (cert0 z.y) 2 ((cert0 z.y 2).1, 0, [], [])⟩) (x := (group0 z.y, held0 z.y 1)) ?_ ?_
    ⟨rfl, 2, by simp [honest_iff], by simp [st], p0 z.y, rfl, by
      simp [Fin.forall_fin_succ, toyTable, toyH, zeroAns, cert0, sig0, p0, context, ascii]⟩
  · simp [recover, check, val_test, val_all, parties3, context, ascii]
  · simp [recoverOff, checkOff, val_test, val_all, toyTable, toyH, zeroAns, cert0, Fin.forall_fin_succ, loadOff_eq,
      unboxOff_eq, val_unbox _ _ _ _ _ _ (xor_ones h), val_load hy, ids_pub0]
    simp [pub0, listed3, group0, held0, fun_zero, keys_zero]
def bent (z : Tri) : Bytes := 0 :: .replicate (32 * secretLength (G := z.y.G) 1 - 1) 1
def bent' (z : Tri) : Bytes := 1 :: .replicate (32 * secretLength (G := z.y.G) 1 - 1) 0
omit hs hy in
theorem length_bent : (bent z).length = 32 * secretLength (G := z.y.G) 1 := by
  unfold bent secretLength; simp; omega
theorem holds_mac : Holds T .mac := by
  have h : xorBytes (bent z) (1 : B (32 * z.y.G.width)).bytes = bent' z := by
    rw [xorBytes_one _ (length_bent.trans_le (Nat.mul_le_mul_left _ (secret_le _))), bent, List.map_cons, List.map_replicate]; rfl
  have c : Live.val (toyTable T sess fun _ => 0) (check (p0 z.y) ⟨0, pub0 z.y, update (cert0 z.y) 1 ((bent z, 0), (cert0 z.y 1).2)⟩) =
      some (group0 z.y) := by
    simp [check, val_test, val_all, toyTable, toyH, zeroAns, cert0, Fin.forall_fin_succ, length_bent, parties3, sig0, p0]
    simp [pub0, listed3, group0]
  refine holds_recover (fips := fun _ => 0) hs .mac (i := 1) (by simp [honest_iff]) (goes5 hy)
    (d := ⟨0, pub0 z.y, update (cert0 z.y) 1 ((bent z, 0), (cert0 z.y 1).2)⟩)
    (x := (group0 z.y, ⟨⟨1, 0, fun _ => 0⟩, 0,
      fun j => if z.pairs ∧ j ≠ 1 then (keys (bent' z)).getD (1 + (others (G := z.y.G) 1).idxOf j) 0 else 0⟩)) ?_ ?_
    ⟨rfl, (cert0 z.y 1).1, (cert0 z.y 1).2, ⟨0, .four (e4 z.y), by simp [play5, steps, honest3]⟩, by simp, by simp [cert0], ?_⟩
  · simp only [recover, val_bind, c, Option.bind_some, update_self, val_unbox _ _ _ _ _ _ h]
    rw [if_neg fun e => by simpa [bent'] using congrFun e 0]; rfl
  · simp only [recoverOff, checkOff_eq (r := .mac) nofun, loadOff_eq (r := .mac) nofun nofun, val_bind, c, Option.bind_some,
      update_self, unboxOff, val_H, val_test, true_or, if_true, val_pure, val_load hy]
    rw [if_pos ⟨ids_pub0 (y := z.y) 1, fun _ _ => rfl⟩]
    simp [toyTable, toyH, zeroAns, h]
  · intro e; have := congrArg (·.head?) e
    simp [cert0, bent, List.head?_replicate, secret_pos] at this
def other1 (z : Tri) := update (e1 z.y) 0 { e1 z.y 0 with coin := B.take 64 (2 : Key) }
theorem goes_other : Goes (toyTable T sess fun _ => 0) answer (st0 T) (play1 T ++ [⟨.step 0 (.one (other1 z)), some (.two (e2 z.y 1))⟩])
    (st T [(1, some (.two 0 0 0 (other1 z) (e2 z.y 1))), (2, some (in1 z.y 2))] []) := by
  refine (stage3 z _ ▸ goes1 hy).append (goes_step (k := 0) rfl ?_)
  simp [in1, Run.step, val_test, val_all, val_view, val_hostSign, toyTable, toyH, zeroAns, e1, FirstEntry.deal, e2, sig0, parties3, above3,
    sent3, Fin.forall_fin_succ, other1]
omit hs in
theorem ends_bare : Live.val (toyTable T sess fun _ => 0) ((Run.two 0 0 0 (other1 z) (e2 z.y 1)).step (p0 z.y) (toySeed 3 1) 1
    (.two (with2 z 0 2 (sig0 z.y 0 "round" (B.take 64 (2 : Key)))))) = none := by
  simp [Run.step, val_test, val_all, val_view, toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', with2, others3, parties3, other1,
    val_payload, val_piece _ hy, val_keyId _ hy, mapM_some, led3, b_one, Fin.exists_fin_succ]
theorem holds_bare : Holds T .bare := by
  let x : ThirdEntry z.y.G := { e3 z.y 1 with images := some (0, [0]) }
  refine holds_step (fips := fun _ => 0) hs .bare (goes_other hs hy) (k := 0) rfl
    (r := .two (with2 z 0 2 (sig0 z.y 0 "round" (B.take 64 (2 : Key))))) (m := .three x [(0, [1])] [0])
    (x' := some (.three 0 0 0 1 (other1 z) 2 0 (fun _ => 0) x)) (ends_bare hy) ?_
    ⟨1, 0, 0, 0, 1, _, 2, 0, _, x, _, _, rfl, rfl, rfl, ⟨0, by simp [led3]⟩, by simp [toyTable, toyH, b_one]⟩
  simp [stepOff, val_test, val_all, val_view, toyTable, toyH, zeroAns, e1, e2, sig0, p0, val_mapM', with2, others3, parties3, other1,
    val_payload, val_piece _ hy, val_keyId _ hy, mapM_some, hide_zeros, sent_le, headD_one, or_not, b_one, x, e3, ids0, vs0,
    comp_def, map_const_getD, Fin.exists_fin_succ, led3, above3, sent3, key_one, hide_one, Fin.sum_univ_succ]
  have : (fun j : Fin 3 => (Option.map (fun x : Parcel z.y.G × Dig × Dig => x.2.2) [((0, [1]), 0, 0)][List.idxOf j [2]]?).getD 0) = fun _ => 0 := by
    funext j; cases List.idxOf j [2] <;> rfl
  split <;> simp [*]
theorem shows : Shows T := by
  refine ⟨_, toyTable_support T sess (fun _ => 0) hs, _, st T [(1, none), (2, some (in1 z.y 2))] [], 0, .two (with2 z 0 2 (sig0 z.y 0 "round" (B.take 64 (2 : Key)))), 0, [0, 0], 1,
    (reach_of (goes_other hs hy)).next (Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem _ _)), b_one (by decide)⟩
  refine (ev_step (k := 0) rfl (ends_bare hy)).trans (Prod.ext ?_ rfl)
  simp [Run.spill, val_view, val_mapM', mapM_some, toyTable, toyH, zeroAns, above3, led3]
end Rime.Control
