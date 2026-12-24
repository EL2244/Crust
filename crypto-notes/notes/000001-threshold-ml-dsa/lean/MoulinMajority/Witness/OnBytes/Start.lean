import MoulinMajority.Proof.ByteEncode
import MoulinMajority.Witness.OnBytes.Take
import MoulinMajority.Witness.OnBytes.Walk
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness
open Common (Layer Game Nothing)

def H0 : Bytes := rosterHash plainKit (fairTab plainKit) data0
def task1 : Bytes := makeTask H0 (points (small 1) 0)
def w1 : Wires (small 1) := { w0 with committees := [(0, data0, H0)] }
def j2 : Party (small 1) := seat3 2 (by norm_num)

theorem sort_on0 : ((small 1).members 0).sort (· ≤ ·) = [seat3 0 (by norm_num), seat3 1 (by norm_num), seat3 2 (by norm_num)] := by
  rw [small_on_zero, Fin.sort_univ]
  decide

theorem decode_task1 : decodeParts task1 = some [text "moulin-m-1", [1], [0], H0, counted (points (small 1) 0), []] :=
  Byte.decode_encode _ (by
    have e4 : H0.length = 64 := by unfold H0 rosterHash; exact List.length_ofFn
    have e1 : (text "moulin-m-1").length = 10 := by simp [text]
    have e5 : (counted (points (small 1) 0)).length = 4 := by simp [counted, points, sort_on0, le]
    simp only [encode_form, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_reverse, le,
      List.length_map, List.length_range, List.append_nil, e4, e1, e5, List.length_nil]
    have a := Nat.log2_le_self (8 * 10); have b := Nat.log2_le_self (8 * (0 + 1)); have c := Nat.log2_le_self (8 * 64)
    have d := Nat.log2_le_self (8 * 4); have f := Nat.log2_le_self (8 * 0)
    omega)

theorem key_of (i : Party (small 1)) :
    (List.take 1568 (List.drop (3 + 1568 * ((small 1).point i - 1)) ((List.lookup ((small 1).committee i) w1.committees).elim [] fun x => x.1))) =
      keyAt data0 i.val := by
  show keyAt data0 ((small 1).point i - 1) = _
  congr 1

theorem handler_enc_congr {G : Setup} (k : Kit G) {x x' : Party G ⊕ Bytes} (e : x = x') {h h'} (st : (Mid G).σ × (Lows k).σ) :
    handler k (.sec (.enc x) h) st = handler k (.sec (.enc x') h') st := by subst e; rfl

theorem seat3_val {n : ℕ} {h : n < 3} : (seat3 n h).val = n := rfl
theorem key0 : keyAt data0 0 = flat 255 := keyAt_rosterOf_zero (flat_len _)
theorem key1' : keyAt data0 1 = key1 := keyAt_rosterOf_one (flat_len _) key1_len
theorem hk0 : plainKit.K.key (flat 255) := flat_len _
theorem hk1 : plainKit.K.key key1 := key1_len
theorem hC0 : seat3 0 (by norm_num) ∈ (small 1).corrupt := mem_small_C.2 (by simp [seat3])
theorem hC1 : seat3 1 (by norm_num) ∉ (small 1).corrupt := by rw [mem_small_C]; simp [seat3]

theorem walk_start (st stA stB stC stD stE stF stG : (Mid (small 1)).σ × (Lows plainKit).σ) (c0 : ℕ) (b0 : Message (small 1))
    (ct0 ct1 n0 : Bytes) (i0 i1 : ℕ)
    (hcount : (c0, stA) ∈ (fixed (fairTab plainKit) (raise (handler plainKit .count st))).support)
    (hstart : (Response.sent b0, stB) ∈ (fixed (fairTab plainKit) (raise (handler plainKit (.start j2 (.keygen 0)) stA))).support)
    (hsrc : ((), stC) ∈ (fixed (fairTab plainKit) (raise (handler plainKit (.sec .source rfl) stB))).support)
    (henc0 : (some (ct0, i0), stD) ∈ (fixed (fairTab plainKit) (raise (handler plainKit (.sec (.enc (.inr (flat 255))) rfl) stC))).support)
    (henc1 : (some (ct1, i1), stE) ∈ (fixed (fairTab plainKit) (raise (handler plainKit (.sec (.enc (.inl (seat3 1 (by norm_num)))) rfl) stD))).support)
    (hsrc2 : ((), stF) ∈ (fixed (fairTab plainKit) (raise (handler plainKit (.sec .source rfl) stE))).support)
    (hnonce : (n0, stG) ∈ (fixed (fairTab plainKit) (raise (handler plainKit (.sec .nonce rfl) stF))).support)
    : ∃ w2, Walk plainKit (fairTab plainKit) st (Wires.answer plainKit (.start j2 task1) w1) (some (n0 ++ (ct0 ++ ct1)), w2) stG := by
  refine ⟨?w2, ?_⟩
  show Walk _ _ _ (Prog.bind _ _) _ _
  change Walk _ _ _ (Prog.bind (Prog.ret ((some w1, w1) : Option (Wires (small 1)) × Wires (small 1))) _) _ _
  dsimp only [Prog.bind]
  rw [decode_task1]
  dsimp only
  have hf : List.find? (fun x => decide (x.2.2 = H0)) w1.committees = some (0, data0, H0) := by
    simp [w1]
  rw [hf]
  simp only [Option.map_some]
  have hS : ({i ∈ (small 1).members 0 | (List.tail (counted (points (small 1) 0))).contains (Fin.ofNat 256 ((small 1).point i)) = true} :
      Finset (Party (small 1))) = (small 1).members 0 := by
    apply Finset.filter_true_of_mem
    intro i _
    simp only [points, sort_on0]
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · revert hi; decide
    · revert hi; decide
    · revert hi; decide
    · exfalso; simp only [small] at hi; omega
  simp only [show w1.stored = [] from rfl, List.find?_nil, Fin.val_one]
  simp only [hS]
  simp only [points, and_self, need', if_true, pure_bind, and_true]
  refine walk_ask _ _ hcount ?_
  dsimp only [Prog.bind]
  refine walk_ask _ _ hstart ?_
  dsimp only [Prog.bind]
  refine walk_ask _ _ hsrc ?_
  dsimp only [Prog.bind]
  have htg : List.flatMap (fun x => Field.targets (Task.keygen 0) j2 x) (List.filter (fun x => decide (j2 ∈ Field.senders (Task.keygen 0) x))
      (((Task.keygen 0 : Task (small 1)).rounds).getD 0 [])) = [seat3 0 (by norm_num), seat3 1 (by norm_num)] := by
    simp [Task.rounds, Task.partyList, Task.receiverList, Task.parties, Task.receivers, sort_on0, Field.senders, Field.targets, j2, seat3]
    decide
  simp only [Link.fields, if_true]
  rw [htg]
  simp only [List.mapM_cons, List.mapM_nil, key_of, seat3_val, key0, key1', hk0, hk1, hC0, hC1, if_true, if_false, pure_bind]
  refine walk_ask _ _ (r := some (ct0, i0)) (st' := stD) ?h0 ?_
  · erw [handler_enc_congr plainKit (x' := .inr (flat 255)) ?e0]
    · exact henc0
    · rw [if_pos hC0, key_of, seat3_val, key0]
  dsimp only [Prog.bind]
  refine walk_ask _ _ (r := some (ct1, i1)) (st' := stE) ?h1 ?_
  · erw [handler_enc_congr plainKit (x' := .inl (seat3 1 (by norm_num))) ?e1]
    · exact henc1
    · rw [if_neg hC1]; rfl
  simp only [pure, StateT.pure, OptionT.pure, Prog.bind, show (Task.keygen 0 : Task (small 1)).attempts = 0 from rfl, if_true]
  simp only [OptionT.mk, StateT.pure, pure, Prog.bind]
  show Walk _ _ _ (Prog.ask (Vault.sec SecretCall.source rfl) _) _ _
  refine walk_ask _ _ hsrc2 ?_
  dsimp only [Prog.bind]
  show Walk _ _ _ (Prog.ask (Vault.sec SecretCall.nonce rfl) _) _ _
  refine walk_ask _ _ hnonce ?_
  dsimp only [Prog.bind]
  simp only [show (Task.keygen 0 : Task (small 1)).candidates = 0 from rfl, ite_self, List.range_zero, List.mapM_nil]
  simp only [Link.put, Link.message, Link.fields, sort_on0]
  simp [Task.rounds, Task.partyList, Task.receiverList, Task.parties, Task.receivers, sort_on0, Field.senders, Field.targets, Link.entry, j2, seat3]
  simp (config := {decide := true}) only [List.erase_cons_tail, List.erase_cons_head, List.erase_nil, List.lookup_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Option.getD_some, beq_iff_eq, Fin.mk.injEq]
  exact walk_ret _ _ _ _
end MoulinMajority.ByteMove.Wit
