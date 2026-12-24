import Refine.MoulinMajorityFull.Proof.JoinShortBase
import Refine.MoulinMajorityFull.Proof.JoinShortPacked
open MoulinMajority
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.MoulinMajorityFull.Short
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

structure Trim (H : Here G) : Prop where
  (ok : H.l.task.Ok) (attempts : H.l.attempts ≤ 32) (live : H.l.live ≤ 32)
  (held : H.l.attempts = 0 → H.l.nonce.length ≤ 64 ∧ H.seeds.length ≤ 64 ∧ (∀ y ∈ H.seeds, y.length ≤ 64) ∧
    (∀ j, (H.sent j).1.length ≤ 1568) ∧ ∀ j, (H.runs j).length ≤ 64)
  (side : H.l.attempts ≠ 0 → H.l.runBelow.isLeft = false)
def Set (H : Here G) : Prop := Trim H ∧ (H.l.taken ≤ 32 ∨ H.l.n ≤ H.l.start ∨ H.l.attempts = 0)
def At (n : ℕ) (H : Here G) : Prop := Set H ∧ H.l.attempts = n

theorem hashAt (w p) : QP (MoulinMajorityFull.hashAt w p) := QP.map (.query trivial)
theorem gAt (w p) : QP (MoulinMajorityFull.gAt w p) := .query trivial
theorem prfAt (k w p) : QP (MoulinMajorityFull.prfAt k w p) := .query trivial
theorem read_length (s : MoulinMajority.Stream) (a n : ℕ) : (s.read a n).length = n := by simp [Stream.read]
theorem flatten_le {l : List α} {v : List Bytes} {c : α → ℕ} (h : List.Forall₂ (fun a y => y.length ≤ c a) l v) :
    v.flatten.length ≤ (l.map c).sum := by
  induction h with
  | nil => exact le_rfl
  | cons u _ ih => rw [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]; omega
theorem flatMap_le {l : List α} {f : α → Bytes} {n : ℕ} (h : ∀ a, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => have := h a; rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem reads {l : List α} {g : α → Prg MoulinMajority.Stream} (hg : ∀ a, QP (g a)) (n : ℕ) :
    SP (fun v => v.flatten.length ≤ n * l.length) (l.mapM fun a => (·.read 0 n) <$> g a) :=
  (SP.mapM (P := fun _ y => y.length ≤ n) fun a _ => SP.map (hg a) fun _ _ => (read_length ..).le).mono fun _ u =>
    (flatten_le (c := fun _ => n) u).trans (by simp [Nat.mul_comm])
variable (K : Kem) (H : Here G)
theorem tag (o w i j x) : QP (H.tag o w i j x) := QP.map (prfAt ..)
theorem arc (o i j) : QP (H.arc o i j) := by
  unfold Here.arc
  repeat' first
    | with_reducible_and_instances first
      | exact SP.pure trivial | exact SP.halt _ | exact SP.need .. | apply SP.query | exact gAt .. | exact prfAt ..
      | apply SP.then | apply QP.map | apply QP.seq | apply QP.mapM | apply QP.each | apply QP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem entry (b f) : QP (H.entry b f) := by
  unfold Here.entry
  repeat' first
    | with_reducible_and_instances first
      | exact SP.pure trivial | exact SP.halt _ | exact SP.need .. | apply SP.query | exact gAt ..
      | apply SP.then | apply QP.map | apply QP.seq | apply QP.mapM | apply QP.each | apply QP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem spoiled (x) : QP (H.spoiled x) := by
  unfold Here.spoiled
  repeat' first
    | with_reducible_and_instances first
      | exact SP.pure trivial | exact SP.halt _ | exact SP.need .. | apply SP.query | exact tag ..
      | apply SP.then | apply QP.map | apply QP.seq | apply QP.mapM | apply QP.each | apply QP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem keyed (x) : SP (fun H' => H'.l = H.l ∧ H'.seeds = H.seeds ∧ H'.sent = H.sent ∧ ∀ j, (H'.runs j).length ≤ 64) (H.keyed K x) := by
  unfold Here.keyed
  have last (keys : Party G → Bytes) (f : Party G → List Bytes) : SP (fun runs => ∀ j, ((runs.lookup j).getD []).length ≤ 64)
      ((H.l.task.partners H.l.party).mapM fun j => (j, ·.read 0 64) <$> MoulinMajorityFull.prfAt (keys j) "run" (f j)) :=
    (SP.mapM (P := fun _ y => y.2.length ≤ 64) fun a _ => SP.map (prfAt ..) fun _ _ => (read_length ..).le).mono fun v u j => by
      generalize H.l.task.partners H.l.party = l at u
      induction u with
      | nil => exact Nat.zero_le _
      | cons a _ ih => rw [List.lookup]; split; exacts [a, ih]
  dsimp only
  split
  all_goals
    refine SP.then ?_ fun y => SP.then ?_ fun got => (last _ _).bind fun _ u => .pure ⟨rfl, rfl, rfl, u⟩
  all_goals
    repeat' first
      | with_reducible_and_instances first
        | exact SP.pure trivial | exact SP.halt _ | exact SP.need .. | apply SP.query | exact hashAt .. | exact prfAt ..
        | apply SP.then | apply QP.map | apply QP.seq | apply QP.mapM | apply QP.each | apply QP.filterM
      | exact trivial | intro _ | split | dsimp only

variable {H} (hG : G.Ok)
include hG
theorem entry_le (h : Trim H) (b : Message G) {f : MoulinMajority.Field G} (lean : Lean H.l.task f) (w : H.l.attempts ≠ 0 → Signed f) :
    SP (·.length ≤ cap f) (H.entry b f) := by
  have held (a : ¬ Signed f) := h.held (by_contra fun z => a (w z))
  cases f with
  | nonces => exact .pure ((held id).1.trans (show _ ≤ 220000000 by decide))
  | ciphertexts s s' =>
    refine .pure ((flatMap_le (held id).2.2.2.1).trans ?_)
    have : (s'.erase H.l.party).length ≤ 256 := List.length_erase_le.trans lean
    show 1568 * (s'.erase H.l.party).length ≤ 220000000; omega
  | deal d =>
    refine .pure ((flatMap_le fun j => (Byte.pack_length ..).trans_le lean).trans ?_)
    have : (Field.targets H.l.task H.l.party (.deal d)).length ≤ 128 := (List.length_filter_le ..).trans (parties_le hG h.ok d)
    cases d <;> simp only [cap, if_true, if_false, Bool.false_eq_true] <;> omega
  | octets s =>
    obtain ⟨-, a, u, -⟩ := held id
    unfold Here.entry
    rcases H.l.n with _ | _ | n
    · exact (reads (fun _ => gAt ..) 192).map fun _ e => e.trans (by rw [List.length_zipIdx, cap]; omega; nofun)
    · have := partners_le hG h.ok H.l.party
      exact (reads (fun _ => gAt ..) 192).map fun _ e => e.trans (by rw [cap]; omega; nofun)
    · refine .pure ?_
      have e : ((H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []) =
          ((H.l.audited.sort (· ≤ ·)).filter (· < 64)).flatMap fun c => H.seeds.getD c [] := by
        generalize H.l.audited.sort (· ≤ ·) = l
        induction l with
        | nil => rfl
        | cons c l ih =>
          by_cases z : c < 64
          · simp only [List.flatMap_cons, List.filter_cons, z, decide_true, if_true, ih]
          · simp only [List.flatMap_cons, List.filter_cons, z, decide_false, ih, List.getD_eq_default _ _ (show H.seeds.length ≤ c by omega)]
            rfl
      have len : ((H.l.audited.sort (· ≤ ·)).filter (· < 64)).length ≤ 64 :=
        (List.Subperm.length_le (List.subperm_of_subset ((sort_nodup _ _).filter _) (l₂ := List.range 64)
          fun c m => List.mem_range.2 (by simpa using (List.mem_filter.1 m).2))).trans (by simp)
      refine e ▸ (flatMap_le (n := 64) fun c => ?_).trans (by rw [cap]; omega; nofun)
      rw [List.getD_eq_getElem?_getD]
      cases z : H.seeds[c]? with
      | none => exact Nat.zero_le _
      | some y => exact u y (List.mem_of_getElem? z)
  | echo w s s' x more =>
    refine .pure ((Byte.pack_length ..).trans_le (le_trans ?_ (lean.1.trans (show _ ≤ 220000000 by decide))))
    rw [Field.entry]; split_ifs <;> simp [Form.size]
  | sum | toCoordinator | batched | list => exact .pure ((Byte.pack_length ..).trans_le (le_trans lean (show _ ≤ 220000000 by decide)))
  | word | image | clear => exact .pure ((Byte.pack_length ..).trans_le (Nat.zero_le _))
  | packed n => exact .pure (packed_le hG h.ok lean H.l.party n b)
theorem message (h : Set H) (b : Message G) : SP (·.length < 2 ^ 32) (H.message b) := by
  obtain ⟨len, sum, lean⟩ := fields_lean hG h.1.ok h.1.attempts h.1.live h.2
  unfold Here.message
  refine (SP.mapM (P := fun f y => y.length ≤ cap f + 8192) fun f hf => ?_).map fun v u => ?_
  · obtain ⟨a, w⟩ := lean f (List.mem_filter.1 hf).1
    refine (entry_le hG h.1 b a w).bind fun x e => ?_
    have tags (w : String) (y : Party G → Bytes) (few : (f.targets H.l.task H.l.party).length ≤ 256) :
        SP (·.length ≤ cap f + 8192) ((x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)) :=
      (reads (fun _ => prfAt ..) 32).map fun _ u => by rw [List.length_append]; omega
    have bare : SP (·.length ≤ cap f + 8192) (pure x : Prg Bytes) := .pure (e.trans (Nat.le_add_right ..))
    cases f with
    | echo => dsimp only; split; exacts [bare, tags _ _ (List.length_erase_le.trans a.2)]
    | batched => dsimp only; split; exacts [bare, tags _ _ (List.length_erase_le.trans ((olds_le hG h.1.ok).trans (by decide)))]
    | _ => exact bare
  · have := flatten_le (c := fun f => cap f + 8192) u
    have sub := List.filter_sublist (l := H.l.fields) (p := fun f => decide (H.l.party ∈ f.senders H.l.task))
    have s1 := (sub.map cap).sum_le_sum fun _ _ => Nat.zero_le _
    have s2 := sub.length_le
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul] at this
    omega
end Refine.MoulinMajorityFull.Short
