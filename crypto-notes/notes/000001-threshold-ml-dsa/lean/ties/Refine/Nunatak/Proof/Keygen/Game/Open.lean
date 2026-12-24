import Refine.Nunatak.Proof.Keygen.Game.Stops
import Refine.Nunatak.Proof.Keygen.Game.Heads
import Refine.Nunatak.Proof.Keygen.HonestLink
/-! # The input that the link opens and the input of the model lead to one step -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Finset Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable {H : Hashes} {own : Bytes} {st : State H} {box : Outbox field (kem H)} {r : ℕ}
variable (H) in
/-- The plain bytes of a message w from j, and the test of its tag. -/
def plainIn (st : State H) (r : ℕ) (j : Party) (w : Bytes) : Bytes := padded H st r j st.me (w.drop (w.length - 32)) (w.take (w.length - 32))
variable (H own) in
def Holding (st : State H) (r : ℕ) (j : Party) (w : Bytes) : Prop :=
  w.drop (w.length - 32) = tagOn H st r j st.me (prefixOf H own st r j (plainIn H st r j w) ++ plainIn H st r j w)
/-- The input of the messages w at stage r + 1. -/
def inputOf (r : ℕ) (w : Party → Bytes) : Bytes := .ofNat 256 (r + 1) :: (List.finRange 3).flatMap w
theorem opened_parts (s : st.stage = r + 1) (l : r ≤ 8) {w : Party → Bytes} (len : ∀ j, (w j).length = messageLength st.roles r j st.me) :
    opened H own st (inputOf r w) = if r < 2 then .ok w else if ∀ j, 0 < messageLength st.roles r j st.me → Holding H own st r j (w j)
      then .ok fun j => plainIn H st r j (w j) else .error .Mac := by
  have m (j : Party) : ((inputOf r w).drop (1 + ∑ k with k < j, messageLength st.roles r k st.me)).take
      (messageLength st.roles r j st.me) = w j := by
    rw [inputOf, Nat.add_comm 1, List.drop_succ_cons, Honest.part_flat _ _ len]
  have h : ((inputOf r w).head?.map Fin.val) = some (r + 1) := by
    simp only [inputOf, List.head?_cons, Option.map_some, Fin.val_ofNat]; congr 1; omega
  have n : (inputOf r w).length = 1 + ∑ j, messageLength st.roles r j st.me := by
    rw [inputOf, List.length_cons, Honest.length_flat _ _ len, Nat.add_comm]
  unfold opened openWith Holding plainIn
  simp only [s, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, m, h, n, ne_eq, not_true_eq_false, len]
theorem opened_nil (s : st.stage ≠ 0) : opened H own st [] = .error .Order := by
  unfold opened openWith; simp [s]
theorem opened_zero (s : st.stage = 0) : opened H own st [] = .ok fun _ => [] := by
  unfold opened openWith; simp [s]
theorem opened_long (s : st.stage = r + 1) {w : Party → Bytes} {c : Party} (x : (w c).length ≠ messageLength st.roles r c st.me)
    (len : ∀ j ≠ c, (w j).length = messageLength st.roles r j st.me) : ∃ e, opened H own st (inputOf r w) = .error e := by
  have n : (inputOf r w).length ≠ 1 + ∑ j, messageLength st.roles r j st.me := by
    rw [inputOf, List.length_cons, Honest.length_flat _ _ fun _ => rfl, Nat.add_comm, ← add_sum_erase _ _ (mem_univ c),
      ← add_sum_erase _ _ (mem_univ c), sum_congr rfl fun j m => len j (ne_of_mem_erase m)]
    omega
  unfold opened openWith
  simp only [s, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_pos n]
  split <;> exact ⟨_, rfl⟩
/-- The step on bytes, without the kind of abort. -/
theorem next_ok {x early parts} (e : opened H own st x = .ok parts) :
    (next H own st early x).toOption = run H own (st.step noExt expandA (inbox H own st parts)) := by
  unfold next
  rw [e]
  show Except.toOption (match run H own (st.step noExt expandA (inbox H own st parts)) with
    | some o => pure o | none => throw (refusal H own st early parts)) = _
  split <;> rename_i h <;> rw [h] <;> rfl
theorem next_error {x early e} (h : opened H own st x = .error e) : (next H own st early x).toOption = none := by
  unfold next; rw [h]; rfl
theorem message_long (two : 2 ≤ r) {j} (d : bodyLength st.roles r j st.me ≠ 0) :
    messageLength st.roles r j st.me = bodyLength st.roles r j st.me + 32 := if_pos ⟨two, by omega⟩
theorem padded_length (i j tag x) : (padded H st r i j tag x).length = x.length := List.length_mapIdx
variable {w : Party → Bytes} {j : Party}
theorem stops (s : st.stage = r + 1) (two : 2 ≤ r) (z : j ≠ st.me) (d : bodyLength st.roles r j st.me ≠ 0)
    (x : ¬ Wanted own st box r j) : run H own (st.step noExt expandA box) = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => x ((full_step s two e j z).2 d)
/-- The body that the plain bytes name. -/
abbrev bodyIn (st : State H) (r : ℕ) (j : Party) (w : Bytes) : Body field :=
  (readBody st.roles r j st.me (plainIn H st r j w)).getD (.rho 0)
variable (own) in
abbrev wantOf (st : State H) (r : ℕ) (j : Party) (b : Body field) : Option Heads :=
  heads own (st.keep r j b) (st.roles.symm j) (finalOf r (st.roles.symm j) st.role)
theorem inbox_at (s : st.stage = r + 1) (two : 2 ≤ r) (z : j ≠ st.me) (d : bodyLength st.roles r j st.me ≠ 0) :
    inbox H own st (fun j => plainIn H st r j (w j)) j =
      some (.body ((wantOf own st r j (bodyIn st r j (w j))).getD (none, none)) (bodyIn st r j (w j))) := by
  have e : st.stage - 1 = r := by omega
  rw [inbox_eq (by omega), if_neg z, e, if_neg d, run_headsFrom, bodyAt, e]
  rfl
theorem plain_length (two : 2 ≤ r) (d : bodyLength st.roles r j st.me ≠ 0) {x : Bytes}
    (len : x.length = messageLength st.roles r j st.me) : (plainIn H st r j x).length = bodyLength st.roles r j st.me := by
  rw [plainIn, padded_length, List.length_take, len, message_long two d]; omega
variable (H) in
/-- The bytes of the message with the heads hd and the body b, from the party in the state st' to j. -/
def wire (st' : State H) (r : ℕ) (j : Party) (m : Msg field (kem H)) : Bytes :=
  padded H st' r st'.me j (tagOn H st' r st'.me j (headBytes H m ++ msgBytes H m)) (msgBytes H m) ++
    tagOn H st' r st'.me j (headBytes H m ++ msgBytes H m)
theorem tagOn_length (i j x) : (tagOn H st r i j x).length = 32 := List.length_ofFn
variable (H own) in
/-- The message that the bytes x from j carry in the byte game, or none if they are refused. -/
def unwrapOn (st : State H) (r : ℕ) (j : Party) (x : Bytes) : Option (Msg field (kem H)) :=
  if x.length = bodyLength st.roles r j st.me + 32 then (readBody st.roles r j st.me (plainIn H st r j x)).bind fun b =>
    (wantOf own st r j b).bind fun hd => if x.drop (x.length - 32) = tagOn H st r j st.me (headBytes H (.body hd b) ++
      plainIn H st r j x) then some (.body hd b) else none else none
variable (H own) in
def arriveOn (st : State H) (r : ℕ) (j : Party) (o : Option Bytes) : Option (Option (Msg field (kem H))) :=
  o.elim (some none) fun x => (unwrapOn H own st r j x).map some
/-- What arrives from j is the message in the crate's input, or both sides stop. -/
theorem arrive_cases (s : st.stage = r + 1) (two : 2 ≤ r) (z : j ≠ st.me) (len : (w j).length = messageLength st.roles r j st.me) :
    let a := arriveOn H own st r j (if messageLength st.roles r j st.me = 0 then none else some (w j))
    let plain := inbox H own st fun j => plainIn H st r j (w j)
    a = some (plain j) ∧ (0 < messageLength st.roles r j st.me → Holding H own st r j (w j)) ∨ a = none ∧
      (0 < messageLength st.roles r j st.me ∧ ¬ Holding H own st r j (w j) ∨ run H own (st.step noExt expandA plain) = none) := by
  intro a plain
  by_cases d : bodyLength st.roles r j st.me = 0
  · have e : messageLength st.roles r j st.me = 0 := by rw [messageLength, d]; simp
    refine .inl ⟨?_, fun x => by omega⟩
    simp only [a, plain, if_pos e, arriveOn, Option.elim, inbox_eq (show 3 ≤ st.stage by omega), s, Nat.add_sub_cancel, if_pos d,
      ite_self]
  have long := message_long two d
  have i : plain j = _ := inbox_at s two z d
  have p := fun hd e => prefix_eq (H := H) (own := own) (hd := hd) z two (plain_length two d len) (by omega) e
  simp only [a, if_neg (show ¬ messageLength st.roles r j st.me = 0 by omega), arriveOn, Option.elim, unwrapOn, if_pos (len.trans long)]
  unfold bodyIn at i
  rcases e : readBody st.roles r j st.me (plainIn H st r j (w j)) with _ | b <;> rw [e] at i p
  · exact .inr ⟨rfl, .inr (junk_stops s two z d e i)⟩
  rcases k : wantOf own st r j b with _ | hd
  · refine .inr ⟨by simp [k], .inr (stops s two z d ?_)⟩
    rintro ⟨hd, b', m, x⟩
    cases i.symm.trans m
    cases k.symm.trans x
  have p := p hd ((run_headsFrom r j).trans k) b
  by_cases t : Holding H own st r j (w j)
  · refine .inl ⟨?_, fun _ => t⟩
    unfold Holding at t
    rw [i, Option.bind_some, k, Option.bind_some, ← p, if_pos t, Option.getD_some, k]; rfl
  · refine .inr ⟨?_, .inl ⟨by omega, t⟩⟩
    unfold Holding at t
    rw [Option.bind_some, k, Option.bind_some, ← p, if_neg t]; rfl
theorem split_input {z : Bytes} (l : r ≤ 8) (len : Party → ℕ) (h : z.head?.map Fin.val = some (r + 1)) (n : z.length = 1 + ∑ j, len j) :
    let w (j : Party) := (z.drop (1 + ∑ k with k < j, len k)).take (len j)
    z = inputOf r w ∧ ∀ j, (w j).length = len j := by
  intro w
  obtain ⟨a, y, rfl⟩ := List.exists_cons_of_length_pos (l := z) (by omega)
  have n : y.length = len 0 + len 1 + len 2 := by simpa [Fin.sum_univ_three, Nat.add_comm 1] using n
  have e₀ : w 0 = y.take (len 0) := by simp [w]
  have e₁ : w 1 = (y.drop (len 0)).take (len 1) := by
    simp only [w, show Finset.univ.filter (· < (1 : Fin 3)) = {0} by decide, Nat.add_comm 1, List.drop_succ_cons, Finset.sum_singleton]
  have e₂ : w 2 = y.drop (len 0 + len 1) := by
    simp only [w, show Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} by decide, Nat.add_comm 1, List.drop_succ_cons]
    rw [Finset.sum_pair (by decide), List.take_of_length_le (by rw [List.length_drop]; omega)]
  refine ⟨?_, fun j => ?_⟩
  · rw [inputOf, Honest.flat3, e₀, e₁, e₂, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    congr 1
    exact Fin.ext ((Option.some.inj h).trans (by rw [Fin.val_ofNat]; omega))
  · fin_cases j
    · exact (congrArg _ e₀).trans (by rw [List.length_take]; simp; omega)
    · exact (congrArg _ e₁).trans (by rw [List.length_take, List.length_drop]; simp; omega)
    · exact (congrArg _ e₂).trans (by rw [List.length_drop]; simp; omega)
/-- **One step from round 3 on**: on the bytes z, the crate's step is the step on what arrives in the byte game. -/
theorem late_step (s : st.stage = r + 1) (two : 2 ≤ r) (l : r ≤ 8) {c : Party} (hc : st.me ≠ c) (z early : Bytes) :
    (next H own st early z).toOption = ((arriveOn H own st r c (senders st.roles r st.me z c)).bind fun a =>
      (arriveOn H own st r (third st.me c) (senders st.roles r st.me z (third st.me c))).map fun b =>
        Engine.Keygen.Wire.pairUp c st.me a b).bind fun box => run H own (st.step noExt expandA box) := by
  unfold senders
  dsimp only
  split <;> rename_i k
  swap
  · have ⟨e, o⟩ : ∃ e, opened H own st z = .error e := by
      unfold opened openWith
      simp only [s, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      split
      · exact ⟨_, rfl⟩
      · rw [if_pos fun n => k ⟨not_not.1 ‹_›, n⟩]; exact ⟨_, rfl⟩
    rw [next_error o]
    simp [arriveOn, unwrapOn]
  obtain ⟨e, len⟩ := split_input l _ k.1 k.2
  obtain ⟨w, hw⟩ : ∃ w : Party → Bytes, ∀ j, (z.drop (1 + ∑ k with k < j, messageLength st.roles r k st.me)).take
    (messageLength st.roles r j st.me) = w j := ⟨_, fun _ => rfl⟩
  simp only [hw] at e len ⊢
  have o := opened_parts (own := own) s l len
  rw [if_neg (by omega), ← e] at o
  obtain ⟨n₁, n₂, -⟩ := third_ne hc
  have stop {j} (p : 0 < messageLength st.roles r j st.me ∧ ¬ Holding H own st r j (w j) ∨
      run H own (st.step noExt expandA (inbox H own st fun j => plainIn H st r j (w j))) = none) :
      (next H own st early z).toOption = none := by
    split at o
    · rename_i t
      rw [next_ok o]
      exact p.resolve_left fun y => y.2 (t j y.1)
    · exact next_error o
  rcases arrive_cases (own := own) s two hc.symm (len c) with ⟨a, p⟩ | ⟨a, p⟩
  swap
  · rw [stop p, a]; rfl
  rcases arrive_cases (own := own) s two n₁ (len _) with ⟨a', p'⟩ | ⟨a', p'⟩
  swap
  · rw [stop p', a, a']; rfl
  have me (j) (x : j ≠ c) (y : j ≠ third st.me c) : j = st.me := (honest_cases hc x).resolve_right y
  rw [if_pos fun j d => by
    by_cases x : j = c
    · exact x ▸ p (x ▸ d)
    by_cases y : j = third st.me c
    · exact y ▸ p' (y ▸ d)
    · simp [me j x y, messageLength, bodyLength] at d] at o
  rw [next_ok o, a, a']
  refine congrArg (fun box => run H own (st.step noExt expandA box)) (funext fun j => ?_)
  show _ = if j = c then _ else if j = third st.me c then _ else none
  split
  · rw [‹j = c›]
  split
  · rw [‹j = third st.me c›]
  · rw [me j ‹_› ‹_›, inbox, if_pos rfl]

end Refine.Nunatak.Keygen.Game
