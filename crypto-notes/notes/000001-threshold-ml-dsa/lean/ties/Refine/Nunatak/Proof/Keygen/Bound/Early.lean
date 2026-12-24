import Refine.Nunatak.Statement.KeygenBound
import Refine.Nunatak.Proof.Keygen.Game.Inv
/-! # Rounds 1 and 2 on bytes: the crate's step is the step on what the relay gives -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (senders inputOf honest_cases)
open Engine.Keygen.Wire (pairUp)
open Engine.Keygen.Bind (helloOf)

variable {H : Hashes} {own : Bytes} {st : State H} {c i : Party} {ρ : Roles}
variable (H own) in
/-- The broadcast of round 0 that the bytes x of party j give party i. -/
def hello (ρ : Roles) (j i : Party) (x : Bytes) : Msg field (kem H) :=
  if x.length ≠ messageLength ρ 0 j i ∨ KeyRefused H own j i x then .cts [] else .hello (read32 x, blocksAt x 32 (2 - j.val))
theorem first_step (me : st.me = i) (ro : st.roles = ρ) (s : st.stage = 1) (z : i ≠ c) (x early : Bytes) :
    (next H own st early x).toOption = run H own (st.step noExt expandA (pairUp c i
      (some (hello H own ρ c i ((senders ρ 0 i x c).getD [])))
      ((helloOf (some (hello H own ρ (third i c) i ((senders ρ 0 i x (third i c)).getD [])))).map .hello))) := by
  subst me ro
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne z
  have pos (j) (a : j ≠ st.me) : messageLength st.roles 0 j st.me ≠ 0 := by simp [messageLength, bodyLength, a]
  unfold senders
  dsimp only
  split <;> rename_i k
  swap
  · have ⟨e, o⟩ : ∃ e, opened H own st x = .error e := by
      unfold opened openWith
      simp only [s, Nat.one_ne_zero, if_false, Nat.sub_self]
      split
      · exact ⟨_, rfl⟩
      · rw [if_pos fun n => k ⟨not_not.1 ‹_›, n⟩]; exact ⟨_, rfl⟩
    rw [Game.next_error o, Game.junk (r := 0) s z.symm (by omega)]
    rw [pairUp, if_pos rfl, hello, if_pos (.inl (pos c z.symm).symm), if_neg (by omega)]
  obtain ⟨e, len⟩ := Game.split_input (r := 0) (by omega) _ k.1 k.2
  obtain ⟨w, hw⟩ : ∃ w : Party → Bytes, ∀ j, (x.drop (1 + ∑ k with k < j, messageLength st.roles 0 k st.me)).take
    (messageLength st.roles 0 j st.me) = w j := ⟨_, fun _ => rfl⟩
  simp only [hw] at e len ⊢
  have o := Game.opened_parts (own := own) (r := 0) s (by omega) len
  rw [if_pos (by omega), ← e] at o
  rw [Game.next_ok o, if_neg (pos c z.symm), if_neg (pos _ n₁), Option.getD_some, Option.getD_some]
  have box (j) (a : j ≠ st.me) : inbox H own st w j = some (hello H own st.roles j st.me (w j)) := by
    rw [Game.inbox_early (r := 0) s a (by omega), if_pos rfl, hello]
    simp only [len j, ne_eq, not_true_eq_false, false_or]
  by_cases r : KeyRefused H own (third st.me c) st.me (w (third st.me c))
  · rw [Game.junk (r := 0) s n₁ (by omega) ((box _ n₁).trans (by rw [hello, if_pos (.inr r), if_neg (by omega)])),
      Game.absent (r := 0) s n₁ (by omega)]
    rw [pairUp, if_neg n₂, if_pos rfl, hello, if_pos (.inr r)]; rfl
  refine congrArg (fun b => run H own (st.step noExt expandA b)) (funext fun j => ?_)
  unfold pairUp
  split
  · rw [‹j = c›, box c z.symm]
  split
  · rw [‹j = third st.me c›, box _ n₁, hello, if_neg (by simp [len, r])]; rfl
  · rw [show j = st.me from (honest_cases z ‹_›).resolve_right ‹_›, inbox, if_pos rfl]
theorem head_length (p : Party) {d : Bytes} (l : d.length = 64) : (headOf p d).length = 85 := by
  simp [headOf, l]; rfl
theorem label_length (p : Party) : (ascii "nunatak/keygen-bound" ++ [Fin.ofNat 256 p]).length = 21 := rfl
theorem read_head {p : Party} {d : Str64} {x : Bytes} (e : x.take 85 = headOf p (str64 d)) : 85 ≤ x.length ∧
    x.take 21 = ascii "nunatak/keygen-bound" ++ [.ofNat 256 p] ∧ read64 (x.drop 21) = d := by
  have l := congrArg List.length e
  rw [head_length p (str64_length d), List.length_take] at l
  have x' : x = (ascii "nunatak/keygen-bound" ++ [.ofNat 256 p]) ++ (str64 d ++ x.drop 85) := by
    rw [← List.append_assoc]; exact (List.take_append_drop 85 x).symm.trans (congrArg (· ++ _) e)
  refine ⟨by omega, ?_, ?_⟩
  · rw [x', List.take_left' (label_length p)]
  · rw [x', List.drop_left' (label_length p), read64_str64]
theorem head_read {p : Party} {x : Bytes} (l : 85 ≤ x.length) (e : x.take 21 = ascii "nunatak/keygen-bound" ++ [.ofNat 256 p]) :
    x.take 85 = headOf p (str64 (read64 (x.drop 21))) := by
  rw [headOf, ← e, str64_read64 (by rw [List.length_drop]; omega)]
  exact List.take_add (i := 21) (j := 64)
theorem named_ok {p : Party} {n : ℕ} {d x : Bytes} : named p n d x = .ok () ↔ x.length = 85 + n ∧ x.take 85 = headOf p d := by
  unfold named
  split
  · simp [*]
  · split <;> simp_all
/-- The test of both replies, with x the corrupt party's and y the other honest party's. -/
theorem unbound_eq (z : i ≠ c) (d x y : Bytes) : (unbound i d (if lower i = c then x else y) (if lower i = c then y else x)).toOption =
    if (x.length = 85 + c.val * 1568 ∧ x.take 85 = headOf c d) ∧ y.length = 85 + (third i c).val * 1568 ∧ y.take 85 = headOf (third i c) d
    then some (.ofNat 256 (1 + 1) :: (List.finRange 3).flatMap fun j =>
      if j = c then x.drop 85 else if j = third i c then y.drop 85 else []) else none := by
  have both (p q : Party) (a b : Bytes) (u : Bytes) : (do named p (p.val * 1568) d a; named q (q.val * 1568) d b; pure u : Except _ _).toOption =
      if (a.length = 85 + p.val * 1568 ∧ a.take 85 = headOf p d) ∧ b.length = 85 + q.val * 1568 ∧ b.take 85 = headOf q d then some u
      else none := by
    simp only [← named_ok]
    rcases named p _ d a with _ | _ <;> rcases named q _ d b with _ | _ <;> simp [Except.toOption, Bind.bind, Except.bind, pure, Except.pure]
  unfold unbound
  rw [both]
  by_cases l : lower i = c
  · have h : higher i = third i c := by revert i c; decide
    simp only [l, h, if_true]
    refine if_congr .rfl (congrArg some (congrArg _ ?_)) rfl
    clear both
    rw [Honest.flat3]
    fin_cases i <;> fin_cases c <;> first | exact absurd l (by decide) | simp +decide
  · have h : higher i = c ∧ lower i = third i c := by revert i c; decide
    rw [if_neg l, if_neg l, h.1, h.2]
    refine if_congr and_comm (congrArg some (congrArg _ ?_)) rfl
    clear both
    rw [Honest.flat3]
    fin_cases i <;> fin_cases c <;> first | exact absurd rfl z | exact absurd (by decide) l | simp +decide
theorem toOption_bind {ε α β : Type} (a : Except ε α) (f : α → Except ε β) :
    (a >>= f).toOption = a.toOption.bind fun v => (f v).toOption := by cases a <;> rfl
theorem cts_length (ρ : Roles) {p q : Party} (n : p ≠ q) : messageLength ρ 1 p q = p.val * 1568 := by
  simp [messageLength, bodyLength, n]
/-- Round 2 on the corrupt party's reply x and the other honest party's reply y, which holds the digest g and the message m. -/
theorem second_step (me : st.me = i) (ro : st.roles = ρ) (s : st.stage = 2) (z : i ≠ c) (D : Str64) (x : Bytes) {y : Option Bytes}
    {g : Option Str64} {m : Option (Msg field (kem H))}
    (hy : y.elim (g = none) fun y => ∃ e ∈ g, y.take 85 = headOf (third i c) (str64 e) ∧ (y.drop 85).length = (third i c).val * 1568 ∧
      m = some (.cts (blocksAt (y.drop 85) 0 (third i c).val))) (early : Bytes) :
    (unbound i (str64 D) (if lower i = c then x else y.getD []) (if lower i = c then y.getD [] else x) >>=
      next H own st early).toOption =
    (if D = read64 (x.drop 21) ∧ g = some (read64 (x.drop 21)) then some (pairUp c i (some (
      if 85 ≤ x.length ∧ x.take 21 = ascii "nunatak/keygen-bound" ++ [.ofNat 256 c] then
        (if (x.drop 85).length = messageLength ρ 1 c i then .cts (blocksAt (x.drop 85) 0 c.val) else .hello default)
      else .hello default)) m) else none).bind fun box => run H own (st.step noExt expandA box) := by
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne z
  rw [toOption_bind, unbound_eq z]
  rcases y with _ | y
  · rw [if_neg fun k => by simpa using k.2.1, if_neg fun k => by rw [show g = none from hy] at k; exact nomatch k.2]; rfl
  obtain ⟨e, rfl, hy, ly, rfl⟩ := hy
  have long := (read_head hy).1
  rw [Option.getD_some]
  by_cases k : D = read64 (x.drop 21) ∧ some e = some (read64 (x.drop 21))
  swap
  · rw [if_neg k, if_neg fun a => k ?_]
    · rfl
    have := (read_head a.1.2).2.2
    exact ⟨this.symm, congrArg some ((read_head hy).2.2.symm.trans ((read_head a.2.2).2.2.trans this.symm))⟩
  obtain ⟨rfl, k'⟩ := k
  obtain rfl := Option.some.inj k'
  rw [if_pos (And.intro rfl rfl), Option.bind_some]
  by_cases a : x.length = 85 + c.val * 1568 ∧ x.take 85 = headOf c (str64 (read64 (x.drop 21)))
  · rw [if_pos ⟨a, by rw [List.length_drop] at ly; omega, hy⟩, Option.bind_some]
    refine Game.early_step (r := 1) me ro s (by omega) z (ly.trans (cts_length ρ n₁).symm) nofun ?_ ?_ ?_ early
    · rw [pairUp, if_neg n₂, if_pos rfl, if_neg (by omega)]
    · rw [pairUp, if_neg z, if_neg n₁.symm]
    · rw [pairUp, if_pos rfl, if_pos ⟨(read_head a.2).1, (read_head a.2).2.1⟩, if_neg (by omega : ¬ 1 = 0), if_pos rfl]
  · rw [if_neg fun b => a b.1, Option.bind_none, Game.junk (r := 1) s (z.symm.trans_eq me.symm) (by omega)]
    rw [pairUp, if_pos rfl, if_pos rfl]
    split
    · rename_i b
      rw [if_neg fun l => a ⟨?_, head_read b.1 b.2⟩]
      rw [List.length_drop, cts_length ρ z.symm] at l
      omega
    · rfl

end Refine.Nunatak.Keygen.Bound
