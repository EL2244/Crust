import Refine.Aggregate.Proof.Rounds.MathClimb
import Refine.Aggregate.Proof.Rounds.WordsWords
open Refine.Aggregate Refine.Aggregate.Rounds

namespace Aggregate.Reader
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (E2)

def _root_.Refine.Aggregate.Left (n : ℕ) (t : Tx) : Prop := (t.link.fresh ∧ n ≤ 102) ∨ (¬ t.link.fresh ∧ t.link.read + n ≤ 110)

variable {t t' : Tx} {n m : ℕ} {g : Cell Srt → Val}

theorem _root_.Refine.Aggregate.Left.mono (h : Left n t) (hm : m ≤ n) : Left m t :=
  h.imp (fun x => ⟨x.1, by omega⟩) fun x => ⟨x.1, by omega⟩
theorem _root_.Refine.Aggregate.left_fresh (h : t.link.fresh) : Left 102 t := .inl ⟨h, le_rfl⟩
theorem _root_.Refine.Aggregate.Left.read_lt (h : Left (n + 1) t) (hf : ¬ t.link.fresh) : t.link.read < 110 := by
  rcases h with h | h
  · exact (hf h.1).elim
  · omega
theorem _root_.Refine.Aggregate.left_drew (t : Tx) (u : Val) (h : m + n ≤ 102) : Left n (t.drew u m) :=
  .inr ⟨not_fresh_drew t u m, by show 8 + m + n ≤ 110; omega⟩
theorem _root_.Refine.Aggregate.Left.more (h : Left (m + n) t) (hf : ¬ t.link.fresh) : Left n (t.more m) := by
  rcases h with h | h
  · exact (hf h.1).elim
  · exact .inr ⟨hf, by show t.link.read + m + n ≤ 110; omega⟩
theorem _root_.Refine.Aggregate.Left.pull {C : Type} (d : Decode C) (h : Left (d.w + n) t) (g) :
    ∃ x t', (pull d).on g t = some (x, t') ∧ Left n t' := by
  by_cases hf : t.link.fresh
  · have hn : d.w + n ≤ 102 := h.elim (·.2) fun x => (x.1 hf).elim
    by_cases h0 : d.w = 0
    · refine ⟨rd d (pt []), t, ?_, h.mono (by omega)⟩
      rw [_root_.Refine.Aggregate.pull, via, h0]; rfl
    · exact ⟨_, _, on_pull_fresh d hf (by omega) (by omega) g, left_drew _ _ hn⟩
  · exact ⟨_, _, on_pull_open d hf (h.elim (fun x => (hf x.1).elim) fun x => by omega) g, h.more hf⟩
theorem _root_.Refine.Aggregate.left_pull {C : Type} {d : Decode C} {x : C} (e : (pull d).on g t = some (x, t')) (h : Left (d.w + n) t) :
    Left n t' := by
  obtain ⟨_, _, e', h'⟩ := h.pull d g
  cases e.symm.trans e'
  exact h'
theorem _root_.Refine.Aggregate.left_word {x : Word} (e : Ref.word.on g t = some (x, t')) (h : Left (1 + n) t) : Left n t' :=
  left_pull (d := Decode.word) (by rwa [pull_word]) h
theorem _root_.Refine.Aggregate.left_chal {x : E2} (e : Ref.chal.on g t = some (x, t')) (h : Left (2 + n) t) : Left n t' :=
  left_pull (d := Decode.elem e2) (by rwa [pull_elem]) h
theorem _root_.Refine.Aggregate.left_chals {x : List E2} (e : (Ref.chals m).on g t = some (x, t')) (h : Left (2 * m + n) t) : Left n t' := by
  rw [chals_eq, Act.on_bind] at e
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 e
  cases h2
  exact left_pull (x := y.1) h1 (by rwa [w_reads])
theorem _root_.Refine.Aggregate.left_grind {gv : ℕ} {u : Unit} (hg : gv ≠ 0) (e : (Ref.grind gv).on g t = some (u, t')) : Left 101 t' := by
  rw [on_grind hg] at e
  split at e <;> cases e
  exact left_drew _ _ le_rfl

noncomputable def Link.due (l : Link) : ℕ := if l.fresh then 1 else 0

structure Tx.Within (s : ℕ) (t : Tx) : Prop where
  rounds : t.link.count + t.link.due + t.rest.length + 64 * t.block.length ≤ 65535 + t.taken
  taken : t.taken ≤ 64 * t.block.length
  msg : t.link.msg.length + t.rest.length + s ≤ Nw
  rest : t.rest.length + 2 ≤ Nw
abbrev Tx.Fits (t : Tx) : Prop := t.Within 2

variable {s : ℕ}

theorem _root_.Refine.Aggregate.due_le (l : Link) : l.due ≤ 1 := by unfold Link.due; split <;> omega
theorem _root_.Refine.Aggregate.due_fresh {l : Link} (h : l.fresh) : l.due = 1 := if_pos h
theorem _root_.Refine.Aggregate.due_open {l : Link} (h : ¬ l.fresh) : l.due = 0 := if_neg h

theorem Tx.Within.msg_le (h : t.Within s) : t.link.msg.length ≤ Nw := by have := h.msg; omega
theorem Tx.Within.count_lt (h : t.Within s) (hf : t.link.fresh) : t.link.count + 1 < 2 ^ 16 := by
  have := h.rounds; have := h.taken; have := due_fresh hf; omega
theorem _root_.Refine.Aggregate.next_num {l : Link} (h : l.count < 2 ^ 16) : l.next.num.val = l.count := by
  unfold Link.count at h ⊢
  unfold Link.next
  cases e : l.past with
  | none => rfl
  | some ch =>
    rw [e] at h
    exact Nat.mod_eq_of_lt h
theorem Tx.Within.next_num (h : t.Within s) (hf : t.link.fresh) : t.link.next.num.val = t.link.count :=
  _root_.Refine.Aggregate.next_num (by have := h.count_lt hf; omega)
theorem Tx.Within.next_lt (h : t.Within s) (hf : t.link.fresh) : t.link.next.num.val + 1 < 2 ^ 16 := by
  rw [h.next_num hf]; exact h.count_lt hf

theorem _root_.Refine.Aggregate.fits_start (b : Cls) (block rest : List Word) (rows nodes) (h : rest.length + 64 * block.length < 65535) :
    Tx.Fits ⟨⟨b, none, 0, 0, []⟩, block, 0, rest, rows, nodes⟩ := by
  have := due_le ⟨b, none, 0, 0, []⟩
  refine ⟨?_, Nat.zero_le _, ?_, ?_⟩ <;> simp only [Link.count, Option.elim, List.length_nil, Nw] <;> omega

theorem Tx.Within.of_kept (h : t.Within s) {r : List Word} (k : Kept t t' r) (hr : r.length ≤ t.rest.length) :
    t'.Within s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [k1, k2, k3, k4] <;> omega
theorem Tx.Within.drop (h : t.Within s) (m : ℕ) : Tx.Within s { t with rest := t.rest.drop m } :=
  h.of_kept (r := t.rest.drop m) ⟨rfl, rfl, rfl, rfl⟩ (by rw [List.length_drop]; omega)
theorem Tx.Within.more (h : t.Within s) (m : ℕ) : (t.more m).Within s := ⟨h.1, h.2, h.3, h.4⟩
theorem Tx.Within.absorb (h : t.Within s) (hf : t.link.fresh) (w : List Word)
    (hw : t.link.msg.length + w.length + t.rest.length + s ≤ Nw) :
    Tx.Within s { t with link.msg := t.link.msg ++ w } := by
  have h1 := h.rounds
  have := due_le { t.link with msg := t.link.msg ++ w }
  rw [due_fresh hf] at h1
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left this _) _) _) h1, h.taken,
    by simpa only [List.length_append] using hw, h.rest⟩
theorem Tx.Within.took (h : t.Within s) (hm : m ≤ t.rest.length) : (t.took m).Within s := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simpa only [Tx.took, List.drop_zero, List.take_zero, List.append_nil] using h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have := due_le (t.took m).link
    have e1 : (t.took m).link.count = t.link.count := rfl
    have e2 : (t.took m).rest.length = t.rest.length - m := List.length_drop
    have e3 : (t.took m).link.msg.length = t.link.msg.length + m := by
      simp only [Tx.took, List.length_append, List.length_take_of_le hm]
    have e4 : (t.took m).block = t.block := rfl
    have e5 : (t.took m).taken = t.taken := rfl
    refine ⟨?_, h2, ?_, ?_⟩ <;> simp only [e1, e2, e3, e4, e5] <;> omega
theorem Tx.Within.drew (h : t.Within s) (hf : t.link.fresh) (u : Val) (m : ℕ) : (t.drew u m).Fits := by
  have e1 : (t.drew u m).link.count = t.link.count + 1 := congrArg (· + 1) (h.next_num hf)
  have h1 := h.rounds
  rw [due_fresh hf] at h1
  refine ⟨?_, h.taken, by simpa only [Tx.drew, Link.closed, List.length_nil, Nat.zero_add] using h.rest, h.rest⟩
  rw [e1, due_open (not_fresh_drew t u m)]
  exact h1
theorem _root_.Refine.Aggregate.five_le_width {gv : ℕ} (h : gv ≠ 0) : 5 ≤ width gv := by unfold width; split_ifs <;> omega
theorem Tx.Within.nonced (h : t.Fits) {gv : ℕ} (hg : gv ≠ 0) (hs : ¬ t.short gv) : (t.nonced gv).Within 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := due_le (t.nonced gv).link
  have := five_le_width hg
  have hw : t.taken + width gv ≤ 64 * t.block.length := Nat.le_of_not_lt fun x => hs ⟨hg, x⟩
  have e1 : (t.nonced gv).link.count = t.link.count := rfl
  have e2 : (t.nonced gv).rest = t.rest := rfl
  have e3 : (t.nonced gv).link.msg.length ≤ t.link.msg.length + 2 := by
    simp [Tx.nonced, if_neg hg]
  have e4 : (t.nonced gv).block = t.block := rfl
  have e5 : (t.nonced gv).taken = t.taken + width gv := rfl
  refine ⟨?_, hw, ?_, h4⟩ <;> simp only [e1, e2, e4, e5] <;> omega

theorem _root_.Refine.Aggregate.fits_climb {tree : Compile.Tree} {depth : ℕ} {rows : List (ℕ × List Word)} {root : Dig} {u : Unit}
    (e : (climb tree depth rows root).on g t = some (u, t')) (h : t.Fits) : t'.Fits :=
  h.of_kept (climb_kept g tree e).1 (climb_kept g tree e).2.length_le

end Aggregate.Reader
