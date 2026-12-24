import Refine.Flat203.Proof.Keyed
/-! # The frames at 203 bits are one to one -/
noncomputable section
namespace Refine.Flat203
open Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Refine.Aggregate (pad begun_eq bytesOf_length le_length le_app le_inj key_app bytesOf_inj bytesOf_app words_lt zeros_le)

theorem pad_key : (pad "aggregate/flat-203-key").length = 64 := by decide
theorem pad_tree : (pad "aggregate/flat-203-tree").length = 64 := by decide
theorem pad_round : (pad "aggregate/flat-203-round").length = 64 := by decide

theorem frame_length (c : Keyed.In) (j : ℕ) : (rounds.frame c j).length ≤ 2 ^ 31 := by
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [rounds, begun_eq, List.length_append, pad_key, pad_tree, pad_round, bytesOf_length, le_length,
      List.length_ofFn, List.length_cons, List.length_nil, List.length_replicate]
  · omega
  · omega
  · omega
  · have := words_lt m; omega
  · have := words_lt row; omega
  · have := Aggregate.Flat3.Frame.small; omega
  · omega
  · have := words_lt m; have := zeros_le m.1.length; omega

def labelOf : Keyed.In → String
  | (none, _) => "aggregate/flat-203-key"
  | (some _, .round ..) => "aggregate/flat-203-round"
  | (some _, _) => "aggregate/flat-203-tree"

theorem frame_take {c : Keyed.In} {j : ℕ} (h : 0 < rounds.width c) : (rounds.frame c j).take 64 = pad (labelOf c) := by
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> simp only [rounds, lt_self_iff_false] at h <;>
    simp only [rounds, begun_eq, labelOf, List.append_assoc]
  · exact List.take_left' pad_key
  · exact List.take_left' pad_tree
  · exact List.take_left' pad_tree
  · exact List.take_left' pad_round

theorem frame_inj {c c' : Keyed.In} {j j' : ℕ} (h1 : 8 * j < rounds.width c) (h2 : 8 * j' < rounds.width c') (h : rounds.frame c j = rounds.frame c' j') :
    (c, j) = (c', j') := by
  have hp : pad (labelOf c) = pad (labelOf c') := by
    rw [← frame_take (j := j) (by omega), ← frame_take (j := j') (by omega), h]
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [rounds, Nat.not_lt_zero] at h1 <;>
    rcases c' with ⟨_ | k', ⟨t', x', row'⟩ | ⟨p', l', r'⟩ | l' | ⟨cls', i', cv', m'⟩⟩ <;>
    simp only [rounds, Nat.not_lt_zero] at h2 <;>
    simp only [labelOf] at hp <;>
    first
      | exact absurd hp (by decide)
      | simp only [rounds, begun_eq, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append] at h
  · have a := words_lt m
    have b := words_lt m'
    obtain ⟨e, h⟩ := le_app (by omega) (by omega) h
    simp only [List.cons.injEq, true_and] at h
    obtain rfl : m = m' := Subtype.ext (bytesOf_inj e h.2)
    obtain rfl := h.1
    split_ifs at h1 h2 with c1 c2 <;> try omega
    obtain ⟨rfl, rfl⟩ := c1
    obtain ⟨rfl, rfl⟩ := c2
    obtain rfl : j = j' := by omega
    rfl
  · split_ifs at h1 h2 with c1 c2 <;> try omega
    replace h := key_app h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e, h⟩ := le_app (x.isLt.trans_eq (by norm_num)) (x'.isLt.trans_eq (by norm_num)) h
    simp only [List.cons.injEq, true_and] at h
    obtain ⟨e', h'⟩ := le_app (by omega) (by omega) h.2
    obtain rfl : row = row' := Subtype.ext (bytesOf_inj e' h')
    obtain rfl := h.1
    obtain rfl := Fin.ext e
    obtain rfl : j = j' := by omega
    rfl
  · replace h := key_app h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨-, h⟩ := le_app (x.isLt.trans_eq (by norm_num)) (p'.index.isLt.trans_eq (by norm_num)) h
    rw [if_pos (List.cons.inj h).1.symm] at h2
    omega
  · replace h := key_app h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨-, h⟩ := le_app (p.index.isLt.trans_eq (by norm_num)) (x'.isLt.trans_eq (by norm_num)) h
    rw [if_pos (List.cons.inj h).1] at h1
    omega
  · split_ifs at h1 h2 with c1 c2 <;> try omega
    replace h := key_app h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e, h⟩ := le_app (p.index.isLt.trans_eq (by norm_num)) (p'.index.isLt.trans_eq (by norm_num)) h
    simp only [List.cons.injEq, true_and] at h
    obtain ⟨a, b⟩ := List.append_inj (bytesOf_inj (by simp) h.2.2) (by simp)
    obtain rfl := List.ofFn_injective a
    obtain rfl := List.ofFn_injective b
    obtain ⟨t, y, x⟩ := p
    obtain ⟨t', y', x'⟩ := p'
    obtain rfl : x = x' := Fin.ext e
    obtain rfl : y = y' := h.1
    obtain rfl : t = t' := h.2.1
    obtain rfl : j = j' := by omega
    rfl
  · have a := words_lt m
    have b := words_lt m'
    replace h := key_app h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e, h⟩ := le_app (by omega) (by omega) h
    obtain ⟨e', h⟩ := le_app (i.isLt.trans_eq (by norm_num)) (i'.isLt.trans_eq (by norm_num)) h
    simp only [List.cons.injEq, true_and] at h
    obtain ⟨w, hj⟩ := bytesOf_app (by simp [e]) h.2
    obtain ⟨u, v⟩ := List.append_inj w (by simp)
    obtain rfl : m = m' := Subtype.ext (List.append_inj v (by simp [e])).2
    obtain rfl := List.ofFn_injective u
    obtain rfl := h.1
    obtain rfl := Fin.ext e'
    obtain rfl : j = j' := le_inj (n := 4) (by omega) (by omega) hj
    rfl

theorem cells_inj : cells.withStreams.Inj := by
  refine (Framing.Raw.named ⟨frame_length, fun _ _ _ _ => frame_inj⟩ Keyed.no_list words_lt Subtype.val_injective
    fun c j hc => ?_).inj
  rw [frame_take hc]
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> simp only [labelOf] <;> decide
theorem cells_width (c : In) : cells.width c ≤ 216 := by
  refine Framing.named_width (by decide) (fun c => ?_) c
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> simp only [rounds] <;>
    first | omega | (split <;> omega)

theorem framed : Framed := Framing.framed cells_width
theorem apart : cells.withStreams.Apart := cells_inj.apart

end Refine.Flat203
