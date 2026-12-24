import Common.Tools.Same
import Refine.Aggregate.Proof.FramesBytes
import Refine.Aggregate.Statement.Game

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Reader Common Aggregate.Iop Aggregate.Iop.Compile
open Aggregate.Iop.Entries (Bytes)

theorem zeros_le (m : ℕ) : zeros m ≤ 3 := by unfold zeros; split <;> omega
theorem words_lt (l : CompileOuter.Words Nw) : l.1.length ≤ 262144 := l.2

theorem pad_id : (pad "aggregate/id").length = 64 := by decide
theorem pad_key : (pad "aggregate/outer-key").length = 64 := by decide
theorem pad_tree : (pad "aggregate/outer-tree").length = 64 := by decide
theorem pad_round : (pad "aggregate/outer-round").length = 64 := by decide

theorem frame_length (c : In) (j : ℕ) : (frame c j).length ≤ 2 ^ 31 := by
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [frame, begun_eq, List.length_append, pad_id, pad_key, pad_tree, pad_round, bytesOf_length, le_length,
      List.length_ofFn, List.length_cons, List.length_nil, List.length_replicate]
  · omega
  · omega
  · have := words_lt l; omega
  · have := words_lt m; omega
  · have := words_lt row; omega
  · omega
  · omega
  · have := words_lt m; have := zeros_le m.1.length; omega

def labelOf : In → String
  | (none, .keys _) => "aggregate/id"
  | (none, _) => "aggregate/outer-key"
  | (some _, .round ..) => "aggregate/outer-round"
  | (some _, _) => "aggregate/outer-tree"

theorem frame_take {c : In} {j : ℕ} (h : 0 < width c) : (frame c j).take 64 = pad (labelOf c) := by
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;> simp only [width, lt_self_iff_false] at h <;>
    simp only [frame, begun_eq, labelOf, List.append_assoc]
  · exact List.take_left' pad_id
  · exact List.take_left' pad_key
  · exact List.take_left' pad_tree
  · exact List.take_left' pad_tree
  · exact List.take_left' pad_round

theorem frame_inj {c c' : In} {j j' : ℕ} (h1 : 8 * j < width c) (h2 : 8 * j' < width c') (h : frame c j = frame c' j') :
    (c, j) = (c', j') := by
  have hp : pad (labelOf c) = pad (labelOf c') := by
    rw [← frame_take (j := j) (by omega), ← frame_take (j := j') (by omega), h]
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [width, Nat.not_lt_zero] at h1 <;>
    rcases c' with ⟨_ | k', ⟨t', x', row'⟩ | ⟨p', l', r'⟩ | l' | ⟨cls', i', cv', m'⟩⟩ <;>
    simp only [width, Nat.not_lt_zero] at h2 <;>
    simp only [labelOf] at hp <;>
    first
      | exact absurd hp (by decide)
      | simp only [frame, begun_eq, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append] at h
  · have a := words_lt l
    have b := words_lt l'
    obtain ⟨e, h⟩ := le_app (by omega) (by omega) h
    obtain rfl : l = l' := Subtype.ext (bytesOf_inj e h)
    obtain rfl : j = j' := by omega
    rfl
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

theorem frame_ge {c : In} {j : ℕ} (h : 0 < width c) : 64 ≤ (frame c j).length := by
  have e := congrArg List.length (frame_take (j := j) h)
  have : (pad (labelOf c)).length = 64 := by unfold labelOf; split <;> decide
  rw [List.length_take] at e
  omega

theorem frame_rest {c c' : In} {j j' : ℕ} {s : List (Fin 256)} (h1 : 8 * j < width c) (h2 : 8 * j' < width c')
    (h : frame c j ++ s = frame c' j') : s.length = 0 := by
  have hp : pad (labelOf c) = pad (labelOf c') := by
    rw [← frame_take (j := j) (by omega), ← frame_take (j := j') (by omega), ← h,
      List.take_append_of_le_length (frame_ge (by omega))]
  have hl := congrArg List.length h
  rcases c with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, l, r⟩ | l | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [width, Nat.not_lt_zero] at h1 <;>
    rcases c' with ⟨_ | k', ⟨t', x', row'⟩ | ⟨p', l', r'⟩ | l' | ⟨cls', i', cv', m'⟩⟩ <;>
    simp only [width, Nat.not_lt_zero] at h2 <;>
    simp only [labelOf] at hp <;>
    first
      | exact absurd hp (by decide)
      | simp only [frame, begun_eq, List.length_append, bytesOf_length, le_length, List.length_ofFn, List.length_cons,
          List.length_nil, List.length_replicate] at hl
        simp only [frame, begun_eq, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append] at h
  · have a := words_lt l
    have b := words_lt l'
    have e := (le_app (by omega) (by omega) h).1
    omega
  · have a := words_lt m
    have b := words_lt m'
    have e := (le_app (by omega) (by omega) h).1
    omega
  · split_ifs at h1 h2 with c1 c2 <;> try omega
    obtain ⟨-, h⟩ := le_app (x.isLt.trans_eq (by norm_num)) (x'.isLt.trans_eq (by norm_num)) (key_app h).2
    simp only [List.cons.injEq, true_and] at h
    have e := (le_app (by omega) (by omega) h.2).1
    omega
  · obtain ⟨-, h⟩ := le_app (x.isLt.trans_eq (by norm_num)) (p'.index.isLt.trans_eq (by norm_num)) (key_app h).2
    rw [if_pos (List.cons.inj h).1.symm] at h2
    omega
  · obtain ⟨-, h⟩ := le_app (p.index.isLt.trans_eq (by norm_num)) (x'.isLt.trans_eq (by norm_num)) (key_app h).2
    rw [if_pos (List.cons.inj h).1] at h1
    omega
  · omega
  · have a := words_lt m
    have b := words_lt m'
    have e := (le_app (by omega) (by omega) (key_app h).2).1
    rw [e] at hl
    omega

theorem frame_prefix (z z' : In × ℕ) (h1 : 8 * z.2 < width z.1) (h2 : 8 * z'.2 < width z'.1)
    (h : frame z.1 z.2 <+: frame z'.1 z'.2) : z = z' := by
  obtain ⟨s, h⟩ := h
  obtain rfl := List.eq_nil_of_length_eq_zero (frame_rest h1 h2 h)
  exact frame_inj h1 h2 (by simpa using h)

theorem framed_inj (z z' : In × ℕ) (h1 : 8 * z.2 < width z.1) (h2 : 8 * z'.2 < width z'.1)
    (h : slice (frame z.1 z.2) = slice (frame z'.1 z'.2)) : z = z' :=
  frame_inj h1 h2 (slice_inj (frame_length _ _) (frame_length _ _) h)

theorem source_frame {z : In × ℕ} (h : 8 * z.2 < width z.1) : source (slice (frame z.1 z.2)) = some z := by
  have e : ∃ y : In × ℕ, 8 * y.2 < width y.1 ∧ slice (frame y.1 y.2) = slice (frame z.1 z.2) := ⟨z, h, rfl⟩
  rw [source, dif_pos e, framed_inj _ _ e.choose_spec.1 h e.choose_spec.2]

theorem source_some {x : Slice U8} {z : In × ℕ} (h : source x = some z) :
    8 * z.2 < width z.1 ∧ slice (frame z.1 z.2) = x := by
  unfold source at h
  split_ifs at h with e
  cases h
  exact e.choose_spec

theorem byte_mk (n : ℕ) : (⟨.ofNat _ n⟩ : U8).val = n % 256 := BitVec.toNat_ofNat n 8

theorem block_byte (z : In × ℕ) (v : Val) (d : Block) {k : ℕ} (hk : k < 64) :
    (block z v d).val[k]!.val = if h : 8 * z.2 + k / 8 < min (width z.1) 110
      then (v ⟨8 * z.2 + k / 8, by omega⟩).val / 256 ^ (k % 8) % 256 else d.val[k]!.val := by
  have e : (block z v d).val = List.ofFn _ := Array.from_val ..
  rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some, apply_dite UScalar.val]
  exact dite_congr rfl (fun _ => byte_mk _) fun _ => rfl

theorem block_ext {d d' : Block} (h : ∀ k < 64, d.val[k]!.val = d'.val[k]!.val) : d = d' := by
  have a : d.val.length = 64 := by simp
  have b : d'.val.length = 64 := by simp
  have e : d.val = d'.val := List.ext_getElem (by omega) fun k h1 h2 => by
    have := h k (by omega)
    rw [getElem!_pos d.val k h1, getElem!_pos d'.val k h2] at this
    exact UScalar.eq_of_val_eq this
  exact (Array.eq_iff _ _).2 e

theorem frames_patch (G : In → Val) (r : Sha) : Frames (patch G r) G := by
  intro c w hw
  have hw' := w.isLt
  rw [patch, source_frame (z := (c, w.val / 8)) (by dsimp only; omega)]
  refine word_ext fun b hb => ?_
  have e : 8 * (w.val / 8) + (8 * (w.val % 8) + b) / 8 = w.val := by omega
  rw [wordAt_byte _ (by omega) hb, Option.elim_some, block_byte _ _ _ (by omega), dif_pos (by dsimp only; omega),
    show (8 * (w.val % 8) + b) % 8 = b by omega]
  simp only [e]

theorem apart : Apart :=
  ⟨fun z z' h1 h2 h => h.elim (framed_inj z z' h1 h2) (frame_prefix z z' h1 h2), fun _ _ _ _ => rfl, frames_patch⟩

def taken (G : In → Val) (r : Sha) : In → Val := fun c w => if w.val < width c then framed r c w else G c w
def swap (p : (In → Val) × Sha) : (In → Val) × Sha := (taken p.1 p.2, patch p.1 p.2)

theorem swap_swap : Function.Involutive swap := by
  rintro ⟨G, r⟩
  refine Prod.ext (funext fun c => funext fun w => ?_) (funext fun x => ?_)
  · show taken (taken G r) (patch G r) c w = G c w
    unfold taken
    split_ifs with h
    · exact (frames_patch G r c w h).symm
    · rfl
  · show patch (taken G r) (patch G r) x = r x
    unfold patch
    cases e : source x with
    | none => rfl
    | some z =>
      obtain ⟨-, rfl⟩ := source_some e
      refine block_ext fun k hk => ?_
      simp only [Option.elim_some]
      rw [block_byte _ _ _ hk]
      split_ifs with h
      · rw [taken, if_pos (by dsimp only; omega), framed]
        dsimp only
        rw [show (8 * z.2 + k / 8) / 8 = z.2 by omega, show (8 * z.2 + k / 8) % 8 = k / 8 by omega,
          wordAt_byte _ (by omega) (by omega), show 8 * (k / 8) + k % 8 = k by omega]
      · rw [block_byte _ _ _ hk, dif_neg h]

theorem patch_unif [Fintype In] [Fintype (Slice U8)] [Fintype Block] {Q α : Type} {A : Q → Type} (k : Sha → Prog Q A α) :
    (do let G ← sample (unif (In → Val)); let r ← sample (unif Sha); k (patch G r)).Same
      (do let h ← sample (unif Sha); k h) := by
  have pair (f : (In → Val) → Sha → Prog Q A α) := Prog.Same.sample_pair (unif (In → Val)) (unif Sha) f
  simp only [← unif_prod] at pair
  exact (pair fun G r => k (patch G r)).trans <|
    (Prog.Same.sample_unif_equiv swap_swap.toPerm fun p => k p.2).trans <|
    (pair fun _ r => k r).symm.trans (Prog.Same.sample_const _ _)

end Refine.Aggregate
