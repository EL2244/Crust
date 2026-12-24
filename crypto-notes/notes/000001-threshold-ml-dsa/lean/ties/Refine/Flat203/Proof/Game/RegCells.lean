import Refine.Flat.Proof.Game.Patch
import Refine.Flat203.Statement.Registration
/-! # The frames of the registered form are one to one -/
noncomputable section
namespace Refine.Registration
open Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Aggregate.Registered (Coins In)
open Aggregate.Iop.Fields (K)
open Common (Bytes)
open Refine.Aggregate (pad begun_eq bytesOf_length le_length le_app le_inj key_app bytesOf_inj bytesOf_app words_lt zeros_le)

/-- The tags of the two builds. -/
def Tagged (tag : String) : Prop := tag = "203" ∨ tag = "142"
/-- The padded labels, by number. -/
def label (tag : String) : Fin 7 → Bytes :=
  ![pad "aggregate/flat-name", pad "aggregate/flat-id", pad ("aggregate/flat-" ++ tag ++ "-key"),
    pad ("aggregate/flat-" ++ tag ++ "-tree"), pad ("aggregate/flat-" ++ tag ++ "-list"),
    pad ("aggregate/flat-" ++ tag ++ "-round"), pad "aggregate/flat-pair"]
variable {tag : String}
theorem labels (ht : Tagged tag) : (∀ i, (label tag i).length = 64) ∧ Function.Injective (label tag) := by
  rcases ht with rfl | rfl <;> simp only [label, String.reduceAppend] <;> decide

variable {E : Type} [Field E] [Algebra K E] [Fintype E] {c : Coins E} [Fact (c.hw ≤ 8)]
/-- The number of the label of an input. -/
def labelAt : In c → Fin 7
  | (none, .keys l) => if l.1.head? = some 0 then 0 else 1
  | (none, _) => 2
  | (some (.inl _), .round ..) => 5
  | (some (.inl _), _) => 3
  | (some (.inr _), _) => 4

theorem frame_eq (ht : Tagged tag) {z : In c} (j : ℕ) (h : 0 < (cells c tag).width z) :
    ((cells c tag).frame z j).take 64 = label tag (labelAt z) := by
  have l := (labels ht).1
  rcases z with ⟨_ | k | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | w | ⟨cls, i, cv, m⟩⟩ <;> simp only [cells, lt_self_iff_false] at h <;>
    simp only [cells, onTree, begun_eq, labelAt, List.append_assoc]
  · split
    · exact List.take_left' (l 0)
    · exact List.take_left' (l 1)
  · exact List.take_left' (l 2)
  · exact List.take_left' (l 3)
  · exact List.take_left' (l 3)
  · exact List.take_left' (l 5)
  · exact List.take_left' (l 4)
  · exact List.take_left' (l 4)

theorem frame_length (ht : Tagged tag) (z : In c) (j : ℕ) : ((cells c tag).frame z j).length ≤ 2 ^ 31 := by
  have l := (labels ht).1
  have l0 : (pad "aggregate/flat-name").length = 64 := l 0
  have l1 : (pad "aggregate/flat-id").length = 64 := l 1
  have l2 : (pad ("aggregate/flat-" ++ tag ++ "-key")).length = 64 := l 2
  have l3 : (pad ("aggregate/flat-" ++ tag ++ "-tree")).length = 64 := l 3
  have l4 : (pad ("aggregate/flat-" ++ tag ++ "-list")).length = 64 := l 4
  have l5 : (pad ("aggregate/flat-" ++ tag ++ "-round")).length = 64 := l 5
  have hw : c.hw ≤ 8 := Fact.out
  have hw' : (Aggregate.Registered.frame c).hw ≤ 8 := hw
  rcases z with ⟨_ | k | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | w | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [cells, onTree, begun_eq, List.length_append, apply_ite pad, apply_ite List.length, l0, l1, l2, l3, l4, l5,
      ite_self, bytesOf_length, le_length, List.length_ofFn, List.length_cons, List.length_nil, List.length_replicate,
      List.length_tail]
  all_goals first
    | omega
    | (have := words_lt w; omega)
    | (have := words_lt row; omega)
    | (have := words_lt m; have := zeros_le m.1.length; omega)

theorem leaf_inj {k k' : Fin 8 → Word} {t t' : Compile.Tree} {x x' : Index} {row row' : CompileOuter.Words Aggregate.Reader.Nw}
    (c1 : row.1.length < 2 ^ 16) (c2 : row'.1.length < 2 ^ 16)
    (h : Refine.Aggregate.bytesOf (List.ofFn k) ++ (Refine.Aggregate.le 4 x ++ 0 :: t :: (Refine.Aggregate.le 2 row.1.length ++
      Refine.Aggregate.bytesOf row.1)) = Refine.Aggregate.bytesOf (List.ofFn k') ++ (Refine.Aggregate.le 4 x' ++ 0 :: t' ::
        (Refine.Aggregate.le 2 row'.1.length ++ Refine.Aggregate.bytesOf row'.1))) : k = k' ∧ t = t' ∧ x = x' ∧ row = row' := by
  replace h := key_app h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨e, h⟩ := le_app (n := 4) (x.isLt.trans_eq (by norm_num)) (x'.isLt.trans_eq (by norm_num)) h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨e', h'⟩ := le_app (by omega) (by omega) h.2
  exact ⟨rfl, h.1, Fin.ext e, Subtype.ext (bytesOf_inj e' h')⟩
theorem head_eq {k k' : Fin 8 → Word} {x x' : Index} {a a' : Fin 256} {s s' : Bytes}
    (h : Refine.Aggregate.bytesOf (List.ofFn k) ++ (Refine.Aggregate.le 4 x ++ a :: s) =
      Refine.Aggregate.bytesOf (List.ofFn k') ++ (Refine.Aggregate.le 4 x' ++ a' :: s')) : k = k' ∧ x = x' ∧ a = a' ∧ s = s' := by
  replace h := key_app h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨e, h⟩ := le_app (n := 4) (x.isLt.trans_eq (by norm_num)) (x'.isLt.trans_eq (by norm_num)) h
  exact ⟨rfl, Fin.ext e, (List.cons.inj h).1, (List.cons.inj h).2⟩
theorem node_inj {n : ℕ} {k k' : Fin 8 → Word} {p p' : Pos} {u : Bytes} {a b a' b' : Fin n → Word}
    (h : Refine.Aggregate.bytesOf (List.ofFn k) ++ (Refine.Aggregate.le 4 p.index ++ p.height :: p.tree ::
      (u ++ Refine.Aggregate.bytesOf (List.ofFn a ++ List.ofFn b))) = Refine.Aggregate.bytesOf (List.ofFn k') ++
        (Refine.Aggregate.le 4 p'.index ++ p'.height :: p'.tree :: (u ++ Refine.Aggregate.bytesOf (List.ofFn a' ++ List.ofFn b')))) :
    k = k' ∧ p = p' ∧ a = a' ∧ b = b' := by
  obtain ⟨e₀, e₁, e₂, h⟩ := head_eq h
  obtain ⟨e₃, h⟩ := List.cons.inj h
  obtain ⟨x, y⟩ := List.append_inj (bytesOf_inj (by simp) (List.append_cancel_left h)) (by simp)
  obtain ⟨t, hh, i⟩ := p
  obtain ⟨t', hh', i'⟩ := p'
  cases e₁; cases e₂; cases e₃
  exact ⟨e₀, rfl, List.ofFn_injective x, List.ofFn_injective y⟩

theorem head_tail {α : Type} : ∀ {l l' : List α}, l.head? = l'.head? → l.tail = l'.tail → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | _ :: _, _ :: _, h, e => by cases h; cases e; rfl

theorem frame_inj (ht : Tagged tag) {z z' : In c} {j j' : ℕ} (h1 : 8 * j < (cells c tag).width z)
    (h2 : 8 * j' < (cells c tag).width z') (h : (cells c tag).frame z j = (cells c tag).frame z' j') : (z, j) = (z', j') := by
  have hp : labelAt z = labelAt z' := (labels ht).2 (by
    rw [← frame_eq ht j (Nat.zero_lt_of_lt h1), ← frame_eq ht j' (Nat.zero_lt_of_lt h2), h])
  rcases z with ⟨_ | k | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | w | ⟨cls, i, cv, m⟩⟩ <;>
    simp only [cells, Nat.not_lt_zero] at h1 <;>
    rcases z' with ⟨_ | k' | k', ⟨t', x', row'⟩ | ⟨p', a', b'⟩ | w' | ⟨cls', i', cv', m'⟩⟩ <;>
    simp only [cells, Nat.not_lt_zero] at h2 <;>
    simp only [labelAt] at hp <;>
    first
      | exact absurd hp (by decide)
      | (exfalso; revert hp; split <;> decide)
      | simp only [cells, onTree, begun_eq, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append] at h
  · have a := words_lt w
    have b := words_lt w'
    have e₀ : w.1.head? = w'.1.head? := by
      split_ifs at h1 h2 hp with c1 c2 <;> first | omega | (exact absurd hp (by decide)) | (simp_all)
    rw [e₀] at h
    simp only [List.append_cancel_left_eq] at h
    obtain ⟨e, h⟩ := le_app (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega) h
    have e₁ := bytesOf_inj e h
    split_ifs at h1 h2 with c1 c2 <;> try omega
    obtain rfl : w = w' := Subtype.ext (head_tail e₀ e₁)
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
    obtain ⟨rfl, rfl, rfl, rfl⟩ := leaf_inj c1 c2 h
    obtain rfl : j = j' := by omega
    rfl
  · rw [if_pos (head_eq h).2.2.1.symm] at h2
    omega
  · rw [if_pos (head_eq h).2.2.1] at h1
    omega
  · split_ifs at h1 h2 with c1 c2 <;> try omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := node_inj h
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
  · split_ifs at h1 h2 with c1 c2 <;> try omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := leaf_inj c1 c2 h
    obtain rfl : j = j' := by omega
    rfl
  · rw [if_pos (head_eq h).2.2.1.symm] at h2
    omega
  · rw [if_pos (head_eq h).2.2.1] at h1
    omega
  · split_ifs at h1 h2 with c1 c2 <;> try omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := node_inj h
    obtain rfl : j = j' := by omega
    rfl

theorem cells_inj (ht : Tagged tag) : (cells c tag).withStreams.Inj :=
  (Framing.Raw.withStreams ⟨frame_length ht, fun _ _ _ _ => frame_inj ht⟩ fun z j hz e => by
    rw [frame_eq ht j hz] at e
    have : labelAt z = 6 := (labels ht).2 e
    rcases z with ⟨_ | k | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | w | ⟨cls, i, cv, m⟩⟩ <;> simp only [labelAt] at this <;>
      revert this <;> first | decide | (split <;> decide)).inj
theorem cells_width (z : In c) : (cells c tag).width z ≤ 216 := by
  rcases z with ⟨_ | k | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | w | ⟨cls, i, cv, m⟩⟩ <;> simp only [cells] <;>
    first | omega | (split <;> omega)

end Refine.Registration
