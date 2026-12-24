import Honest.Hears
import Honest.BCut
/-! Disputes between two parties. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO Fields MM Spec Classical

theorem lh_out (l : List Bytes) : outOf (.msg {} [] l : RAns K) = l.flatten := by
  have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  show body .nil ++ body .nil ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ [] ++ l.flatten = _
  rw [z]; rfl
theorem lh_cut {G : List Place} {F : Place → Bytes} {n : Nat} (hF : ∀ l, (F l).length = n) (pre rest : Bytes) {v : Nat} (hv : v < G.length) :
    cut (pre ++ (G.map F).flatten ++ rest) (pre.length + n * v) n = F G[v] := by
  rw [cut_flatten (fun b hb => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; exact hF y) pre rest (by rwa [List.length_map]),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv]; rfl
theorem lh_at {G : List Place} {F : Place → Bytes} {n : Nat} (hF : ∀ l, (F l).length = n) (pre rest : Bytes) {j : Place} (hj : j ∈ G) :
    cut (pre ++ (G.map F).flatten ++ rest) (pre.length + n * G.idxOf j) n = F j := by
  rw [lh_cut hF pre rest (List.idxOf_lt_length_of_mem hj), List.getElem_idxOf]
theorem lh_len {G : List Place} {F : Place → Bytes} {n : Nat} (hF : ∀ l, (F l).length = n) : (G.map F).flatten.length = n * G.length := by
  induction G with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, List.length_append, ih, hF, List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem lh_run (o : Ops) (k : Bytes) (y : Y) (i j : Place) : Spec.runHash o k y i j = Spec.runHash o k y j i := by
  have : lo i j = lo j i ∧ hi i j = hi j i := by
    unfold lo hi
    by_cases a : i < j
    · have b : ¬ j < i := Nat.lt_asymm a
      rw [if_pos a, if_pos a, if_neg b, if_neg b]; exact ⟨rfl, rfl⟩
    · by_cases b : j < i
      · rw [if_neg a, if_neg a, if_pos b, if_pos b]; exact ⟨rfl, rfl⟩
      · obtain rfl : i = j := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt b) (Nat.le_of_not_lt a)); exact ⟨rfl, rfl⟩
  unfold Spec.runHash; rw [this.1, this.2]
theorem lh_row (o : Ops) (c : Cmt) (d : Nat) (i : Place) (x : File) : outOf (disputeCall o c d i x .row) =
    ((fellows c i).map fun l => (Spec.runHash o (x.pk l) x.name i l).take 64).flatten ++ ((fellows c i).map fun l => noteOf o (x.pk l)
      (pubH o (.ctx d x.name (pubH o (.rowd x.name i ((fellows c i).map fun l => (Spec.runHash o (x.pk l) x.name i l).take 64))))) i l i).flatten ++ [] := by
  simp only [disputeCall, outOf, List.flatten_cons, List.flatten_nil, List.append_assoc]
theorem lh_vouch {f : Nat} {i : Place} {G : List Place} {p : Place → Prop} [DecidablePred p] (hi : i ∈ G) (hp : p i) :
    Vouched f i (G.map fun l => (l, decide (p l))) := .inl (List.mem_map.2 ⟨i, hi, by rw [decide_eq_true hp]⟩)

theorem pair_heard : Heard := by
  intro o c d i j x y hj hi en ek u n note row
  have ne : j ≠ i := of_decide_eq_true (List.mem_filter.1 hj).2
  have nl : ∀ k cx a b w, (noteOf o k cx a b w).length = 32 := fun _ _ _ _ _ => length_take _ _
  refine ⟨fun st tk h => ?_, ?_, fun l dg t h => ?_, fun dg l h1 h2 => ?_, fun dg slots h => ?_, fun st slots h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · simp only [disputeCall] at h ⊢
    split at h
    · rename_i a
      rw [if_pos a]
      refine ⟨?_, fun slots => ?_⟩
      · have := lh_at (F := fun l => noteOf o (x.pk l) (pubH o (.ctx d x.name (pubH o (.claim st)))) i l i) (fun _ => nl ..) [] [] hj
        simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at this
        rw [lh_out, this, ek, en]
      · rw [if_neg fun b => a.2.2.1 (by have := b.2.2.2; rw [a.1.2.1, ← ek] at this; rw [b.1.2.1]; exact this)]; rfl
    · exact absurd rfl h
  · have fl : ∀ (z : File) (a l : Place), ((Spec.runHash o (z.pk l) z.name a l).take 64).length = 64 := fun _ _ _ => length_take _ _
    have c1 : ∀ (z : File) (a : Place) v (hv : v < (fellows c a).length), cut (outOf (disputeCall o c d a z .row)) (64 * v) 64 =
        (Spec.runHash o (z.pk (fellows c a)[v]) z.name a (fellows c a)[v]).take 64 := fun z a v hv => by
      have := lh_cut (fl z a) [] (((fellows c a).map fun l => noteOf o (z.pk l) (pubH o (.ctx d z.name (pubH o (.rowd z.name a
        ((fellows c a).map fun l => (Spec.runHash o (z.pk l) z.name a l).take 64))))) a l a).flatten ++ []) hv
      rw [List.nil_append, List.length_nil, Nat.zero_add, ← List.append_assoc] at this
      rw [lh_row, this]
    refine ⟨?_, ?_⟩
    · show cut (outOf _) (64 * (fellows c i).idxOf j) 64 = _
      rw [c1 x i _ (List.idxOf_lt_length_of_mem hj), c1 y j _ (List.idxOf_lt_length_of_mem hi), List.getElem_idxOf, List.getElem_idxOf, ek, en, lh_run]
    · have e : (tab n fun v => cut row (64 * v) 64) = (fellows c i).map fun l => (Spec.runHash o (x.pk l) x.name i l).take 64 := by
        apply List.ext_getElem
        · simp [tab, n]
        · intro v h1 h2
          rw [List.length_map] at h2
          simp only [tab, List.getElem_map, List.getElem_range]
          exact c1 x i v h2
      rw [e]
      show cut (outOf _) (64 * (fellows c i).length + 32 * (fellows c i).idxOf j) 32 = _
      rw [lh_row, ← lh_len (fl x i), lh_at (fun _ => nl ..) _ _ hj, ek, en]
  · simp only [disputeCall] at h ⊢
    split at h
    · cases h
    · rename_i a
      rw [if_neg a]
      split at h
      · rename_i b
        rw [if_pos b, if_neg ne]
        simp only [outOf, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, ek, en]; rfl
      · cases h
  · simp only [disputeCall]
    rw [if_neg fun z => z ⟨hi, fun e => h1 e.symm, h2⟩, if_pos rfl]; rfl
  · simp only [disputeCall]
    rw [if_pos hi, decide_eq_true (lh_vouch (p := fun l => slots l = noteOf o (y.pk l) (pubH o (.ctx d y.name dg)) l j i) hi h)]; rfl
  · subst h2
    simp only [disputeCall]
    rw [if_pos ⟨⟨h1, h3, hi, h4⟩, lh_vouch (p := fun l => slots l = noteOf o (y.pk l) (pubH o (.ctx d y.name (pubH o (.claim st)))) l j st.i) hi h7, h5, h6⟩, lh_out]
    simp
end Threshold.Moulin.Hon
