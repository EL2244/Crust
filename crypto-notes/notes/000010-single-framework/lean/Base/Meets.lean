import Base.Res
import Base.Unif

namespace Comp

/-- Who is corrupt, and which lists of parties may sign. -/
structure Pol (Pt : Type) where
  cor : Pt → Bool
  ok : List Pt → Prop

end Comp

namespace Comp.Late
variable {Pt : Type}

/-- The signer sets W that a session may name on a slot with the holders H. By default, all sets among the holders. -/
class Use (Pt : Type) where
  rel : List Pt → List Pt → Prop
instance (priority := low) Use.among : Use Pt := ⟨fun H W => W ⊆ H⟩

variable [Use Pt]

/-- **The premise.** Two allowed sets among the holders of one slot, each with an honest member, share an honest party that is
not resettable. -/
def Meets (P : Pol Pt) (hold : List Pt → Prop) (res : Pt → Bool) : Prop :=
  ∀ H W W', hold H → P.ok W → P.ok W' → Use.rel H W → Use.rel H W' → (∃ i ∈ W, P.cor i = false) → (∃ i ∈ W', P.cor i = false) →
    ∃ j ∈ W, j ∈ W' ∧ P.cor j = false ∧ res j = false

end Comp.Late

namespace Comp.Late
open Classical
variable {Pt : Type}

theorem len_le {l m : List Pt} (hl : l.Nodup) (hs : l ⊆ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha : a ∈ m := hs List.mem_cons_self
    have hn := List.nodup_cons.1 hl
    have := ih (m := m.erase a) hn.2 fun x hx =>
      (List.mem_erase_of_ne fun (e : x = a) => hn.1 (e ▸ hx)).2 (hs (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem len_split (l : List Pt) (p : Pt → Bool) : l.length = (l.filter p).length + (l.filter fun x => !p x).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

/-- **Counting.** At most m holders, of which at most f are corrupt and at most e resettable, and sets of at least T parties:
2T − m > f + e gives the premise. -/
theorem meets_of_count {P : Pol Pt} {hold : List Pt → Prop} {res : Pt → Bool} {m T f e : Nat}
    (hH : ∀ H, hold H → H.length ≤ m ∧ (H.filter P.cor).length ≤ f ∧ (H.filter res).length ≤ e)
    (hW : ∀ W, P.ok W → W.Nodup ∧ T ≤ W.length) (h : m + f + e < 2 * T) : Meets P hold res := by
  intro H W W' hh o o' s s' _ _
  refine Classical.byContradiction fun no => ?_
  obtain ⟨h1, h2, h3⟩ := hH H hh
  obtain ⟨n1, t1⟩ := hW W o
  obtain ⟨n2, t2⟩ := hW W' o'
  have both : (W.filter fun j => decide (j ∈ W')).length ≤ f + e := by
    have := len_le (m := H.filter P.cor ++ H.filter res) (n1.filter fun j => decide (j ∈ W')) fun j hj => by
      obtain ⟨a, b⟩ := List.mem_filter.1 hj
      rw [List.mem_append, List.mem_filter, List.mem_filter]
      cases c : P.cor j with
      | true => exact .inl ⟨s a, rfl⟩
      | false =>
        cases r : res j with
        | true => exact .inr ⟨s a, rfl⟩
        | false => exact absurd ⟨j, a, of_decide_eq_true b, c, r⟩ no
    rw [List.length_append] at this; omega
  have rest : (W.filter fun j => !decide (j ∈ W')).length + W'.length ≤ m := by
    have := len_le (m := H) (l := (W.filter fun j => !decide (j ∈ W')) ++ W')
      (List.nodup_append.2 ⟨n1.filter _, n2, fun a ha b hb x => by
        have := (List.mem_filter.1 ha).2
        subst x; simp [hb] at this⟩)
      fun j hj => (List.mem_append.1 hj).elim (fun a => s (List.mem_filter.1 a).1) fun a => s' a
    rw [List.length_append] at this; omega
  have sum := len_split W fun j => decide (j ∈ W')
  omega

end Comp.Late
