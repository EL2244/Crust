import Frm.AdMutImg
namespace Frm.Ad.Mut
open Classical
variable {Pt In : Type}

/-- **One-time slots, threshold t**: an input is accepted once those who approved it and those who were corrupted are t together. -/
theorem excused_once {Ps : List Pt} (hn : Ps.Nodup) (ha : ∀ i, i ∈ Ps) (t : Nat) {l : AL Pt In} (hl : ∀ a ∈ l, a.2.2 = none)
    (c : List Pt) (m : In) : Excused (fun W => W.Nodup ∧ t ≤ W.length) true (l, c) m ↔
      t ≤ (Ps.filter fun i => i ∈ c ∨ (i, m, none) ∈ l).length := by
  refine ⟨fun ⟨W, o, g⟩ => Nat.le_trans o.2 (List.Nodup.length_le_of_subset o.1 fun i hi => List.mem_filter.2 ⟨ha i, ?_⟩),
    fun h => ⟨_, ⟨hn.filter _, h⟩, fun i hi n => .inl ?_⟩⟩
  · by_cases e : i ∈ c
    · simp [e]
    · rcases g i hi (mem_false.2 e) with a | a
      · simp [a]
      · cases hl _ a
  · have := (List.mem_filter.1 hi).2
    simp only [decide_eq_true_eq] at this
    exact this.resolve_left (mem_false.1 n)
/-- **Reusable slots**: an input is accepted once a party approved it before its corruption. -/
theorem excused_many {Ps : List Pt} (hn : Ps.Nodup) (ha : ∀ i, i ∈ Ps) {t : Nat} (ht : t ≤ Ps.length) {l : AL Pt In}
    (hl : ∀ a ∈ l, a.2.2 = none) (c : List Pt) (m : In) :
    Excused (fun W => W.Nodup ∧ t ≤ W.length) false (l, c) m ↔ ∃ i, (i, m, none) ∈ l :=
  ⟨fun ⟨_, _, i, _, _, a⟩ => a.elim (fun a => ⟨i, a⟩) fun a => (nomatch hl _ a),
    fun ⟨i, a⟩ => ⟨Ps, ⟨hn, ht⟩, i, ha i, cor_nil _ i, .inl a⟩⟩

end Frm.Ad.Mut
