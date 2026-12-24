import Selection.Proof.Seeds.Ideal
import Selection.Proof.Sdith.Labels
/-! The games with many keys for an ideal cipher. -/
namespace Selection.Sdith
open Faest Seeds
variable {P : Params}

theorem apart_of_subset {m : Nat} {lab : Labels 128 128 m} {salt} {l l' : List Nat} {rest₁ rest₂}
    (h : Apart (rest₁ ++ labelsOf lab salt l' ++ rest₂) 1) (hn : l.Nodup) (hs : l ⊆ l') : Apart (labelsOf lab salt l) 1 := by
  refine ⟨fun x hx => h.1 x ?_, fun x => Nat.le_trans ?_ (h.2 x)⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (hs hv)))
  · simp only [List.countP_append, labelsOf, List.countP_map]
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    simp only [List.countP_eq_length_filter]
    exact List.Nodup.length_le_of_subset (hn.filter _) (List.filter_subset _ hs)

theorem names_mono {O : Sig} {Q A : Type} {B : Adv O Q A} {n} {ok ok' : Q → Prop} (h : B.Names n ok) (e : ∀ q, ok q → ok' q) :
    B.Names n ok' := always_iff.2 ((always_iff.1 h).mono fun _ hr => ⟨hr.1, fun x hx => e x (hr.2 x hx)⟩)

theorem prfGamesIdeal : PrfGamesIdeal := by
  intro P H qp ν hν
  obtain ⟨a, b, c, d, e⟩ := labelsFit P H
  have hl : P.saltBits ≤ 128 := by cases P <;> decide
  refine ⟨fun B hB => prfIdeal _ _ _ _ _ _ _ _ _ 1 ν qp B a c hl (by omega) hν (names_mono hB ?_),
    fun B hB => prfIdeal _ _ _ _ _ _ _ _ _ 1 ν qp B b d hl (by omega) hν (names_mono hB ?_)⟩
  · rintro l ⟨h1, h2, i, h3⟩
    exact ⟨h2, fun salt => apart_of_subset (rest₁ := []) (e i salt) h1 h3⟩
  · rintro l ⟨h1, h2, i, h3⟩
    exact ⟨h2, fun salt => apart_of_subset (rest₂ := []) (by rw [List.append_nil]; exact e i salt) h1 h3⟩

end Selection.Sdith
