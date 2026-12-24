import MoulinHelped.Proof.CallFormCut
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.CallWire
open Classical Finset Shared.Games MoulinHelped.ByteBlame MoulinHelped.Linking.Keep
variable {G : Setup} {l l' : Link G}

def replySums (l : Link G) (v : Vals) : Bytes := l.fields.flatMap fun | .sum _ f => pack f v | _ => []
def sumPieces (l : Link G) (v : Vals) : List ((Field G × Option (Party G) × Form × ℕ) × Bytes) :=
  l.fields.flatMap fun f => match f with | .sum T x => [((f, T.head?, x, 0), pack x v)] | _ => []
theorem cut_sums (hf : ∀ f ∈ l.fields, ∃ T x, f = .sum T x) (v : Vals) :
    l.cut (replySums l v) [] = some ⟨(sumPieces l v).map fun y => ((y.1.1, y.1.2.1), y.2), []⟩ := by
  have fills (y) (hy : y ∈ sumPieces l v) : Road.Fills y.1.2.2 y.2 := by
    obtain ⟨f, hf', hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨T, x, rfl⟩ := hf f hf'
    simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨v, [], by simp, rfl⟩
  obtain ⟨a, b⟩ := Road.cut_zip (sumPieces l v) (fun x : Field G × Option (Party G) × Form × ℕ => x.2.2) (fun x => (x.1, x.2.1)) fills
  · have cs : (l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map (f, ·)) =
        (sumPieces l v).map (·.1) := by
      rw [sumPieces, List.map_flatMap]
      refine List.flatMap_congr fun f hf' => ?_
      obtain ⟨T, x, rfl⟩ := hf f hf'
      cases T <;> simp [Field.senders, Field.common]
    have ps : (l.fields.flatMap fun f => (f.sources l.task l.party).map (f, ·)) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun f hf' => ?_
      obtain ⟨T, x, rfl⟩ := hf f hf'
      simp [Field.sources, Field.targets]
    have com : replySums l v = ((sumPieces l v).map (·.2)).flatten := by
      rw [replySums, sumPieces]
      generalize l.fields = F at hf
      induction F with
      | nil => rfl
      | cons f F ih =>
        obtain ⟨T, x, rfl⟩ := hf f (List.mem_cons_self ..)
        simp [ih fun f h => hf f (List.mem_cons_of_mem _ h)]
    simp only [Link.cut, cs, ps, com, a, List.map_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, b]
    rw [show cutBy ([] : List (Form × ℕ)) ([] : Bytes) = some [] from rfl]; rfl
end MoulinHelped.Fast.CallWire
