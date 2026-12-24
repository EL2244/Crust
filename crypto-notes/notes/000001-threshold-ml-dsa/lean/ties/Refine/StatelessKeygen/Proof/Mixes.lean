import Refine.StatelessKeygen.Statement.Mixes
/-! # A seed reads each contribution -/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

theorem parts_inj {h h' : Held} {l} (w : ∀ x, (h.get x).length = 32 ∧ (h'.get x).length = 32) : ∀ K : Listed,
    (K.flatMap fun g => n4 g.src ++ h.get (g.src, l)) = (K.flatMap fun g => n4 g.src ++ h'.get (g.src, l)) →
      ∀ g ∈ K, h.get (g.src, l) = h'.get (g.src, l)
  | [], _, _, m => nomatch m
  | a :: K, e, g, m => by
    simp only [List.flatMap_cons, List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨x, y⟩ := List.append_inj e ((w _).1.trans (w _).2.symm)
    rcases List.mem_cons.1 m with rfl | m
    exacts [x, parts_inj w K y g m]
theorem mixes_holds : Mixes where
  seed E kd0 L h h' l w e := by
    by_cases c : parts L h l = parts L h' l
    · exact .inl fun g m n => parts_inj w _ c g (List.mem_filter.2 ⟨m, decide_eq_true n⟩)
    · exact .inr ⟨fun x => c (List.append_cancel_left x), e⟩
  pair E kd0 σ s s' j i x hx y hy n e := by
    simp only [Setting.pairKey, Setting.partsOf, if_neg n, Option.mem_def.1 hx, Option.mem_def.1 hy, Option.map_some, Option.some.injEq] at e
    refine (Classical.em (x.p = y.p)).imp_right fun c => ?_
    split_ifs at e ⊢
    · exact ⟨fun z => c (List.append_cancel_left (List.append_cancel_left z)), e⟩
    · exact ⟨fun z => c (List.append_cancel_right (List.append_cancel_left z)), e⟩

end Refine.StatelessKeygen
