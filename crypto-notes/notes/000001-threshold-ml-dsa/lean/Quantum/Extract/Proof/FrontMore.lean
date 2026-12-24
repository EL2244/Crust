import Quantum.Extract.Proof.ExactFront
import Quantum.Extract.Proof.ExactMixed
import Quantum.Extract.Proof.PointsShape
import Quantum.Lift.Proof.Layers
/-! # FrontUsual, Transfers and Whole -/
noncomputable section
namespace Quantum.Extract
open Classical Common Textbook
theorem frontUsual : FrontUsual := by
  intro I P Q C T Y α β RP R _ _ _ _ mark F A a o code enc q d h N m hA hN hF hm B n
  have ans : F.Answers a o 1 := fun x s e => by
    obtain ⟨f, e', k⟩ := hF x s e
    refine ⟨f, ?_, e'⟩
    rcases k with k | ⟨r, rfl⟩ | ⟨y, g, hy, rfl, -⟩
    · exact .inl k
    · exact .inr ⟨.ret r, trivial, rfl⟩
    · exact .inr ⟨.ask y fun r => .ret (g r), ⟨hy, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  have cA : A.Caps a 1 q d h := ⟨hA.1, fun i => caps_weaker (fun f ⟨x, hx, e⟩ => e ▸ ⟨hx, Nat.one_pos, fun _ => trivial⟩) (hA.2 i)⟩
  have meets : B.Meets o (Known o enc) q d n := ⟨(mass_empty _).trans hA.1, fun i => by
    have c1 := caps_player ans cA hN (c := fun | .other x => o x | _ => false) (v := 1) (fun _ => Nat.zero_le _) (fun _ _ hg => hg.calls) hm i
    have c2 : (F.player A i).Caps (fun _ => false) (fun f => (∃ c, ∃ e : Y → A.S.V, f = .ask (.hash c) fun y => .ret (e y)) ∨
        ∃ g, Known o enc g ∧ f = lift g) q d 0 := caps_serve _ (hA.2 i) (fun f s ⟨x, hx, e⟩ => by
      obtain ⟨g, e', k⟩ := hF x s hx
      have : Prod.fst <$> f.serve F.host s = code x <$> g := by
        rw [e]
        show Prod.fst <$> (F.host x s).bind _ = _
        rw [e', Law.map_bind, Law.map_eq, Law.bind_assoc]; rfl
      rw [this]
      rcases k with ⟨c, v, rfl⟩ | ⟨r, rfl⟩ | ⟨y, v, hy, rfl, k⟩
      · exact .inl ⟨c, code x ∘ v, rfl⟩
      · exact .inr ⟨.ret (code x r), .inr ⟨_, rfl⟩, rfl⟩
      · exact .inr ⟨.ask y fun r => .ret (enc y r), .inl ⟨y, hy, rfl⟩, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (k r))⟩) _
    exact single C T Q Y β R A.S (mark i) _ o enc o q d n ∅ (caps_mark (caps_of_skel c2 c1.skel) (fun x => by cases x <;> rfl) (by rw [one_mul]))⟩
  exact ⟨meets, Lifting.pads _ _ _ _ B o o enc q d n meets⟩
theorem transfers : Transfers := by
  intro Q α R o E p p' P x hE hx
  refine ⟨fun h => ?_, fun g => ⟨abs_sub_le_iff.2 ⟨?_, ?_⟩, mix_root hE hx fun σ host s hs => (g σ host s hs).2.1,
    mix_root hE hx fun σ host s hs => (g σ host s hs).2.2⟩⟩
  · simpa using mix_le hE le_rfl hx (p' := p) (P' := fun _ => True) fun σ host s hs => by simpa using h σ host s hs
  · have := mix_le hE zero_le_one hx (p := p) (p' := p') (P := P) (P' := P) fun σ host s hs => by
      linarith [(abs_sub_le_iff.1 (g σ host s hs).1).1]
    linarith
  · have := mix_le hE zero_le_one hx (p := p') (p' := p) (P := P) (P' := P) fun σ host s hs => by
      linarith [(abs_sub_le_iff.1 (g σ host s hs).1).2]
    linarith
theorem caps_less {Q α : Type} {R : Q → Type} {S : Regs} {c : Q → Bool} {ok} {t : Tree S Q R α} {q d n n'} (h : t.Caps c ok q d n)
    (l : n ≤ n') : t.Caps c ok q d n' := by
  induction t generalizing q d n n' with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) l⟩
  | layer m f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 l⟩
theorem whole : Whole := by
  intro Q α R S start c ok t q d h ht
  induction t generalizing q d h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b q d h (ht b hb)
  | ask x k ih =>
    intro r
    have := caps_less (ht.2 r) (Nat.sub_le h _)
    split_ifs
    exacts [⟨d, caps_weaker (fun _ _ => trivial) this⟩, ih r q d h this]
  | act m op k ih => exact fun i => ih i q d h (ht.2 i)
  | layer l f k ih => exact ih q (d - 1) h (Unrolled.caps_more ht.2.2.2 (Nat.sub_le _ _) le_rfl)
end Quantum.Extract
