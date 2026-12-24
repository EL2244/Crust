import MoulinHelped.Counted.Proof.Programs.AlgTab
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Common
variable {α β Q : Type} {R : Q → Type}

theorem leaves_then {P : α → Prop} {T : β → Prop} {f : α → Prog Q R β} (h : ∀ a, P a → Leaves T (f a)) :
    ∀ {p : Prog Q R α}, Leaves P p → Leaves T (p.bind f)
  | .ret a, e => h a e | .draw .., e => fun b => leaves_then h (e b) | .ask .., e => fun b => leaves_then h (e b)
theorem leaves_any : ∀ p : Prog Q R α, Leaves (fun _ => True) p
  | .ret _ => trivial | .draw _ k => fun b => leaves_any (k b) | .ask _ k => fun b => leaves_any (k b)
theorem sim_meets {γ : Type} {δ} {J : Port Q R} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : _root_.Cost.Run γ} (h : Sim δ J P p m)
    {T : α → Prop} : Leaves T p → Sim δ J (fun a y g => P a y g ∧ T a) p m := by
  induction h with
  | ret h => exact fun l => .ret ⟨h, l⟩
  | ask hc _ ih => exact fun l => .ask hc fun r w hr => ih r w hr (l r)
  | draw C b hC _ ih => exact fun l => .draw C b hC fun z hz => ih z hz (l _)
  | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
theorem ex_meets {E δ v c n} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {T : α → Prop} (h : _root_.Cost.Ex E δ J v p r c n) (h' : Leaves T p) :
    _root_.Cost.Ex E δ J v p (fun a w => r a w ∧ T a) c n := ⟨(sim_meets h.out h').mono fun _ _ _ g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩⟩
end MoulinHelped.Counted.Programs.Simulator
