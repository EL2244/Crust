import Common.Threshold.Statement.Machines
/-! # Proofs on what faults and ideal resources give away -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

theorem store_stays_hidden : StoreStaysHidden := by
  intro τ O RO S bad i j n
  refine ⟨fun hi => ⟨fun f keeps z h => ?_, fun t z h => ?_⟩, fun hi => ⟨fun f keeps z h => ?_, fun t z h => ?_⟩⟩
  · show Prog.ret ((Store.serve true bad (some i) (.get i n) h).1, z, (Store.serve true bad (some i) (.get i n) h).2) = _
    simp [Store.serve, hi]; rfl
  · show Prog.ret ((Store.serve false bad (some i) (.get j n) h).1, z, (Store.serve false bad (some i) (.get j n) h).2) = _
    simp [Store.serve, hi]; rfl
  · show Prog.ret ((Store.serve true bad (some i) (.get j n) h).1, z, (Store.serve true bad (some i) (.get j n) h).2) = _
    simp [Store.serve, hi]; rfl
  · show Prog.ret ((Store.serve false bad (some i) (.get j n) h).1, z, (Store.serve false bad (some i) (.get j n) h).2) = _
    simp [Store.serve, hi]; rfl

theorem noDraw_of_onOracles {O A α β : Type} {RO : O → Type} {Ans : A → Type} (f : α → β) :
    ∀ p : Prog O RO α, NoDraw (f <$> onOracles (Ask := A) (Ans := Ans) p) → NoDraw p
  | .ret _, _ => trivial
  | .draw _ _, h => h.elim
  | .ask _ k, h => fun v => noDraw_of_onOracles f (k v) (h v)

theorem tossed_list_draws_nothing : TossedListDrawsNothing := by
  intro Q R N Γ code hT sk ⟨k, D, m⟩ ⟨i, hi⟩
  have := hT.1 i 0 (.inl (.sign ⟨⟨k, committeeOf k⟩, D, m, ()⟩)) () (some sk)
  have hs : statementFor (Γ := Γ) i ⟨⟨k, committeeOf k⟩, D, m, ()⟩ = some (k, D, m) := by
    simp only [statementFor, statementOf, if_true]; exact if_pos hi
  simp only [hs] at this
  exact noDraw_of_onOracles _ _ this

theorem resources_are_fair : ResourcesAreFair := by
  intro Id O M X Y RO _ hide named parties f
  refine ⟨⟨fun _ _ _ x _ _ _ => ?_, fun _ _ _ x _ => ?_⟩, ⟨fun _ _ _ x _ _ _ => ?_, fun _ _ _ x _ => ?_⟩,
    fun _ _ _ x _ _ _ => ?_, fun _ _ _ x _ => ?_⟩ <;> cases x <;> rfl
theorem call_the_store : FaultsCallTheStore := fun _ _ _ _ =>
  ⟨fun e => e.false (.inr (.get (Classical.arbitrary _) 0)), fun e => e.false (.inr (.get (Classical.arbitrary _) 0))⟩

theorem list_over_mldsa_not_tossed : ListOverMldsaNotTossed := by
  intro full χ L ω N code h
  have := tossed_list_draws_nothing (Γ := World.rom.mldsa full χ (L + 1) ω) code h
    ((fun _ => 0, fun _ _ _ => 0), (0, 0)) ((1, {0}), {0}, []) (by simp)
  exact this (fun _ => 0) (fun _ => 0)
end Common.Threshold.Witness
