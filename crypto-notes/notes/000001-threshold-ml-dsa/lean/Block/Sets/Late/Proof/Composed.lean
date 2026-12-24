import Block.Sets.Late.Proof.ToCore
import Block.Sets.Late.Proof.Core
import Block.Sets.Proof.CheapToCore
/-! # The counts of the reduction, and the steps joined -/
noncomputable section
namespace Block.Sets.Late
open Common Common.Threshold Moulin Classical
open MoulinUnaided (Light layerOf lightHosts law_mono)
open MoulinTracked.Signer (lines18)
open Block.Late (notes Twin)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]

/-- The same events, as a log of the scheme with the old notes. -/
def back {Q : Caps} (w : Log (shadow Q)) : Log (Sets.shadow Q) :=
  ⟨w.pub, w.events.map fun | .step i n x o l => .step i n x o l | .corrupt i => .corrupt i⟩
theorem twin_back {Q : Caps} (w : Log (shadow Q)) : Twin (back w) w := by
  constructor
  · funext i
    refine propext ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
    obtain ⟨e, h, q⟩ := List.mem_map.1 h
    cases e <;> cases q; exact h
  · funext i n c
    refine propext ⟨fun ⟨o, l, h⟩ => ?_, fun ⟨o, l, h⟩ => ⟨o, l, List.mem_map.2 ⟨_, h, rfl⟩⟩⟩
    obtain ⟨e, h, q⟩ := List.mem_map.1 h
    cases e <;> cases q; exact ⟨o, l, h⟩
theorem late_light (Q : Caps) : Light Move.isOracle Core.Call.isOracle (coreHost Q) 42 12 := by
  have up {c k} (h : ∀ x s, (Sets.coreHost Q x s).Calls c k) (x s) : (coreHost Q x s).Calls c k := by
    obtain ⟨f, e, -⟩ := host_eq (c := ⟨back s.log, s.state, s.shared⟩) (twin_back s.log) x
    exact (congrArg (Prog.Calls c · k) e).mpr (h _ _).map
  exact ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => serve_call ..⟩ | cases h),
    up (cheapToCore Q).oracles, up (cheapToCore Q).messages⟩
theorem toCore_eq (Q : Caps) (C : Finset ℕ) : ∃ first, ∀ A, toCore Q C A =
    (layerOf first (coreHost Q) fun r : Forgery τ × _ => (r.1.msg, r.1.sig)).run A :=
  ⟨(((), fun i => if i ∈ C then some .init else .none), ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init,
    (.empty, ⟨0, 0, fun _ => .none, fun _ => .none⟩), .init _⟩), fun A => funext fun _ => by
    rw [(lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (late_light Q)).1 A]
    refine congrArg (_ <$> ·) ?_
    simp only [Model.play, pure_bind, serve_via]; rfl⟩
omit U in
theorem counted : Counted := fun Q C A n M hn hM => by
  obtain ⟨f, e⟩ := toCore_eq Q C; obtain ⟨f', e'⟩ := simulator_eq Q
  obtain ⟨h₁, h₂⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f _ (late_light Q)).2.1 A n M hn hM
  obtain ⟨h₃, h₄⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f' _ (Core.cheap Q)).2.1 _ _ _ h₁ h₂
  simp only [reduction, e, e']
  exact ⟨fun i => law_mono (h₃ i) (by omega), fun i => law_mono (h₄ i) (by omega)⟩
omit U in
theorem online_holds : Online := fun Q C A h => (toCore_holds Q C A h.1).trans (simulated Q _ h.2)
end Block.Sets.Late
