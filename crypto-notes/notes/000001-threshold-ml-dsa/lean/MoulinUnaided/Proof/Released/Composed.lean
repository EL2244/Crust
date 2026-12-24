import MoulinUnaided.Proof.Released.ToCore
import MoulinUnaided.Proof.Released.Core
/-! # The counts of the reduction, and the steps joined -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin Classical

/-- The same events, as a log of the scheme with the old notes. -/
def back {Q : Caps} (w : Log (shadow Q)) : Log (MoulinUnaided.shadow Q) :=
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
theorem late_light (Q : Caps) : Light Move.isOracle Core.Call.isOracle (lateHost Q) 42 12 := by
  have up {c k} (h : ∀ x s, (MoulinUnaided.coreHost Q x s).Calls c k) (x s) : (lateHost Q x s).Calls c k := by
    obtain ⟨f, e, -⟩ := lateHost_eq (c := ⟨back s.log, s.state, s.shared⟩) (twin_back s.log) x
    exact (congrArg (Prog.Calls c · k) e).mpr (h _ _).map
  exact ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => serve_call ..⟩ | cases h),
    up (cheapToCore Q).oracles, up (cheapToCore Q).messages⟩
theorem toCore_eq (Q : Caps) (C : Finset ℕ) : ∃ first, ∀ A, toCore Q C A =
    (layerOf first (lateHost Q) fun r : Forgery τ × _ => (r.1.msg, r.1.sig)).run A :=
  ⟨(((), fun i => if i ∈ C then some .init else .none), ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init,
    (.empty, ⟨0, 0, fun _ => .none, fun _ => .none⟩), .init _⟩), fun A => funext fun _ => by
    rw [(lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (late_light Q)).1 A]
    refine congrArg (_ <$> ·) ?_
    simp only [Model.play, pure_bind, serve_via]; rfl⟩
theorem counted : Counted := fun Q C A n M hn hM => by
  obtain ⟨f, e⟩ := toCore_eq Q C; obtain ⟨f', e'⟩ := simulator_eq Q
  obtain ⟨h₁, h₂⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f _ (late_light Q)).2.1 A n M hn hM
  obtain ⟨h₃, h₄⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f' _ (Core.cheap Q)).2.1 _ _ _ h₁ h₂
  simp only [reduction, e, e']
  exact ⟨fun i => law_mono (h₃ i) (by omega), fun i => law_mono (h₄ i) (by omega)⟩
theorem exact : Exact := fun i n x m y h => by
  unfold releases at h
  split at h
  swap; · cases h
  split at h
  swap; · cases h
  rename_i σ _ sid a msg p v W run
  obtain ⟨b, ld, -⟩ := Option.map_eq_some_iff.1 h
  refine ⟨.expandA b.hold.key.1, ?_, sid, b.task, a, msg, σ, v, W, b.D, b.dw, ?_⟩
  swap
  · simp only [Machine.step, run, Machine.online, ld, Option.elim]; rfl
theorem online_holds : Online := fun Q C A h => (toCore_holds Q C A h).trans (simulated Q _)
theorem composes_holds : Composes := fun ideal => by
  rintro Q C A α n M ⟨h1, range, calls, sends, cap⟩
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := online_holds Q C A h1
  unfold Caps.extra
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Released
