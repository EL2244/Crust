import RangeKeys.Proof.ShapesTop
import RangeKeys.Proof.TightQuantum
/-! # Shapes: the reductions after the step to one shape are quantum programs -/
noncomputable section
namespace RangeKeys.Shapes
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {Y : Pool G} {sh : Fin G.U → Shape G} {Z : Kinds}

theorem wrap_relays : Compose.Relays (wrap Y sh Z) Move.isHash Lists.Move.isHash (fun _ => ()) routine [] (fun _ => True) 0 1 where
  reads := by
    refine ⟨fun s x hx => ?_, fun _ x k hx => ⟨(hash_moveOf _ x).trans hx, le_max_left .., fun _ => trivial⟩⟩
    cases x with
    | hash | commit | draw => rfl
    | _ => cases hx
  calls := ⟨fun _ => trivial, fun x n hx _ => ⟨quiet x n hx, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  sends := ⟨fun _ => trivial, fun x n hx _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  uniform := ⟨fun e => e.elim, fun e => e.elim⟩
  passing _ x hx := by
    cases x with
    | hash | commit | draw => exact .inr ⟨.inl _, rfl, rfl, rfl⟩
    | _ => cases hx
  covers y hy := by
    cases y with
    | hash x => exact ⟨.hash x, rfl, rfl⟩
    | commit e op => exact ⟨.commit e op, rfl, rfl⟩
    | draw e σ => exact ⟨.draw e σ, rfl, rfl⟩
    | _ => cases hy
theorem after_of {E : Fin G.f ↪ Party G} {w : ℕ} {Q Z' I' α' T : Type} {R : Q → Type} {V : Z' → Type} [Nonempty α']
    (h : Y.Fit E w) {o' : Q → Bool} {F : RangeKeys.Adversary (bare G) → I' → Prog Q R α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare G)) → Prog (Q ⊕ Z') (Two R V) x.Reply} {k n c}
    (p : Solver.Prepared o' F fits ans k n c) : RunsAfter Y sh Z E w o' F fits ans k n c := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r0 := (Lists.relays (X := Z.dealing G) h).comp ((Full.relays (G := bare G) (X := bareDealing (Z.dealing G)) E).comp p)
  have r1 := (wrap_relays (Y := Y) (sh := sh) (Z := Z)).comp r0
  have r2 := (r1.mono (w' := 2 * (Y.perStep w * k + (G.N + 3) * (2 * n))) (by ring_nf; omega)).reduction small_shapes
  let L := (wrap Y sh Z).comp ((Lists.relay E Y (Z.dealing G)).comp ((Full.relay (G := bare G) E (bareDealing (Z.dealing G))).comp
    ⟨σ, Z', V, ν, first, host, last⟩))
  have e : (fun 𝒜 : Adversary Y sh Z => Layer.run ⟨σ, Z', V, ν, first, host, last⟩ (toFirst E (toLists 𝒜))) = L.run :=
    funext fun 𝒜 => by rw [toFirst, Full.toBase_relay (G := bare G) E, Lists.toFull_relay, ← wrap_run, composes, composes, composes]
  exact ⟨L.σ, L.ν, L.first, L.host, L.last, _, e ▸ r2⟩
theorem solvesAfter : SolvesAfter := fun _ _ _ _ _ _ h W σ0 u m =>
  have b := Lists.bare_fit h.base
  ⟨after_of h (Solver.prepared_msis b m), fun j => ⟨after_of h (rank_key b W m j), after_of h (rank_sis b W m j)⟩,
    fun j => after_of h (Tight.many_key b W σ0 u m j), after_of h (Tight.many_sis b W u m)⟩
theorem rest : Rest := by
  intro G Y sh Z E w h
  refine ⟨fun 𝒜 n m hA => ?_, fun _ j => ?_⟩
  · have z := (Full.toBase_asks (G := bare G) E (n := sent G n) (m := m)
      (toFull_asks h ((reduces G Y sh Z 𝒜).2.1 n m hA))).2
    exact ⟨(Solver.cuts (G := bare G) (E := E) _ z).1, rank_cut z, Tight.many_cut (G := bare G) E _ m z⟩
  · have r1 := (wrap_relays (Y := Y) (sh := sh) (Z := Z)).comp (ready_euf (X := Z.dealing G) h j)
    have r2 := (r1.mono (w' := 2 * Y.perStep w) (by omega)).reduction small_shapes
    let L := (wrap Y sh Z).comp (Solver.inward (eufWrap Y (Z.dealing G) j) IsLot)
    have e : (fun 𝒜 : Adversary Y sh Z => Lists.toEuf (toLists 𝒜) j) = L.run :=
      funext fun 𝒜 => by rw [toEuf_wrap, ← Solver.inward_run _ IsLot, ← wrap_run, composes]
    exact ⟨L.σ, L.ν, L.first, L.host, L.last, _, e ▸ r2⟩
end RangeKeys.Shapes
