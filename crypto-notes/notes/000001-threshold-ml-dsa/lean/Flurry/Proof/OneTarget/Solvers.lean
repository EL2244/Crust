import Flurry.Statement.OneTarget
import Flurry.Proof.QuantumTop
/-! # The reductions to MLWE-G and to one SelfTargetMSIS target are quantum programs -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Strong Setup Hop Ladder
variable {G : Setting} {I J α : Type}

theorem still_leaking (A : Mat) (τ : ℕ) (t : Vec 6 Fq) : Setup.Still (leaking (G := G) A τ t) :=
  ⟨fun _ K => by dsimp only [leaking]; split_ifs; exacts [rfl, ownKey_still _ _ K], putOff_still,
    fun _ _ _ K => by dsimp only [leaking]; split_ifs; exacts [fun _ => rfl, rfl, ownHint_still _ _ _ K]⟩
/-- A layer that draws the input of its player and passes all calls of `H` on. -/
abbrev drawL (first : I → P (J × Unit)) (α : Type) : Layer J (fun _ : Bytes => Out) α I (fun _ : Bytes => Out) α :=
  layerOf first (fun x s => (·, s) <$> call x) fun a _ => pure a
theorem run_drawL (first : I → P (J × Unit)) (D : J → P α) (i : I) : (drawL first α).run D i = first i >>= fun y => D y.1 := by
  rw [run_layerOf, around']
  refine congrArg (first i >>= ·) (funext fun y => ?_)
  rw [serve_still, via_self]; simp
theorem shaped_drawL {first : I → P (J × Unit)} (h : ∀ c i, Law.Calls c (first i) 0) (j : ℕ) :
    Shaped (drawL first α) (fun _ => true) (fun _ => true) (fun _ => ()) (fun _ => True) id 0 j False :=
  shaped_of_above (m := 0) (above_layerOf (fun x _ => ⟨x, id, rfl, fun _ => rfl⟩) fun c _ k =>
    ⟨fun i => Law.calls_mono (h c i) (Nat.zero_le _), fun _ _ hx => absurd rfl hx, fun _ _ => trivial⟩)

theorem solvers : Solvers := by
  intro G I _ K S qI w N0 bd n all
  refine ⟨fun a1 a2 σ1 σ2 τ => ?_, ?_⟩
  · exact solves_beside S N0 bd (J := Mat × Vec 6 Fq) (·.1) (fun j => leaking j.1 τ j.2) (won Past) (fun _ _ => rfl)
      (fun m j => ⟨fun _ => .act fun K h => by dsimp only [leaking]; split_ifs; exacts [h, fun _ _ _ _ => h],
        fun _ => putOff_within _ _, fun _ _ _ => .act fun K h => by
          dsimp only [leaking]; split_ifs; exacts [⟨Bool.toNat_le _, fun _ => h⟩, h, fun _ _ => h]⟩)
      (fun j => still_leaking j.1 τ j.2) (fun _ => opening (G.machine a1 a2) σ1 σ2)
      (fun i x => ((i.1.2, i.2 + image i.1.2 (x.1 + x.2)), (), (G.machine a1 a2).first,
        (opened (G.machine a1 a2) σ1 σ2 x Set.univ)⁻¹ • opened (G.machine a1 a2) σ1 σ2 x))
      (fun _ => (G.machine a1 a2).answer) fun _ _ => by unfold toKey toMlwe toLeak; rfl
  · have one (m : Bytes ⊕ Own G → Bool) (y n) (l : (m (.inl y)).toNat ≤ n) :
        Law.Calls (R := Over G fun _ => Out) m (call (Sum.inl y)) n := ⟨l, fun _ => trivial⟩
    have s := above_sim (o' := all) (J := Mat × (Fin G.U → Vec 5 ℤ) × (Fin G.U → Vec 6 Fq)) (A := (·.1))
      (core := fun i => solo (planted i.1 i.2.2))
      (last := fun i => readingAll (w := w) (sim i.1 (solo (planted i.1 i.2.2))) i.1 fun f _ x _ K =>
        let s : Vec 5 ℤ := (K.plant f.r.kid).elim 0 fun p => if h : p.1 < G.U then i.2.1 ⟨p.1, h⟩ else 0
        (((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z - scale (x i).2.2 (modq s))).find?
          fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0) : World.Target)) (w := 7 * 1 * w) (j := 2) _
      (fun _ _ => rfl) (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun m i => ⟨fun _ => ownKey_within _ _, fun _ => putOff_within _ _, fun _ _ _ => ownHint_within _ _ _ _⟩)
      (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
      (fun i rho f s => readingAll_calls (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
      fun i rho f s => Law.calls_mono (readingAll_calls (a := 0) (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K)
        _ _ _ _ _) (by simp)
    have d := shaped_drawL (α := World.Target) (first := fun i : (Rho × Mat) × Vec 6 Fq => do
      let g ← sample (each G.U fun _ => wideShift); let k ← sample (each G.U fun j => plantedKey i.1.2 i.2 (g j))
      pure ((i.1.2, g, k), ())) (fun _ _ _ _ _ _ => trivial) 2
    refine solves_of (Shaped.recode (Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (Shaped.comp one_le_two s d))
      (·.2.1) (fun t => ((), t, ())) (fun _ => rfl) fun _ h => h.2.1) rfl
      (by simp only [n, id, show max 1 2 = 2 from rfl, max_self]; ring_nf; omega) (fun 𝒜 => funext fun i => ?_)
      (uniform_comp (uniform_layerOf ..) (uniform_comp uniform_own (uniform_layerOf ..))) (small_const _)
      (fun _ h => Tables.Finite.size h) (Fills.lower (sending_idealL S N0 bd)
        (Fills.upper (adds_sim (fun _ => ⟨ownKey_still _, putOff_still, ownHint_still⟩) _)))
      (local_idealL S (.upper (local_sim _)))
    refine Eq.symm ((run_over ..).trans ((congrFun (composes ..) i).trans ((run_drawL ..).trans ?_)))
    simp only [run_playL]
    rfl
end Flurry.OneTarget
