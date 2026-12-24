import Graupel.Keygen.Quantum.Proof.Claim.Front
import Graupel.Keygen.Quantum.Proof.Claim.Layers
import Graupel.Keygen.Quantum.Proof.Late.Many
import Graupel.Keygen.Quantum.Proof.Early.Named
import Graupel.Keygen.Quantum.Proof.Claim.Acting
/-! # The reduction to ideal channels passes calls -/
set_option maxRecDepth 8000
namespace Graupel.Keygen.Quantum
open Common Common.Hop Links MoulinUnaided.EngineWire

theorem weigh_side {Q' Z β : Type} {R' : Q' → Type} {V : Z → Type} {o' : Q' → Bool} {f : Prog Z V β} {j k n : ℕ}
    (u : Law.Plain (fun _ => true) f j) (l : j ≤ n) : Weigh (R' := R') o' k (f.via fun z => .ask (.inr z) .ret) n := by
  induction f generalizing j n with
  | ret b => trivial
  | draw => exact u.elim
  | ask z g ih => exact ⟨u.2.1.trans_le l, fun v => ih v (u.2.2 v) (Nat.sub_le_sub_right l 1)⟩
open Early MoulinUnaided.EngineWire.Tosses in
theorem profile_compiler {G α} {F : Moulin.Engine.Face G} {Γ : Suite G} {c : F.Q → Bool} (L : Limits) :
    (compiler α F Γ L).Profile (askMark c) (Join.netMark c false) (max · 2) := profile_of_wide fun x u hx => by
  rcases x with (y | _ | _ | _ | _ | y | _) | y <;> try cases hx
  · exact ⟨.ask (.inl (.base y)) .ret, rfl, fun _ => ⟨hx, le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨inCells (Lifted.look u.2.2.2.toss y), ?_, fun _ => weigh_side (plain_look _ y) (le_max_right ..)⟩
    simp only [Early.wide]
    rw [host_move, MoulinUnaided.EngineWire.wire, serve_map]
    erw [serve_call]
    simp only [Early.compiling, Early.tossing, Lifted.ideal, inCells, Common.via_map, Functor.map_map]
    rfl
  · refine ⟨inCells (part (Lifted.look u.2.2.2.toss) y), ?_, fun _ => weigh_side (j := 2) ?_ (le_max_right ..)⟩
    · refine (congrArg ((fun r => (r.1.1, u.1, r.1.2, r.2)) <$> ·) (bind_pure_comp (fun r : Asked F Γ (.inr y) × _ => ((r.1, u.2.1), r.2))
        (Early.compiling L u.1 (.inr y) u.2.2))).trans ?_
      simp only [Early.compiling, Functor.map_map]
      rfl
    · rcases y with ⟨p | m, i⟩ <;> exact (_root_.Quantum.plain_map _).2 (plain_look _ _)
namespace Claim
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) {K₀ : Type} {κ : Channels.Capsule K₀} {σ : Channels.Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → MoulinUnaided.Written.Input (OnKem.format J) κ → Key)
attribute [local irreducible] Layer.Profile Layer.comp in
theorem profile_compiled (h : Early.Named) :
    (Solvers.compiled loads F Q L party G).Profile mark (Program.Quantum.mark fun x => Late.shared (.inl x)) (max · 2) := by
  have c : (Early.compiler (Threshold.Forgery types) (J.face loads F Q) J.engine L).Profile (Early.mark fun x => Late.shared (.inl x))
      (Program.Quantum.mark fun x => Late.shared (.inl x)) (max · 2) := by
    rw [Early.mark_eq, Program.Quantum.mark_eq]; exact profile_compiler L
  exact profile_mono (Pass.profile_comp (is_guarded party G h).2.profile c) fun k => show 0 + max k 2 ≤ max k 2 by omega
attribute [local irreducible] Layer.Profile left atRun Program.translate Common.Layer.run Cut.guarded Layer.comp Is Solvers.compiled in
theorem lowers (h : Early.Named) : Lowers := fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G _ g => by
  have s := Layers.many_simulator (Λ := J.late) (loads := loads) (F := F) (Q := Q) (n := n) (naming L (Program.setup T N C R))
  have b := Layers.many_translate (Λ := J.late) (T := T) (N := N) (C := C) (loads := loads) (F := F) (Q := Q) (R := R)
  have d := (Late.named J.late T N C loads E F).2.2 Q |>.2 g
  refine ⟨(((((is_compiled L party G h).comp s.is).comp b).comp d).comp (Late.passes_simulator (C := C)).is).mono le_rfl (by norm_num) (by norm_num),
    profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_compiled L party G h) s.profile)
      b.passes.profile) d.passes.profile) Late.profile_simulator) fun k => show max (0 + (0 + (0 + max k 2))) 2 ≤ max k 2 by omega⟩
attribute [local irreducible] Layer.Profile atRun lowered Common.Layer.run OnKem.alone Own.passed Layer.comp Solvers.lowered Ideal.Rows Late.simulate in
theorem signingSolvers (h : Early.Named) (hN : Ideal.Named) (hB : Ideal.Behind) : SigningSolvers :=
  fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G Φ g 𝒜 q d c M u => by
  obtain ⟨⟨e, p⟩, pr⟩ := lowers h T N C R J loads E F Q L n K₀ κ σ party G Φ g
  obtain ⟨a, s⟩ := Late.acts_atRun (g := g) (acts_lowered L n h (acts_left party G (.of_caps u.1))) (moves_lowered L n (Join.lower_kem party G _) u.2)
  have := hB T N C loads E F _ _ _ _ _ mark 4 _ _ 𝒜 q d c M M p pr u (e _ ▸ (Late.acts_simulate a s).2)
  rw [show 4 * 2 ^ 22 = 2 ^ 24 by norm_num] at this
  exact ⟨(composes ..).trans (((hN T N C loads E F).1 _).trans (congrArg _ (e _))), this⟩
end Claim
end Graupel.Keygen.Quantum
