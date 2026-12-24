import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.KeySeed.Solvers
/-! # The oracles of the signing solvers have finite answers -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Common Common.Threshold Whole Links MoulinUnaided MoulinUnaided.EngineWire Graupel.Proof Graupel.Proof.Two
open KeySeed (small_nothing small_oracle small_prf small_fixed small_label small_inner)

theorem small_raw {G : Moulin.Engine.Setup} (Γ : Suite G) : KeySeed.Small (Early.Raw (Γ := Γ)) :=
  .among [Γ.plan.Fp, Γ.plan.W, Γ.plan.V, Early.Grid]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_secret (Λ : Tools) : KeySeed.Small (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)) := (KeySeed.Small.const _).two (.const _)
theorem small_cell : KeySeed.Small Late.Cell.Ans := .among [Digest, Bits, Vow]
  (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_stream : KeySeed.Small Stream.Ans := .among [Stream.Ans (.projection 0), Stream.Ans (.claims 0), Stream.Ans (.forms 0)]
  (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
  fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem small_central {E : Evaluator} (F : Primitives E) (T N C) : KeySeed.Small (IdealKeygen.Solver.central F T N C).V := by
  have : Finite (setup E T N C).Share := inferInstanceAs (Finite RQ)
  exact ((((small_oracle.two small_prf).comp small_nothing).comp
    (.among [Dig, Dig × Rounded] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, nofun⟩ <;> infer_instance)
      (by rintro (_ | _); exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]))).comp (.const _)).comp small_nothing
theorem coded : Coded := fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G _ g => by
  have z := small_nothing
  have a : KeySeed.Small (Solvers.left (J := J) loads F Q party G).V := ((((z.two z).two z).two z).two z).two z
  have b : KeySeed.Small (Solvers.compiled (J := J) loads F Q L party G).V := ((a.two z).two (.const _)).two (small_raw _)
  have d : KeySeed.Small ((Solvers.lowered (J := J) loads F Q L n party G g).comp (Ideal.front T N C loads F)).V :=
    ((((b.two z).two z).two (small_secret _)).two small_cell).two (small_stream.two z)
  have c := small_central F T N C
  have top := (small_inner.two small_label).two small_fixed
  have f := d.comp (L' := IdealKeygen.Solver.forger F T N C) (((c.two small_fixed).two small_label).two small_inner)
  have e := d.comp (L' := IdealKeygen.Solver.generator F T N C) ((c.two small_fixed).two (small_inner.two small_label))
  have out := KeySeed.Small.const (Z := Bytes) Out
  exact ⟨KeySeed.Coded.none.two (d.two small_oracle), KeySeed.Coded.none.two (d.two (small_oracle.two small_prf)),
    KeySeed.Coded.none.two (d.two (c.two top)), KeySeed.Coded.none.two (d.two (c.two top)), KeySeed.Coded.none.two e,
    fun _ => KeySeed.Coded.none.two (d.two ((((c.two small_fixed).two small_label).two z).two small_inner)),
    KeySeed.Coded.two out f, KeySeed.Coded.two out (f.two z), KeySeed.Coded.two out (f.two z), fun _ => KeySeed.Coded.none.two (e.two z)⟩
theorem small_public : KeySeed.Small Links.Public.Ans := (small_oracle.two small_stream).two (.const _)
theorem small_hash {G : Moulin.Engine.Setup} (Γ : Suite G) : KeySeed.Small (Game.Raw (Γ := Γ)) :=
  .among [Γ.plan.Fp × Γ.plan.W, Γ.plan.V, Early.Grid]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun z => by cases z <;> simp only [List.mem_cons, true_or, or_true]
theorem coded_left {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (a : KeySeed.Small R) : KeySeed.Coded (Two R R') Sum.isLeft := by
  rw [show (Sum.isLeft : Q ⊕ Q' → Bool) = Sum.elim (fun _ => true) fun _ => false from funext fun z => by cases z <;> rfl]
  exact KeySeed.Coded.two a .none
theorem keysCoded : KeysCoded := fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G _ => by
  have z := small_nothing
  have o : KeySeed.Small (Game.Oracles.Ans J) := small_public.two (small_hash _)
  have l {Y : Type} {RY : Y → Type} : KeySeed.Coded (Two (Game.Outer.Ans J) RY) (onBelow Sum.isLeft) := (coded_left o).two .none
  have d {X : Type} {RX : X → Type} : KeySeed.Small (Solvers.reading J loads F Q L n RX).V := z.two z
  have y : KeySeed.Small (Solvers.real (J := J) loads F Q L n party G).V := d.two (z.two z)
  have a : KeySeed.Small (Solvers.left (J := J) loads F Q party G).V := ((((z.two z).two z).two z).two z).two z
  have c : KeySeed.Small (Solvers.compiled (J := J) loads F Q L party G).V := ((a.two z).two (.const _)).two (small_raw _)
  have p := c.two (small_public.two (small_secret J.late))
  exact ⟨⟨(coded_left o).two (y.two (z.two (.const _))), (coded_left o).two (y.two (z.two (.const _))),
    (coded_left o).two ((y.two z).two ((z.two z).two ((KeySeed.Small.const _).two (.const _)))), KeySeed.Coded.two o ((y.two z).two z),
    fun _ => l.two ((d.two (z.two z)).two z), l.two ((d.two (z.two z)).two z), l.two (d.two ((z.two z).two z)),
    l.two (d.two (((z.two z).two z).two (.const _))), (coded_left o).two (d.two (((z.two z).two z).two z))⟩,
    fun _ => KeySeed.Coded.none.two p, fun _ _ _ _ => KeySeed.Coded.none.two p⟩
end Graupel.Keygen.Quantum.Claim
