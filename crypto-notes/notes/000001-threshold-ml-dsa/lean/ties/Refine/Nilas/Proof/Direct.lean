import Refine.Nilas.Statement.Solvers
import Refine.Nilas.Proof.Seeded.Chain
/-! # The model's reductions around the step from the code, as quantum programs -/
noncomputable section
namespace Refine.Nilas.Direct
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Function Rust
open _root_.Nilas hiding Move Adversary Output State Solves Solvers
open _root_.Nilas.Plan _root_.Nilas.Layers _root_.Nilas.Steps
open Refine.Nilas.Code (Setting toModel run_layer moves_toModel)
open Refine.Nilas.Seeded (above_model counted_grow)
variable {Y : Setting} (mat : Rho × Mat → Rho → Mat)

theorem small_code : Hop.Small (Code.Move.isOracle (Y := Y)) Code.Move.Reply :=
  small_of_kinds (kinds Y.P) (by simp only [kinds, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by
      cases x <;> try cases hx
      next z => exact kinds_point (P := Y.P) (I := Y.I) z
theorem right_once {G Z₀ Z β σ₂ σ₃ : Type} {RG : G → Type} {V₀ : Z₀ → Type} {V : Z → Type}
    (p : Prog (G ⊕ Z) (Two RG V) β) (s₂ : σ₂) (s₃ : σ₃) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.bind (right (V₀ := V₀) ((·, s₃) <$> p)) (fun r => Prog.ret ((r.1, s₂), r.2)) = (·, s₂, s₃) <$> right p := by
  induction p with
  | ret x => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext ih)
theorem solves_of {I' Q α' T Z : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o' : Q → Bool}
    {F : Nilas.Adversary Y.P Y.I → I' → Prog Q R α'} {fits : T → Prop} {route k w} (h : Ready.Prepared ν o' F fits route k w) :
    Solves mat ν o' F fits route k w := by
  obtain ⟨σ, first, host, last, data, c, pin, hk, h, hF, hc, u, sm⟩ := h
  let L : Layer ((Rho × Mat) × List Bytes) (Nilas.Move.Reply (P := Y.P) (I := Y.I)) (Nilas.Output Y.I) I' R α' :=
    ⟨σ, Z, V, ν, first, host, last⟩
  obtain ⟨ans, Inv, r, s, f, -⟩ := (Shaped.comp (L' := L) hk (above_model mat k) h).mono
    (w' := 2 * w) (fits' := fun t : Unit × T => fits t.2) (by omega) fun _ h => h.2
  have g := Hop.grows _ _ _ _ _ _ _ _ _ ((Code.layer mat).comp L) Code.Move.isOracle o' _
    (fun _ (t : Unit × T) => fits t.2) ans (kinds Y.P) _ (fun N => 2 * w * (N + 2)) (2 * k) r
    (counted_grow (fun _ _ => True) s (fun _ => leaves_true _) (fun _ _ _ _ _ => leaves_true _) fun t _ _ _ hs _ => f t hs)
    ⟨fun z => by rcases z with z | z; exacts [z.elim, u.1 z], fun z => by rcases z with z | z; exacts [z.elim, u.2 z]⟩
    small_code sm (.inl (by simp only [id, hc]; omega))
  simp only [id, hc] at g
  refine ⟨_, _, _, _, _, ans, fun x t => ?_, (show (fun A => F (toModel mat A)) = _ from
    funext fun A => by rw [hF, ← run_layer, ← composes]) ▸ g⟩
  have e : ((Code.layer mat).comp L).host (.point x) t = (fun r => (r.1.1, r.1.2, r.2)) <$>
      Prog.bind (right (host (.point x) t.2)) fun r => Prog.ret ((r.1, t.1), r.2) := rfl
  refine e.trans ?_
  rw [pin]
  exact right_once ..
open Ready in
theorem solvers : Solvers := fun _ mat W σ0 _ U w _ hI =>
  ⟨fun p => solves_of mat (around_euf hI p), solves_of mat (around_msis hI w), fun u =>
    ⟨solves_of mat (around_lattice hI U u (by omega) (toKey_eq W w) (fun i => (calls_keyFix W i).mono (by simp; omega))
      fun i out st => (calls_keyEnd w i out st).mono (by omega)),
    solves_of mat (around_lattice hI U u (by omega) (toSis_eq W w) (fun i => (calls_sisFix W i).mono (by simp; omega))
      fun i out st => (calls_sisEnd w i out st).mono (by omega))⟩, fun u => solves_of mat (around_keyT hI W σ0 U w u),
    fun g => solves_of mat (around_sis hI W U w g),
    fun Λ G p => ⟨solves_of mat (around_forgers hI Λ G p).1, solves_of mat (around_forgers hI Λ G p).2⟩⟩
theorem cuts_of (ha : Nilas.Solvers) (hb : Nilas.U.Solvers) : Cuts := fun Y A _ U w hA mat n qI hI => by
  have m := moves_toModel mat _ hA
  have a := (ha Y.P Y.I Y.row.widths n U w qI hI).2.1 _ fun i => (m i).2.2
  have b := (hb Y.P Y.I Y.row.widths ShortLived.Many.sigma0 n U w qI hI).1 _ fun i => (m i).2.2
  exact ⟨a.1, a.2, b.2⟩
end Refine.Nilas.Direct
