import Rime.Mldsa87.Proof.KeyGeneration.EndShapeTop
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufCount
import Rime.Mldsa87.Stamped.Statement.Rows
import Rime.Proof.Bound.RowSide
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
open Common.Hop (Flat)
open Rime.Bound (steps_mark made_pair made_signer sends_on signer_steps pair_steps even flat_laws flat_none)
theorem _root_.Common.Hop.Shaped.solver'' {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} (tl : Tools) (ls : Lasts)
    {L : Layer I R α I' R' α'} {o o' F} {data : L.σ → T} {fits c w j k} (h : Shaped L o o' data fits c w j False)
    (hF : ∀ A, F A = L.run A) (hc : c 1 = k) : Solver L o o' F data fits k w False :=
  let ⟨a, Inv, r, s, f, _⟩ := h
  Shaped.solver' tl ls ⟨a, Inv, r, s, f, False.elim⟩ hF hc False.elim False.elim False.elim
theorem leads_dealt (tl : Tools) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r j : ℕ) :
    ShapedAbove (toDealt T C' ld r) Call.isOra Dealt.Call.isOra (·.2.1.data) (·.Fits ld) (max · (width G))
      (work G w * (work G w + width G + 1)) 1 j False :=
  let ⟨a, Inv, b, c, _, d⟩ := Shape.profiled tl G T C' ld w r h; ⟨_, Inv, a, c, d, b, False.elim⟩
theorem made_prf (F : Prf) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : Shaped (toKey F i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 1 j False := by
  refine ⟨fun _ x => .ask (.inr x) .ret, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  simp only [toKey]
  split_ifs
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem rowsKey (tl : Tools) (ls : Lasts) (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w}
    (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey T w C' ld r := by
  refine ⟨fun i => ?_, fun c j i => ?_, fun c i => ?_⟩
  · obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
    exact ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩
      (made_signer G.W.identity i 1)).mono (by simp) fun _ _ => trivial).solver' tl ls (fun A => by rw [tl.composes])
      rfl False.elim False.elim
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine ((Shaped.comp' tl ls le_rfl (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      fun _ _ => trivial, False.elim⟩ (made_pair G.W.kem _ j i 1)).mono (by simp) fun _ _ => trivial).solver' tl ls (fun A => ?_)
      rfl False.elim False.elim
    rw [tl.composes, tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine ((Shaped.comp' tl ls le_rfl (fits := (·.Fits ld)) ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      f, False.elim⟩ (made_prf G.W.prf i 1)).mono (w' := 2 * (work G w * (work G w + 2)) + 1) (by simp only [max_self]; omega)
      fun _ d => d.1).solver' tl ls (fun A => ?_)
      rfl False.elim False.elim
    rw [tl.composes, tl.composes]
theorem key_steps (F : Prf) {ι : Type} [Fintype ι] (i : ι) :
    (toKey F i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  simp only [toKey]; split_ifs
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
theorem asksKey (tl : Tools) (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    AsksKey T w C' ld r := by
  refine ⟨fun i A N s y => ?_, fun c j i A N s y => ?_, fun c i A N s y => ?_⟩
  · obtain ⟨a, -, d⟩ := Shell.eufShape G T C' ld w h
    obtain ⟨_, b⟩ := (made_signer G.W.identity i 1).reads
    exact Law.calls_mono (sends_on tl b (signer_steps _ i) (sends_on tl a d s) y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_pair G.W.kem (G.n ^ 2) j i 1).reads
    have := sends_on tl (kem G T c C' ld w r (fun _ => false) h).1 (steps_mark _ (kem G T c C' ld w r (fun _ => true) h).2) s
    rw [tl.composes] at this
    exact Law.calls_mono (sends_on tl b (pair_steps _ _ j i) this y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_prf G.W.prf i 1).reads
    obtain ⟨Inv, -, d⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    have := sends_on tl (prf G T c C' ld w r (fun _ => false) h).1 (steps_mark _ d) s
    rw [tl.composes] at this
    exact Law.calls_mono (sends_on tl b (key_steps _ i) this y) (by beta_reduce; omega)
theorem flat_use : Flat Use.law := fun u => by cases u <;> exact even fun _ => rfl
variable {G : Setting} {T : Signer G}
theorem flat_name : Flat (DrawName.law (G := G)) := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_deal : Flat (Deal.law (G := G)) := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_pt : Flat (Point.law (G := G)) := fun u => by
  cases u <;> first | exact flat_name _ | exact flat_deal _ | exact even fun _ => rfl
theorem flat_cell : Flat (Cell.law (G := G)) := fun u => by
  cases u
  case seed i x => cases x <;> exact even fun _ => rfl
  all_goals first | exact flat_name _ | exact flat_deal _ | exact flat_use _ | exact even fun _ => rfl
theorem flatKey (h : Flat T.law) (C' : PieceSet G) (ld : Party G) (r : ℕ) : FlatKey T C' ld r :=
  have o : Flat (laws (Ora.law (T := T)) (Cell.law (G := G))) := flat_laws
    (fun | .h x => flat_pt x | .a _ => (even fun _ => rfl) | .s x => h x | .f _ => even fun _ => rfl) flat_cell
  ⟨flat_laws (flat_none _) o, o, fun _ => ⟨o, o⟩, fun _ c => flat_use c.2, fun _ => flat_none _, fun _ _ => flat_none _⟩
end Rime.Mldsa87.Bound
