import Gyre.Async.Quantum.Proof.Attackers.LazyBase
import Gyre.Async.Quantum.Proof.Attackers.LazyExc
open Gyre.Async.Game Gyre.Async.Hashed Common Quantum
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (z : Circ Fq (V L) ℕ)
  (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L) (h : In (V L) → Ans L)
  (σ : State ℕ (V L))
theorem params_base (strm) : p.params u τ υ π z strm = base p p.cor u z τ υ π strm := rfl
theorem excused_exc (b : C L) : p.excused b = excOf p b fun _ _ _ _ ro => ro := rfl
theorem own_exc : p.own u τ τ' υ π z =
    excOf p (tab (untabled p u z) (base p p.cor u z τ υ π (ownStrm p τ τ'))) fun _ _ _ _ ro => ro := by
  rw [← base_tab, ← params_base, ← excused_exc]
  rfl
def ownRoots (b : C L) : Roots L := fun s i prev N _ => (b.mkHeader s i prev N (keys τ s (prev.length + 1) i)
  ((σ.procs.findSome? fun x => (x.joinedAt s).filter (·.1 = i)).elim [] (·.2))).roots
theorem ownRoots_rd {ι : Type} {X : ι → Type} {p : Game.Setup L} {c : C L} {μ₀ μ w : ℕ} {o : ((i : ι) → X i) → C L}
    (hb : Rds (Ranged p) c μ₀ μ o) {τ : ((i : ι) → X i) → Place (V L) → V L} (hτ : Flat τ) {s prev} {N : List ℕ} (hs : Ranged p s)
    (hN : N.length ≤ 128) (hw : (c.layout s prev).length ≤ w) (i ro) :
    Rd (128 + (128 * (w * 130) + μ₀)) fun t => ownRoots (τ t) σ (tab c (o t)) s i prev N ro := by
  unfold ownRoots
  generalize (σ.procs.findSome? fun x => (x.joinedAt s).filter (·.1 = i)).elim [] (·.2) = sh
  have := Rd.app (fun t ks => ((tab c (o t)).mkHeader s i prev N ks sh).roots) (keys_rd hτ hs.2 (prev.length + 1) i)
    fun _ => roots_rd hb i prev hN hw hs.1.m _ sh
  exact this
abbrev realBase : C L :=
  base p (fun _ => true) u z (inField sidOf (Hashed.calls h τ)) (inField (·.s) (muls h)) π (ownStrm p τ τ')
theorem real_exc : Hashed.own p u h τ τ' π σ z = excOf p (tab (untabled p u z) (realBase p u z τ τ' π h))
    (ownRoots τ σ (tab (untabled p u z) (realBase p u z τ τ' π h))) := by
  rw [← base_tab]
  rfl
theorem exc_tab (c b : C L) (r) : excOf p (tab c b) r = tab c (excOf p (tab c b) r) := rfl
variable (L) in
theorem fields : Fields L := fun p u H z _ hz => by
  refine ⟨fun _ => sized hz, fun ι X τ τ' π hτ hτ' hπ => ⟨fun υ hυ => ?_, fun h h' σ hh hh' => ?_⟩⟩
  · simp only [own_exc p u z (τ _)]
    have hb := base_rds p p.cor u z (κ := 1) (fun y _ => hτ y) (fun y _ => hυ y) hπ (ownStrm_rd (p := p) hτ hτ')
    exact ⟨fun _ => exc_tab p _ _ _, exc_rds (ρ := 0) hb (fun _ hs => layout_le hz hs) (fun _ _ _ _ _ _ _ => .const _)
      (fun t => base_formsDealt p _ u z _ _ _ _) (by norm_num) (by norm_num)⟩
  · simp only [real_exc]
    have hb := base_rds p (fun _ => true) u z (calls_rd hh hτ) (muls_rd hh) hπ (ownStrm_rd (p := p) hτ hτ')
    refine ⟨fun _ => exc_tab p _ _ _, exc_rds (ρ := 128 + (128 * ((2 ^ 28 + 64) * 130) + 60 * 31)) hb
      (fun _ hs => layout_le hz hs) (fun s i prev N _ hs hN => ?_) (fun t => base_formsDealt p _ u z _ _ _ _)
      (by norm_num) (by norm_num), digs_rd hh hh'⟩
    exact ownRoots_rd σ hb hτ hs hN (layout_le hz hs prev) i _
end Gyre.Async.Quantum.Lazy
