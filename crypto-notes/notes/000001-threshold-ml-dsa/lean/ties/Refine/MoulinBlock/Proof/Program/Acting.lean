import Refine.MoulinUnaided.Proof.Program.Defs
import Refine.MoulinBlock.Statement.Maps
import Refine.MoulinBlock.Proof.MapsLinear
/-! # The two maps as matrices -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset

variable {a b : ℕ}
/-- A map on vectors over each module, which commutes with linear maps. -/
structure Natural (a b : ℕ) where
  on (S : Type) [AddCommGroup S] [Module Fp S] : (Fin a → S) → Fin b → S
  comm {S S' : Type} [AddCommGroup S] [Module Fp S] [AddCommGroup S'] [Module Fp S'] (f : S →ₗ[Fp] S') (e i) :
    f (on S e i) = on S' (f ∘ e) i
variable (Φ : Natural a b)
def Natural.row (i : Fin b) : Fin a → Fp := Φ.on (Fin a → Fp) (fun j => Pi.single j 1) i
def Natural.mat (i j : ℕ) : Fp := if h : i < b ∧ j < a then Φ.row ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
theorem Natural.sum {S : Type} [AddCommGroup S] [Module Fp S] (X : ℕ → S) (i : Fin b) :
    ∑ j ∈ range a, Φ.mat i j • X j = Φ.on S (fun j => X j) i := by
  have e := Φ.comm (Fintype.linearCombination Fp fun j : Fin a => X j) (fun j => Pi.single j 1) i
  rw [Fintype.linearCombination_apply] at e
  rw [show (fun j : Fin a => X j) = Fintype.linearCombination Fp (fun j : Fin a => X j) ∘ fun j => Pi.single j 1 from
    funext fun j => by simp, ← e, sum_range]
  exact sum_congr rfl fun j _ => by rw [Natural.mat, dif_pos ⟨i.2, j.2⟩]; rfl
theorem below_of {l : List U64} {n : ℕ} {x : ℕ → Fp} (h : Fps l n x) : Below P l fun i : Fin n => x i :=
  List.ext_getElem (by simp [nats, h.1]) fun i h1 h2 => by
    have hi : i < l.length := by simpa [nats] using h1
    have := h.2 i (h.1 ▸ hi)
    rw [getElem!_pos l i hi] at this
    simpa [nats, Word] using this
theorem fps_below {l : List U64} {n : ℕ} {y : Fin n → Fp} {x : ℕ → Fp} (h : Below P l y) (e : ∀ i : Fin n, y i = x i) : Fps l n x :=
  ⟨h.length, fun i hi => by
    have hl : i < l.length := h.length ▸ hi
    have := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem?_ofFn, hi, dif_pos, Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos l i hl, Word, this, e]⟩
theorem acts_of {L : Type} {I : program.outside.Linear L} {m : L} (h : Computes I m (Φ.on Fp)) :
    Acts ⟨I.apply m, I.transpose m⟩ a b Φ.mat where
  shares x f hx := spec_mono (h.1 x _ (below_of hx)) fun _ hr => fps_below hr fun i => (Φ.sum f i).symm
  weights y g hy := spec_mono (h.2 y _ (below_of hy)) fun _ ⟨t, ht, e⟩ => fps_below ht fun j => by
    have := e (Pi.single j 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    rw [this, sum_range]
    refine sum_congr rfl fun i _ => ?_
    have s := Φ.sum (fun k => if k = j.val then (1 : Fp) else 0) i
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, j.2, if_true] at s
    rw [s, mul_comm]
    congr 2
    funext k
    simp [Pi.single_apply, Fin.ext_iff]
def lineSums (A : MoulinTracked.Lines.p18.Public) : Natural 4953953 (670400 + 670400) := ⟨fun _ _ _ => sums A, fun f e i => sums_map f A e i⟩
def mixing : Natural 670400 670208 := ⟨fun _ _ _ => Block.Joined.Box.mixed, fun f e i => mixed_map f e i⟩
theorem on_mk (f) (h) (S : Type) [AddCommGroup S] [Module Fp S] : (Natural.mk (a := a) (b := b) f h).on S = f S := rfl
theorem mixing_on (S : Type) [AddCommGroup S] [Module Fp S] : mixing.on S = Block.Joined.Box.mixed := on_mk _ _ S
theorem mixer_acts {m} (h : IsMixer m) : let I := maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear
    Acts ⟨I.apply m, I.transpose m⟩ 670400 670208 mixing.mat := acts_of mixing (by rw [mixing_on]; exact h)
end Refine.MoulinBlock.Prog
