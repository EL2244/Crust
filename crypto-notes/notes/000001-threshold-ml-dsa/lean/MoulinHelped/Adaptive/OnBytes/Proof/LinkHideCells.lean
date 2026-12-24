import Common.Hops.Proof.On
import MoulinHelped.Proof.ByteGauss
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideLayer
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideRest
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
variable {G : Setup} {M : ℕ}

abbrev KC (M : ℕ) := Keyed.Cell Common.Dig (Hd M) Rest
abbrev KA (M : ℕ) : KC M → Type := Keyed.Cell.Ans fun _ : Rest => Stream
abbrev LA := Two Cell.Ans Names.Ans
abbrev BA (M : ℕ) := Two LA (KA M)
abbrev νL := laws Cell.law Names.law
abbrev νK (M : ℕ) : (c : KC M) → PMF (KA M c) := Keyed.Cell.law fun _ : Rest => unif Stream
abbrev νB (M : ℕ) := laws νL (νK M)
scoped instance : DecidableEq (Cell ⊕ Names) := fun a b => propDecidable (a = b)
scoped instance : DecidableEq ((Cell ⊕ Names) ⊕ KC M) := fun a b => propDecidable (a = b)
def Alike (z : Cell ⊕ Names) : Prop := (∃ P, Free P z) ∨ ∃ w y, z = .inl (.pub (.g w y)) ∧ ¬ Led y
abbrev ledAt (n : Common.Dig) (x : Rest) : Cell ⊕ Names := .inl (.pub (.g x.1 (encode [List.ofFn n] ++ x.2)))
theorem ledAt_inj {n n' x x'} (h : ledAt n x = ledAt n' x') : n = n' ∧ x = x' := by
  simp only [ledAt, Sum.inl.injEq, Cell.pub.injEq, Fun.g.injEq] at h
  exact ⟨(led_inj h.2).1, Prod.ext h.1 (led_inj h.2).2⟩
theorem Alike.ne_led {z} (h : Alike z) (n x) : z ≠ ledAt n x := by
  rintro rfl; rcases h with ⟨_, h⟩ | ⟨w, y, e, h⟩
  · exact h
  · cases e; exact h ⟨n, List.prefix_append ..⟩
theorem Alike.ne_name {z} (h : Alike z) (c) : z ≠ .inr (.name c) := by
  rintro rfl; rcases h with ⟨_, h⟩ | ⟨w, y, e, -⟩
  exacts [h, by cases e]
theorem alike_run (x) : Alike (runAt x) := .inl ⟨[x.1], by simp, fun _ => List.mem_singleton.2 rfl⟩
def head (u : Stream) : Common.Dig := fun i => u (i.castLE (by decide))
theorem head_law : (unif Stream).map head = unif Common.Dig := Byte.marginal _ (Fin.castLE_injective _)
theorem read_head (u : Stream) : u.read 0 64 = List.ofFn (head u) := by
  refine List.ext_getElem (by simp [Stream.read]) fun i h _ => ?_
  have l : i < 64 := by simpa [Stream.read] using h
  simp only [Stream.read, List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add, nth, head]
  rw [dif_pos (by omega)]; rfl
abbrev early (M : ℕ) := Hop.under (V := KA M) LA (Key.earlyCall (N := Common.Dig) (Y := fun _ : Rest => Stream) (may M))
abbrev late (M : ℕ) := Hop.under (V := KA M) LA (Key.lateCall (N := Common.Dig) (Y := fun _ : Rest => Stream) (may M))
theorem early_eq : Keyed.early (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
    Hop.box (Keyed.Cell.law fun _ => unif Stream) () (Key.earlyCall (may M)) fun _ => True := by unfold Keyed.early; congr 1
theorem sound_first (x) : Sound ({ seeds := x } : HiddenStore G) :=
  ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun _ ⟨_, h, _⟩ => (by cases h), fun _ h => (by cases h)⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
