import Graupel.LockHides.Proof.Lead
import Graupel.Proof.Gauss.Key.NameTool
import Graupel.Statement.Reductions.SignAttempts
open Common.Hop Graupel.Proof.Hops.Keygen
noncomputable section
namespace Graupel.Proof.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Common (Game Layer Nothing onBelow)
variable {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {C : Caps} {E : Engine}

section
variable (up : (z : Inner) → Prog Q R z.Ans) (set : Cover)
theorem read_via (y) : read up set y = (read call set y).via up := by
  unfold read; cases set y
  exacts [(Hops.Keygen.via_call up _).symm, rfl]
theorem reading_via (z) : reading up set z = (reading call set z).via up := by
  rcases z with (y | _) | _
  exacts [read_via up set y, (Hops.Keygen.via_call up _).symm, (Hops.Keygen.via_call up _).symm]
theorem fresh_via (nb n) : fresh C E nb n set = (fresh C E nb n set : Prog Inner Inner.Ans _).via up := by
  unfold fresh; split <;> rfl
theorem arm_via (hash : Bytes → Prog Q' R' Out) (r : (x : Q') → Prog Q R (R' x)) (b k s γ o) :
    (arm E hash b k s γ o).via r = arm E (fun y => (hash y).via r) b k s γ o := by
  simp only [arm, balls, Hop.via_map, Hops.Keygen.via_each]
theorem written_via (k x mu b o a) : written E up k x mu b set o a = (written E call k x mu b set o a).via up := by
  cases a <;> simp only [written, keep, Option.elim, Hop.via_bind, Hop.via_map, Hops.Keygen.via_sample, Hop.via_pure, ← read_via]
theorem covered_via (x z sd) : covered up x z sd = (covered call x z sd).via up := by
  simp only [covered, Hop.via_map, Hops.Keygen.via_call]
theorem written_keeps (k x mu b o a) : Leaves (fun r => ∃ z, r.2.1 = a.map fun a => (short (o a.pick), a, z))
    (written E up k x mu b set o a) := by
  refine leaves_bind (leaves_true _) fun y _ => leaves_fmap ?_
  cases a
  exacts [⟨0, rfl⟩, leaves_map _ fun _ => ⟨_, rfl⟩]
variable {up} {mark : Q → Bool} {d : ℕ} (h : ∀ z, Law.Calls mark (up z) d)
include h
theorem calls_read (y) : Law.Calls mark (read up set y) d := by
  unfold read; cases set y
  exacts [h _, trivial]
theorem calls_written (k x mu b o a) : Law.Calls mark (written E up k x mu b set o a) d := fun _ _ => by
  refine Law.calls_map.2 ?_
  cases a
  exacts [trivial, Law.calls_map.2 (calls_read set h _)]
theorem calls_arm (b k s γ o) : Law.Calls mark (arm E (read up set) b k s γ o) (16 * d) :=
  Law.calls_map.2 (calls_each fun _ => Law.calls_map.2 (calls_read set h _))
omit h
theorem calls_fresh (nb n) : Law.Calls mark (fresh C E nb n set : Prog Q R _) 0 := by
  unfold fresh; split
  exacts [fun _ _ => trivial, trivial]
end

variable (C E)
abbrev Over (R' : Q' → Type) := Holder → Code (Two R' Nothing) Inner.Ans E.Block (Fin 8) Unit Cover
end Graupel.Proof.Sign.Boxed
