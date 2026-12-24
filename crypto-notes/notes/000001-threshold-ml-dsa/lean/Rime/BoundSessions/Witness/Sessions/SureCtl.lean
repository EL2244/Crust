import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.SignBase
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open Rime.Live.Sign (ev ev_bind ev_map ev_pure ev_call ev_each nd_call nd_bind nd_map nd_each nd_ite nd_pure nd_digest all_bind all_pure)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept maskOf
variable {ρ : Row} {W : World ρ.n}
theorem take_cut (b : Block) : B.take 32 (b.cut 0 80) = b.cut 0 32 := by
  funext i
  have : 0 + i.val < 80 := by omega
  simp only [B.take, B.slice, Block.cut, dif_pos this, Nat.zero_add]
theorem join_cut {m : ℕ} (b : Block) : Masked.join (b.cut m 80) (b.cut 0 m) = b.cut 0 80 := by
  funext i
  simp only [Masked.join, Block.cut, Nat.zero_add]
  split_ifs with h
  · rfl
  · congr 2; omega
theorem nd_tags {Q : Type} {R : Q → Type} {F : Fin ρ.n → (u : Use) → Prog Q R u.Ans} (hF : ∀ j u, NoDraw (F j u)) (i S c lab) :
    NoDraw (Masked.tags (W := W) F i S c lab) := by
  refine nd_each _ _ fun j => nd_ite _ (nd_bind (hF _ _) fun _ => ?_) (nd_pure _)
  split_ifs
  exacts [nd_map _ (hF _ _), nd_map _ (hF _ _), nd_pure _]
theorem nd_pairs (i S c lab) : NoDraw (Masked.tags (W := W) (Masked.pair (W := W)) i S c lab) :=
  nd_tags (F := Masked.pair (W := W)) (fun _ _ _ => trivial) i S c lab
theorem xor_swap {n : ℕ} (a b c : B n) : Rime.xor (Rime.xor a b) c = Rime.xor (Rime.xor a c) b := by
  funext i; apply Fin.ext; simp only [Rime.xor]; exact Nat.xor_right_comm ..
theorem xor_twice {n : ℕ} (a b : B n) : Rime.xor (Rime.xor a b) b = a := by
  funext i; apply Fin.ext; simp only [Rime.xor]; exact Nat.xor_xor_cancel_right ..
theorem fold_twice {n : ℕ} {ι : Type} (f : ι → B n) (l : List ι) (x : B n) :
    l.foldr (fun j s => Rime.xor s (f j)) (l.foldr (fun j s => Rime.xor s (f j)) x) = x := by
  have pass (l : List ι) (x b : B n) : l.foldr (fun j s => Rime.xor s (f j)) (Rime.xor x b) =
      Rime.xor (l.foldr (fun j s => Rime.xor s (f j)) x) b := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldr_cons, List.foldr_cons, ih, xor_swap]
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, List.foldr_cons, pass, ih, xor_twice]
theorem gated_twice (sd : Seed) (t : Fin ρ.n → B 80) : Masked.gated (Masked.gated sd t) t = sd := fold_twice _ _ _
end Rime.BoundSessions.Model.Honest
