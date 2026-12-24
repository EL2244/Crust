import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Estimates.Model.Entries
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Sess
open Classical Function Shared.Games Shared.GamesRime Common
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_each {n : ℕ} (r : (x : Q) → Prog Q' R' (R x)) (f : Fin n → Prog Q R α) :
    (each n f).via r = each n fun i => (f i).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih, Hop.via_pure]
theorem via_call (r : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via r = r x := bind_pure (r x)
variable (f : Bytes → Prog Q R Out)
theorem pointOf_via (k msg y) : pointOf f k msg y = (pointOf call k msg y : P _).via f := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure, via_call]
end Rime.Estimates.Sess
namespace Rime.Estimates
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {P : Type} {A : P → Type} (x : P) (label : A x → Dig) (i : Party G)
theorem noise_calls : Law.Calls (fun _ => true) (noise x label i) (G.n + 1) :=
  calls_le (calls_one _) (fun _ => calls_each (n := 1) fun _ => calls_ite (calls_one _) (calls_ite (calls_one _) trivial)) (by omega)
theorem noise_only {c : Ask G P → Bool} (h : c (.h x) = false) (own : ∀ l, c (.own (.dither l)) = false)
    (pair : G.pairs → ∀ j l, j ≠ i → c (.pair j (.dither l)) = false) : Law.Calls c (noise x label i) 0 := by
  refine calls_le (n := 0) (m := G.n * 0) (calls_call _ (by simp [h])) (fun _ => calls_each fun j => ?_) (by omega)
  split_ifs with a b
  exacts [calls_call _ (by simp [own]), calls_call _ (by simp [pair b j _ a]), trivial]
theorem noise_noDraw : NoDraw (noise x label i) := by
  refine noDraw_bind (noDraw_call _) fun _ => noDraw_each fun j => ?_
  split_ifs
  exacts [noDraw_call _, noDraw_call _, trivial]
def blocks (K : Key) (k : Party G → Key) (lab : Dig) (j : Party G) : Strings :=
  if j = i then G.W.prf.use K (.dither lab) else if G.pairs then G.W.prf.use (k j) (.dither lab) else 0
theorem each_pure {Q β : Type} {R : Q → Type} {n : ℕ} (f : Fin n → β) : each n (fun j => (pure (f j) : Prog Q R β)) = pure f := by
  induction n with
  | zero => exact congrArg pure (funext fun j => j.elim0)
  | succ n ih => simp only [each, ih, pure_bind]; exact congrArg _ (Fin.cons_self_tail f)
end Rime.Estimates
