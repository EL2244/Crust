import Rime.Mldsa87.Masked.Proof.Box.Built
import Rime.Mldsa87.Proof.Game.MassWorkKey
import Rime.Mldsa87.Proof.Game.RarePlan
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Masked Rime.Mldsa87.Keygen
section
variable {Q α β : Type} {R : Q → Type} {n m : ℕ}
def Spent (n : ℕ) (p : Prog Q R α) : Prop := Law.Calls (fun _ => true) p n
theorem Spent.mono {p : Prog Q R α} (h : Spent n p) (l : n ≤ m) : Spent m p := Law.calls_mono h l
theorem Spent.pure (a : α) : Spent n (Pure.pure a : Prog Q R α) := trivial
theorem Spent.pure0 (a : α) : Spent 0 (Pure.pure a : Prog Q R α) := trivial
theorem Spent.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Spent n p) (h' : ∀ a, Spent m (f a)) : Spent (n + m) (p >>= f) :=
  calls_add h h'
theorem Spent.ite {b : Prop} {d : Decidable b} {p q : Prog Q R α} (h : Spent n p) (h' : Spent m q) :
    Spent (n + m) (@_root_.ite _ b d p q) := by
  split_ifs; exacts [h.mono (by omega), h'.mono (by omega)]
theorem Spent.elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Spent n p) (h' : ∀ a, Spent m (f a)) :
    Spent (n + m) (o.elim p f) := by
  cases o; exacts [h.mono (by omega), (h' _).mono (by omega)]
theorem Spent.each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Spent n (f i)) : Spent (k * n) (Common.each k f) := calls_each h
theorem Spent.map {p : Prog Q R α} {f : α → β} (h : Spent n p) : Spent n (f <$> p) := Spent.bind (m := 0) h fun _ => trivial
theorem spent_call (x : Q) : Spent 1 (call x : Prog Q R _) := calls_one _
theorem spent_sample (q : PMF α) : Spent 0 (sample q : Prog Q R α) := calls_sample _
theorem spent_steer {hash : Bytes → Prog Q R Out} (h : ∀ y, Spent 1 (hash y)) (A t hd mu w) : Spent 16 (steer hash A t hd mu w) :=
  Spent.bind (Spent.each fun _ => .map (h _)) fun _ => .bind (Spent.each fun _ => .map (h _)) fun _ => .pure0 _
theorem spent_digest {hash : Bytes → Prog Q R Out} (h : ∀ y, Spent 1 (hash y)) (k m) : Spent 2 (digest hash k m) :=
  Spent.bind (h _) fun _ => .bind (h _) fun _ => .pure0 _
end
variable {ρ : Row} {W : World ρ.n}
theorem spent_H (x : Masked.Point ρ W) : Spent 1 (Masked.H x) := calls_one _
theorem spent_own (u) : Spent 1 (own (W := W) u) := calls_one _
theorem spent_fips (u) : Spent 1 (Masked.fips (W := W) u) := calls_one _
theorem spent_offer : Spent 1 (offer (W := W)) := by
  unfold offer; exact Spent.bind (spent_sample _) fun r => spent_H (.handle r)
theorem spent_values (g a u salt) : Spent (2 * ρ.K + 3) (values (W := W) g a u salt) := by
  unfold values
  apply Spent.mono
  repeat' first
    | with_reducible first
      | apply Spent.ite | exact Spent.pure0 _ | exact Spent.pure _ | exact spent_H _ | exact spent_own _ | exact spent_fips _ | exact spent_call _
      | exact spent_sample _
      | apply Spent.bind | apply Spent.each | apply Spent.map | apply Spent.elim | intro _
    | split | dsimp only
  omega
theorem spent_picks (g c pad) : Spent (ρ.K * 16) (picks (W := W) g (Masked.fips (W := W)) c pad) := Spent.each fun _ => spent_steer spent_fips ..
theorem spent_masks (a S lab) : Spent ρ.n (masks (W := W) a S lab) := by
  unfold masks
  apply Spent.mono
  repeat' first
    | with_reducible first
      | apply Spent.ite | exact Spent.pure0 _ | exact Spent.pure _ | exact spent_H _ | exact spent_own _ | exact spent_fips _ | exact spent_call _
      | exact spent_sample _
      | apply Spent.bind | apply Spent.each | apply Spent.map | apply Spent.elim | intro _
    | split | dsimp only
  omega
theorem spent_share (a S v X k c) : Spent (ρ.n + 3) (share (W := W) a S v X k c) := by
  unfold share
  refine Spent.mono (n := 1 + (1 + (1 + (ρ.n + 0) + 0))) (Spent.bind (spent_H (.coin ..)) fun _ =>
    .bind (spent_own (.coins _)) fun _ => ?_) (by omega)
  generalize accept _ _ _ _ _ _ _ = b
  exact .ite (.bind (spent_H (.mask ..)) fun _ => .bind (spent_masks ..) fun _ => .pure0 _) (.pure0 _)
theorem spent_session (g a y s) : Spent (5 * Share.work ρ) (session (W := W) g a y s) := by
  unfold Share.work
  cases y <;> simp only [session] <;> (try split) <;> (try exact .pure _) <;> apply Spent.mono
  repeat' first
    | with_reducible first
      | apply Spent.ite | exact Spent.pure0 _ | exact Spent.pure _ | exact spent_H _ | exact spent_own _ | exact spent_fips _ | exact spent_call _
      | exact spent_sample _ | exact spent_offer | exact spent_values .. | exact spent_picks .. | exact spent_share .. | exact spent_digest spent_fips ..
      | apply Spent.bind | apply Spent.each | apply Spent.map | apply Spent.elim | intro _
    | split | dsimp only
  all_goals ring_nf; omega
theorem spent_held {α : Type} {n : ℕ} (a : Held (setting ρ W)) {p : Z ρ W α} (h : Spent n p) : Spent n (p.via (a.answer (T := signer ρ W))) :=
  Law.calls_mono (calls_via (k := 1) h fun | .h _ | .f _ => calls_one _ | .own _ | .pair .. => trivial) (by omega)
theorem work_holds : Work := fun ρ _ W => by
  have n : ρ.n ≤ (setting ρ W).width := Nat.le_add_right ..
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  unfold work
  refine ⟨?_, fun x y s => ?_, fun k least weak f s => ?_⟩
  · refine Spent.mono (Spent.bind (spent_sample _) fun _ => .bind (.each fun _ => .ite (cost_H _) (.pure0 _)) fun _ => .pure0 _) ?_
    omega
  · cases y <;> simp only [answer] <;> (try split) <;> (try split) <;> (try exact trivial)
    · exact Spent.mono (Spent.bind (cost_round1 ..) fun _ => .pure0 _) (by omega)
    · exact Spent.mono (Spent.bind (cost_round ..) fun _ => .pure0 _) (by omega)
    · exact Spent.mono (Spent.bind (cost_recover ..) fun _ => .pure0 _) (by dsimp only [setting] at *; nlinarith)
    · exact Spent.mono (Spent.bind (spent_sample _) fun _ => .map (cost_sign ..)) (by omega)
    · exact Spent.mono (Spent.map (spent_held _ (spent_session ..))) (by omega)
  · unfold final
    refine Spent.mono (Spent.elim (.pure0 _) fun _ => .bind (cost_check ..) fun _ => .elim (.pure0 _) fun _ =>
      .bind (n := 7) (Core.calls_pointOf (fun _ => calls_one _) ..) fun _ => .pure0 _) ?_
    dsimp only [setting] at *; omega
end Rime.Mldsa87.MaskedForm.Model
