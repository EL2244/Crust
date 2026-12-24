import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Model.Sessions
import Rime.BoundSessions.Proof.Sessions.SharePlan
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Masked Rime.Keygen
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
theorem spent_tag {j : Fin ρ.n} (c lab) : Spent (1 + 1) (Masked.tag (Masked.pair (W := W) j) c lab) := by
  refine Spent.bind (calls_one _) fun _ => ?_
  split_ifs
  exacts [.map (calls_one _), .map (calls_one _), .pure _]
theorem spent_tags (i S c lab) : Spent (ρ.n * (1 + 1)) (Masked.tags (W := W) (Masked.pair (W := W)) i S c lab) :=
  Spent.each fun _ => Spent.mono (.ite (spent_tag ..) (.pure0 _)) (by omega)
theorem spent_session (g a y s) : Spent (5 * Share.work ρ) (session (W := W) g a y s) := by
  unfold Share.work
  cases y <;> simp only [session, Masked.step, free] <;> (try split) <;> (try exact .pure _) <;> apply Spent.mono
  repeat' first
    | with_reducible first
      | apply Spent.ite | exact Spent.pure0 _ | exact Spent.pure _ | exact spent_H _ | exact spent_own _ | exact spent_fips _ | exact spent_call _
      | exact spent_sample _ | exact spent_offer | exact spent_values .. | exact spent_picks .. | exact spent_share .. | exact spent_digest spent_fips .. | exact spent_tags ..
      | apply Spent.bind | apply Spent.each | apply Spent.map | apply Spent.elim | intro _
    | split | dsimp only
  all_goals ring_nf; omega
end Rime.BoundSessions.Model
