import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Mldsa87.Model.Protocol
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {n m : ℕ}
def Cost (n : ℕ) (p : Y T α) : Prop := Law.Calls (fun _ => true) p.run n
theorem Cost.mono {p : Y T α} (h : Cost n p) (l : n ≤ m) : Cost m p := Law.calls_mono h l
theorem Cost.pure (a : α) : Cost n (Pure.pure a : Y T α) := trivial
theorem Cost.fail : Cost n (failure : Y T α) := trivial
theorem Cost.pure0 (a : α) : Cost 0 (Pure.pure a : Y T α) := trivial
theorem Cost.fail0 : Cost 0 (failure : Y T α) := trivial
theorem Cost.bind {p : Y T α} {f : α → Y T β} (h : Cost n p) (h' : ∀ a, Cost m (f a)) : Cost (n + m) (p >>= f) :=
  calls_optionBind h h'
theorem Cost.ite {b : Prop} {d : Decidable b} {p q : Y T α} (h : Cost n p) (h' : Cost m q) : Cost (n + m) (@_root_.ite _ b d p q) := by
  split_ifs; exacts [h.mono (by omega), h'.mono (by omega)]
theorem Cost.elim {o : Option β} {p : Y T α} {f : β → Y T α} (h : Cost n p) (h' : ∀ a, Cost m (f a)) : Cost (n + m) (o.elim p f) := by
  cases o; exacts [h.mono (by omega), (h' _).mono (by omega)]
theorem Cost.mapM {l : List ι} {f : ι → Y T α} (hl : l.length ≤ G.width) (h : ∀ i, Cost n (f i)) : Cost (G.width * n) (l.mapM f) :=
  Law.calls_mono (calls_optionMapM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem Cost.all {l : List ι} {f : ι → Y T Unit} (hl : l.length ≤ G.width) (h : ∀ i, Cost n (f i)) : Cost (G.width * n) (Mldsa87.all l f) :=
  Law.calls_mono (calls_optionForM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem Cost.map {p : Y T α} {f : α → β} (h : Cost n p) : Cost n (f <$> p) := Cost.bind (m := 0) h fun _ => trivial
theorem Cost.discard {p : Y T α} (h : Cost n p) : Cost n (Functor.discard p) := Cost.bind (m := 0) h fun _ => trivial
theorem Cost.lift {p : X T α} (h : Law.Calls (fun _ => true) p n) : Cost n (OptionT.lift p) := calls_add (m := 0) h fun _ => trivial
theorem cost_H (x : Point G) : Cost 1 (H (T := T) x) := .lift (calls_one _)
theorem cost_expand (x : Key) : Cost 1 (expandA (T := T) x) := .lift (calls_one _)
theorem cost_sample (q : PMF α) : Cost 0 (OptionT.lift (sample q) : Y T α) := .lift (calls_sample _)
theorem cost_test (p : Prop) : Cost 0 (test (T := T) p) := by unfold test; split_ifs <;> trivial
theorem cost_need (o : Option α) : Cost 0 (need (T := T) o) := trivial

theorem len_parties : (parties G).length ≤ G.width := by simp [parties, Setting.width]
theorem len_filter {l : List ι} {p : ι → Bool} (h : l.length ≤ n) : (l.filter p).length ≤ n := (List.length_filter_le ..).trans h
theorem len_zip {l : List ι} {l' : List α} (h : l.length ≤ n) : (l.zip l').length ≤ n := by rw [List.length_zip]; omega
theorem len_above (i : Party G) : (above i).length ≤ G.width := len_filter len_parties
theorem len_below (i : Party G) : (below i).length ≤ G.width := len_filter len_parties
theorem len_others (i : Party G) : (others i).length ≤ G.width := len_filter len_parties
theorem len_led (i : Party G) : (dealtBy i).length ≤ G.width := len_filter (Nat.le_add_left ..)
theorem len_held (i : Party G) : (held i).length ≤ G.width := len_filter (Nat.le_add_left ..)

theorem cost_tries (key sid) (C : PieceSet G) (l) : Cost l.length (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact .fail
  | cons r l ih =>
    unfold pieceTries
    exact (Cost.bind (cost_H _) fun _ => .bind (cost_need _) fun _ => .ite (.pure0 _) ih).mono (by simp; omega)
theorem cost_piece (seed sid) (C : PieceSet G) : Cost 65 (piece (T := T) seed sid C) :=
  (Cost.bind (cost_H _) fun _ => cost_tries ..).mono (by simp)
theorem cost_keyId (K sid) (i j : Party G) : Cost 1 (keyId (T := T) K sid i j) := Cost.bind (cost_H _) fun _ => .pure0 _
theorem cost_payload (rs) (i j : Party G) : Cost G.width (dealSeeds (T := T) rs i j) :=
  Cost.mono (Cost.mapM (len_filter (len_led _)) fun _ => cost_H _) (Nat.mul_one _).le
theorem cost_view (V k) (es : Party G → Entry G) : Cost (G.width + 1) (view (T := T) V k es) :=
  Cost.mono (Cost.bind (Cost.mapM len_parties fun _ => cost_H _) fun _ => cost_H _) (by rw [Nat.mul_one])
theorem cost_load (P : Public G) (i x) : Cost (131 * G.width + 3) (load (T := T) P i x) := by
  unfold load
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  omega
theorem cost_check (p : Description G) (r) : Cost (G.width + 4) (check (T := T) p r) := by
  unfold check
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  omega
theorem cost_unbox (seed gid i b) : Cost 2 (unbox (T := T) seed gid i b) :=
  Cost.bind (cost_H _) fun _ => .bind (cost_H _) fun _ => .bind (cost_test _) fun _ => .pure0 _
theorem cost_recover (p : Description G) (seed i r) : Cost (132 * G.width + 9) (recover (T := T) p seed i r) :=
  (Cost.bind (cost_check ..) fun _ => .bind (cost_unbox ..) fun _ => .bind (cost_load ..) fun _ => .pure0 _).mono (by omega)
end Rime.Mldsa87.MaskedForm.Model
