import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Rime.Proof.KeyGeneration.CountTac
import Rime.Proof.KeyGeneration.EndShapeTac
import Rime.Proof.KeyGeneration.Up
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop Rime.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shape
section
variable {Q α β ι : Type} {R : Q → Type} {c : Q → Bool} {n m k : ℕ} {p q : OptionT (Prog Q R) α}
theorem few_bind {f : α → OptionT (Prog Q R) β} (h : Shape.Few c n p) (h' : ∀ a, Shape.Few c m (f a)) : Shape.Few c (n + m) (p >>= f) :=
  calls_optionBind h h'
theorem few_max {b : Prop} {d : Decidable b} (h : Shape.Few c n p) (h' : Shape.Few c m q) : Shape.Few c (max n m) (@ite _ b d p q) := by
  split_ifs; exacts [h.mono (le_max_left ..), h'.mono (le_max_right ..)]
theorem few_elim {o : Option β} {f : β → OptionT (Prog Q R) α} (h : Shape.Few c n p) (h' : ∀ a, Shape.Few c m (f a)) :
    Shape.Few c (max n m) (o.elim p f) := by cases o; exacts [h.mono (le_max_left ..), (h' _).mono (le_max_right ..)]
theorem few_list {l : List ι} {g : ι → OptionT (Prog Q R) α} (hl : l.length ≤ k) (h : ∀ i, Shape.Few c n (g i)) :
    Shape.Few c (k * n) (l.mapM g) := Law.calls_mono (calls_optionMapM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem few_lists {l : List ι} {g : ι → OptionT (Prog Q R) Unit} (hl : l.length ≤ k) (h : ∀ i, Shape.Few c n (g i)) :
    Shape.Few c (k * n) (l.forM g) := Law.calls_mono (calls_optionForM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem zero_pure (a : α) : Shape.Few c 0 (pure a : OptionT (Prog Q R) α) := trivial
theorem zero_fail : Shape.Few c 0 (failure : OptionT (Prog Q R) α) := trivial
end
variable {G : Setting} {T : Signer G} {α : Type} {a : Keygen.Op T → Bool} {g k : ℕ}
theorem len_less {i : Party G} {f : Party G → Bool} (h : f i = false) : ((List.finRange G.n).filter f).length ≤ G.n - 1 := by
  have := List.length_filter_lt_length_iff_exists.2 ⟨i, List.mem_finRange i, show ¬ f i = true by simp [h]⟩
  rw [List.length_finRange] at this; omega
theorem len_above (i : Party G) : (above i).length ≤ G.n - 1 := len_less (i := i) (by simp)
theorem len_below (i : Party G) : (below i).length ≤ G.n - 1 := len_less (i := i) (by simp)
theorem len_parties : (parties G).length ≤ G.n := by simp [parties]
def rare : Keygen.Op T → Bool | .dec .. | .take .. | .kid _ | .ids .. | .guessKid .. => true | _ => false
structure Quiet (a : Keygen.Op T → Bool) : Prop where off : ∀ {y}, rare y = false → (a y).toNat ≤ 0
theorem mk_of {y : Keygen.Op T} {n : ℕ} (h : (a y).toNat ≤ n) : Law.Calls a (call y : Mid T _) n := calls_call _ h
def Ids (a : Keygen.Op T → Bool) (g : ℕ) : Prop :=
  (∀ j, (a (.kid j)).toNat ≤ g) ∧ (∀ j l, (a (.ids j l)).toNat ≤ g) ∧ ∀ j d, (a (.guessKid j d)).toNat ≤ g
variable (h : Quiet a) {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
include h
theorem zero_route (z : Ora T) : Law.Calls a (route i m z) 0 := by
  unfold route
  split <;> first | exact Shape.calls_map (mk_of (h.off rfl)) | exact mk_of (h.off rfl)
theorem zero_text {q : Y T α} : Shape.Few a 0 (text i m q) := calls_via (k := 0) (Shape.calls_none q.run) (zero_route h)
theorem zero_quit : Shape.Few a 0 (quit : W T α) := Shape.calls_map (mk_of (h.off rfl))
theorem zero_keep (b : Prop) : Shape.Few a 0 (keep b : W T Unit) := few_ite (fun _ => trivial) fun _ => zero_quit h
theorem zero_rest (j) : Shape.Few a 0 (restOf (T := T) C' i m j) := few_mapM fun _ => few_ite (fun _ => trivial) fun _ => zero_text h
theorem zero_start (mine) : Shape.Few a 0 (Keygen.start (T := T) C' p i m mine) := by
  unfold Keygen.start; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem zero_found (s : Up T) (V e) : Shape.Few a 0 (found i m s V e) := by
  unfold found; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem zero_one (s : Up T) (mine e) : Shape.Few a 0 (replyOne p i m s mine e) := by
  unfold replyOne; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | exact zero_found h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem zero_claim (s : Up T) (r b) : Shape.Few a 0 (claim s r b) := by
  unfold claim; split
  · exact few_then (zero_keep h _) fun _ => few_ite (fun _ => few_then (mk_of (h.off rfl)) fun _ => trivial) fun _ => trivial
  · trivial
theorem zero_recover (s : Up T) (r) : Shape.Few a 0 (Keygen.recover p i s r) := by
  refine few_then (zero_text h) fun _ => few_then (zero_claim h ..) fun o => ?_
  cases o; exacts [few_then (zero_keep h _) fun _ => few_map (zero_text h), trivial]
theorem few_three (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (b c d e f x y z) :
    Shape.Few a ((G.n - 1) * k) (replyThree (T := T) p i m b c d e f x y z) := by
  unfold replyThree; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (hd _) | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
theorem few_onTwo (hg : Ids a g) (R b c d e f x) : Shape.Few a (G.n * g) (onRun (T := T) C' ld p i m R (.two b c d e f) (.two x)) := by
  simp only [onRun]; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | exact mk_of (hg.1 _) | exact mk_of (hg.2.1 _ _) | intro _ | dsimp only | split
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ G.n from i.pos)
  simp [e, Nat.add_mul]
theorem few_onThree (hg : Ids a g) (ht : ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (R b c d e f x y z u v w) :
    Shape.Few a (G.n * g + (G.n - 1) * k) (onRun (T := T) C' ld p i m R (.three b c d e f x y z u) (.three v w)) := by
  simp only [onRun]; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | exact mk_of (hg.2.2 _ _) | exact mk_of (ht _ _ _) | intro _ | dsimp only | split
  simp
theorem zero_onFour (R b c d e f x y z u v w) :
    Shape.Few a 0 (onRun (T := T) C' ld p i m R (.four b c d e f x y z u v) (.four w)) := by
  simp only [onRun]; apply Shape.Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..

      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact len_above _ | exact len_below _ | exact len_parties | apply Keygen.len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  simp
end Rime.Costs
