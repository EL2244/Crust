import Rime.Estimates.Model.Functions
import Rime.Estimates.Repair.Proof.KeyGeneration.CountTac
import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTac
import Rime.Estimates.Repair.Proof.OverTerms
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Classical Function Shared.Games Common
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
section
variable {Q α β ι : Type} {R : Q → Type} {c : Q → Bool} {n m k : ℕ} {p q : OptionT (Prog Q R) α}
theorem few_bind {f : α → OptionT (Prog Q R) β} (h : Few c n p) (h' : ∀ a, Few c m (f a)) : Few c (n + m) (p >>= f) :=
  calls_optionBind h h'
theorem few_max {b : Prop} {d : Decidable b} (h : Few c n p) (h' : Few c m q) : Few c (max n m) (@ite _ b d p q) := by
  split_ifs; exacts [h.mono (le_max_left ..), h'.mono (le_max_right ..)]
theorem few_elim {o : Option β} {f : β → OptionT (Prog Q R) α} (h : Few c n p) (h' : ∀ a, Few c m (f a)) :
    Few c (max n m) (o.elim p f) := by cases o; exacts [h.mono (le_max_left ..), (h' _).mono (le_max_right ..)]
theorem few_list {l : List ι} {g : ι → OptionT (Prog Q R) α} (hl : l.length ≤ k) (h : ∀ i, Few c n (g i)) :
    Few c (k * n) (l.mapM g) := Law.calls_mono (calls_optionMapM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem few_lists {l : List ι} {g : ι → OptionT (Prog Q R) Unit} (hl : l.length ≤ k) (h : ∀ i, Few c n (g i)) :
    Few c (k * n) (l.forM g) := Law.calls_mono (calls_optionForM fun i _ => h i) (Nat.mul_le_mul_right _ hl)
theorem zero_pure (a : α) : Few c 0 (pure a : OptionT (Prog Q R) α) := trivial
theorem zero_fail : Few c 0 (failure : OptionT (Prog Q R) α) := trivial
end
variable {G : Setting} {T : Signer G} {α : Type} {a : Keygen.Op T → Bool} {k : ℕ}
theorem less_le {i : Party G} {f : Party G → Bool} (h : f i = false) : ((List.finRange G.n).filter f).length ≤ G.n - 1 := by
  have := List.length_filter_lt_length_iff_exists.2 ⟨i, List.mem_finRange i, show ¬ f i = true by simp [h]⟩
  rw [List.length_finRange] at this; omega
theorem above_le (i : Party G) : (above i).length ≤ G.n - 1 := less_le (i := i) (by simp)
theorem below_le (i : Party G) : (below i).length ≤ G.n - 1 := less_le (i := i) (by simp)
theorem seats_le : (parties G).length ≤ G.n := by simp [parties]
def rare : Keygen.Op T → Bool | .dec .. | .take .. => true | _ => false
structure Quiet (a : Keygen.Op T → Bool) : Prop where off : ∀ {y}, rare y = false → (a y).toNat ≤ 0
theorem mk_of {y : Keygen.Op T} {n : ℕ} (h : (a y).toNat ≤ n) : Law.Calls a (call y : Mid T _) n := calls_call _ h
variable (h : Quiet a) {C' : PieceSet G} {ld : Party G} {p : Description G} {i : Party G} {m : ℕ}
include h
theorem zero_route (z : Ora T) : Law.Calls a (route i m z) 0 := by
  unfold route
  split <;> first | exact calls_map (mk_of h.off rfl) | exact mk_of (h.off rfl) | exact calls_map (mk_of (h.off rfl))
theorem zero_text {q : Y T α} : Few a 0 (text i m q) := calls_via (k := 0) (Shape.calls_none q.run) (zero_route h)
theorem zero_quit : Few a 0 (quit : W T α) := Shape.calls_map (mk_of (h.off rfl))
theorem zero_keep (b : Prop) : Few a 0 (keep b : W T Unit) := few_ite (fun _ => trivial) fun _ => zero_quit h
theorem zero_rest (j) : Few a 0 (Still.Keygen.restOf (T := T) C' i m j) := few_mapM fun _ => few_ite (fun _ => trivial) fun _ => zero_text h
theorem zero_start (mine) : Few a 0 (Still.Keygen.start (T := T) C' p i m mine) := by
  unfold Still.Keygen.start; apply Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact below_le _ | exact above_le _ | exact seats_le | apply len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem zero_found (s : Up T) (V e) : Few a 0 (Still.Keygen.found i m s V e) := by
  unfold Still.Keygen.found; apply Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact below_le _ | exact above_le _ | exact seats_le | apply len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem zero_one (s : Up T) (mine e) : Few a 0 (Still.Keygen.replyOne p i m s mine e) := by
  unfold Still.Keygen.replyOne; apply Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | exact zero_found h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact below_le _ | exact above_le _ | exact seats_le | apply len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem zero_claim (s : Up T) (r b) : Few a 0 (Still.Keygen.claim s r b) := by
  unfold Still.Keygen.claim; split
  · exact few_then (zero_keep h _) fun _ => few_ite (fun _ => few_then (mk_of (h.off rfl)) fun _ => trivial) fun _ => trivial
  · trivial
theorem zero_recover (s : Up T) (r) : Few a 0 (Still.Keygen.recover p i s r) := by
  refine few_then (zero_text h) fun _ => few_then (zero_claim h ..) fun o => ?_
  cases o; exacts [few_then (zero_keep h _) fun _ => few_map (zero_text h), trivial]
theorem few_three (hd : ∀ ct, (a (.dec m ct)).toNat ≤ k) (b c d e f x y z) :
    Few a ((G.n - 1) * k) (Still.Keygen.replyThree (T := T) p i m b c d e f x y z) := by
  unfold Still.Keygen.replyThree
  refine few_then (zero_text h) fun _ => few_then (zero_text h) fun _ => ?_
  refine (few_bind (m := 0) (few_list (below_le i) fun j => few_bind (few_mk (mk_of (hd _))) fun _ => zero_text h)
    fun _ => zero_text h).mono (by simp)
omit h in
theorem zero_foldlM {β γ : Type} {l : List β} {f : γ → β → W T γ} (hf : ∀ x y, Few a 0 (f x y)) (x₀ : γ) :
    Few a 0 (l.foldlM f x₀) := by
  induction l generalizing x₀ with
  | nil => exact zero_pure _
  | cons y l ih => rw [List.foldlM_cons]; exact few_then (hf _ _) fun _ => ih _
theorem zero_third (V₂ e sid A R) : Few a 0 (Still.Keygen.third (T := T) C' ld i m V₂ e sid A R) := by
  unfold Still.Keygen.third; apply Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact below_le _ | exact above_le _ | exact seats_le | apply len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
theorem zero_onTwo (R b c d e f x) : Few a 0 (Still.Keygen.onRun (T := T) C' ld p i m R (.two b c d e f) (.two x)) := by
  simp only [Still.Keygen.onRun]
  refine few_then (zero_text h) fun _ => few_then (zero_keep h _) fun _ => few_then (few_mk (mk_of (h.off rfl))) fun _ => ?_
  split
  · exact few_then (zero_pure _) fun _ => few_then (few_mk (calls_pure _)) fun _ => zero_pure _
  · exact few_then (zero_foldlM (fun _ _ => by split <;> first | exact zero_third h .. | exact zero_pure _) _) fun _ =>
      few_then (few_mk (calls_pure _)) fun _ => zero_pure _
theorem few_onThree (ht : ∀ j V ct, (a (.take i j V ct)).toNat ≤ k) (R b c d e f x y z u v w) :
    Few a ((G.n - 1) * k) (Still.Keygen.onRun (T := T) C' ld p i m R (.three b c d e f x y z u) (.three v w)) := by
  simp only [Still.Keygen.onRun]
  refine few_then (zero_text h) fun _ => few_then (zero_text h) fun _ => few_then (zero_keep h _) fun _ => ?_
  refine (few_bind (m := 0) (few_list (below_le i) fun j => few_ite (fun _ => (zero_pure _).mono (Nat.zero_le k))
    fun _ => few_bind (few_mk (mk_of (ht _ _ _))) fun _ => zero_text h) fun _ => ?_).mono (by simp)
  refine few_then (zero_text h) fun _ => ?_
  split
  · exact few_then (few_map (few_mk (mk_of (h.off rfl)))) fun _ => zero_pure _
  · split
    · exact few_then (zero_pure _) fun _ => zero_pure _
    · exact few_then (zero_text h) fun _ => zero_pure _
theorem zero_onFour (R b c d e f x y z u v w) :
    Few a 0 (Still.Keygen.onRun (T := T) C' ld p i m R (.four b c d e f x y z u v) (.four w)) := by
  simp only [Still.Keygen.onRun]; apply Few.mono
  repeat' first
    | with_reducible first
      | exact zero_pure _ | exact zero_fail | exact zero_text h | exact zero_quit h | exact zero_keep h _ | exact zero_rest h ..
      | apply few_bind | apply few_map | apply few_discard | apply few_max | apply few_elim | apply few_list | apply few_lists
      | exact below_le _ | exact above_le _ | exact seats_le | apply len_zip | exact le_rfl
    | exact mk_of (h.off rfl) | intro _ | dsimp only | split
  all_goals first | exact Nat.mul_le_mul_left _ le_rfl | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl⟩ | rfl | simp
end Rime.Estimates.Repair.Costs
