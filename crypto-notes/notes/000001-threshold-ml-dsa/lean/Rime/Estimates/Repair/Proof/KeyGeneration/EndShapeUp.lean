import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeText
import Rime.Estimates.Repair.Proof.KeyGeneration.Up
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} {n : ℕ}
def sends : Op T → Bool | .tries | .showSi _ | .load .. | .name .. | .request .. => true | _ => false
def forwards : Op T → Bool | .pub z => hashes z | _ => false
def reaches (x : Op T) : Bool := sends x || forwards x
theorem route_calls (i : Party G) (m : ℕ) (z : Ora T) : Law.Calls reaches (route i m z) (1 * (hashes z).toNat) := by
  unfold route
  split <;> first | exact calls_map (calls_call _ (Nat.le_refl 0)) | exact calls_call _ (by simp [reaches, sends, forwards])
theorem few_text {i : Party G} {m : ℕ} {p : Y T α} (h : Few hashes 0 p) : Few reaches n (text i m p) :=
  Few.mono (n := 1 * 0) (calls_via h (route_calls i m)) (Nat.zero_le n)
theorem few_text₁ {i : Party G} {m : ℕ} {p : Y T α} (h : Few hashes 1 p) : Few reaches 1 (text i m p) :=
  Few.mono (n := 1 * 1) (calls_via h (route_calls i m)) le_rfl
theorem few_quit : Few reaches n (quit : W T α) := few_mk (calls_map (calls_call _ (Nat.zero_le n)))
theorem few_keep (p : Prop) : Few reaches n (keep p : W T Unit) := few_ite (fun _ => few_pure _) fun _ => few_quit
theorem few_some {o : Option α} {p : W T β} {f : α → W T β} (h : Few reaches n p) (h' : ∀ a, Few reaches n (f a)) :
    Few reaches n (o.elim p f) := by cases o; exacts [h, h' _]
theorem few_rest (C' : PieceSet G) (i m j) : Few reaches n (restOf (T := T) C' i m j) :=
  few_mapM fun _ => few_ite (fun _ => few_pure _) fun _ => few_text (few_H _)
theorem parts_nodup (G : Setting) : (pieceSets G).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  subst h
  dsimp only at hx hy
  split_ifs at hx hy <;> cases hx <;> try cases hy
  have h := congrArg Subtype.val (Option.some.inj hy)
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases l : k < G.n
  · have := congrArg ((⟨k, l⟩ : Fin G.n) ∈ ·) h
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this.symm
  · have u (x : ℕ) (hx : x ∈ List.range (2 ^ G.n)) : x.testBit k = false :=
      Nat.testBit_lt_two_pow ((List.mem_range.1 hx).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 l)))
    rw [u a ha, u b hb]
variable (C' : PieceSet G) (p : Description G) (i : Party G) (m : ℕ)
theorem few_start (mine) : Few reaches 0 (start (T := T) C' p i m mine) := by
  unfold start
  repeat' first
    | with_reducible first
        | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_hostSign ..
        | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
        | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
        | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
        | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
    | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
    | split | dsimp only
theorem few_found (s : Up T) (V e) : Few reaches 0 (found i m s V e) := by
  unfold found
  repeat' first
    | with_reducible first
        | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_hostSign ..
        | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
        | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
        | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
        | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
    | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
    | split | dsimp only
theorem few_replyOne (s : Up T) (mine e) : Few reaches 0 (replyOne p i m s mine e) := by
  unfold replyOne
  repeat' first
    | with_reducible first
        | exact few_pure _ | exact few_fail | exact few_found .. | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_hostSign ..
        | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
        | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
        | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
        | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
    | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
    | split | dsimp only
theorem few_replyThree (a b c d e f g h) : Few reaches 0 (replyThree (T := T) p i m a b c d e f g h) := by
  unfold replyThree
  repeat' first
    | with_reducible first
        | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_seedId .. | exact few_hostSign ..
        | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
        | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
        | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
        | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
    | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
    | split | dsimp only
end Rime.Estimates.Repair.Still.Keygen.Shape
