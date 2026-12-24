import Rime.Mldsa87.Proof.Costs.Tool
import Rime.Mldsa87.Proof.KeyGeneration.EndShapeTop
open Common.Hop Rime.Mldsa87.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ω : Q → ℕ} {n m : ℕ}
def Weighs (ω : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Weighs ω (k b) n
  | .ask x k, n => ω x ≤ n ∧ ∀ r, Weighs ω (k r) (n - ω x)
theorem Weighs.mono {p : Prog Q R α} (h : Weighs ω p n) (l : n ≤ m) : Weighs ω p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Weighs.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Weighs ω p n) (h' : ∀ a, Weighs ω (f a) m) :
    Weighs ω (p.bind f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (h' a).mono (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem Weighs.map {p : Prog Q R α} (f : α → β) (h : Weighs ω p n) : Weighs ω (f <$> p) n :=
  Weighs.bind (m := 0) h fun _ => trivial
theorem weighs_call (x : Q) (l : ω x ≤ n) : Weighs ω (call x : Prog Q R (R x)) n := ⟨l, fun _ => trivial⟩
theorem weighs_of_calls {p : Prog Q R α} {k : ℕ} (h : Law.Calls (fun _ => true) p n) (l : ∀ x, ω x ≤ k) : Weighs ω p (k * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from h.1)
    have := l x
    exact ⟨by rw [Nat.mul_add]; omega, fun r => (ih r (h.2 r)).mono (by simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.mul_add]; omega)⟩
theorem Weighs.via {p : Prog Q R α} {ω' : Q' → ℕ} {r : (x : Q) → Prog Q' R' (R x)} (h : Weighs ω p n)
    (u : ∀ x, Weighs ω' (r x) (ω x)) : Weighs ω' (p.via r) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ((u x).bind fun y => ih y (h.2 y)).mono (by have := h.1; omega)
theorem spends_weighed {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q' → Bool} (u : ∀ x t, Law.Calls c (h x t) (ω x))
    {p : Prog Q R α} {P : α → Prop} {N : ℕ} (v : Weighs ω p n) (w : Law.Spends (fun _ => false) p 0 fun a _ => P a) (t : σ)
    (l : n + m ≤ N) : Law.Spends c (p.serve h t) N fun r j => P r.1 ∧ m ≤ j := by
  induction p generalizing n N t with
  | ret a => exact ⟨w, by omega⟩
  | draw q f ih => exact fun b hb => ih b (v b hb) (w b hb) t l
  | ask x f ih =>
    have := v.1
    exact Law.spends_bind.2 (Law.spends_of_calls (u x t) (by omega) fun r j e => ih r.1 (v.2 r.1) (w.2 r.1) r.2 (by omega))
theorem spends_none (p : Prog Q R α) : Law.Spends (fun _ => false) p 0 fun _ _ => True := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨le_rfl, ih⟩
end
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def weight : Keygen.Op T → ℕ
  | .pub (.s _) | .pub (.f _) | .own .. => 1 | .pub _ => width G | .request .. | .name .. | .quit => 0 | _ => 8 * G.width + 80
theorem width_small : 2 ≤ width G ∧ width G ≤ G.width + 2 := by
  have := Finset.card_le_univ G.W.C; have := n_le (G := G); simp only [Fintype.card_fin] at *; unfold Keygen.width; omega
theorem weight_le (y : Keygen.Op T) : weight y ≤ 8 * G.width + 80 := by
  have := width_small (G := G); unfold weight; split <;> omega
theorem act_own_one (s : Box' T) (i x) : CostO (act C' ld 13 s (.own i x)) 1 := by
  cases x <;> rw [act]
  · exact costO_bind (n := 0) (costO_pure _) fun _ => costO_map _ (cost_up (cost_cell _))
  all_goals exact costO_bind (n := 0) (m := 1) (cost_must _) fun _ =>
    costO_bind (n := 0) (m := 1) (costO_pure _) fun _ => costO_map _ (cost_up (cost_cell _))
theorem refuse_calls (s : Box' T) (x : Keygen.Op T) {n : ℕ} (h : CostO (act C' ld 13 s x) n) : Cost (refuse C' ld 13 s x) n :=
  (cost_ite (cost_pure _) (cost_map _ h)).le (by omega)
theorem finish_calls (y : Keygen.Op T) (t : Last T) : Law.Calls (every Dealt.Call.isOra) (finish C' ld y t) (weight y) := by
  have l := n_le (G := G)
  cases y <;> simp only [finish]
  case pub z =>
    refine Law.calls_map.2 ?_
    cases z
    case s x => exact calls_one _
    case f y => exact calls_one _
    all_goals exact Shape.side_calls (ask_plain ..).calls
  case vs => trivial
  case showSi l' =>
    split
    · refine calls_le (Shape.side_calls (calls_one _)) (fun _ => calls_add (m := 0) (Shape.side_calls (calls_each (n := 1) fun j => ?_))
        fun _ => calls_add (n := 0) (m := 0) (calls_call _ (Nat.le_refl 0)) fun _ => trivial) (by simp only [weight]; omega)
      cases l' j; exacts [trivial, Law.calls_map.2 (calls_one _)]
    · trivial
  case tries => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case load => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case name => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case request => exact Law.calls_map.2 (calls_call _ (Nat.zero_le _))
  case quit => exact Law.calls_map.2 (Shape.side_calls (refuse_calls _ _ (costO_failure.le (Nat.zero_le _))))
  all_goals refine Law.calls_map.2 (Shape.side_calls (refuse_calls _ _ ?_))
  all_goals first
    | exact act_own_one .. | exact act_make .. | exact act_watch .. | exact act_draw .. | exact act_deal .. | exact act_dealt ..
    | exact act_ek .. | exact act_dec .. | exact act_coinDig .. | exact act_star .. | exact act_toss .. | exact act_seen ..
    | exact act_send .. | exact act_take .. | exact act_kid .. | exact act_ids .. | exact act_guessKid .. | exact act_image ..
    | exact act_guessSi .. | exact act_opened .. | exact act_close ..
end Rime.Mldsa87.Costs
