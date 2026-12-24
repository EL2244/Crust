import Rime.BoundSessions.Proof.KeyGeneration.Count
import Rime.BoundSessions.Proof.KeyGeneration.CountBox
import Rime.BoundSessions.Proof.KeyGeneration.EndShapeInv
import Rime.BoundSessions.Proof.KeyGeneration.EndShapeRun
import Rime.Proof.KeyGeneration.EndShapeTop
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Data Fit Last alone width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shape
export Rime.Keygen.Shape (Capped calls_less calls_map calls_none comp_steps few_discard few_first few_mk few_pure few_then right_map steps_less weigh_right)
end Rime.BoundSessions.Keygen.Shape
noncomputable section
namespace Rime.BoundSessions.Keygen.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {α : Type}
theorem calls_alone {a : Op T → Bool} {p : Mid T α} {n : ℕ} (h : Law.Calls a p n) : Law.Calls (onBelow a) (alone p) n := by
  simpa [alone] using calls_via (c' := onBelow (Z := Empty) a) (k := 1) (r := fun z => call (Sum.inl z)) h fun z => calls_call _ (by simp)
theorem side_none (c : Dealt.Call T → Bool) (p : Low T α) : Law.Calls (onBelow c) (side p) 0 :=
  calls_via (k := 0) (calls_none p) fun _ => calls_call _ (Nat.le_refl 0)
theorem side_calls {c : Dealt.Call T ⊕ Ora T ⊕ Cell G → Bool} {p : Low T α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c (side p) n := by
  simpa [side] using calls_via (c' := c) (k := 1) (r := fun z => (call (Sum.inr z) : End T _)) h fun z => calls_one _
theorem leaves_via {P : α → Prop} {p : Low T α} (h : Leaves P p) : Leaves P (side p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun r => ih r (h r)
theorem finish_capped (x : Op T) (s : Last T) (h : Capped ld s.1) : Leaves (Capped ld ·.2.1) (finish C' ld x s) := by
  cases x <;> simp only [finish]
  case vs => exact h
  case showSi l =>
    split
    · rename_i e
      refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
        ⟨h.1, h.2, h.3, fun x hx => ?_⟩
      cases hx; simpa using h.4 _ e
    · exact h
  all_goals first
    | exact leaves_bind (leaves_via (answer_capped h _)) fun _ e => e
    | exact leaves_map _ fun _ => ⟨h.1, h.2, h.3, h.4⟩
theorem finish_below (c : Dealt.Call T → Bool) (a : Op T → Bool) (hs : ∀ x, (c (.s x)).toNat ≤ (a (.pub (.s x))).toNat)
    (hf : ∀ y, (c (.f y)).toNat ≤ (a (.pub (.f y))).toNat) (hm : ∀ x y, ¬ x.isOra → sends y → (c x).toNat ≤ (a y).toNat)
    (x : Op T) (s : Last T) : Law.Calls (onBelow c) (finish C' ld x s) (a x).toNat := by
  cases x <;> simp only [finish]
  case pub z =>
    refine calls_map ?_
    cases z
    case s x => exact calls_call _ (hs x)
    case f y => exact calls_call _ (hf y)
    all_goals exact Law.calls_mono (side_none ..) (Nat.zero_le _)
  case vs => trivial
  case showSi l =>
    split
    · exact calls_le (side_none ..) (fun _ => calls_le (side_none ..) (fun _ => calls_add (m := 0)
        (calls_call _ (hm _ (.showSi l) (by simp [Dealt.Call.isOra]) rfl)) fun _ => trivial) (Nat.zero_add _).le) (Nat.zero_add _).le
    · trivial
  all_goals first
    | exact calls_map (Law.calls_mono (side_none ..) (Nat.zero_le _))
    | exact calls_map (calls_call _ (hm _ _ (by simp [Dealt.Call.isOra]) rfl))
theorem weigh_answer (d : Data G) (z : Ora T) (k : ℕ) : Weigh Dealt.Call.isOra k (answerOf C' ld d z) (max k (width G)) := by
  cases z
  case s x => exact weigh_below rfl (le_max_left ..)
  case f y => exact weigh_below rfl (le_max_left ..)
  all_goals exact weigh_mono (weigh_plain (ask_plain ..)) (le_max_right ..)
theorem bottom_profile : (bottom T C' ld).Profile Op.isOra Dealt.Call.isOra (max · (width G)) := fun x s h => by
  cases x
  case pub z => exact ⟨_, rfl, weigh_answer _ z⟩
  all_goals cases h
theorem first_capped (i) : Leaves (Capped ld ·.2.1) ((bottom T C' ld).first i) :=
  leaves_map _ fun _ => ⟨List.nodup_nil, fun _ h => (nomatch h), fun _ h => absurd rfl h, fun _ h => nomatch h⟩
theorem bottom_steps (fit : Fit T C' ld w) :
    (bottom T C' ld).Steps Op.isOra (Sum.elim Dealt.Call.isOra fun _ => true) (Capped ld ·.1) (work G w) := by
  refine ⟨fun i => spends_of (P := fun y : _ × Last T => Capped ld y.2.1) (calls_map (calls_sample _)) (first_capped i),
    fun x s h u => spends_of (P := fun y : _ × Last T => Capped ld y.2.1) ?_ (finish_capped x s u), fun _ _ _ => trivial⟩
  have l : 1 + G.n * 1 ≤ work G w := by unfold work Setting.width; nlinarith [Nat.zero_le (pieceSets G).length, Nat.zero_le w]
  show Law.Calls _ (finish C' ld x s) _
  cases x <;> simp only [finish]
  case pub => exact absurd rfl h
  case vs => trivial
  case showSi l' =>
    split
    · refine calls_le (side_calls (calls_one _)) (fun _ => calls_add (m := 0) (side_calls (calls_each (n := 1) fun j => ?_)) fun _ =>
        calls_add (n := 0) (m := 0) (calls_call _ (Nat.le_refl 0)) fun _ => trivial) l
      cases l' j; exacts [trivial, calls_map (calls_one _)]
    · trivial
  all_goals first
    | exact calls_map (side_calls (answer_calls fit ..))
    | exact calls_map (calls_call _ (Nat.zero_le _))
theorem upper_ends (r : ℕ) : (∀ i, Law.Calls (onBelow reaches) ((upper C' ld T r).first i) 1) ∧
    ∀ b s, Law.Calls (onBelow reaches) ((upper C' ld T r).last b s) 1 := by
  refine ⟨fun _ => calls_alone (calls_le (n := G.n * 0) (m := 0) (calls_each fun i => ?_) (fun _ => trivial) (by omega)),
    fun b s => calls_alone ?_⟩
  · split_ifs; exacts [few_text (few_H _), trivial]
  · exact few_then (few_mk trivial) fun _ => few_then (few_text (few_check ..)) fun _ => few_first (few_claim ..) fun _ =>
      few_then (few_discard (few_mk trivial)) fun _ => few_pure _
theorem profiled_of (tl : Tools) (counts : Counts) : Profiled := fun G T C' ld w r fit => by
  have e := upper_ends (T := T) (C' := C') (ld := ld) r
  have less {γ : Type} {a : Op T → Bool} (h : ∀ x, a x → reaches x) {p : Prog (Op T ⊕ Empty) (Two Op.Reply Nothing) γ}
      (u : Law.Calls (onBelow reaches) p 1) : Law.Calls (onBelow a) p 1 := calls_less u fun | .inl x => h x | .inr z => z.elim
  have h₁ (x : Op T) (h : forwards x) : reaches x := by simp [reaches, h]
  have h₂ (x : Op T) (h : sends x) : reaches x := by simp [reaches, h]
  refine ⟨⟨fun s x h => ?_, fun t x k h => ?_⟩, fun s => True ∧ Capped ld s.2.1, fun s h => h.2.fits, ?_, ?_, ?_⟩
  · cases x
    case ora z =>
      show _ <$> (right ((·, s.2) <$> answerOf C' ld s.2.1.data z) >>= fun x => pure ((x.1, s.1), x.2)) = _
      rw [right_map]; simp only [bind_map_left]; exact _root_.map_bind ..
    all_goals cases h
  · cases x
    case ora z => exact weigh_right (weigh_answer t z k)
    all_goals cases h
  · have c := (counts G T C' ld w r fit).2
    have := tl.steps _ _ _ _ _ _ _ _ _ _ _ _ (upper C' ld T r) (bottom T C' ld) _ _ _ _ _ _ _ _ _ bottom_profile (steps_less c _)
      (steps_less c _) (bottom_steps fit)
    have l : 1 ≤ width G := le_trans one_le_two (le_max_left ..)
    convert this using 1
    rw [max_eq_right l, max_eq_right l]; ring
  · exact comp_steps (upper C' ld T r) (bottom T C' ld) _ forwards Dealt.Call.isOra (Capped ld ·.1) _ (fun i => Law.calls_mono (less h₁ (e.1 i)) (by omega))
      (fun x s h => calls_alone (serve_calls fit r x s h).1) (fun b s => Law.calls_mono (less h₁ (e.2 b s)) (by omega))
      (fun i => ⟨calls_map (calls_sample _), first_capped i⟩)
      (finish_below Dealt.Call.isOra forwards (fun _ => le_rfl) (fun _ => le_rfl) fun x y h _ => by simp [h]) finish_capped fun _ _ => trivial
  · exact comp_steps (upper C' ld T r) (bottom T C' ld) _ sends (!Dealt.Call.isOra ·) (Capped ld ·.1) _ (fun i => less h₂ (e.1 i))
      (fun x s h => calls_alone (serve_calls fit r x s h).2) (fun b s => less h₂ (e.2 b s))
      (fun i => ⟨calls_map (calls_sample _), first_capped i⟩)
      (finish_below (!Dealt.Call.isOra ·) sends (fun _ => le_rfl) (fun _ => le_rfl) fun x y _ h => by rw [h]; exact Bool.toNat_le _) finish_capped
      fun _ _ => trivial
theorem profiled (tl : Tools) : Profiled := profiled_of tl counts
end Rime.BoundSessions.Keygen.Shape
