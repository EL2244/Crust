import Rime.Proof.Adaptive.Cost
import Rime.Reasons.Proof.Base
import Rime.Reasons.Statement.AdaptiveReductions
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Rime.Model.Adaptive (Act Kept)
open Rime.Model.Adaptive.Cost (drawn_calls serve_calls up_calls aside_up perStep below_calls)
variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans} {κ : ℕ} (x : Tests)

theorem cost_round1' (p : Description (setting ρ W)) (seed i) : Cost (half ρ W) (round1 p seed i) := by
  unfold round1
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_test _
      | exact cost_need _ | exact cost_payload .. | exact cost_sample _
      | exact len_above _ | apply Cost.bind | apply Cost.mapM | apply cost_attempt | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_mine (y : Adaptive.Act ρ W) (k : Kept ρ W) : Cost (half ρ W) (mine y k) := by
  rcases y with (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩) | i <;> simp only [mine] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_test _
      | exact cost_need _ | exact cost_payload .. | exact cost_sample _ | exact cost_roundKeys .. | exact cost_unboxed .. | exact cost_roundWhy .. | exact cost_recoverWhy .. | exact cost_sessionWhy ..
      | exact len_above _ | apply Cost.bind | apply Cost.mapM | apply cost_attempt | intro _
    | split | dsimp only
  all_goals nlinarith [Nat.zero_le (setting ρ W).width]
theorem heard_calls {α : Type} {c : Φ.O ⊕ Move ρ W → Bool} {p : Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) α} :
    ∀ {n} (w : Option Why), Law.Calls c p n → Law.Calls c (p.serve heard w) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun w h b hb => ih b w (h b hb)
  | ask y k ih =>
    intro n w h
    rcases y with o | y
    exacts [⟨h.1, fun r => ih r w (h.2 r)⟩, ⟨h.1, fun r => ih r.1 r.2 (h.2 r.1)⟩]
section
variable (htr : ∀ z, Law.Calls (fun _ => true) (tr z) κ) {c : Φ.O ⊕ Move ρ W → Bool} {a b : Bool}
  (ha : ∀ o, c (.inl o) = a) (hb : ∀ y, c (.inr y) = b)
include htr ha
theorem via_calls {β : Type} {R : Move ρ W → Type} {p : X (signer ρ W) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls c (p.via fun z => (tr z).via fun o => (call (Sum.inl o) : Prog _ (Two Φ.Rep R) _)) (a.toNat * (κ * n)) := by
  have one (z : Ora (signer ρ W)) : Law.Calls c ((tr z).via fun o => (call (Sum.inl o) : Prog _ (Two Φ.Rep R) _))
      (a.toNat * κ * true.toNat) := by
    rw [Bool.toNat_true, mul_one]
    exact calls_via (k := a.toNat) (htr z) fun o => calls_call _ (by rw [ha]; simp)
  exact mul_assoc a.toNat κ n ▸ calls_via (k := a.toNat * κ) h one
include hb
theorem plain_calls (y : Adaptive.Act ρ W) (k : Kept ρ W) :
    Law.Calls c (Model.Adaptive.reach tr x (.inr y) k) (a.toNat * (κ * (half ρ W + 5 * Share.work ρ)) + b.toNat) := by
  have big : 200 * (setting ρ W).width + 100 ≤ half ρ W := by unfold half; nlinarith [Nat.zero_le (setting ρ W).width]
  have own {β γ : Type} {p : X (signer ρ W) β} {m : ℕ} (f : β × List Bytes → γ) (h : Law.Calls (fun _ => true) p m)
      (l : m ≤ half ρ W + 5 * Share.work ρ) : Law.Calls c (f <$> Adaptive.here tr (drawn p))
        (a.toNat * (κ * (half ρ W + 5 * Share.work ρ)) + b.toNat) :=
    Law.calls_map.2 (Law.calls_mono (via_calls htr ha (Law.calls_mono (drawn_calls h) l)) (Nat.le_add_right ..))
  have pass {γ : Type} (y : Move ρ W) (f : y.Reply → γ) :
      Law.Calls c (f <$> Adaptive.below (Φ := Φ) y) (a.toNat * (κ * (half ρ W + 5 * Share.work ρ)) + b.toNat) :=
    Law.calls_map.2 (Law.calls_mono (below_calls hb y) (Nat.le_add_left ..))
  rcases y with (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩) | i <;> simp only [Model.Adaptive.reach]
  · exact calls_ite (pass _ _) trivial
  · split
    · exact calls_ite trivial (calls_ite (own _ (cost_round1' ..) (by omega)) (pass _ _))
    · trivial
  · split
    · exact calls_ite trivial (own _ (cost_round' ..) (by omega))
    · exact pass _ _
    · trivial
  · split
    · exact calls_ite trivial (calls_ite (own _ (cost_recover ..) (by dsimp only [setting] at *; omega)) (pass _ _))
    · trivial
  · exact calls_ite trivial (calls_ite (own _ (Spent.bind (spent_sample _) fun _ => cost_sign ..) (by omega)) (pass _ _))
  · split
    · exact calls_ite trivial (own _ (spent_held _ (spent_session ..)) (by omega))
    · exact pass _ _
    · trivial
  · trivial
theorem reach_calls (y : Adaptive.Act ρ W) (k : Kept ρ W) :
    Law.Calls c (reach tr x (.inr y) k) (a.toNat * (κ * perStep ρ W) + b.toNat) := by
  refine calls_le (heard_calls none (plain_calls x htr ha hb y k)) (m := a.toNat * (κ * half ρ W))
    (fun r => Law.calls_map.2 (calls_ite (Law.calls_map.2 (via_calls htr ha (cost_mine y k))) trivial)) (le_of_eq ?_)
  unfold perStep work half; ring
omit hb in
theorem start_calls (vk : Model.Keys ρ W) : Law.Calls c (start tr vk) (a.toNat * (κ * perStep ρ W)) :=
  Law.calls_map.2 (heard_calls none (Cost.start_calls htr ha vk))
end
theorem reach_ora {c : Φ.O ⊕ Move ρ W → Bool} {a : Bool} (ha : ∀ o, c (.inl o) = a) (o : Φ.O) (k : Kept ρ W) :
    Law.Calls c (reach tr x (.inl o) k) a.toNat := ⟨by rw [ha], fun _ => trivial⟩

variable (tr) in
def layer : Layer (Model.Keys ρ W) (Replies Φ) (Output ρ W) (Model.Keys ρ W) (Reasons.Replies Φ (Option Why)) (Output ρ W) where
  σ := Kept ρ W
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := Cost.up (start tr vk)
  host y k := Cost.up (reach tr x y k)
  last f _ := pure f
theorem layer_run (A : Player Φ (Output ρ W)) : (layer tr x).run A = guess tr x A := funext fun vk => by
  rw [← aside_up (layer tr x).ν (guess tr x A vk)]
  refine congrArg (aside _) ?_
  unfold guess Cost.up
  rw [Hop.via_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [Hop.via_map, Hop.via_serve]
  rfl
theorem layer_profile : (layer tr x).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
variable (htr : ∀ z, Law.Calls (fun _ => true) (tr z) κ) {A : Player Φ (Output ρ W)} {N : ℕ}
include htr
theorem guess_sends (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (guess tr x A) N := fun vk => by
  refine calls_le (n := 0) (m := 0 * 0 + 1 * N) ?_ (fun z => Law.calls_map.2 (serve_calls (o := Sum.isLeft) ?_ ?_ _ _ 0 N
    (.inl rfl) (hN _))) (by omega)
  · simpa using start_calls htr (a := false) (fun _ => rfl) vk
  · rintro (o | y) k h
    · exact reach_ora x (a := false) (fun _ => rfl) o k
    · cases h
  · rintro (o | y) k h
    · exact (h rfl).elim
    · simpa using reach_calls x htr (c := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) (fun _ => rfl) y k
theorem guess_calls {q : ℕ} (hq : ∀ i, Law.Calls Sum.isLeft (A i) q) (hN : Sends Sum.isLeft A N) (vk : Model.Keys ρ W) :
    Law.Calls Sum.isLeft (guess tr x A vk) (q + κ * Keygen.calls (setting ρ W) (Share.work ρ) N) := by
  refine calls_le (n := κ * perStep ρ W) (m := 1 * q + κ * perStep ρ W * N) ?_ (fun z => Law.calls_map.2
    (serve_calls (o := Sum.isLeft) ?_ ?_ _ _ q N (.inr (hq _)) (hN _))) ?_
  · simpa using start_calls htr (c := Sum.isLeft) (a := true) (fun _ => rfl) vk
  · rintro (o | y) k h
    · exact reach_ora x (a := true) (fun _ => rfl) o k
    · cases h
  · rintro (o | y) k h
    · exact (h rfl).elim
    · simpa using reach_calls x htr (c := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) (fun _ => rfl) y k
  · unfold Keygen.calls perStep; ring_nf; omega
theorem guess_bounds {v : Gains} (hv : v.Bounds Sum.isLeft A) (hN : Sends Sum.isLeft A N) :
    (v.under id (κ * Keygen.calls (setting ρ W) (Share.work ρ) N)).Bounds Sum.isLeft (guess tr x A) := by
  have one (vk) : Law.Calls Sum.isLeft (start tr vk) (κ * perStep ρ W) := by
    simpa using start_calls htr (c := Sum.isLeft) (a := true) (fun _ => rfl) vk
  have two (y k) : Law.Calls Sum.isLeft (reach tr x (.inr y) k) (κ * perStep ρ W) := by
    simpa using reach_calls x htr (c := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) (fun _ => rfl) y k
  have s : (layer tr x).Steps Sum.isLeft (onBelow Sum.isLeft) (fun _ => True) (κ * perStep ρ W) := by
    refine ⟨fun vk => Law.spends_of_calls (up_calls (one vk)) le_rfl fun _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
    rintro (o | y) k h -
    · exact (h rfl).elim
    · exact Law.spends_of_calls (up_calls (two y k)) le_rfl fun _ _ _ => trivial
  have own := (Pass.owns _ _ _ _ _ _ _ _ (layer tr x) Sum.isLeft (onBelow Sum.isLeft) A N hN).1 _ _ s
  rw [← layer_run, show κ * Keygen.calls (setting ρ W) (Share.work ρ) N = κ * perStep ρ W * (N + 2) from (mul_assoc ..).symm]
  exact Pass.bounds_layer (L := layer tr x) ⟨fun _ => 0, fun _ => none, none, [], [],
    fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, ∅, fun _ => []⟩ (layer_profile x) own hv
end Rime.Reasons.Adaptive
