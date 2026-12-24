import Common.Hops.Proof.PassTop
import Rime.Mldsa87.Model.AdaptiveGame
import Rime.Mldsa87.Proof.Game.MassWork
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Cost
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem drawn_calls {c : Q → Bool} {p : Prog Q R α} : ∀ {n}, Law.Calls c p n → Law.Calls c (drawn p) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b hb => Law.calls_map.2 (ih b (h b hb))
  | ask y k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem serve_calls {o : Q → Bool} {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {a w : ℕ}
    (ha : ∀ x s, o x → Law.Calls c (h x s) a) (hw : ∀ x s, ¬ o x → Law.Calls c (h x s) w) (p : Prog Q R α) :
    ∀ s q N, (a = 0 ∨ Law.Calls o p q) → Law.Calls (!o ·) p N → Law.Calls c (p.serve h s) (a * q + w * N) := by
  induction p with
  | ret b => exact fun _ _ _ _ _ => trivial
  | draw l k ih => exact fun s q N u v b hb => ih b s q N (u.imp_right fun u => u b hb) (v b hb)
  | ask x k ih =>
    intro s q N u v
    by_cases hx : o x
    · refine calls_le (p := h x s) (ha x s hx) (fun r => ih r.1 r.2 (q - 1) N (u.imp_right fun u => ?_) ?_) ?_
      · simpa [hx] using u.2 r.1
      · simpa [hx] using v.2 r.1
      · rcases u with rfl | u
        · simp
        · have e : 1 ≤ q := by simpa [hx] using u.1
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' e
          simp only [Nat.add_sub_cancel, Nat.mul_add]; omega
    · refine calls_le (p := h x s) (hw x s hx) (fun r => ih r.1 r.2 q (N - 1) (u.imp_right fun u => ?_) ?_) ?_
      · simpa [hx] using u.2 r.1
      · simpa [hx] using v.2 r.1
      · have e : 1 ≤ N := by simpa [hx] using v.1
        obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' e
        simp only [Nat.add_sub_cancel, Nat.mul_add]; omega
def up (p : Prog Q R α) : Prog (Q ⊕ _root_.Empty) (Two R Nothing) α := p.via fun y => call (Sum.inl y)
theorem up_calls {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onBelow c) (up p) n :=
  one_mul n ▸ calls_via (k := 1) h fun _ => calls_call _ (one_mul _).ge
theorem aside_up (ν : (z : _root_.Empty) → PMF (Nothing z)) (p : Prog Q R α) : aside ν (up p) = p := by
  unfold aside
  generalize (fun _ => none : (z : _root_.Empty) → Option (Nothing z)) = T
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask y k ih => exact congrArg _ (funext ih)
end

variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans} {κ : ℕ} (x : Tests)
abbrev perStep (ρ : Row) (W : World ρ.n) : ℕ := work (setting ρ W) (Share.work ρ)
section
variable (htr : ∀ z, Law.Calls (fun _ => true) (tr z) κ) {c : Φ.O ⊕ Move ρ W → Bool} {a b : Bool}
  (ha : ∀ o, c (.inl o) = a) (hb : ∀ y, c (.inr y) = b)
include htr ha in
theorem here_calls {β : Type} {p : X (signer ρ W) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (l : n ≤ perStep ρ W) :
    Law.Calls c (here tr p) (a.toNat * (κ * perStep ρ W)) := by
  have one (z : Ora (signer ρ W)) : Law.Calls c ((tr z).via fun o => (call (Sum.inl o) : Prog _ (Model.Replies Φ) _))
      (a.toNat * κ * true.toNat) := by
    rw [Bool.toNat_true, mul_one]
    exact calls_via (k := a.toNat) (htr z) fun o => calls_call _ (by rw [ha]; simp)
  exact Law.calls_mono (calls_via (k := a.toNat * κ) h one) (by rw [mul_assoc]; gcongr)
include hb in
theorem below_calls (y : Move ρ W) : Law.Calls c (below (Φ := Φ) y) b.toNat := calls_call _ (by rw [hb])
include htr ha hb in
theorem reach_calls (y : Act ρ W) (k : Kept ρ W) :
    Law.Calls c (reach tr x (.inr y) k) (a.toNat * (κ * perStep ρ W) + b.toNat) := by
  have n : ρ.n ≤ (setting ρ W).width := Nat.le_add_right ..
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  have own {β γ : Type} {p : X (signer ρ W) β} {m : ℕ} (f : β × List Bytes → γ) (h : Law.Calls (fun _ => true) p m) (l : m ≤ perStep ρ W) :
      Law.Calls c (f <$> here tr (drawn p)) (a.toNat * (κ * perStep ρ W) + b.toNat) :=
    Law.calls_map.2 (Law.calls_mono (here_calls htr ha (drawn_calls h) l) (Nat.le_add_right ..))
  have pass {γ : Type} (y : Move ρ W) (f : y.Reply → γ) :
      Law.Calls c (f <$> below (Φ := Φ) y) (a.toNat * (κ * perStep ρ W) + b.toNat) :=
    Law.calls_map.2 (Law.calls_mono (below_calls hb y) (Nat.le_add_left ..))
  rcases y with (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩) | i <;> simp only [reach]
  · exact calls_ite (pass _ _) trivial
  · split
    · exact calls_ite trivial (calls_ite (own _ (cost_round1 ..) (by unfold perStep work; omega)) (pass _ _))
    · trivial
  · split
    · exact calls_ite trivial (own _ (cost_round ..) (by unfold perStep work; omega))
    · exact pass _ _
    · trivial
  · split
    · exact calls_ite trivial (calls_ite (own _ (cost_recover ..) (by unfold perStep work; dsimp only [setting] at *; omega)) (pass _ _))
    · trivial
  · exact calls_ite trivial (calls_ite (own _ (Spent.bind (spent_sample _) fun _ => cost_sign ..) (by unfold perStep work; omega))
      (pass _ _))
  · split
    · exact calls_ite trivial (own _ (spent_held _ (spent_session ..)) (by unfold perStep work; omega))
    · exact pass _ _
    · trivial
  · trivial
include htr ha in
theorem start_calls (vk : Keys ρ W) : Law.Calls c (start tr vk) (a.toNat * (κ * perStep ρ W)) := by
  have n : ρ.n ≤ (setting ρ W).width := Nat.le_add_right ..
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  have l : ρ.n ≤ perStep ρ W := by unfold perStep work; omega
  have one (s : Key) : Law.Calls c (here tr (H (T := signer ρ W) (.identity s)).run) (a.toNat * κ) := by
    have e : Law.Calls c ((tr (.h (.identity s))).via fun o => (call (Sum.inl o) : Prog _ (Model.Replies Φ) _)) (a.toNat * κ) :=
      calls_via (k := a.toNat) (htr _) fun o => calls_call _ (by rw [ha]; simp)
    exact calls_add (m := 0) e fun _ => trivial
  have all (seed : Fin ρ.n → Key) : Law.Calls c
      (each ρ.n fun j => if j ∈ W.C then here tr (H (T := signer ρ W) (.identity (seed j))).run else pure none) (ρ.n * (a.toNat * κ)) :=
    calls_each fun j => calls_ite (one _) (calls_pure _)
  have le : 0 + (ρ.n * (a.toNat * κ) + 0) ≤ a.toNat * (κ * perStep ρ W) :=
    calc 0 + (ρ.n * (a.toNat * κ) + 0) = a.toNat * (κ * ρ.n) := by ring
      _ ≤ _ := by gcongr
  unfold start
  exact Law.calls_mono (calls_add (calls_sample _) fun seed => calls_add (all seed) fun _ => calls_pure _) le
end
theorem reach_ora {c : Φ.O ⊕ Move ρ W → Bool} {a : Bool} (ha : ∀ o, c (.inl o) = a) (o : Φ.O) (k : Kept ρ W) :
    Law.Calls c (reach tr x (.inl o) k) a.toNat := ⟨by rw [ha], fun _ => trivial⟩

variable (tr)
def layer : Layer (Keys ρ W) (Replies Φ) (Output ρ W) (Keys ρ W) (Model.Replies Φ) (Output ρ W) where
  σ := Kept ρ W
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := up (start tr vk)
  host y k := up (reach tr x y k)
  last f _ := pure f
theorem layer_run (A : Player Φ (Output ρ W)) : (layer tr x).run A = guess tr x A := funext fun vk => by
  rw [← aside_up (layer tr x).ν (guess tr x A vk)]
  refine congrArg (aside _) ?_
  unfold guess up
  rw [Hop.via_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [Hop.via_map, Hop.via_serve]
  rfl
theorem layer_profile : (layer tr x).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Cost

namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm.Model.Adaptive.Cost
variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans} {κ : ℕ} (x : Tests)
  (htr : ∀ z, Law.Calls (fun _ => true) (tr z) κ) {A : Player Φ (Output ρ W)} {N : ℕ}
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
theorem guess_calls {q : ℕ} (hq : ∀ i, Law.Calls Sum.isLeft (A i) q) (hN : Sends Sum.isLeft A N) (vk : Keys ρ W) :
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
    fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, ∅, fun _ => []⟩ (layer_profile tr x) own hv
omit htr in
theorem Cost.pos_under {v : Gains} (h : Pos v) (c : ℕ → ℕ) (n : ℕ) : Pos (v.under c n) := fun _ _ => h _ _
end Rime.Mldsa87.MaskedForm.Model.Adaptive
