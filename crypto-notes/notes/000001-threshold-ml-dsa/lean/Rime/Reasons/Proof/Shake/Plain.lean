import Rime.Proof.KeyGeneration.Top
import Rime.Proof.Shake.ForgeTop
import Rime.Proof.Shake.PlainStreams
import Rime.Reasons.Proof.Shake.Pass
import Rime.Reasons.Proof.Shake.PlainCount
import Rime.Reasons.Statement.Shake.PlainStreams
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Plain
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Bound Rime.Shake.Passing
variable {ρ : Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) {S : Coded C.L VK σ}
  (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) {c k : ℕ} (ok : S.Ok c)
  (st : (Shell.toEuf (signer ρ (marked W₀ lab σ))).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) k)
  {d : Hash ⊕ Rime.Signed × Key → Bool} {b : Bool} (hd : ∀ z, d (.inl z) = b)
namespace Shown
theorem profile : (Shown.forger C S use i).Profile Plan.onHash Sum.isLeft id := by
  rintro ((z | y) | y) s h
  · exact ⟨.ask (.inl (.inl z)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  all_goals cases h
include ok hd in
theorem first_few (vk) : Law.Calls (onBelow d) ((Shown.forger C S use i).first vk) (b.toNat * (ρ.n * c)) :=
  calls_le (n := 0) (calls_sample _) (fun xi => calls_add (m := 0) (asked_few C hd (calls_each fun j =>
    calls_ite trivial (ok.costs.1 _))) fun _ => trivial) (by simp)
include ok st hd in
theorem step_few (x s) (h : ¬ Plan.onHash x) (a : Bool) (ha : ∀ y, d (.inr y) = a) :
    Law.Calls (onBelow d) ((Shown.forger C S use i).host x s) (b.toNat * (60 * k + c) + a.toNat) := by
  rcases x with (z | y) | ⟨j, y, rnd⟩
  · exact (h rfl).elim
  · exact Law.calls_map.2 (Law.calls_mono (host_few C use hd st y s.2) (by nlinarith))
  · refine calls_ite ⟨(congrArg Bool.toNat (ha _)).le.trans (Nat.le_add_left ..), fun _ => trivial⟩ (calls_ite trivial ?_)
    exact Law.calls_map.2 (Law.calls_mono (asked_few C hd (ok.costs.2.1 ..)) (by nlinarith))
include st hd in
theorem end_few (f s) : Law.Calls (onBelow d) ((Shown.forger C S use i).last f s) (b.toNat * 30 * k) :=
  Law.calls_map.2 (last_few C use hd st f s.2)
theorem solvers_le : Solvers := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld fit use i A v N pos hv hN => by
  obtain ⟨b1, b2⟩ := Shown.passedUp ρ hρ W₀ VK σ lab w S c hw ok A v N hN
  replace ok := ok.toOk
  have st := (Keygen.claims.2.2.2.1 _ _ C' ld _ (fitMasked hρ fit)).2.1
  have P := pass_of (L := Shown.forger (code w) S use i) (o := Plan.onHash) (o' := Sum.isLeft) (j := 1)
    (w := 60 * work (setting ρ (marked W₀ lab σ)) (Share.work ρ) + (ρ.n + 1) * c)
    ⟨0, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin fun _ => lab 0).2⟩ (profile _ use i)
    ⟨fun vk => spends_of (Law.calls_mono (first_few _ use i ok (b := true) (fun _ => rfl) vk) (by simp; nlinarith)) (leaves_true _),
      fun x s h _ => spends_of (Law.calls_mono (step_few _ use i ok st (b := true) (fun _ => rfl) x s h false fun _ => rfl)
        (by simp; nlinarith)) (leaves_true _),
      fun f s _ => Law.calls_mono (end_few _ use i st (b := true) (fun _ => rfl) f s) (by simp; nlinarith)⟩
    (fun vk => Law.calls_mono (first_few _ use i ok (b := false) (fun _ => rfl) vk) (by simp))
    (fun x s h => Law.calls_mono (step_few _ use i ok st (b := false) (fun _ => rfl) x s h true fun _ => rfl) (by simp))
    (fun f s => Law.calls_mono (end_few _ use i st (b := false) (fun _ => rfl) f s) (by simp)) (v := v.under id (own ρ c N)) b2
  rw [one_mul] at P
  exact streams _ _ _ S c ok _ _ _ (under_pos (under_pos pos _ _) _ _) (P.1 (b1 hv)) P.2
theorem bound_of (H : Shake.Shown.Bound) : Bound := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A fit oy ox u ⟨pos, hv⟩ hN => by
  refine (H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A fit oy ox u ⟨pos, hv⟩ hN).trans (add_le_add le_rfl ?_)
  have q₁ := under_pos (under_pos pos id (own ρ c N)) (max · 1) 0
  have q₃ := under_pos (under_pos q₁ (· + 1) 0) (Whole.weight true) 0
  have s (use) := sum_le_sum fun i (_ : i ∈ univ) => solvers_le ρ hρ W₀ VK σ lab w S c hw ok C' ld fit use i A v N pos hv hN
  exact root_mono (add_le_add (add_le_add le_rfl (add_le_add (keyed_mono q₃ (s false))
    (headed_mono (G := setting ρ (marked W₀ lab σ)) q₃ (s true)))) le_rfl) ((q₁ _ _).1 _ (by positivity)).1
theorem counted_of (H : Bound) : Counted := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N A fit oy ox u ⟨q, e, h⟩ =>
  H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N A fit oy ox u (e ▸ ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q h⟩)
theorem quantum_of (H : Bound) : Quantum := fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ fit oy ox u ⟨F, q, d, h, e, e', m⟩ =>
  H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N _ fit oy ox u (e ▸ e' ▸ ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h m⟩)
theorem claims_of (H : Shake.Shown.Bound) : Claims :=
  ⟨streams, solvers_le, bound_of H, counted_of (bound_of H), quantum_of (bound_of H), small⟩
end Shown
end Rime.Shake.Plain
