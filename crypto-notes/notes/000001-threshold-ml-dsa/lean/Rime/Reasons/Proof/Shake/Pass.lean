import Rime.Proof.Shake.FullPass
import Rime.Reasons.Proof.Shake.PassBase
import Rime.Reasons.Proof.Shake.Plan
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
namespace Passing
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ)))
  {S : Coded C.L VK σ} {c n m : ℕ}
namespace Shown
theorem marker_profile : (Shown.marker C S).Profile Sum.isLeft Plan.onHash id := by
  rintro (z | y) s h
  · exact ⟨.ask (.inl (.inl (.inl z))) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases h
theorem rekey_profile : (Shown.rekey C S).Profile Plan.onHash Sum.isLeft id := by
  rintro (((z | z) | y) | y) s h
  · exact ⟨_, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · exact ⟨_, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases h
  · cases h
end Shown
variable {d : Hash ⊕ Model.Move ρ (marked W₀ lab σ) → Bool} {h y : Bool} (dh : ∀ z, d (.inl z) = h) (dy : ∀ z, d (.inr z) = y)
namespace Shown
include dh in
theorem on_called {p : Code C.L α} (u : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow d) (Shown.called (W := marked W₀ lab σ) p) (h.toNat * n) := by
  refine calls_into (fun z => ?_) u; exact And.intro (congrArg Bool.toNat (dh z)).le fun _ => trivial
end Shown
variable (ok : S.Ok c)
namespace Shown
include dh ok in
theorem on_first (vk) : Law.Calls (onBelow d) ((Shown.rekey C S).first vk) (h.toNat * (ρ.n * c)) :=
  Law.calls_map.2 (on_called C dh (calls_each fun j => by
    dsimp only; cases (vk j).map (seedOf C.w.vk); exacts [trivial, Law.calls_map.2 (ok.costs.1 _)]))
include dh dy ok in
theorem on_inner (x s) : Law.Calls (onBelow d) ((Shown.rekey C S).inner Nothing x s)
    ((onBelow (plainBit h y) x).toNat + c * (onBelow (wantBit h) x).toNat) := by
  rcases x with (((z | x) | ⟨j, m, rnd⟩) | e)
  · exact calls_right (Law.calls_map.2 (Law.calls_mono (on_called C dh (asking_one C _ z)) (by simp [plainBit])))
  · refine calls_right ?_
    have u (x) {γ} (k : _ → γ) : Law.Calls (onBelow d) (Prog.ask (.inl (.inr x)) fun r => .ret (k r) : Shown.Above ρ (marked W₀ lab σ) C.L γ)
        (y.toNat + c * false.toNat) := And.intro ((congrArg Bool.toNat (dy x)).le.trans (Nat.le_add_right ..)) fun _ => trivial
    cases x
    case name p => obtain ⟨a, _ | τ⟩ := s; exacts [trivial, u _ _]
    all_goals exact u _ _
  · refine calls_right (Law.calls_map.2 ?_)
    cases s.1 j
    · trivial
    · refine Law.calls_mono (on_called C dh (calls_into (b := true) (asking_one C _) (ok.costs.2.1 ..))) ?_
      simp [plainBit, wantBit, Nat.mul_comm]
  · exact e.elim
include dh dy ok in
theorem on_host (x s) : Law.Calls (onBelow d) ((Shown.lift C S).host (.inr x) s) (h.toNat * (ρ.n * (c + 3) + 3 + c) + y.toNat) :=
  Law.calls_map.2 (Law.calls_mono (calls_serve c (on_inner C dh dy ok)
    (on_relay C ok (d := plainBit h y) (w := false) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ x s.1)
    (on_relay C ok (d := wantBit h) (h := false) (y := false) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ x s.1))
    (by cases h; simp; simp; omega))
include dh dy ok in
theorem on_end (f s) : Law.Calls (onBelow d) ((Shown.lift C S).last f s) (h.toNat * (ρ.n * (c + 3) + 3)) :=
  calls_le (m := 0) (calls_serve c (on_inner C dh dy ok)
    (on_last C ok (d := plainBit h y) (w := false) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ f s.1)
    (on_last C ok (d := wantBit h) (h := false) (y := false) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ f s.1)) (fun _ => trivial) (by simp)
include dh ok in
theorem on_start (vk) : Law.Calls (onBelow d) ((Shown.lift C S).first vk) (h.toNat * (ρ.n * c)) :=
  calls_add (m := 0) (calls_right (on_first C dh ok vk)) fun _ => trivial
theorem some_of {p : Prog (((Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) ⊕ _root_.Empty) (Two (Shown.Mid ρ (marked W₀ lab σ) σ C.L) Nothing) α}
    {d} (u : Law.Calls d p n) (l : n ≤ m) : Law.Spends d p m fun _ _ => True := Law.spends_of_calls u l fun _ _ _ => trivial
end Shown
end Passing
open Rime.Shake.Passing
namespace Shown
theorem passedUp : Shake.Plan.Shown.PassedUp := by
  intro ρ _ W₀ VK σ lab w S c _ ⟨ok, _⟩ A v N n
  have b : Bits (W₀ := W₀) (lab := lab) (σ := σ) Plan.onHash true false false := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have b' : Bits (W₀ := W₀) (lab := lab) (σ := σ) (!Plan.onHash ·) false true true := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have l : ρ.n * (c + 3) + 3 ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  refine pass_of (L := marker (code w) S) ⟨⟨fun _ => none, none, []⟩⟩ (Shake.Passing.Shown.marker_profile _) ⟨fun _ => trivial, ?_, fun a s _ => ?_⟩ (fun _ => trivial) ?_ (fun a s => ?_) n
  · rintro (z | y) s u -
    · exact (u rfl).elim
    · exact Shake.Passing.Shown.some_of _ (Shake.Passing.Shown.on_relay _ ok b y s) (by simpa using l)
  · exact Law.calls_mono (Shake.Passing.Shown.on_last _ ok b a s) (by simpa using l)
  · rintro (z | y) s u
    · exact (u rfl).elim
    · exact Law.calls_mono (Shake.Passing.Shown.on_relay _ ok b' y s) (by simp)
  · exact Law.calls_mono (Shake.Passing.Shown.on_last _ ok b' a s) (by simp)
theorem passed : Passed := by
  intro ρ _ W₀ VK σ lab w S c _ ⟨ok, _⟩ A v N n
  have pro := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Shake.Passing.Shown.marker_profile (S := S) (code w))).2.2 _ _ _ _ _ _ _ (Shake.Passing.Shown.rekey_profile (S := S) (code w))
  have l : ρ.n * (c + 3) + 3 + c ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  have l' : ρ.n * c ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  have := pass_of (L := lift (code w) S) (w := (ρ.n + 1) * (c + 4)) (j := 1) (v := v) ⟨⟨fun _ => none, none, []⟩, fun _ => none, none⟩ pro
    ⟨fun i => Law.spends_of_calls (Shake.Passing.Shown.on_start _ (h := true) (fun _ => rfl) ok i) (by simpa using l') fun _ _ _ => trivial, ?_,
      fun a s _ => Law.calls_mono (Shake.Passing.Shown.on_end _ (h := true) (y := false) (fun _ => rfl) (fun _ => rfl) ok a s) (by simp; omega)⟩
    (fun i => Law.calls_mono (Shake.Passing.Shown.on_start _ (h := false) (fun _ => rfl) ok i) (by simp)) ?_
    (fun a s => Law.calls_mono (Shake.Passing.Shown.on_end _ (h := false) (y := true) (fun _ => rfl) (fun _ => rfl) ok a s) (by simp)) n
  · rwa [one_mul] at this
  · rintro (z | y) s u -
    · exact (u rfl).elim
    · exact Law.spends_of_calls (Shake.Passing.Shown.on_host _ (h := true) (y := false) (fun _ => rfl) (fun _ => rfl) ok y s) (by simpa using l)
        fun _ _ _ => trivial
  · rintro (z | y) s u
    · exact (u rfl).elim
    · exact Law.calls_mono (Shake.Passing.Shown.on_host _ (h := false) (y := true) (fun _ => rfl) (fun _ => rfl) ok y s) (by simp)
end Shown
end Rime.Shake
