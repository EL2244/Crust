import Refine.Ogive.Statement.Apart
/-! # The uses of the framed hash in key generation and in pools lie apart -/
noncomputable section
namespace Refine.Ogive.Apart
open Classical Common
open Rust (le number number_le)
open Rime (ascii)
open Rime.Encoding (frame le64)

theorem parts : ∀ {p p' : List Bytes}, (∀ x ∈ p ++ p', x.length < 2 ^ 64) →
    (p.flatMap fun x => le64 x.length ++ x) = (p'.flatMap fun x => le64 x.length ++ x) → p = p'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simpa [le64] using congrArg List.length h
  | x :: p, y :: p', k, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨a, b⟩ := List.append_inj h (by simp [le64])
    have e : number (le 8 x.length) = number (le 8 y.length) := congrArg number a
    rw [number_le, number_le, show 256 ^ 8 = 2 ^ 64 by norm_num, Nat.mod_eq_of_lt (k x (by simp)), Nat.mod_eq_of_lt (k y (by simp))] at e
    obtain ⟨rfl, c⟩ := List.append_inj b e
    rw [parts (fun z m => k z (by rcases List.mem_append.1 m with m | m <;> simp [m])) c]
def padded (s : String) : Bytes := ascii s ++ List.replicate (64 - s.length) 0
theorem apart : (heads.map padded).Nodup ∧ ∀ s ∈ heads, (padded s).length = 64 := by decide +kernel
theorem framed : Framed := by
  refine ⟨apart.1.of_map _, by decide +kernel, fun s m s' m' p p' k e => ?_⟩
  obtain ⟨a, b⟩ := List.append_inj (s₁ := padded s) (s₂ := padded s') e ((apart.2 s m).trans (apart.2 s' m').symm)
  exact ⟨List.inj_on_of_nodup_map apart.1 m m' a, parts k b⟩
theorem isK {φ : Fns} {tag p n} (h : tag ∈ keygenTags := by decide +kernel) : IsHK φ (φ.HK tag p n) tag p n := ⟨rfl, h⟩
theorem isF {φ : Fns} {F tag p n} (h : tag ∈ formTags := by decide +kernel) : IsH φ F (φ.H F tag p n) tag p n := ⟨rfl, h⟩
theorem bind_ok {α β : Type} {x : Step α} {g : α → Step β} {y} (h : x >>= g = .ok y) : ∃ a, x = .ok a ∧ g a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem keys : KeysApart := fun φ => by
  refine ⟨fun _ => ⟨_, isK, rfl⟩, fun _ _ _ _ _ => isK, fun _ _ => ⟨⟨_, isK, rfl⟩, isK⟩, fun _ _ => ⟨⟨_, isK, isF⟩, isF⟩, fun _ _ _ _ => ⟨_, _, isK, isK, rfl⟩,
    fun _ _ _ _ => isF, fun _ => ⟨isF, isF, fun _ => isF, isF⟩, fun seed d fresh u entry h => ?_, fun u u' m h => ?_, fun u x h => ?_⟩
  · iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    exact ⟨isK, isK, _, isK, List.append_assoc .. ▸ List.prefix_append _ _⟩
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact isK
  · iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨_, rfl⟩
theorem pools : PoolsApart := fun _ =>
  ⟨fun _ _ _ _ => isF, fun _ _ _ => isF, fun _ _ _ _ _ _ => ⟨⟨_, isF, rfl⟩, isF, rfl⟩,
    fun _ _ _ => ⟨_, congrArg _ (List.append_nil _)⟩, fun _ _ _ _ _ => ⟨isF, isF⟩⟩
end Refine.Ogive.Apart
