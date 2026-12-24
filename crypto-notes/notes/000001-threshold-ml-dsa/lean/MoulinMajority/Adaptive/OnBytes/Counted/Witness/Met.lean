import Common.LowBits.Proof.GameAsks
import MoulinMajority.Adaptive.Counted.Witness.Shapes
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
import MoulinMajority.Adaptive.OnBytes.Witness.Premises
/-! # The premises are met, and a short script is brief -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Witness (sampler samples)
open MoulinMajority.Adaptive.Counted.Witness (nat_size)
open MoulinMajority.Adaptive.OnBytes.Witness
variable {G : Setup} {α : Type}

theorem script_calls (c : Call G → Bool) (o : α) : ∀ (xs : List (Call G)) (n : ℕ), xs.countP c ≤ n → Law.Calls c (script o xs) n
  | [], _, _ => trivial
  | x :: xs, n, h => by
    rw [List.countP_cons] at h
    exact ⟨by cases e : c x <;> simp [e] at h ⊢; omega, fun _ => script_calls c o xs _ (by cases e : c x <;> simp [e] at h ⊢ <;> omega)⟩
theorem script_spends {P : α → ℕ → Prop} {o : α} (h : P o 0) : ∀ xs : List (Call G), Law.Spends (fun _ => false) (script o xs) 0 P
  | [] => h
  | _ :: xs => ⟨le_rfl, fun _ => script_spends h xs⟩
theorem brief_script [Data α] {x : Caps} {o : α} {xs : List (Call G)} (hM : xs.length ≤ x.M) (hB : ∀ z ∈ xs, (code z).size ≤ x.B)
    (ho : (code o).size ≤ x.B) : Brief x fun _ => script o xs :=
  ⟨fun _ => script_calls _ _ _ _ (List.countP_le_length.trans hM),
    fun _ => ⟨script_calls _ _ _ _ (List.countP_eq_zero.2 fun z hz => by simpa using fun _ => hB z hz).le, script_spends ho xs⟩⟩
theorem read_falls (o : α) : ∀ l : List (Party G), (script o (l.map .fall)).via Call.read = (fun _ => o) <$> fallAll l
  | [] => rfl
  | j :: l => by
    rw [fallAll_cons]
    exact congrArg (Prog.ask (ByteMove.fall j)) (funext fun _ => (read_falls o l).trans (Functor.map_map (_ :: ·) (fun _ => o) (fallAll l)).symm)
/-- A kit with the toy KEM meets the premises beside those of Adaptive/Counted. -/
theorem given_plain {k : Kit G} {D x pre} (h : Adaptive.Counted.Given G D x pre) (ok : k.Ok) (e : k.K = MoulinMajority.ByteMove.Wit.plainKem) (r : k.r < 2 ^ 256)
    (w : width k ≤ 2 ^ 16) : Given k x D pre := ⟨h, ok, r, w, fun s => by
  simp only [e, MoulinMajority.ByteMove.Wit.plainKem, List.length_append, List.length_ofFn, List.length_replicate]; omega⟩
theorem moves_eq (k : Kit G) (M : ℕ) : moves k M = (2 ^ 17 + width k) * (M + 2) := rfl
theorem twice_width : width twiceKit = 2 := by decide +kernel
theorem met : Met := by
  refine ⟨⟨LowBits.someSolver⟩, twice_width, ⟨sampler, fun M hM B hB pre hp => ⟨given_plain ⟨twice_fit, le_rfl, samples, by simp only [twice]; omega,
    fun j => by have := lt256 j; simp only [twice]; omega, fun _ => show 128 < _ by norm_num, hp⟩ twice_ok rfl (by decide) (by rw [twice_width]; decide),
    twice_fit, le_rfl, le_rfl, le_rfl, ?_⟩⟩, fun l o x hM hB ho => ⟨brief_script (by simpa using hM) (fun z hz => ?_) ho, funext fun _ => read_falls o l⟩⟩
  · rw [moves_eq, twice_width]; omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    have := nat_size (k := 8) (lt256 j); have := nat_size (n := 15) (k := 4) (by decide)
    show (code 15).size + (code j.val).size + 1 ≤ _
    omega
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
