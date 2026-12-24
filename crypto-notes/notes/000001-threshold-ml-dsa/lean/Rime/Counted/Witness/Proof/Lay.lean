import Cost.Proof.Circuit.Table
import Cost.Proof.Control.Size
import Rime.Counted.Proof.Library.Circuit.ControlFits
import Rime.Counted.Witness.Proof.Code
open Cost
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace Rime.Counted.Witness
open Classical Finset Function Common Rime Cost.Val Cost.Circuit
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Coded Output Signs Replies Ans Sent Move)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size out_size)
theorem b_holds {n : ℕ} (d : B n) : (Shape.bits (8 * n + 1)).Holds (code d) :=
  bits_iff.2 (Nat.le_of_succ_le_succ (b_size d).le)
theorem sites : Sites := fun x y w h z hz => by
  have s := _root_.Cost.bytes_size y
  change (code y).nat.size + 1 = _ at s
  have : (Shape.cell w (.known (num 0)) (.known (num 0))).Holds (code y) := show (code y).nat.size ≤ w by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  obtain rfl | rfl := hz <;> exact ⟨rfl, rfl, this⟩
theorem answers : Answers := fun x z r => by
  rcases z with z | z
  exacts [b_holds (n := 1344) r, b_holds (n := x.L) r]
variable (x : Caps)
theorem laws (D y i j t u) (hu : (lends x i).out (some j) t = some u) (v : Val) (_ : t.Holds v) :
    ∀ w ∈ ((library x D y i).law j v).support, u.Holds w := fun w hw => by
  match j, hu, hw with
  | 2, hu, hw =>
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact Option.some.inj hu ▸ b_holds (n := 1344) s
  | 3, hu, hw =>
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact Option.some.inj hu ▸ b_holds (n := x.L) s
  | 0, hu, _ | 1, hu, _ | _ + 4, hu, _ => cases hu
theorem signs (t u) (hu : (lends x 0).out none t = some u) (z : Hash ⊕ Signed × Key) (hz : t.Holds (code z)) (r : Signs x.L Bytes z) :
    u.Holds (code r) := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hu
  dsimp only at hj
  split at hj
  · contradiction
  · rename_i n _ h0 h1
    split_ifs at hj
    obtain rfl : n = j := Option.some.inj hj
    rcases z with (z | z) | z <;> obtain ⟨p, q⟩ := parts_hold hz
    · obtain rfl : 0 = n := num.inj (value_eq h1 (parts_hold q).1); exact b_holds (n := 1344) r
    · obtain rfl : 1 = n := num.inj (value_eq h1 (parts_hold q).1); exact b_holds (n := x.L) r
    · cases value_eq h0 p
  · cases hj
theorem none_below : ∀ i ∈ [1, 2, 3], ∀ t, (lends x i).out none t = none := by
  intro i hi t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain rfl | rfl | rfl := hi <;> rfl
theorem hash_below (t u) (hu : (lends x 4).out none t = some u) (r : Out) : u.Holds (code r) :=
  Option.some.inj hu ▸ b_holds (n := 256) r
theorem lent_fits : Lends := fun x => ⟨laws x, signs x, none_below x, hash_below x⟩
theorem gives : Gives := fun x => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h _ => congrArg (Option.map (answer x)) (if_pos h), fun _ => rfl⟩
theorem sound : Sound := fun x D y _ _ _ _ _ _ hv =>
  have no (i) (hi : i ∈ [1, 2, 3]) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ q, Data (R' q)] : (lends x i).Fits R' (library x D y i) (2 ^ 23) :=
    ⟨fun t _ e => absurd ((none_below x i hi t).symm.trans e) nofun, laws x D y i⟩
  ⟨fun h => lay_sound ⟨fun t u e z hz r _ => signs x t u e z hz r, laws x D y 0⟩ h hv, fun h => lay_sound (no 1 (by simp) _) h hv,
    fun h => lay_sound (no 2 (by simp) _) h hv, fun h => lay_sound (no 3 (by simp) _) h hv,
    fun h => lay_sound ⟨fun t u e _ _ r _ => hash_below x t u e r, laws x D y 4⟩ h hv⟩
theorem full (x : Caps) (i : ℕ) : (lends x i).Full := fun j t u h => by
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h
  match k with
  | 0 => exact ⟨_, b_holds (n := 1344) 0⟩
  | 1 => exact ⟨_, b_holds (n := x.L) 0⟩
  | _ + 2 => exact ⟨_, b_holds (n := 256) 0⟩
theorem back : Back := fun x => ⟨fun D y =>
  have no (i) (hi : i ∈ [1, 2, 3]) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ q, Data (R' q)] : (lends x i).Fits R' (library x D y i) (2 ^ 23) :=
    ⟨fun t _ e => absurd ((none_below x i hi t).symm.trans e) nofun, laws x D y i⟩
  ⟨run_back ⟨fun t u e z hz r _ => signs x t u e z hz r, laws x D y 0⟩ (full x 0), run_back (no 1 (by simp) _) (full x 1),
    run_back (no 2 (by simp) _) (full x 2), run_back (no 3 (by simp) _) (full x 3),
    run_back ⟨fun t u e _ _ r _ => hash_below x t u e r, laws x D y 4⟩ (full x 4)⟩, fun j d => by
  unfold perms; dsimp only; generalize d.cut (answer x j).width = n; split_ifs <;> omega⟩
end Rime.Counted.Witness
