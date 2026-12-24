import Refine.GlazeNamed.Statement.Written
import Refine.Glaze.Proof.Honest.Read
/-! # The written form reads back and is short -/
namespace Refine.Glaze.Play.Coder
open Rust
open Common (Bytes)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {α β : Type} {a : Coder α} {b : Coder β} {m n : ℕ}

def Back (a : Coder α) : Prop := ∀ x t, a.get (a.put x ++ t) = some (x, t)
theorem back_byte : byte.Back := fun _ _ => rfl
theorem back_score : score.Back := fun x t => by
  have l : x.val < 256 ^ 6 := (ZMod.val_lt x).trans (by decide)
  refine Parse.map_some.2 ⟨x.val, Parse.map_some.2 ⟨_, Honest.take_app (le_length ..), ?_⟩, ZMod.natCast_zmod_val x⟩
  exact (number_le ..).trans (Nat.mod_eq_of_lt l)
theorem back_nat : nat.Back := fun x t => by
  show getNat (putNat x ++ t) = _
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [putNat]
    split
    · rename_i h
      have : (Fin.ofNat 256 x).val = x := Nat.mod_eq_of_lt (by omega)
      rw [List.singleton_append, getNat, this, if_pos h]
    · have : (Fin.ofNat 256 (128 + x % 128)).val = 128 + x % 128 := Nat.mod_eq_of_lt (by omega)
      rw [List.cons_append, getNat, this, if_neg (by omega), ih _ (by omega), Option.map_some]
      congr 2
      dsimp only; omega
theorem Back.pair (ha : a.Back) (hb : b.Back) : (a.pair b).Back := fun x t =>
  Parse.bind_some.2 ⟨_, _, (List.append_assoc ..).symm ▸ ha x.1 _, Parse.bind_some.2 ⟨_, _, hb x.2 t, Parse.pure_some.2 ⟨rfl, rfl⟩⟩⟩
theorem Back.option (ha : a.Back) : a.option.Back
  | none, t => Parse.bind_some.2 ⟨0, t, rfl, by rw [if_pos rfl]; rfl⟩
  | some x, t => Parse.bind_some.2 ⟨1, a.put x ++ t, rfl, by rw [if_neg (by decide)]; exact Parse.map_some.2 ⟨x, ha x t, rfl⟩⟩
theorem Back.times (ha : a.Back) (t : Bytes) : ∀ l : List α, a.times l.length (l.flatMap a.put ++ t) = some (l, t)
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.append_assoc]
    exact Parse.bind_some.2 ⟨_, _, ha x _, Parse.bind_some.2 ⟨_, _, ha.times t l, Parse.pure_some.2 ⟨rfl, rfl⟩⟩⟩
theorem Back.list (ha : a.Back) : a.list.Back := fun l t =>
  Parse.bind_some.2 ⟨_, _, (List.append_assoc ..).symm ▸ back_nat l.length _, ha.times t l⟩
theorem Back.vec [Inhabited α] (ha : a.Back) : (vec n a).Back := fun v t => by
  have := ha.times t (List.ofFn v)
  rw [List.length_ofFn] at this
  exact Parse.map_some.2 ⟨_, this, funext fun j => by simp⟩
theorem Back.under (ha : a.Back) {f : β → α} {g : α → β} (h : ∀ x, g (f x) = x) : (a.under f g).Back := fun x t =>
  Parse.map_some.2 ⟨_, ha _ t, h x⟩
theorem back_later : later.Back := back_score.vec.vec.under fun _ => funext fun c => dif_pos c.2
theorem back_column : column.Back := back_score.vec.vec.pair (back_byte.vec.pair back_byte.vec.list)
theorem back_proof : proof.Back := (back_byte.vec.pair <| back_score.vec.vec.pair <| back_later.pair <|
  (back_score.vec.vec.pair back_score.vec.vec).pair <| (back_score.vec.vec.pair back_score.vec.vec.vec).pair <|
    back_nat.pair back_column.option.vec).under fun _ => rfl

theorem flat_le {l : List α} (h : ∀ x ∈ l, (a.put x).length ≤ m) : (l.flatMap a.put).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem vec_le [Inhabited α] {v : Fin n → α} (h : ∀ j, (a.put (v j)).length ≤ m) : ((vec n a).put v).length ≤ n * m := by
  have := flat_le (a := a) (l := List.ofFn v) (m := m) fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact h j
  rwa [List.length_ofFn] at this
theorem pair_le {x : α × β} (h : (a.put x.1).length ≤ m) (k : (b.put x.2).length ≤ n) : ((a.pair b).put x).length ≤ m + n :=
  List.length_append.trans_le (Nat.add_le_add h k)
theorem score_le (x : Score) : (score.put x).length ≤ 6 := (le_length ..).le
theorem byte_le (x : Fin 256) : (byte.put x).length ≤ 1 := le_rfl
theorem nat_le : ∀ k x, x < 128 ^ (k + 1) → (putNat x).length ≤ k + 1
  | 0, x, h => by rw [putNat, if_pos (by simpa using h)]; exact le_rfl
  | k + 1, x, h => by
    rw [putNat]
    split
    · simp
    · exact Nat.succ_le_succ (nat_le k _ (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])))
theorem column_le {y : Option Column} (h : ∀ z ∈ y, z.2.2.length = 13) : (column.option.put y).length ≤ 1034 := by
  rcases y with _ | z
  · show 1 ≤ _; omega
  have l := h z rfl
  have p : ((vec 48 byte).list.put z.2.2).length ≤ 1 + 13 * (48 * 1) :=
    List.length_append.trans_le (Nat.add_le_add (nat_le 0 _ (by omega)) (l ▸ flat_le fun _ _ => vec_le fun _ => byte_le _))
  exact Nat.succ_le_succ (pair_le (vec_le fun _ => vec_le fun _ => score_le _) (pair_le (vec_le fun _ => byte_le _) p))

/-- The written form. -/
def form : Form where
  enc := writeProof
  dec := readProof
  back π := by
    have := back_proof π []
    rw [List.append_nil] at this
    rw [readProof, writeProof, Parse.all_ok.2 this]; rfl
  short π h1 h2 := (pair_le (vec_le fun _ => byte_le _) <| pair_le (vec_le fun _ => vec_le fun _ => score_le _) <|
    pair_le (show (later.put _).length ≤ _ from vec_le fun _ => vec_le fun _ => score_le _) <|
    pair_le (pair_le (vec_le fun _ => vec_le fun _ => score_le _) (vec_le fun _ => vec_le fun _ => score_le _)) <|
    pair_le (pair_le (vec_le fun _ => vec_le fun _ => score_le _) (vec_le fun _ => vec_le fun _ => vec_le fun _ => score_le _)) <|
    pair_le (nat_le 9 _ (h1.trans (by norm_num))) (vec_le fun p => column_le (h2 p))).trans_lt (by norm_num)

end Refine.Glaze.Play.Coder
