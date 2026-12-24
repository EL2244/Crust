import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Bytes
import Cost.Proof.LogicOption
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {α : Type} {E : Library} {v : Val} {c : Code} {a b d e k k' m w : ℕ}

class Le' (a b : ℕ) : Prop where out : a ≤ b
class IsTrue' (x : Bool) : Prop where out : x = true
instance : IsTrue' (no_index true) := ⟨rfl⟩
instance (priority := 300) [h : Fact (a ≤ b)] : Le' a b := ⟨h.out⟩
instance (priority := 400) [h : IsTrue' (Nat.ble a b)] : Le' a b := ⟨Nat.le_of_ble_eq_true h.out⟩
instance (priority := 500) [h : Le' a b] : Le' a (b + d) := ⟨h.out.trans (Nat.le_add_right ..)⟩
instance (priority := 450) [h : Le' a d] : Le' a (b + d) := ⟨h.out.trans (Nat.le_add_left ..)⟩
instance (priority := 600) [h : Le' a b] [h' : Le' d e] : Le' (a + d) (b + e) := ⟨Nat.add_le_add h.out h'.out⟩
instance (priority := 500) [h : Le' a b] : Le' a (max b d) := ⟨h.out.trans (le_max_left ..)⟩
instance (priority := 450) [h : Le' a d] : Le' a (max b d) := ⟨h.out.trans (le_max_right ..)⟩
instance (priority := 700) [h : Le' a d] [h' : Le' b d] : Le' (max a b) d := ⟨max_le h.out h'.out⟩
instance (priority := 600) [h : Le' a b] : Le' (wd a) (wd b) := ⟨by have := Nat.size_le_size h.out; simp only [wd_eq]; omega⟩
instance (priority := 700) [h : Le' (a + d) e] [h' : Le' (b + d) e] : Le' (max a b + d) e :=
  ⟨by have := h.out; have := h'.out; omega⟩
instance (priority := 400) [h : IsTrue' (Nat.ble (Nat.succ (Nat.mul 2 a)) (Nat.pow 2 b))] [h' : Le' 1 b] : Le' (wd a) b := ⟨by
  have e : 2 * a + 1 ≤ 2 ^ b := Nat.le_of_ble_eq_true h.out
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h'.out
  rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by rw [pow_succ] at e; omega))⟩
instance : Le' 0 a := ⟨Nat.zero_le a⟩
instance : Le' a a := ⟨le_rfl⟩
instance (priority := 450) [Data α] [h : Le' a b] : Sub (sized a : Rep α) (sized b) := ⟨fun _ _ => sized_le h.out⟩
instance (priority := 450) [h : Le' a b] : Sub (upto a) (upto b) := ⟨fun _ _ u => ⟨u.1, u.2.trans h.out⟩⟩
instance (priority := 450) [h : Le' (wd a) b] : Sub (upto a) (sized b) := ⟨fun _ _ u => sized_le h.out (upto_sized u)⟩
instance (priority := 450) {r r' : Rep α} [h : Sub r r'] [h' : Le' k k'] : Sub (many r k) (many r' k') :=
  ⟨fun _ _ g => many_mono h.out g (g.1.trans h'.out)⟩
theorem Ev.into' {x : α} {r r' : Rep α} (h : Ev E v x r c m) [s : Sub r r'] : Ev E v x r' c m := h.as (s.out x)

instance (priority := 1100) {y : Bytes} [h : Ev E v y (sized a) c m] : Ev E v (y = []) (sized 2) (ap .eq c (.num 1)) (m + 2 + 1 + (a + 2) + 1) :=
  h.op (y := ([] : Bytes)) (r' := sized 2) .eq Ev.want fun _ _ p p' =>
    ⟨⟨by simp [Op.run, p.1, p'.1, (Inj.out (α := Bytes)).eq_iff]; by_cases g : y = [] <;> simp [g, code], by simp only [Op.run]; split_ifs <;> decide⟩, Nat.add_le_add p.2 p'.2⟩

end Cost
