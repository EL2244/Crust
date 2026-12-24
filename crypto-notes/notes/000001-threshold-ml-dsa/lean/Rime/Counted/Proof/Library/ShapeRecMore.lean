import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicOption
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
variable {α : Type} {E : Library} {v : Val} {c : Code} {a b d e k k' m w : ℕ}

class Le (a b : ℕ) : Prop where out : a ≤ b
class IsTrue (x : Bool) : Prop where out : x = true
instance : IsTrue (no_index true) := ⟨rfl⟩
instance (priority := 300) [h : Fact (a ≤ b)] : Le a b := ⟨h.out⟩
instance (priority := 400) [h : IsTrue (Nat.ble a b)] : Le a b := ⟨Nat.le_of_ble_eq_true h.out⟩
instance (priority := 450) [h : Le a d] : Le a (b + d) := ⟨h.out.trans (Nat.le_add_left ..)⟩
instance (priority := 500) [h : Le a b] : Le a (max b d) := ⟨h.out.trans (le_max_left ..)⟩
instance (priority := 700) [h : Le a d] [h' : Le b d] : Le (max a b) d := ⟨max_le h.out h'.out⟩
instance (priority := 700) [h : Le (a + d) e] [h' : Le (b + d) e] : Le (max a b + d) e :=
  ⟨by have := h.out; have := h'.out; omega⟩
instance : Le 0 a := ⟨Nat.zero_le a⟩
instance : Le a a := ⟨le_rfl⟩
instance (priority := 450) [Data α] [h : Le a b] : Sub (sized a : Rep α) (sized b) := ⟨fun _ _ => sized_le h.out⟩
instance (priority := 450) [h : Le a b] : Sub (upto a) (upto b) := ⟨fun _ _ u => ⟨u.1, u.2.trans h.out⟩⟩
instance (priority := 450) {r r' : Rep α} [h : Sub r r'] [h' : Le k k'] : Sub (many r k) (many r' k') :=
  ⟨fun _ _ g => many_mono h.out g (g.1.trans h'.out)⟩
theorem Ev.into {x : α} {r r' : Rep α} (h : Ev E v x r c m) [s : Sub r r'] : Ev E v x r' c m := h.as (s.out x)

end Cost
