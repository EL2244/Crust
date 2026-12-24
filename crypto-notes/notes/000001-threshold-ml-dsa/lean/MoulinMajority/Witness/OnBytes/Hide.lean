import MoulinMajority.Proof.Packed.Base
import MoulinMajority.Witness.OnBytes.Spec
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

theorem act_stop_open (k : Kit G) (w : Wires G) (c : ℕ) (l : Link G) (hl : w.links[c]? = some l) (ho : l.isOpen = true) :
    act k (.abort c) w = .ask (.abort l) fun y => .ret (y.bind some, { w with links := w.links.set c { l with isOpen := false } }) := by
  show Prog.bind _ _ = _
  change (Prog.bind (Prog.ret ((some w, w) : Option (Wires G) × Wires G)) _) = _
  dsimp only [Prog.bind]
  rw [hl]
  dsimp only [need']
  rw [if_pos ho]
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext y
  cases y <;> rfl

theorem act_stop_shut (k : Kit G) (w : Wires G) (c : ℕ) (l : Link G) (hl : w.links[c]? = some l) (ho : l.isOpen = false) :
    act k (.abort c) w = .ret (none, w) := by
  show Prog.bind _ _ = _
  change (Prog.bind (Prog.ret ((some w, w) : Option (Wires G) × Wires G)) _) = _
  dsimp only [Prog.bind]
  rw [hl]
  dsimp only [need']
  rw [if_neg (by simp [ho])]
  rfl

theorem host_stop_shut (k : Kit G) (s : St k) (c : ℕ) (l : Link G) (hl : s.1.1.links[c]? = some l) (ho : l.isOpen = false) :
    (Γ k).host (.abort c) s = .ret (none, s) := by
  simp only [Γ, onBytes, above, Layer.comp, wire, Wires.answer, Law.nest, act_stop_shut k s.1.1 c l hl ho]
  rfl

end MoulinMajority.ByteMove.Wit
