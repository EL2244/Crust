import MoulinBinary.Joined
import MoulinBinary.Replace
import Moulin.JStepLen
import MoulinBinary.JoinTie
/-! The chain joins. -/
namespace Threshold.Moulin.On
open E2E E2E.RO Fields Lang Spec Processor Classical

theorem ran_of {ε : Type} {B : Binary ε} {code : ε → Lang.Proc} {bare F} (h : InPlace B code bare F) {e : ε} {ins : List Bytes}
    {Q : Events → Prop} (hb : bare e → ins.take 2 = [[], []]) (hq : Q (marks keccakOracle (code e) ins))
    (hn : Ev.fault ∉ marks keccakOracle (code e) ins) : Ran B code e ins Q := fun P junk s O hR => by
  obtain ⟨G, h⟩ := h
  have r : (B.call code e P ins junk true).Ready s ins := { hR with }
  obtain ⟨k1, k2⟩ := (h e P ins junk s O r hb).2 (fault_noLeak hn)
  refine ⟨?_, k2⟩
  rw [k1, marks_replace, ((h e P ins junk s keccakOracle r hb).1 (fault_noLeak hn)).1]
  exact hq

/-- **The chain joins.** -/
theorem joined {B : Binary Entry} {code : Entry → Lang.Proc} {F room Rep} (h : InPlace B code (· = .make) F) (hR : Refines code room Rep) :
    JoinedOn B code room Rep where
  tied := ⟨_, tied_at _⟩
  make coins hc := by
    have k := hR.make keccakOracle coins hc
    dsimp only at k
    exact ran_of h (fun _ => rfl) k (by rw [k]; simp)
  start W g o t d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 := by
    have k := hR.start W g _ o t d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine ran_of h (fun z => by subst z; cases h8) k ?_
    dsimp only at k
    split at k
    · exact k.fault
    · have z : ∀ {c : Prop} [Decidable c] {A B G : Prop}, (A → G) → (B → G) → (if c then A else B) → G := fun f g h => by
        split at h
        · exact f h
        · exact g h
      exact z Acts.fault Idle.fault k
  call W g o t e he inp msg s h1 h2 :=
    have k := hR.call W g _ o t e he inp msg s h1 h2
    have z : e = .make → [s.1, s.2, inp, msg, [], []].take 2 = [[], []] := fun z => by subst z; simp at he
    ⟨fun r => ran_of h z (k.1 r) (k.1 r).fault, fun P r => ran_of h z (k.2 P r) (k.2 P r).fault⟩
  hear W o g t d i x inp h1 h2 h3 h4 :=
    have k := hR.hear W _ o g t d i x inp h1 h2 h3 h4
    ran_of h nofun k k.1

end Threshold.Moulin.On
