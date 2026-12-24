import SpongeEnd.Bin
import SpongeEnd.Light
/-! Two calls over two functions in the place of Keccak-f. The contents of reveals, stores and replies may differ. That the two programs leak
the same is a premise. -/
namespace Threshold.Moulin.Perm
open Lang Processor Sponge KCode.Ora

/-- Leakage as it is; of all other events only the kind. -/
def blur : Ev Store → Ev Unit
  | .leak l => .leak l | .hash d l n => .hash d l n | .reveal _ => .reveal [] | .commit _ => .commit () | .reply .. => .reply [] [] | .fault => .fault
/-- Calls of one entry at one place whose programs leak the same, over π and π' that keep the fixed pair, on strings of equal lengths, leak
the same on the machine, where a call of the permutation is one step. -/
def SteadyOn {ε : Type} (k : Nat) (B : Binary ε) (code : ε → Lang.Proc) (bare : ε → Prop) : Prop :=
  ∀ π π', π firstBlock = keccakF firstBlock → π' firstBlock = keccakF firstBlock → ∀ e P (ins ins' : List Bytes) junk junk' s s',
    let (c, c') := (B.call code e P ins junk true, B.call code e P ins' junk' true)
    let (t, t') := (trace (Five.sponge π) (asking (code e)) ins, trace (Five.sponge π') (asking (code e)) ins')
    ins.map (·.length) = ins'.map (·.length) → c.Ready s ins → c'.Ready s' ins' → (bare e → ins.take 2 = [[], []] ∧ ins'.take 2 = [[], []]) →
    Ev.fault ∉ t → Processor.Few t → t.map blur = t'.map blur →
    (settle (ins.getD 0 [], ins.getD 1 []) (c.runOn k π s)).map blur = (settle (ins'.getD 0 [], ins'.getD 1 []) (c'.runOn k π' s')).map blur
theorem unhash_blur (t : Events) : (unhash t).map blur = unhash (t.map blur) := by
  unfold unhash
  rw [List.filter_map]
  exact congrArg _ (List.filter_congr fun x _ => by cases x <;> rfl)
theorem steadyOn_of {ε : Type} {k : Nat} {B : Binary ε} {code bare F} (h : InPlaceOn k B code bare F) : SteadyOn k B code bare := by
  intro π π' a a' e P ins ins' junk junk' s s' l r r' z n f eq
  have back : ∀ {x : Ev Store} {y}, x ∈ trace (Five.sponge π') (asking (code e)) ins' → blur x = y →
      ∃ v ∈ trace (Five.sponge π) (asking (code e)) ins, blur v = y := fun m y => List.mem_map.1 (eq ▸ y ▸ List.mem_map_of_mem m)
  have n' : Ev.fault ∉ trace (Five.sponge π') (asking (code e)) ins' := fun m => by
    obtain ⟨v, w, y⟩ := back m rfl
    cases v <;> first | exact n w | cases y
  have f' : Processor.Few (trace (Five.sponge π') (asking (code e)) ins') := fun p q m => by
    obtain ⟨v, w, y⟩ := back m rfl
    cases v <;> cases y
    exact f p q w
  have u := (h π a e P ins junk s r (fun b => (z b).1) n f).2
  have u' := (h π' a' e P ins' junk' s' r' (fun b => (z b).2) n' f').2
  have m := fun T t => feed_map blur (fun _ => rfl) (fun x y w => by cases x <;> first | exact absurd rfl (y _) | nofun) T t
  have g : ∀ (T : Tr) (t : Events), (T.feed t).1.map blur = (T.feed (t.map blur)).1 := fun T t => by rw [m]
  refine (congrArg _ u).trans (Eq.trans ?_ (congrArg _ u').symm)
  rw [unhash_blur, unhash_blur, g, g, eq]
  exact congrArg (fun n => unhash ((F e P n).feed _).1) l
/-- **Outside the code of Keccak-f, the binary adds no leak to those of its program**, for functions that keep the fixed pair, at equal place and lengths. -/
theorem steady (i : Bool) : SteadyOn (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make) := steadyOn_of (carried i)

end Threshold.Moulin.Perm

/-- info: 'Threshold.Moulin.Perm.steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.steady
