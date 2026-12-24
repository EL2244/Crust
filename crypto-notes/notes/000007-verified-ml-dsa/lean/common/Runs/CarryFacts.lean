import Runs.Carry
import Runs.RunFacts
import Runs.Play
import Processor.JoinOpen
import Processor.JoinTime
/-! What follows from Implements, Real and Wipes. -/
namespace MlDsa.Processor.Ends
open Lang

variable {ε : Type} {B : Binary ε} {code : ε → Proc} {F : ε → Place → Tr} {G}
theorem extends_of (h : ∃ H : Shell ε, H.Ok B code) : Extends code B := fun H p hp => by
  classical
  obtain ⟨G, hG⟩ := h
  refine ⟨⟨fun e l => if p e l then H.place e l else G.place e l, fun e i => if p e (i.map (·.length)) then H.start e i else G.start e i,
    fun e i => if p e (i.map (·.length)) then H.junk e i else G.junk e i⟩, fun e ins a b => ?_, fun e ins k => ?_⟩
  · by_cases k : p e (ins.map (·.length))
    · simpa only [Shell.call, k, if_true] using hp e ins k fun x hx => (a x hx).2
    · simpa only [Shell.call, k, if_false] using hG e ins a b
  · simp only [Shell.call, k, if_true, and_self]
theorem simulated (k : Carries B code F G) (hc : ∀ e, (code e).entryChecked = true) :
    Simulated B code F G := fun e P inp msg priv coins junk s O r => by
  have feed : ∀ (T : Tr) (t : Events), (T.feed t).1.map outside = (T.feed (t.map outside)).1 := fun T t => by
    rw [feed_map outside (fun _ => rfl) fun x h l => by cases x <;> first | exact absurd rfl (h _) | exact nofun]
  have a := fun O hn => erase_ends (hc e) O inp msg priv coins _ rfl hn []
  simp only [List.append_nil] at a
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨u, x, -, y⟩ := k.1 e P _ junk s O r hn
    refine ⟨u, x, ?_⟩
    rw [y, feed, ← a O hn]
    rfl
  · obtain ⟨u, v, x, z, w⟩ := k.2.1 e P _ junk s O r hn
    obtain ⟨v', z', -, y⟩ := k.1 e P _ junk s _ r hn
    refine ⟨u, x, ?_⟩
    rw [w, z.unique z', map_replace, y, feed, ← a _ hn]
    rfl
/-- What a binary computes, from what the program computes. -/
theorem computes (k : Carries B code F G) {e ins f} (g : Gives keccakOracle f (marks keccakOracle (code e) ins)) {l : List (List Nat)} {a b}
    (m : marks keccakOracle (code e) ins = l.map .reveal ++ [.reply a b]) : Computes B code e ins f := fun O L junk s r => by
  have n : Ev.fault ∉ trace keccakOracle (code e) ins := fun z => by
    have : Ev.fault ∈ marks keccakOracle (code e) ins := List.mem_filter.mpr ⟨z, rfl⟩
    rw [m] at this; simp at this
  obtain ⟨u, x, w⟩ := k.2.2.1 e L ins junk s O r n
  obtain ⟨u', v, x', z, y⟩ := k.2.1 e L ins junk s O r.flags n
  obtain ⟨v', z', q, -⟩ := k.1 e L ins junk s _ r.flags n
  refine ⟨u, x, ?_, w⟩
  rwa [x.unique x', y, noLeak_replace, z.unique z', q]

end MlDsa.Processor.Ends
