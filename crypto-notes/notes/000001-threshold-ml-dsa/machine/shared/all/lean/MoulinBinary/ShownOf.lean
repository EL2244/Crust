import MoulinBinary.Shown
import MoulinBinary.Steady
/-! ShownIn from InPlace. -/
namespace Threshold.Processor
open Lang

theorem map_swap (G) (t : Events) : (replace G t).map open_ = swap G (t.map open_) := by
  fun_induction replace G t with
  | case1 l d p n t ih => rw [List.map_append, ih, List.map_map]; rfl
  | case2 e t hn ih =>
    rw [List.map_cons, List.map_cons, ih, swap]
    intro l d p n u e1 e2
    match t, e2 with
    | y :: t, e2 =>
      refine hn l d p n t (by cases e <;> simp_all [open_]) ?_
      have := (List.cons.inj e2).1
      cases y <;> simp_all [open_]
  | case3 => rfl
theorem shown_in {ε : Type} {B : Binary ε} {code : ε → Proc} {bare : ε → Prop} {F} (h : InPlace B code bare F)
    (hp : ∀ e, (code e).entryChecked = true) : ShownIn B code bare F := by
  obtain ⟨G, h⟩ := h
  refine ⟨G, fun e P pub sec inp msg priv coins junk s O r hb hn => ?_⟩
  have a := erase_open (hp e) keccakOracle pub sec inp msg priv coins _ rfl hn []
  rw [List.append_nil] at a
  have z : bare e → [pub, sec, inp, msg, priv, coins].take 2 = [[], []] := fun y => by simp only [(hb y).1, (hb y).2]; rfl
  have feed : ∀ (T : Tr) (t : Events), (T.feed t).1.map open_ = (T.feed (t.map open_)).1 := fun T t => by
    rw [feed_map open_ (fun _ => rfl) fun x h l => by cases x <;> first | exact absurd rfl (h _) | exact nofun]
  rw [((h e P _ junk s O { r with } z).2 hn).1, map_swap, ((h e P _ junk s _ { r with } z).1 hn).2, feed, ← a]
  rfl

end Threshold.Processor
