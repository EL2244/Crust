import Graupel.Keygen.Links.Statement.Joined
import Graupel.Keygen.Links.Proof.Effects
/-! # The record of the layer agrees with the network after each move -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Prog Effects
open MoulinUnaided.EngineWire (nameOf)
open MoulinUnaided.EngineWire.Apart (pass leaves_map leaves_mono leaves_bind)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {b : Record J} {w w' : MoulinUnaided.EngineWire.Whole J.engine}

namespace Record.Agrees
variable (h : b.Agrees w)
include h
theorem same (e : sight w'.2 = sight w.2) : b.Agrees w' := by
  simp only [sight, Prod.mk.injEq] at e
  rw [Record.Agrees, e.1, e.2.1, e.2.2]; exact h
theorem key {n i j k} (e : sight w'.2 = ((sight w.2).1.set n i j k, (sight w.2).2)) :
    Record.Agrees { b with named := b.named.set n i j k } w' := by
  simp only [sight, Prod.mk.injEq] at e
  rw [Record.Agrees, e.1, e.2.1, e.2.2, ← h.1]; exact ⟨rfl, h.2⟩
theorem start {a : Moulin.Engine.Run _} {j t} (e : sight w'.2 = ((sight w.2).1, (sight w.2).2.1, (sight w.2).2.2 ++ [a])) (p : a.party = j)
    (d : a.dg = (t, [])) (k : a.kept = none) : Record.Agrees { b with runs := b.runs ++ [(j, t)] } w' := by
  simp only [sight, Prod.mk.injEq] at e
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  rw [Record.Agrees, e.1, e.2.1, e.2.2]
  refine ⟨h₁, h₂, by simp [h₃, p, d], fun c o => h₄ c (o.imp_left fun o => ?_), fun c x o => ?_⟩
  · simp only [List.getElem?_eq_none_iff, List.length_append] at o ⊢; omega
  rcases lt_or_ge c w.2.2.1.runs.length with l | l
  · exact h₅ c x ((List.getElem?_append_left l).symm.trans o)
  rw [Option.mem_def, List.getElem?_append_right l, List.getElem?_singleton] at o
  split_ifs at o; cases o
  exact ⟨fun _ => k, fun _ => ⟨by rw [d]; exact (h₄ c (.inl (by simpa [h₃] using l))).symm, fun _ _ n => absurd (by rw [d]) n⟩⟩
theorem begin {c ns} (n : (sight w.2).2.1 c = none) (e : sight w'.2 = ((sight w.2).1, update (sight w.2).2.1 c (some ns), (sight w.2).2.2)) :
    Record.Agrees { b with nonces := update b.nonces c (some ns) } w' := by
  simp only [sight, Prod.mk.injEq] at e n
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  rw [Record.Agrees, e.1, e.2.1, e.2.2, ← h₂]
  have z := h₄ c (.inr (h₂ ▸ n))
  refine ⟨h₁, rfl, h₃, fun k o => ?_, fun k a o => ⟨(h₅ k a o).1, fun l => ⟨((h₅ k a o).2 l).1, ?_⟩⟩⟩ <;> by_cases x : k = c
  · exact x ▸ z
  · exact h₄ k (by simpa only [update_of_ne x] using o)
  · exact fun _ _ d => absurd (((h₅ k a o).2 l).1.trans (x ▸ z)) d
  · simpa only [update_of_ne x] using ((h₅ k a o).2 l).2
theorem found {c : ℕ} {a : Moulin.Engine.Run _} (o : a ∈ (sight w.2).2.2[c]?) : b.runs[c]? = some (a.party, a.dg.1) := by
  rw [h.2.2.1, List.getElem?_map, show w.2.2.1.runs[c]? = _ from o]; rfl
theorem reply {c ns r} {a a' : Moulin.Engine.Run _} {m : Prop} (o : a ∈ (sight w.2).2.2[c]?) (n : ns ∈ (sight w.2).2.1 c) (hw : a.wait.isSome)
    (e : sight w'.2 = ((sight w.2).1, (sight w.2).2.1, (sight w.2).2.2.set c a')) (hr : a.dg.2 = [] → r.nonces = ns)
    (f : Follows { a with dg := (a.dg.1, r :: a.dg.2) } a' m) {seen} (v : seen = if m then update b.seen c (r :: b.seen c) else b.seen) :
    Record.Agrees { b with seen := seen } w' := by
  have fd := h.found o
  simp only [sight, Prod.mk.injEq] at e n o
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨f₁, f₂, f₃, f₄⟩ := f
  obtain ⟨k, q⟩ := h₅ c a o
  obtain ⟨q₁, q₂⟩ := q (.inl hw)
  rw [← h₂] at n
  have lt := (List.getElem?_eq_some_iff.1 o).1
  have off {x} (y : x ≠ c) : seen x = b.seen x := by subst v; split_ifs; exacts [update_of_ne y .., rfl]
  rw [Record.Agrees, e.1, e.2.1, e.2.2]
  refine ⟨h₁, h₂, ?_, fun x y => ?_, fun x y z => ?_⟩
  · rw [List.map_set, f₁, f₂, ← h₃]
    obtain ⟨l, q⟩ := List.getElem?_eq_some_iff.1 fd
    exact (q ▸ List.set_getElem_self l).symm
  · have ne : x ≠ c := by rintro rfl; simp [fd, Option.mem_def.1 n] at y
    exact (off ne).trans (h₄ x y)
  by_cases u : c = x
  swap; · simpa only [off (Ne.symm u)] using h₅ x y ((List.getElem?_set_ne u).symm.trans z)
  subst u
  cases (List.getElem?_set_self lt).symm.trans z
  refine ⟨fun l => (f₃ (.inl l)).trans (k hw), fun l => ?_⟩
  have hm : m := by_contra fun y => by simp [f₄ y, f₃ (.inr y), k hw] at l
  rw [if_pos hm] at v
  refine ⟨by simp [v, f₂, q₁], fun _ y _ => ?_⟩
  cases Option.mem_unique n y
  rw [f₂]
  rcases d : a.dg.2 with _ | ⟨x, l⟩
  · exact congrArg (a.dg.1, ·) (hr d)
  · simpa only [nameOf, d, List.getLast?_cons_cons] using q₂ ns n (by simp [d])
end Record.Agrees

/-- The layer keeps the agreement over any host whose moves have these effects. -/
theorem keeps {loads E} {F : Primitives E} {Q Z : _} {V : Z → Type}
    (H : (x : _) → _ → Prog Z V (MoulinUnaided.EngineWire.Asking (J.face loads F Q) J.engine x × MoulinUnaided.EngineWire.Whole J.engine))
    (moves : ∀ m w, Leaves (fun r => Effect m (sight w.2) r.1 (sight r.2.2)) (H (.inl m) w))
    (small : ∀ y w, Leaves (fun r => sight r.2.2 = sight w.2) (H (.inr y) w)) (x) (h : b.Agrees w) :
    Leaves (fun r => r.1.2.Agrees r.2) ((keeping J loads F Q x b).serve H w) := by
  have move (m w) : Leaves (fun r => Effect m (sight w.2) r.1 (sight r.2.2)) ((pass m).serve H w) :=
    Eq.mpr (congrArg _ (serve_call ..)) (moves m w)
  have ask {β : Type} (x) (k : _ → β) (q : Leaves (fun r => sight r.2.2 = sight w.2) (H x w)) :
      Leaves (fun r => r.1.2.Agrees r.2) ((Prog.ask x fun r => .ret (k r, b)).serve H w) := leaves_bind q fun _ => h.same
  rcases x with (y | ⟨j, t⟩ | ⟨c, ns⟩ | ⟨c, r, held, sum, tags⟩ | ⟨c, v, tags⟩ | y | ⟨k, i, j, y⟩) | y
  · have p := ask (.inl (.base y)) id (moves (.base y) w)
    rcases y with (y | y | ⟨s, y | y | y | ⟨i, ⟨_, _, _, _⟩ | ⟨_, _, _⟩⟩⟩) | y
    case inl.name => exact h
    case inl.within.inr.inr.inr.begin =>
      rw [keeping]
      split
      exacts [ask _ _ (moves (.base _) w), h]
    all_goals exact p
  · rw [keeping, serve_map]
    refine leaves_map (leaves_mono (move (.start j t) w) ?_)
    rintro ⟨_, w'⟩ (⟨rfl, e⟩ | ⟨rfl, a, e, q⟩)
    exacts [h.same e, h.start e q.1 q.2.1 q.2.2]
  · rw [keeping, serve_map]
    refine leaves_map (leaves_mono (move (.begin c ns) w) ?_)
    rintro ⟨_ | m, w'⟩ (⟨z, e⟩ | ⟨z, q, e⟩) <;> cases z
    exacts [h.same e, h.begin q e]
  · rw [keeping, serve_map]
    refine leaves_map (leaves_mono (move (.reply c r held sum tags) w) ?_)
    rintro ⟨m, w'⟩ (⟨rfl, e⟩ | ⟨a, o, ns, q, hw, a', e, f⟩)
    · exact h.same e
    have fin := @h.reply (o := o) (n := q) (hw := hw) (e := e) (hr := fun d => filled_nonces d ns r) (f := f)
    rcases m with _ | m
    · exact fin (if_neg nofun).symm
    have z : b.nonces c = some ns := h.2.1 ▸ q
    simp only [h.found o, z]
    refine fin ((if_pos rfl).trans ?_).symm
    rw [← ((h.2.2.2.2 c a o).2 (.inl hw)).1]; rfl
  · rw [keeping]
    split
    swap; · exact h
    rw [serve_seq]
    refine leaves_bind (move _ w) fun u e => ?_
    rw [serve_map]
    refine leaves_map (leaves_mono (move (.pass c v tags) u.2) fun u' e' => ?_)
    have := (h.same e).same e'
    dsimp only; split_ifs <;> exact this
  · exact ask (.inl (.G y)) id (moves (.G y) w)
  · rw [keeping, serve_map]
    exact leaves_map (leaves_mono (move (.key k i j y) w) fun _ => h.key)
  · exact ask (.inr y) id (small y w)

theorem tracks : Tracks := fun _ _ _ _ J _ _ _ _ L _ _ =>
  ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, nofun⟩, fun x _ _ => keeps _ (lines_effect L J.wider) (lines_small L J.wider) x⟩
end Graupel.Keygen.Links
