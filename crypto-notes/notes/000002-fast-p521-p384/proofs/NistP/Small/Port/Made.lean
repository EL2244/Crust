import NistP.Small.Port.Sound
import NistP.Small.Text.Kernel
import NistP.Small.Port.Values
import NistP.Small.Check.Made
import NistP.Small.Witness
/-! # Curve::new on the portable machine (statement and soundness of the check) -/
namespace NistP.Small.Port
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Text

/-- The call ends, and the results that promised lists have these values. -/
def Makes (P : Program) (D : Dump) (head : List ℕ × List ℕ) (combs : List W) : Prop :=
  combs.length = Seam.words D 0 + Seam.words D 1 ∧ SmallBase.Words.Acts P (Init.entry D (head.1.length + head.2.length)) fun _ y => ∀ e ∈ promised D head combs, y[e.1]? = some e.2

/-- Both tests on the curve give 1, the first results are front, and k from h on with those from h + g on are rest. -/
def madeBy (inl : Isa.Sym.Trie Fn) (front : List ℕ) (h k g : ℕ) (rest : List W) (ws : List Way) (n : ℕ) : Bool := ws.any fun w => w.π == [true, true] && Nat.ble (2 + front.length) w.outs.length && Nat.ble (2 + h + k) w.outs.length &&
  Values.gives inl w.rev.reverse n (w.outs.take (2 + front.length) ++ ((w.outs.drop (2 + h)).take k ++ w.outs.drop (2 + h + g))) (1 :: 1 :: front.map (BitVec.ofNat 64) ++ (rest ++ [0]))

/-- STATUS: if the check passes, Curve::new on the portable machine makes the curve (`Makes`). -/
theorem makes {P D T jobs head combs p inl front h k g} (U : Units P T jobs) (e : pickTable (fun _ => true) T 0 = inl) (wf : inl.all (fun g => wfBody g.nIn g.body) = true) (len : combs.length = Seam.words D 0 + Seam.words D 1)
    (ef : head.1 ++ head.2.take (Rust.used D) = front) (eh : head.1.length + head.2.length = h) (ek : Seam.words D 0 = k) (eg : Init.up k = g)
    (c : Walks P rules ((jobs.map (·.sum)).filter p) (Init.entry D h) (madeBy inl front h k g combs)) : Makes P D head combs := by
  obtain ⟨F, t, G, hs⟩ := U.world
  obtain ⟨ws, _, walked, c⟩ := c
  simp only [madeBy, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at c
  obtain ⟨w, hw, ⟨⟨π, two⟩, long⟩, c⟩ := c
  refine ⟨len, fun Y m args x ld I pw _ => ?_⟩
  rw [eh] at I pw ⊢
  have ok := (walked w hw).good (Y := Y) t rules_ok fun u hu => hs Y u (List.mem_filter.1 hu).1
  have s : (w.fn.eval F x).take (2 + front.length) ++ (((w.fn.eval F x).drop (2 + h)).take k ++ (w.fn.eval F x).drop (2 + h + g)) = 1 :: 1 :: front.map (BitVec.ofNat 64) ++ (combs ++ [0]) := by
    have := Values.gives_sound (e ▸ G.inlines _) wf (fun y hy => ok.sats x y (List.mem_reverse.1 hy)) c
    simp only [List.map_append, List.map_take, List.map_drop] at this; exact this
  obtain ⟨s1, s2⟩ := List.append_inj s (by simp [Fn.eval, Way.fn]; omega)
  refine (ok.follows m args x ld I pw ?_).mono fun v m' ⟨a, b, y, ey, q⟩ => ⟨a, b, y, fun p hp => ?_, q⟩
  · rw [π, ← List.take_append_drop (2 + front.length) (w.fn.eval F x), s1]
    simp
  · rw [← ey, π, List.getElem?_drop]
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨⟨z, i⟩, hz, rfl⟩ := List.mem_map.1 hp <;> have at' := List.mem_zipIdx_iff_getElem?.1 hz
    · rw [ef] at at'
      have := congrArg (·[i + 2]?) s1
      have lt := (List.getElem?_eq_some_iff.1 at').1
      simp only [List.getElem?_take, show i + 2 < 2 + front.length by omega, if_true, List.getElem?_cons_succ, List.getElem?_map, at', Option.map_some] at this
      simpa [Nat.add_comm 2 i] using this
    · have := congrArg (·[i]?) s2
      have n : (((w.fn.eval F x).drop (2 + h)).take k).length = k := by simp [Fn.eval, Way.fn]; omega
      simp only [List.getElem?_append, n, at'] at this
      simp only [eh, ek, eg, List.length_cons, List.length_nil]
      split at this <;> rename_i q
      · simp only [if_pos q, List.getElem?_take, List.getElem?_drop] at this ⊢; rw [← this]; congr 1; omega
      · rw [if_neg q, ← this, List.getElem?_drop]; congr 1; omega

end NistP.Small.Port
