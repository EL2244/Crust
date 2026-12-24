import Stateless.Steps.Proof.Adder.Wires
/-! # What a corrupt evaluator sees of one round of the adder

In round `n` a corrupt evaluator takes the other evaluator's shares and, if it is `E₂`, the dealt halves. Each of these bits is one bit
of the stream that it lacks, plus a value of earlier wires. So the map from that stream to these bits, with the other bits of the
stream left as they are, is one-to-one. -/
namespace Stateless.Steps.Circuit
open Classical
open Nunatak.Adder (Bit bit)

variable {C : Circuit}

/-! ## A half reads earlier wires of no later round -/
section On
variable {p : ℕ → Prop} (hp : ∀ w x, p w → x < w → C.round x ≤ C.round w → p x)
include hp
theorem Order.first_on (hO : C.Order) (iA : ℕ) {stA stA' : ℕ → ℕ → Bit}
    (hs : ∀ w, p w → stA (C.round w) w = stA' (C.round w) w) :
    ∀ w, p w → (C.first iA stA).getD w 0 = (C.first iA stA').getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    rcases e : C.gates[w]? with _ | ⟨m, g⟩
    · rw [getD_past (length_first ..) e, getD_past (length_first ..) e]
    have k := hs w hw
    rw [round_of e] at k
    rw [hO.first _ _ e, hO.first _ _ e]
    cases g with
    | sum ws => exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1 (hp w x hw (hO.sum e x hx).1 (round_of e ▸ (hO.sum e x hx).2))
    | mask => exact k
    | deal => exact k
    | _ => rfl
theorem Order.dealt_on (hO : C.Order) (iB : ℕ) {h₁ h₁' : List Bit} {stB stB' : ℕ → ℕ → Bit}
    (hh : ∀ w, p w → h₁.getD w 0 = h₁'.getD w 0) (hs : ∀ w, p w → stB (C.round w) w = stB' (C.round w) w) :
    ∀ w, p w → (C.dealt h₁ iB stB).getD w 0 = (C.dealt h₁' iB stB').getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    rcases e : C.gates[w]? with _ | ⟨m, g⟩
    · rw [getD_past (length_dealt ..) e, getD_past (length_dealt ..) e]
    have k := hs w hw
    rw [round_of e] at k
    rw [hO.dealt _ _ _ e, hO.dealt _ _ _ e]
    cases g with
    | sum ws => exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1 (hp w x hw (hO.sum e x hx).1 (round_of e ▸ (hO.sum e x hx).2))
    | mask => exact k
    | deal y z l =>
      have c := (hO.deal e).2
      have q (x : ℕ) (hx : x ∈ y ++ z ++ l) : p x := hp w x hw (c x hx).1 (round_of e ▸ (c x hx).2)
      have a (ws : List ℕ) (hs : ∀ x ∈ ws, x ∈ y ++ z ++ l) : sumAt h₁ ws + sumAt (C.dealt h₁ iB stB) ws =
          sumAt h₁' ws + sumAt (C.dealt h₁' iB stB') ws := by
        rw [sumAt_congr fun x hx => hh x (q x (hs x hx)), sumAt_congr fun x hx => ih x (c x (hs x hx)).1 (q x (hs x hx))]
      dsimp only
      rw [a y (by simp +contextual), a z (by simp +contextual), a l (by simp +contextual), hh w hw]
    | _ => rfl
end On

/-- Halves of `E₂` that agree on the dealt wires agree on all wires. -/
theorem Order.dealt_of_dealt (hO : C.Order) (iB : ℕ) {h₁ h₁' : List Bit} (stB : ℕ → ℕ → Bit) {n : ℕ}
    (hd : ∀ m ≤ n, ∀ w, C.dealtIn m w → (C.dealt h₁ iB stB).getD w 0 = (C.dealt h₁' iB stB).getD w 0) :
    ∀ w, C.round w ≤ n → (C.dealt h₁ iB stB).getD w 0 = (C.dealt h₁' iB stB).getD w 0 := fun w hw =>
  (hO.second_eq iB (got := fun w => (C.dealt h₁ iB stB).getD w 0) (fun _ _ => rfl) (fun _ _ _ _ => rfl) w hw).symm.trans
    (hO.second_eq iB (fun _ _ => rfl) hd w hw)

/-! ## The bits that are seen -/
variable (C) in
/-- The bit that wire `w` shows in round `n`: if `two` holds and the wire is dealt, its half in `d`; if it masks an opening, the share on
the halves `h`; and else the bit of the stream `x`. -/
noncomputable def seen (n : ℕ) (two : Prop) (one : Bit) (h d : List Bit) (r : ℕ) (e x : ℕ → Bit) (w : ℕ) : Bit :=
  if two ∧ C.dealtIn n w then d.getD w 0
  else if k : ∃ o ∈ C.opens, o.round = n ∧ o.mask = w then C.share one h r e k.choose else x w

variable {n : ℕ} {two : Prop} {one : Bit} {h h' d d' : List Bit} {r : ℕ} {e x : ℕ → Bit}
theorem seen_dealt (t : two) {w : ℕ} (k : C.dealtIn n w) : C.seen n two one h d r e x w = d.getD w 0 := if_pos ⟨t, k⟩
theorem Order.seen_mask (hO : C.Order) {j : ℕ} {o : Opening} (k : C.opens[j]? = some o) :
    C.seen o.round two one h d r e x o.mask = C.share one h r e o := by
  have m := List.mem_of_getElem? k
  have c : ∃ o' ∈ C.opens, o'.round = o.round ∧ o'.mask = o.mask := ⟨o, m, rfl, rfl⟩
  rw [seen, if_neg, dif_pos c, List.inj_on_of_nodup_map hO.nodup c.choose_spec.1 m c.choose_spec.2.2]
  rintro ⟨-, t⟩
  obtain ⟨y, z, l, g⟩ := dealtIn_iff.1 t
  rw [(hO.opens k).2.2.2.1] at g
  cases g
/-- Away from the dealt wires, a seen bit fixes the bit of the stream. -/
theorem Order.seen_cancel (hO : C.Order) {x' : ℕ → Bit} {w : ℕ} (nd : ¬ (two ∧ C.dealtIn n w))
    (old : ∀ v, C.round v < n → h.getD v 0 = h'.getD v 0)
    (m : C.gates[w]? = some (n, .mask) → h.getD w 0 = x w ∧ h'.getD w 0 = x' w)
    (k : C.seen n two one h d r e x w = C.seen n two one h' d' r e x' w) : x w = x' w := by
  rw [seen, seen, if_neg nd, if_neg nd] at k
  split at k
  · next c =>
    obtain ⟨m₀, c₁, c₂⟩ := c.choose_spec
    obtain ⟨j, hj⟩ := List.getElem?_of_mem m₀
    obtain ⟨-, -, t, g, -⟩ := hO.opens hj
    rw [c₁, c₂] at g
    have s : (c.choose.val.terms.map fun v => v.2 r (C.before c.choose.round e) * h.getD v.1 0) =
        c.choose.val.terms.map fun v => v.2 r (C.before c.choose.round e) * h'.getD v.1 0 :=
      List.map_congr_left fun v hv => by rw [old v.1 (c₁ ▸ t v hv)]
    dsimp only [share] at k
    rw [s, c₂, (m g).1, (m g).2] at k
    exact add_left_cancel k
  · exact k
/-- What `E₂` sees fixes stream A of the round. -/
theorem Order.seen_first (hO : C.Order) {iA iB N : ℕ} {stA stA' stB : ℕ → ℕ → Bit} {x' : ℕ → Bit}
    (k : ∀ w < N, C.seen n two one (C.first iA stA) (C.dealt (C.first iA stA) iB stB) r e x w =
      C.seen n two one (C.first iA stA') (C.dealt (C.first iA stA') iB stB) r e x' w)
    (hs : ∀ m ≠ n, stA m = stA' m) (hx : stA n = x) (hx' : stA' n = x') : ∀ w < N, x w = x' w := by
  subst hx hx'
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases nd : two ∧ C.dealtIn n w
    · obtain ⟨y, z, l, g⟩ := dealtIn_iff.1 nd.2
      have lt : ∀ v u, v < w → u < v → C.round u ≤ C.round v → u < w := fun _ _ a b _ => b.trans a
      have a := hO.first_on lt iA (stA := stA) (stA' := stA') fun v hv => by
        by_cases c : C.round v = n
        · rw [c]; exact ih v hv (hv.trans hw)
        · rw [hs _ c]
      have b := hO.dealt_on lt iB (stB := stB) a fun _ _ => rfl
      have c := (hO.deal g).2
      have s (ws : List ℕ) (hs : ∀ x ∈ ws, x ∈ y ++ z ++ l) :
          sumAt (C.first iA stA) ws + sumAt (C.dealt (C.first iA stA) iB stB) ws =
            sumAt (C.first iA stA') ws + sumAt (C.dealt (C.first iA stA') iB stB) ws := by
        rw [sumAt_congr fun x hx => a x (c x (hs x hx)).1, sumAt_congr fun x hx => b x (c x (hs x hx)).1]
      have := k w hw
      rw [seen_dealt nd.1 nd.2, seen_dealt nd.1 nd.2, hO.dealt _ _ _ g, hO.dealt _ _ _ g] at this
      dsimp only at this
      rw [s y (by simp +contextual), s z (by simp +contextual), s l (by simp +contextual), hO.first _ _ g, hO.first _ _ g] at this
      exact add_left_cancel this
    · exact hO.seen_cancel nd (hO.first_on (p := (C.round · < n)) (fun _ _ a _ b => b.trans_lt a) iA fun v hv => by rw [hs _ hv.ne])
        (fun g => ⟨hO.first _ _ g, hO.first _ _ g⟩) (k w hw)
/-- What `E₁` sees fixes stream B of the round. -/
theorem Order.seen_second (hO : C.Order) {h₁ : List Bit} {iB w : ℕ} {stB stB' : ℕ → ℕ → Bit} {x' : ℕ → Bit}
    (k : C.seen n two one (C.dealt h₁ iB stB) d r e x w = C.seen n two one (C.dealt h₁ iB stB') d' r e x' w) (t : ¬ two)
    (hs : ∀ m ≠ n, stB m = stB' m) (hx : stB n = x) (hx' : stB' n = x') : x w = x' w := by
  subst hx hx'
  exact hO.seen_cancel (fun c => t c.1) (hO.dealt_on (p := (C.round · < n)) (fun _ _ a _ b => b.trans_lt a) iB (fun _ _ => rfl)
    fun v hv => by rw [hs _ hv.ne]) (fun g => ⟨hO.dealt _ _ _ g, hO.dealt _ _ _ g⟩) k
end Stateless.Steps.Circuit
