import Stateless.Steps.Proof.Adder.Order
/-! # Halves of wires, wire by wire

In a circuit with the order of `Ordered`, each half is given by its gate from the halves of earlier wires, and reads the streams of
its round and of earlier rounds alone. An opening reads the openings of earlier rounds alone. In a run that follows the steps, the
sums of the halves and the opened values meet the circuit's equations. -/
namespace Stateless.Steps
open Nunatak.Adder (Bit bit)

theorem bit_add_self (x : Bit) : x + x = 0 := by revert x; decide

/-! ## Lists that grow by one entry for each gate -/

/-- One entry for each gate, from the entries before it. -/
def grow (f : List Bit → ℕ × Gate → Bit) (gs : List (ℕ × Gate)) : List Bit := gs.foldl (fun h g => h ++ [f h g]) []

theorem grow_concat (f : List Bit → ℕ × Gate → Bit) (gs : List (ℕ × Gate)) (g : ℕ × Gate) :
    grow f (gs ++ [g]) = grow f gs ++ [f (grow f gs) g] := by simp [grow, List.foldl_append]

theorem grow_length (f : List Bit → ℕ × Gate → Bit) (gs : List (ℕ × Gate)) : (grow f gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [grow_concat, ih]

theorem grow_getD (f : List Bit → ℕ × Gate → Bit) (gs : List (ℕ × Gate)) {w : ℕ} {g : ℕ × Gate} (h : gs[w]? = some g) :
    (grow f gs).getD w 0 = f ((grow f gs).take w) g := by
  induction gs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton gs g' ih =>
    have hl := grow_length f gs
    rw [grow_concat]
    by_cases hw : w < gs.length
    · rw [List.getElem?_append_left hw] at h
      rw [List.getD_append _ _ _ _ (by omega), List.take_append_of_le_length (by omega), ih h]
    · have hlt := (List.getElem?_eq_some_iff.1 h).1
      simp only [List.length_append, List.length_singleton] at hlt
      obtain rfl : w = gs.length := by omega
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.getD_append_right _ _ _ _ (by omega), List.take_append_of_le_length (by omega), ← hl, List.take_length]
      simp

theorem sumAt_congr {h h' : List Bit} {ws : List ℕ} (e : ∀ x ∈ ws, h.getD x 0 = h'.getD x 0) : sumAt h ws = sumAt h' ws := by
  unfold sumAt; rw [List.map_congr_left e]

theorem sumAt_take (h : List Bit) {w : ℕ} {ws : List ℕ} (e : ∀ x ∈ ws, x < w) : sumAt (h.take w) ws = sumAt h ws :=
  sumAt_congr fun x hx => by simp [List.getD_eq_getElem?_getD, e x hx]

theorem sumAt_add (h h' : List Bit) (ws : List ℕ) :
    sumAt h ws + sumAt h' ws = (ws.map fun x => h.getD x 0 + h'.getD x 0).sum := by
  unfold sumAt; rw [List.sum_map_add]

namespace Circuit
variable {C : Circuit}

theorem length_first (iA : ℕ) (stA : ℕ → ℕ → Bit) : (C.first iA stA).length = C.gates.length := grow_length _ _
theorem length_second (iB : ℕ) (stB : ℕ → ℕ → Bit) (got : ℕ → Bit) : (C.second iB stB got).length = C.gates.length :=
  grow_length _ _
theorem length_dealt (h₁ : List Bit) (iB : ℕ) (stB : ℕ → ℕ → Bit) : (C.dealt h₁ iB stB).length = C.gates.length :=
  grow_length _ _

theorem lt_of_gate {w : ℕ} {g : ℕ × Gate} (h : C.gates[w]? = some g) : w < C.gates.length := (List.getElem?_eq_some_iff.1 h).1

/-- The half of `E₁` at a wire, by its gate. -/
theorem Order.first (hO : C.Order) (iA : ℕ) (stA : ℕ → ℕ → Bit) {w n : ℕ} {g : Gate} (h : C.gates[w]? = some (n, g)) :
    (C.first iA stA).getD w 0 = match g with
      | .inA i => bit iA i | .inB _ => 0 | .sum ws => sumAt (C.first iA stA) ws | .mask => stA n w | .deal .. => stA n w := by
  have hl : ((C.first iA stA).take w).length = w := by
    rw [List.length_take, length_first]; have := lt_of_gate h; omega
  refine (grow_getD _ _ h).trans ?_
  cases g with
  | sum ws => exact sumAt_take _ fun x hx => (hO.sum h x hx).1
  | mask => exact congrArg (stA n) hl
  | deal => exact congrArg (stA n) hl
  | _ => rfl

/-- The half of `E₂` at a wire, as it forms it. -/
theorem Order.second (hO : C.Order) (iB : ℕ) (stB : ℕ → ℕ → Bit) (got : ℕ → Bit) {w n : ℕ} {g : Gate}
    (h : C.gates[w]? = some (n, g)) :
    (C.second iB stB got).getD w 0 = match g with
      | .inA _ => 0 | .inB i => bit iB i | .sum ws => sumAt (C.second iB stB got) ws | .mask => stB n w | .deal .. => got w := by
  have hl : ((C.second iB stB got).take w).length = w := by
    rw [List.length_take, length_second]; have := lt_of_gate h; omega
  refine (grow_getD _ _ h).trans ?_
  cases g with
  | sum ws => exact sumAt_take _ fun x hx => (hO.sum h x hx).1
  | mask => exact congrArg (stB n) hl
  | deal => exact congrArg got hl
  | _ => rfl

/-- The half of `E₂` at a wire, as the dealer forms it. -/
theorem Order.dealt (hO : C.Order) (h₁ : List Bit) (iB : ℕ) (stB : ℕ → ℕ → Bit) {w n : ℕ} {g : Gate}
    (h : C.gates[w]? = some (n, g)) :
    (C.dealt h₁ iB stB).getD w 0 = match g with
      | .inA _ => 0 | .inB i => bit iB i | .sum ws => sumAt (C.dealt h₁ iB stB) ws | .mask => stB n w
      | .deal y z l => (sumAt h₁ y + sumAt (C.dealt h₁ iB stB) y) * (sumAt h₁ z + sumAt (C.dealt h₁ iB stB) z) +
        (sumAt h₁ l + sumAt (C.dealt h₁ iB stB) l) + h₁.getD w 0 := by
  have hl : ((C.dealt h₁ iB stB).take w).length = w := by
    rw [List.length_take, length_dealt]; have := lt_of_gate h; omega
  refine (grow_getD _ _ h).trans ?_
  cases g with
  | sum ws => exact sumAt_take _ fun x hx => (hO.sum h x hx).1
  | mask => exact congrArg (stB n) hl
  | deal y z l =>
    have e := (hO.deal h).2
    show (sumAt h₁ y + sumAt ((C.dealt h₁ iB stB).take w) y) * (sumAt h₁ z + sumAt ((C.dealt h₁ iB stB).take w) z) +
      (sumAt h₁ l + sumAt ((C.dealt h₁ iB stB).take w) l) + h₁.getD ((C.dealt h₁ iB stB).take w).length 0 = _
    rw [hl, sumAt_take _ fun x hx => (e x (by simp [hx])).1, sumAt_take _ fun x hx => (e x (by simp [hx])).1,
      sumAt_take _ fun x hx => (e x (by simp [hx])).1]
  | _ => rfl

/-! ## A half reads the rounds up to its own -/

theorem getD_past {h : List Bit} {w : ℕ} (hl : h.length = C.gates.length) (e : C.gates[w]? = none) : h.getD w 0 = 0 :=
  List.getD_eq_default _ _ (by rw [hl]; exact List.getElem?_eq_none_iff.1 e)

theorem Order.first_congr (hO : C.Order) (iA : ℕ) {stA stA' : ℕ → ℕ → Bit} {n : ℕ} (hs : ∀ m ≤ n, stA m = stA' m) :
    ∀ w, C.round w ≤ n → (C.first iA stA).getD w 0 = (C.first iA stA').getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    rcases e : C.gates[w]? with _ | ⟨m, g⟩
    · rw [getD_past (length_first ..) e, getD_past (length_first ..) e]
    rw [round_of e] at hw
    rw [hO.first _ _ e, hO.first _ _ e]
    cases g with
    | sum ws => exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1 ((hO.sum e x hx).2.trans hw)
    | mask => exact congrFun (hs m hw) w
    | deal => exact congrFun (hs m hw) w
    | _ => rfl

theorem Order.dealt_congr (hO : C.Order) (iB : ℕ) {h₁ h₁' : List Bit} {stB stB' : ℕ → ℕ → Bit} {n : ℕ}
    (hh : ∀ w, C.round w ≤ n → h₁.getD w 0 = h₁'.getD w 0) (hs : ∀ m ≤ n, stB m = stB' m) :
    ∀ w, C.round w ≤ n → (C.dealt h₁ iB stB).getD w 0 = (C.dealt h₁' iB stB').getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    rcases e : C.gates[w]? with _ | ⟨m, g⟩
    · rw [getD_past (length_dealt ..) e, getD_past (length_dealt ..) e]
    have hw' := hw
    rw [round_of e] at hw
    rw [hO.dealt _ _ _ e, hO.dealt _ _ _ e]
    cases g with
    | sum ws => exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1 ((hO.sum e x hx).2.trans hw)
    | mask => exact congrFun (hs m hw) w
    | deal y z l =>
      have k := (hO.deal e).2
      have a (ws : List ℕ) (hs : ∀ x ∈ ws, x ∈ y ++ z ++ l) : sumAt h₁ ws + sumAt (C.dealt h₁ iB stB) ws =
          sumAt h₁' ws + sumAt (C.dealt h₁' iB stB') ws := by
        rw [sumAt_congr fun x hx => hh x ((k x (hs x hx)).2.trans hw),
          sumAt_congr fun x hx => ih x (k x (hs x hx)).1 ((k x (hs x hx)).2.trans hw)]
      dsimp only
      rw [a y (by simp +contextual), a z (by simp +contextual), a l (by simp +contextual), hh w hw']
    | _ => rfl

theorem dealtIn_iff {n w : ℕ} : C.dealtIn n w = true ↔ ∃ y z l, C.gates[w]? = some (n, .deal y z l) := by
  unfold dealtIn
  split
  · rename_i m y z l e; simp only [e, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq, Gate.deal.injEq]
    exact ⟨fun h => ⟨y, z, l, h, rfl, rfl, rfl⟩, fun ⟨_, _, _, h, _⟩ => h⟩
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists]
    exact fun y z l e => hn _ _ _ _ e

theorem opensIn_iff {n j : ℕ} : C.opensIn n j = true ↔ ∃ o, C.opens[j]? = some o ∧ o.round = n := by
  unfold opensIn
  split <;> simp [*]

/-- On the halves that the dealer forms, `E₂` forms the same halves. -/
theorem Order.second_eq (hO : C.Order) (iB : ℕ) {h₁ : List Bit} {stB stB' : ℕ → ℕ → Bit} {got : ℕ → Bit} {n : ℕ}
    (hs : ∀ m ≤ n, stB m = stB' m) (hg : ∀ m ≤ n, ∀ w, C.dealtIn m w → got w = (C.dealt h₁ iB stB').getD w 0) :
    ∀ w, C.round w ≤ n → (C.second iB stB got).getD w 0 = (C.dealt h₁ iB stB').getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    rcases e : C.gates[w]? with _ | ⟨m, g⟩
    · rw [getD_past (length_second ..) e, getD_past (length_dealt ..) e]
    rw [round_of e] at hw
    rw [hO.second _ _ _ e]
    cases g with
    | deal y z l => exact hg m hw w (dealtIn_iff.2 ⟨_, _, _, e⟩)
    | sum ws => rw [hO.dealt _ _ _ e]; exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1 ((hO.sum e x hx).2.trans hw)
    | mask => rw [hO.dealt _ _ _ e]; exact congrFun (hs m hw) w
    | _ => rw [hO.dealt _ _ _ e]

theorem ext_getD {h h' : List Bit} (hl : h.length = h'.length) (e : ∀ w, h.getD w 0 = h'.getD w 0) : h = h' :=
  List.ext_getElem hl fun w h1 h2 => by
    have := e w
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem Order.second_eq_dealt (hO : C.Order) (iB : ℕ) {h₁ : List Bit} (stB : ℕ → ℕ → Bit) {got : ℕ → Bit}
    (hg : ∀ m w, C.dealtIn m w → got w = (C.dealt h₁ iB stB).getD w 0) : C.second iB stB got = C.dealt h₁ iB stB :=
  ext_getD (by rw [length_second, length_dealt]) fun w => hO.second_eq iB (fun _ _ => rfl) (fun m _ => hg m) w le_rfl

/-! ## Openings -/

theorem before_congr {n : ℕ} {e e' : ℕ → Bit} (h : ∀ j o, C.opens[j]? = some o → o.round < n → e j = e' j) :
    C.before n e = C.before n e' := by
  funext j
  unfold before
  rcases k : C.opens[j]? with _ | o
  · rfl
  · dsimp only; split_ifs with hr
    · exact h j o k hr
    · rfl

theorem share_congr {one : Bit} {h h' : List Bit} {r : ℕ} {e e' : ℕ → Bit} {o : Opening}
    (he : C.before o.round e = C.before o.round e') (ht : ∀ t ∈ o.val.terms, h.getD t.1 0 = h'.getD t.1 0)
    (hm : h.getD o.mask 0 = h'.getD o.mask 0) : C.share one h r e o = C.share one h' r e' o := by
  unfold share
  rw [he, hm]
  exact congrArg (fun l : List Bit => _ + l.sum + _) (List.map_congr_left fun t ht' => by rw [ht t ht'])

variable (h₁ h₂ : List Bit) (r : ℕ)
theorem opened_of_le {j : ℕ} {o : Opening} (k : C.opens[j]? = some o) {n : ℕ} (hn : o.round ≤ n) :
    C.opened h₁ h₂ r n j = C.opened h₁ h₂ r o.round j := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [opened]; simp only [k]; rw [if_neg (by omega), ih]

/-- After the last round, each opened value is the sum of the two shares on the values opened. -/
theorem Order.opened_eq (hO : C.Order) {j : ℕ} {o : Opening} (k : C.opens[j]? = some o) :
    C.opened h₁ h₂ r (C.E + 1) j =
      C.share 1 h₁ r (C.opened h₁ h₂ r (C.E + 1)) o + C.share 0 h₂ r (C.opened h₁ h₂ r (C.E + 1)) o := by
  obtain ⟨h1, h2, -⟩ := hO.opens k
  obtain ⟨n, hn⟩ : ∃ n, o.round = n + 1 := ⟨o.round - 1, by omega⟩
  have hb : C.before o.round (C.opened h₁ h₂ r n) = C.before o.round (C.opened h₁ h₂ r (C.E + 1)) :=
    before_congr fun j' o' k' hr => by rw [opened_of_le h₁ h₂ r k' (by omega), opened_of_le h₁ h₂ r k' (by omega : _ ≤ C.E + 1)]
  rw [opened_of_le h₁ h₂ r k h2, hn, opened]
  simp only [k]
  rw [if_pos hn, share_congr hb (fun _ _ => rfl) rfl, share_congr hb (fun _ _ => rfl) rfl]

/-- In a run that follows the steps, the sums of the halves and the opened values meet the circuit's equations. -/
theorem Order.meets (hO : C.Order) (iA iB r : ℕ) (stA stB : ℕ → ℕ → Bit) :
    let h₁ := C.first iA stA
    let h₂ := C.dealt h₁ iB stB
    C.Meets iA iB r (fun w => h₁.getD w 0 + h₂.getD w 0) (C.opened h₁ h₂ r (C.E + 1)) := by
  intro h₁ h₂
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun {w n y z l} e => ?_, fun {j o} k => ?_⟩
  · rw [hO.first _ _ e, hO.dealt _ _ _ e, add_zero]
  · rw [hO.first _ _ e, hO.dealt _ _ _ e, zero_add]
  · rw [hO.first _ _ e, hO.dealt _ _ _ e]; exact sumAt_add ..
  · rw [hO.dealt _ _ _ e, ← sumAt_add, ← sumAt_add, ← sumAt_add]
    linear_combination bit_add_self (h₁.getD w 0)
  · rw [hO.opened_eq _ _ _ k]
    simp only [share, mul_add, List.sum_map_add]
    ring
end Circuit
end Stateless.Steps
