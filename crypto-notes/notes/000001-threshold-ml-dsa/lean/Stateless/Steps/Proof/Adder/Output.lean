import Stateless.Steps.Proof.Adder.Output.Deal
import Stateless.Steps.Proof.Adder.Output.Nodes
/-! # The output of the adder

If the values of wires and openings meet the equations of a circuit of Table 4, then the root's `G` is the carry into place `b` of
`(I_A + I_B) + r`, the top openings hold the bits of the top of `I_A + I_B` plus this carry, and the output is the top of the sum. -/
namespace Stateless.Steps
open Nunatak.Adder (Bit bit carryNat two_eq_zero)
namespace Output

variable {C : Circuit} {iA iB r : ℕ} {v e : ℕ → Bit} {P : Prop}

/-- The places of the digits and of the nodes up to exchange `n`. -/
def places (L : Plan) : ℕ → List (ℕ × ℕ)
  | 0 => (spans L.digits).1
  | n + 1 => places L n ++ (here L (n + 1)).map fun nd => span (places L n) nd.1
/-- The checks on a plan: digits of two or three places within the low places, three or four top places, nodes whose children
follow one another, and a root over all low places. -/
def planOk (L : Plan) : Bool := (L.digits.all (· ∈ [2, 3])) && L.digits.sum ≤ L.b && (L.κ = 3 || L.κ = 4) &&
  ((List.range L.E).all fun n => (here L (n + 1)).all fun nd => nodeOk (places L n) (needsAt L nd) nd.1) &&
  (places L (L.E - 1)).getLast? = some (0, L.b)

theorem plans_ok (k : Kind) (plan : Bool) : planOk (planOf k plan) = true := by
  cases k <;> cases plan <;> decide +kernel

/-- The builder of a plan's circuit. -/
def build (L : Plan) : StateM Build Unit := do
  let one : Coef := fun _ _ => 1
  let (a, vals, pre) ← L.deal
  let vals ← ((List.range L.E).drop 1).foldlM L.exchange vals
  let (j, m) ← openUp L.E (vals.getLastD (⟨one, []⟩, ⟨one, []⟩)).1
  let t ← ((List.range L.κ).drop 1).mapM fun i => wire L.E (.deal [pre.getD i 0] [m] [])
  let _ ← openUp (L.E + 1) ⟨fun _ e => e j, [(a.getD L.b 0, one), (m, one)]⟩
  let _ ← ((List.range L.κ).drop 1).mapM fun i =>
    openUp (L.E + 1) ⟨fun _ _ => 0, [(a.getD (L.b + i) 0, one), (pre.getD i 0, fun _ e => e j), (t.getD (i - 1) 0, one)]⟩

theorem circuit_eq (L : Plan) : L.circuit =
    ⟨L.b, L.κ, L.E, (go (build L) ⟨[], [], []⟩).2.gates, (go (build L) ⟨[], [], []⟩).2.opens⟩ := rfl

/-- The last openings. -/
theorem Ends.last (n : ℕ) (L₀ : Lin) (f : ℕ → Lin) (l : List ℕ) :
    Ends C v P (openUp n L₀ >>= fun _ => (l.mapM fun i => openUp n (f i)) >>= fun _ => pure ()) fun _ s =>
      ∃ (pre : List Opening) (m : ℕ) (ms : List ℕ), ms.length = l.length ∧
        s.opens = pre ++ ⟨n, L₀, m⟩ :: (l.zip ms).map fun p => ⟨n, f p.1, p.2⟩ := fun s => by
  have h : Spec C v P (openUp n L₀ >>= fun _ => (l.mapM fun i => openUp n (f i)) >>= fun _ => pure ()) fun _ => True :=
    Ends.bind (Spec.openUp n L₀) fun _ => Ends.bind (Spec.mapM _ _ fun i _ => Spec.openUp n (f i)) fun _ =>
      Spec.pure fun _ => trivial
  refine ⟨(h s).1, fun p hF hg => ⟨((h s).2 p hF hg).1, ?_⟩⟩
  obtain ⟨ms, h1, h2⟩ := go_opens n f l (go (openUp n L₀) s).2
  refine ⟨s.opens, s.gates.length, ms, h1, ?_⟩
  rw [go_bind, go_bind, go_pure, h2, go_openUp]
  simp

theorem getLastD_of {γ δ : Type} {R : γ → δ → Prop} {l : List γ} {l' : List δ} (h : List.Forall₂ R l l') {y : δ}
    (hy : l'.getLast? = some y) (d : γ) : R (l.getLastD d) y := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 hy
  have := forall₂_getD h (c := t.length) (by simp) d y
  have hl := h.length_eq
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hl]
  simpa [List.getD_eq_getElem?_getD] using this

/-- Top bit `i` of `a` plus the carry `c` into place `b`. -/
def topBit (a b : ℕ) (c : Bit) (i : ℕ) : Bit := bit a (b + i) + (∏ l ∈ Finset.range i, bit a (b + l)) * c

/-- The last `κ` openings hold the top bits. -/
theorem Ends.build (h : C.Meets iA iB r v e) (L : Plan) (ok : planOk L = true) :
    Ends C v P (build L) fun _ s => ∃ pre tops : List Opening, s.opens = pre ++ tops ∧ tops.length = L.κ ∧
      ∀ i < L.κ, ∃ o, tops[i]? = some o ∧
        ev r v (C.before o.round e) o.val = topBit (iA + iB) L.b (carryNat (iA + iB) r L.b) i := by
  simp only [planOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨⟨hd, hs⟩, hκ⟩, hn⟩, hr⟩ := ok
  have hE : 1 ≤ L.E := Nat.le_add_left _ _
  unfold Output.build
  refine Ends.bind (Spec.dealRound h L hd hs (by omega)) fun x => ?_
  obtain ⟨a, vals, pre⟩ := x
  dsimp only
  refine Ends.bind (Spec.foldRange (fun i vals => List.Forall₂ (Block C r v e (iA + iB) i) vals (places L (i - 1))) 1 _ _ hE
    (fun i vals h1 hi => ?_) fun q => q.2.2.1.imp fun _ _ b => b.mono (Nat.zero_le _)) fun vals => ?_
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact Spec.exchange h L vals _ (hn i (by omega)) fun q => q.2
  refine Ends.bind (Spec.shows h _ _) fun x => ?_
  obtain ⟨j, m⟩ := x
  dsimp only
  refine Ends.bind (Spec.mapM _ _ fun i _ => Spec.times h _ _ _) fun t => (Ends.last _ _ _ _).mono id ?_
  rintro - s ⟨⟨⟨⟨-, qa, -, qp⟩, qv⟩, qc⟩, qt⟩ ⟨before, m₀, ms, hl, hs⟩
  obtain ⟨G, Pr, hG, -, hc⟩ := getLastD_of qv hr (⟨fun _ _ => 1, []⟩, ⟨fun _ _ => 1, []⟩)
  rw [carry_zero, Nat.cast_zero, mul_zero, add_zero] at hc
  have hj := qc G hG (L.E + 1) (Nat.lt_succ_self _)
  dsimp only at hj hc
  rw [← hc] at hj
  refine ⟨before, _, hs, by simp at hl ⊢; omega, fun i hi => ?_⟩
  cases i with
  | zero =>
    refine ⟨_, rfl, ?_⟩
    simp only [ev, topBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qa L.b (by omega), ← hj]
    simp only [Finset.range_zero, Finset.prod_empty, Nat.add_zero]; ring
  | succ i =>
    have hl' : ((List.range L.κ).drop 1).length = L.κ - 1 := by simp
    have hi' : ((List.range L.κ).drop 1)[i]? = some (i + 1) := by
      rw [List.getElem?_drop, List.getElem?_range (by omega), Nat.add_comm]
    have ht := forall₂_getD qt (c := i) (by rw [← qt.length_eq, hl']; omega) 0 0
    rw [List.getD_eq_getElem?_getD (l := (List.range L.κ).drop 1), hi', Option.getD_some] at ht
    have hz : (((List.range L.κ).drop 1).zip ms)[i]? = some (i + 1, ms[i]'(by omega)) :=
      List.getElem?_zip_eq_some.2 ⟨hi', List.getElem?_eq_getElem _⟩
    refine ⟨_, by rw [List.getElem?_cons_succ, List.getElem?_map, hz]; rfl, ?_⟩
    · simp only [ev, topBit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, qa (L.b + (i + 1)) (by omega), ← hj,
        Nat.add_sub_cancel, ht, qp (i + 1) (by omega) hi]
      ring

theorem top_bits : ∀ κ ∈ [3, 4], ∀ X < 2 ^ κ, ∀ c < (2 : ℕ),
    ((List.range κ).map fun i => (topBit X 0 (c : ℕ) i).val * 2 ^ i).sum = (X + c) % 2 ^ κ := by
  decide +kernel

theorem topBit_low (a b κ : ℕ) (c : Bit) {i : ℕ} (hi : i < κ) : topBit a b c i = topBit (a / 2 ^ b % 2 ^ κ) 0 c i := by
  simp only [topBit, Nat.zero_add, bit_digit a b κ i hi]
  rw [Finset.prod_congr rfl fun l hl => bit_digit a b κ l ((Finset.mem_range.1 hl).trans hi)]
end Output
open Output

/-- If the values of wires and openings meet the equations of the circuit, and `η₁ + η₂` is the mask of each top opening, the output
is the top of `I_A + I_B + r`. -/
theorem output_of_meets (k : Kind) (plan : Bool) {iA iB r : ℕ} {v e : ℕ → Bit} (h : (circuitOf k plan).Meets iA iB r v e)
    (η₁ η₂ : ℕ → Bit)
    (hη : ∀ i o, (circuitOf k plan).opens[(circuitOf k plan).topAt i]? = some o → η₁ i + η₂ i = v o.mask) :
    (circuitOf k plan).output r e η₁ η₂ = (iA + iB + r) / 2 ^ (circuitOf k plan).b % 2 ^ (circuitOf k plan).κ := by
  have ok := plans_ok k plan
  unfold circuitOf at h hη ⊢
  generalize planOf k plan = L at h hη ok ⊢
  obtain ⟨pre, tops, hs, hl, ht⟩ := ((Ends.build (P := True) h L ok ⟨[], [], []⟩).2 trivial
    ⟨List.prefix_rfl, List.prefix_rfl⟩ (fun _ hp => by cases hp)).2
  have hκ : L.κ ∈ [3, 4] := by
    simp only [planOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    simpa using ok.1.1.2
  have hopen : L.circuit.opens = pre ++ tops := hs
  have hb : L.circuit.b = L.b := rfl
  have hk : L.circuit.κ = L.κ := rfl
  have key : ∀ i ∈ List.range L.κ, (e (L.circuit.topAt i) + η₁ i + η₂ i).val * 2 ^ i =
      (topBit ((iA + iB) / 2 ^ L.b % 2 ^ L.κ) 0 (carryNat (iA + iB) r L.b) i).val * 2 ^ i := fun i hi => by
    have hi := List.mem_range.1 hi
    obtain ⟨o, ho, hv⟩ := ht i hi
    have ho' : L.circuit.opens[L.circuit.topAt i]? = some o := by
      rw [Circuit.topAt, hopen, hk, List.length_append, hl, Nat.add_sub_cancel, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, ho]
    rw [← topBit_low _ _ _ _ hi, ← hv, add_assoc, hη i o ho', h.opens ho', ev]
    congr 2
    linear_combination two_eq_zero (v o.mask)
  have hc := Nunatak.Adder.carryNat_le (iA + iB) r L.b
  rw [Circuit.output, hk, hb, List.map_congr_left key,
    top_bits _ hκ _ (Nat.mod_lt _ (Nat.two_pow_pos _)) _ (by omega), Nunatak.Adder.add_div_pow (iA + iB) r]
  simp only [Nat.mod_add_mod]
  congr 1
  ring
end Stateless.Steps
