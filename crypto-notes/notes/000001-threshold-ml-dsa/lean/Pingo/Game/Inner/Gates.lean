import Pingo.Game.Inner.Secrets.Strip
import Pingo.Game.Inner.Secrets.Lift
import Pingo.Game.Inner.Ledger.Legal
import Pingo.Game.Inner.Ledger.Merge

/-! # Pingo: gates are drawn at their call

A gate between two honest signers is one hidden cell. It is read by a guess and by its one call, and until that call it is uniform
beside the run. -/
noncomputable section
namespace Pingo.Game.Secrets
open Classical Finset Function
open Common Coin Relation Ledger
open scoped ENNReal
variable {Γ : Family}

/-- The hidden cells of gates. -/
abbrev GateCell (Γ : Family) := (Dig × Party Γ × Party Γ) × (Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ)
/-- The cell of the gate from `j` to `i`. -/
def gateCell (L : Layout Γ) (ct : Dig) (j i : Place Γ) : GateCell Γ := ((ct, L.S j, L.S i), .inr (min j i, max j i))
/-- The hidden values with the gates `w`. -/
def gated (w : GateCell Γ → Salt) (H : Hid Γ) : Hid Γ
  | .gate ct a b => fun p => w ((ct, a, b), p)
  | c => H c
def gatesOf (H : Hid Γ) (e : GateCell Γ) : Salt := H (.gate e.1.1 e.1.2.1 e.1.2.2) e.2
theorem gated_self (H : Hid Γ) : gated (gatesOf H) H = H := funext fun c => by cases c <;> rfl
def gateStep (l : Ledger Γ) (o : GateCell Γ → Option Salt) : (Σ x : Inner Γ, x.Ans) → GateCell Γ → Option Salt
  | ⟨.gate ct j i, a⟩ => (l.place ct).elim o fun y => update o (gateCell y.2.2 ct j i) (some a.1)
  | _ => o
/-- The gates that were sent. -/
def shownGate : Ledger Γ → GateCell Γ → Option Salt
  | [] => fun _ => none
  | e :: l => gateStep l (shownGate l) e
def gatePut (l : Ledger Γ) (v : GateCell Γ → Salt) (s : St Γ) : St Γ := { s with hid := gated (fill (shownGate l) v) s.hid }

variable {C : Finset (Party Γ)} {l : Ledger Γ}
theorem shown_sent (h : Legal C l) {ct a b p u} (e : shownGate l ((ct, a, b), p) = some u) :
    ∃ y j i, l.place ct = some y ∧ y.2.2.S j = a ∧ y.2.2.S i = b ∧ l.Has (.gate ct j i) := by
  induction h with
  | nil => cases e
  | @cons l x T q z hl al ih =>
    have old : shownGate l ((ct, a, b), p) = some u → ∃ y j i, Ledger.place (⟨x, z⟩ :: l) ct = some y ∧ y.2.2.S j = a ∧
        y.2.2.S i = b ∧ Ledger.Has (⟨x, z⟩ :: l) (.gate ct j i) := fun e =>
      let ⟨y, j, i, c, d, d', m⟩ := ih e; ⟨y, j, i, al.place c, d, d', m.cons⟩
    cases x
    case gate ct' j i =>
      obtain ⟨-, -, y, c, -⟩ := id al
      simp only [shownGate, gateStep, Option.elim_some, Option.mem_def.1 c] at e
      by_cases q : ((ct, a, b), p) = gateCell y.2.2 ct' j i
      · cases q; exact ⟨y, j, i, al.place c, rfl, rfl, has_cons.2 (.inl rfl)⟩
      · exact old ((update_of_ne q ..).symm.trans e)
    all_goals exact old e
theorem shown_gate (h : Legal C l) {ct y j i} (e : l.place ct = some y) (n : ¬ l.Has (.gate ct j i)) :
    shownGate l (gateCell y.2.2 ct j i) = none := Option.eq_none_iff_forall_ne_some.2 fun u q => by
  obtain ⟨y', j', i', c, d, d', m⟩ := shown_sent h q
  cases e.symm.trans c; cases y.2.2.S.injective d; cases y.2.2.S.injective d'; exact n m
theorem bind_honest (h : Legal C l) {ct j y} (m : l.Has (.bind ct j)) (e : l.place ct = some y) : y.2.2.S j ∉ C := by
  obtain ⟨_, m⟩ := m
  obtain ⟨l₀, _, _, s, -, y', c, n, -⟩ := h.of_mem m
  cases (h.place_later ((List.suffix_cons ..).trans s) c).symm.trans e; exact n

variable (C) (key : KeyOnly.Public) (part : Parts Γ) (l)
/-- The calls that read no gate. -/
def Gateless : Inner Γ → Prop
  | .gate .. | .tryGate .. => False
  | _ => True
theorem stage_three {x : Inner Γ} (hx : Gateless x) (s : St Γ) : stage C key part 3 l x s = stage C key part 2 l x s := by
  cases x <;> first | rfl | exact hx.elim
theorem gated_plain (w : GateCell Γ → Salt) (H : Hid Γ) (c : Cell Γ) (h : plain c) : gated w H c = H c := by
  cases c <;> first | rfl | exact h.elim
theorem stage_gated {x : Inner Γ} (hx : Gateless x) (w : GateCell Γ → Salt) (s : St Γ) :
    stage C key part 2 l x { s with hid := gated w s.hid } = rehid (gated w s.hid) <$> stage C key part 2 l x s := by
  cases x
  case gate => exact hx.elim
  case tryGate => exact hx.elim
  case tryLeaf => rfl
  case read => exact base_read ..
  case point => exact base_of_retape C key part l s _ fun _ _ => rfl
  case tryTurn => exact base_of_retape C key part l s _ fun _ _ => rfl
  case prove ct k j =>
    have e : ∀ s, stage C key part 2 l (.prove ct k j) s = sample (unif Salt) >>= fun salt =>
      (fun r => (r.1.map fun y => (salt, y.2), r.2)) <$> base C key part l (.prove ct k j) s := fun _ => rfl
    simp only [e, base_plain C key part l (x := .prove ct k j) trivial s (gated_plain w _), map_bind, Functor.map_map]; rfl
  all_goals exact base_plain C key part l (by trivial) s (gated_plain w _)
theorem stage_gated' {x : Inner Γ} (hx : Gateless x) (w : GateCell Γ → Salt) (s : St Γ) :
    stage C key part 2 l x { s with hid := gated w s.hid } =
      (fun r => (r.1, { r.2 with hid := gated w r.2.hid })) <$> stage C key part 2 l x s := by
  rw [stage_gated C l key part hx, map_rehid (by simpa only [gated_self] using stage_gated C l key part hx (gatesOf s.hid) s) (gated w)]
theorem base_gate (r : Lasting.OnLine Γ.row) {ct : Dig} {y} (e : l.place ct = some y) {j i : Place Γ} (n : j ≠ i) (hj : y.2.2.S j ∉ C)
    (hi : y.2.2.S i ∉ C) (w : GateCell Γ → Salt) (s : St Γ) :
    base C key part l (.gate ct j i) { s with hid := gated w s.hid } =
      (fun r => ((w (gateCell y.2.2 ct j i), r.1.2), { r.2 with hid := gated w r.2.hid })) <$> base C key part l (.gate ct j i) s := by
  simp only [base, truth, layoutFor, e, Option.map_some, Option.elim_some, Functor.map_map, covering_retape, St.at,
    merge_pair_ne r n hj hi]
  rfl
theorem writes_gate : Writes C (gatePut (Γ := Γ)) (Legal C) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, .nil, fun _ _ _ _ a h u => .cons a h u,
    fun T E G => by
      rw [mean_comm]
      exact (mean_lens gatesOf (fun H w => gated w H) (fun _ _ => rfl) gated_self (fun _ _ _ => funext fun c => by cases c <;> rfl)
        fun _ H => G { tapes := T, fair := E, hid := H }).symm⟩

theorem gates_at (r : Lasting.OnLine Γ.row) (D : Outer Γ (Bytes × Sig)) {g : ℕ} (hD : Law.Calls guesses D g) :
    runAt 2 C key part D ≤ runAt 3 C key part D + g * (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  refine runAt_le_lazy (writes_gate C) (by decide) (fun l s t x h al F one => ?_) hD
  simp only [Nat.reduceAdd]
  by_cases hx : Gateless x
  · have : ∀ a, shownGate (⟨x, a⟩ :: l) = shownGate l := fun a => by cases x <;> first | rfl | exact hx.elim
    simp only [this, stage_three C l key part hx, gatePut, stage_gated' C l key part hx, mean_lawWith_map]
    rw [mean_comm]; exact le_self_add
  cases x <;> try exact (hx trivial).elim
  case gate ct j i =>
    refine le_trans (le_of_eq ?_) le_self_add
    obtain ⟨n, m, y, e, a, k, hi⟩ := id al
    have e2 : ∀ s, stage C key part 2 l (.gate ct j i) s = base C key part l (.gate ct j i) s := fun _ => rfl
    have e3 : stage C key part 3 l (.gate ct j i) s = sample (unif Salt) >>= fun g =>
      (fun r => ((g, r.1.2), r.2)) <$> base C key part l (.gate ct j i) s := rfl
    simp only [e2, e3, gatePut, base_gate C l key part r e (fun q : j = i => a (q ▸ active_of_keeper k)) (bind_honest h m e) hi,
      mean_lawWith_map, mean_lawWith_sample_seq]
    rw [mean_comm, mean_comm (unif Salt)]
    refine congrArg _ (funext fun ⟨⟨a, s'⟩, t'⟩ => ?_)
    simp only [shownGate, gateStep, Option.elim_some, Option.mem_def.1 e]
    exact fill_read (shown_gate h e n) fun u w => F (((u, a.2), { s' with hid := gated w s'.hid }), t')
  case tryGate ct j i u =>
    have e2 : ∀ s, stage C key part 2 l (.tryGate ct j i u) s = base C key part l (.tryGate ct j i u) s := fun _ => rfl
    have e3 : stage C key part 3 l (.tryGate ct j i u) s = pure ((), s) := rfl
    simp only [e2, e3, mean_lawWith_pure]
    refine (mean_le_add_bad _ (g' := fun v => F (((), gatePut l v s), t)) (fun _ => mean_le_one _ one) (B := fun v => ∃ y ∈ l.place ct, ∃ p p',
      y.2.2.S p = j ∧ y.2.2.S p' = i ∧ j ∉ C ∧ i ∉ C ∧ ¬ Γ.Active y.2.1 p ∧ p' ∈ Γ.keepers y.2.1 ∧
        (layoutFor l (.tryGate ct j i u)).elim s.tapes ((gatePut l v s).at C) {j, i} (.gate ct j i) = u ∧
        ¬ l.Has (.gate ct p p')) fun v _ n => ?_).trans (add_le_add le_rfl ?_)
    · rw [base_wrong C key part l (x := .tryGate ct j i u) (a := ()) rfl n, mean_lawWith_pure]
    by_cases q : ∃ y ∈ l.place ct, ∃ p p', y.2.2.S p = j ∧ y.2.2.S p' = i ∧ j ∉ C ∧ i ∉ C ∧ ¬ Γ.Active y.2.1 p ∧
      p' ∈ Γ.keepers y.2.1 ∧ ¬ l.Has (.gate ct p p')
    · obtain ⟨y, e, p, p', rfl, rfl, hj, hi, a, k, n⟩ := q
      refine (mean_ind_mono _ (E' := fun v => fill (shownGate l) v (gateCell y.2.2 ct p p') = u) ?_).trans ?_
      · rintro v - ⟨-, -, -, -, -, -, -, -, -, -, c, -⟩
        simp only [layoutFor, Option.mem_def.1 e, Option.map_some, Option.elim_some, St.at,
          merge_pair_ne r (fun q : p = p' => a (q ▸ active_of_keeper k)) hj hi] at c
        exact c
      · rw [fill_guess (shown_gate h e n)]; simp [guesses]
    · exact ((mean_ind_eq_zero _ _).2 fun v _ ⟨y, e, p, p', a, b, c, d, f, k, _, n⟩ =>
        q ⟨y, e, p, p', a, b, c, d, f, k, n⟩).le.trans zero_le
theorem _root_.Pingo.Game.gates : Gates := Step.of_at (fun _ _ => by positivity) fun Γ C key part D N g f c => by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
    ← card_salt]
  exact gates_at C key part f.row D c.1
end Pingo.Game.Secrets
