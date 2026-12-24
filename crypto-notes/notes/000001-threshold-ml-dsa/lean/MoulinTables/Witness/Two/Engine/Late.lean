import MoulinTables.Witness.Two.Engine.Controls
import MoulinTables.Proof.Two.Engine.Rules.Places
import MoulinTables.Proof.Coin.Tail

/-! # Not all gates on the top bits of `o` can come before `e_o` -/
noncomputable section
namespace MoulinTables.Two.Run.Controls
open Common Finset Function Classical SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Run.Frame Wired
open MoulinCores.Run (Lin Quad Circuit)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

theorem low_coin (r : Row) : ∃ E ∈ r.coin.support, E.2 = 0 := by
  have z : r.highMasses 0 ≠ 0 := by rw [Coin.highMasses_eq]; cases r <;> decide +kernel
  obtain ⟨lo, hlo⟩ := (r.above 1 r.digits).support_nonempty
  have s : ∑ j, r.highMasses j ≠ 0 := fun h => z (sum_eq_zero_iff.1 h _ (mem_univ _))
  refine ⟨((0 : Fin 2).val + lo, (0 : Fin (r.top + 1)).val), ?_, rfl⟩
  simp only [Row.coin, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, lo, hlo, 0, ?_, rfl⟩
  rw [PMF.mem_support_iff, MoulinCores.byMass_apply _ s]
  exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 z, ENNReal.natCast_ne_top _⟩
theorem lin_three {V : Type} (l : Lin Unit V) (x y z : V → Bit) : l.value () x + l.value () y + l.value () z = l.value () (x + y + z) := by
  obtain ⟨ts, c⟩ := l
  have three : ∀ c : Bit, c + c + c = c := by decide
  induction ts with
  | nil => simpa [Lin.value] using three _
  | cons t ts ih =>
    simp only [Lin.value, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    linear_combination ih
/-- The bits of a number under 4. -/
def bitsOf (r : Row) (n : ℕ) : Fin r.cellBits → Bit := fun i => (n / 2 ^ i.val : ℕ)
theorem not_linear (r : Row) : (∀ n < 4, number (bitsOf r n) = n) ∧ bitsOf r 0 + bitsOf r 1 + bitsOf r 2 = bitsOf r 3 ∧ ∃ j : Fin r.cells,
    let f (n : ℕ) : Bit := if 0 ≤ ((n : ℤ) - j.val - r.k₀ - 1) % r.cells + r.k₀ - r.cells + 1 + (0 : ℕ) then 1 else 0
    f 0 + f 1 + f 2 ≠ f 3 := by cases r <;> decide +kernel
theorem topBit_inj (r : Row) : Injective r.topBit := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

/-- **Control.** Some gate on the top bits of `o` must come after `e_o`: in each order that does not put `e_o` before it, rule (W2) fails for the written pieces and rest,
with any circuits that meet their premises. The verdict bits are no sums of the top bits, so some gate reads them. The claim does not say which gate. -/
theorem cells_early (ok : F.kit.Ok) {a : F.Index} (ha : a.val < o.attempts) : ∃ y, ∀ rank : F.Spot → ℕ, rank (.cells a y) ≤ rank (.difference a) →
    ¬ (o.program L).Ordered { matching (o.program L) with rank := rank } := by
  by_contra! all
  let P := o.program L
  have has : o.Has a := ha
  obtain ⟨E, hE, E0⟩ := low_coin p.row
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (ok.coin ▸ hE)
  let A := F.kit.aboveBits b
  let root (β : Fin p.row.cellBits → Bit) : (r : F.Root) → ZMod (2 ^ (r.size.val + 1))
    | .cell a' c => if ∃ i, a' = a ∧ c = p.row.topBit i ∧ β i = 1 then -1 else 0
    | _ => 0
  let g (β) : F.Sources := { (default : F.Sources) with root := root β, coin := fun _ => b }
  let e (w : F.kit.cells.Gate → Bit) : F.Values
    | .toss _ x => F.kit.toss.wires () b (.inr x) | .cells _ x => w x | _ => 0
  have tot' {γ : Type} [AddCommMonoid γ] (β) (f : F.Sources × F.Values → γ) (z : f (default, 0) = 0) : tot (hiddenAs (C' := C') (g β)) f = f (g β, 0) := by
    rw [tot, Fintype.sum_eq_single C' fun U h => by rw [hiddenAs, update_of_ne h]; exact z, hiddenAs_self]
  have sq (β r) : MoulinCores.Circuits.square (root β r) = 0 := by
    cases r <;> simp only [root] <;> (try split_ifs) <;> unfold MoulinCores.Circuits.square <;> ring
  have bitsAt (β w y v) (hv : Sum.elim (fun _ => True) (F.kit.cells.layer · < F.kit.cells.layer y) v) :
      cellsBits (hiddenAs (C' := C') (g β)) (prior o L (.cells a y) (e w)) a v = Sum.elim (Sum.elim β A) w v := by
    have one := (ok.layered.2 y).1
    rcases v with (i | i) | x
    · simp only [cellsBits, rootAt, Sum.elim_inl]
      rw [tot' β _ rfl]
      have par {n : ℕ} : parity (n := n) (-1) = 1 ∧ parity (n := n) 0 = 0 := ⟨by simp [parity], by simp [parity]⟩
      simp only [g, root]
      split_ifs with h
      · obtain ⟨k, -, h₁, h₂⟩ := h
        rw [topBit_inj _ h₁, h₂]; exact par.1
      · rcases (by decide : ∀ v : Bit, v = 0 ∨ v = 1) (β i) with z | z
        exacts [z ▸ par.2, absurd ⟨i, trivial, rfl, z⟩ h]
    · refine congrArg ((F.kit.above i).value ()) (funext ?_)
      rintro (c | x)
      · exact tot' β (·.1.coin a c) rfl
      · refine (congrArg₂ (· + ·) (tot' β (·.2 (.toss a x)) rfl) (before_has (x := .toss a x) has ?_ _)).trans (zero_add _)
        have := (ok.layered.1 x).2.1
        simp only [Spot.round]; omega
    · refine (congrArg₂ (· + ·) (tot' β (·.2 (.cells a x)) rfl) (before_has (x := .cells a x) has ?_ _)).trans (zero_add _)
      have : F.kit.cells.layer x < F.kit.cells.layer y := hv
      simp only [Spot.round]; omega
  have S (β r) : ∑ U, (hiddenAs (C' := C') (g β) U).1.root r = root β r := hiddenAs_root _ _
  have off (β β' r) (hr : ∀ c, r ≠ .cell a c) : root β r = root β' r := by
    rcases r with _ | _ | ⟨a', c⟩
    · rfl
    · rfl
    · have z : a' ≠ a := fun z => hr c (z ▸ rfl)
      simp only [root, z, false_and, exists_false, if_false]
  have off' (β β' r) (hr : ∀ c, r ≠ .cell a c) : ∑ U, (hiddenAs (C' := C') (g β) U).1.root r = ∑ U, (hiddenAs (C' := C') (g β') U).1.root r :=
    (S β r).trans ((off β β' r hr).trans (S β' r).symm)
  have blindTo (β β' w y) : (F.kit.cells.form y).value () (Sum.elim (Sum.elim β A) w) = (F.kit.cells.form y).value () (Sum.elim (Sum.elim β' A) w) := by
    obtain ⟨rank, early, u⟩ := all y
    have key := u (plain P (hiddenAs (g β))) (plain P (hiddenAs (g β'))) 0 (e w) (.cells a y) (plain_values P _) ⟨hiddenAs_known _ _, ?_, rfl, rfl⟩ rfl
      (matched_iff.2 ⟨has, .inl rfl⟩) ?_
    · have := key.2 (by simp only [matching, plain, hiddenAs_self])
      rw [truth_cells _ _ _ has, truth_cells _ _ _ has] at this
      simp only [plain] at this
      rw [tot' β _ rfl, tot' β' _ rfl, sub_left_inj, Quad.value_congr (ok.layered.2 y).2.2 () (bitsAt β w y),
        Quad.value_congr (ok.layered.2 y).2.2 () (bitsAt β' w y)] at this
      exact this
    · simp only [matching, plain, hiddenAs_self]
      congr 2
      funext r
      rcases r with l | _ | ⟨a', c⟩
      · exact if_congr Iff.rfl (congrArg _ (off' β β' (.mask l) nofun)) rfl
      · rfl
      · by_cases z : a' = a
        · subst z
          have : (o.program L).Opens (.difference a') .covered := ⟨_, _, if_pos has⟩
          simp only [if_pos this]
          exact (congrArg _ (S β (.cell a' c))).trans (((sq β (.cell a' c)).trans (sq β' (.cell a' c)).symm).trans (congrArg _ (S β' (.cell a' c))).symm)
        · have ne (c') : Root.cell (F := F) a' c ≠ .cell a c' := fun e => z (by cases e; rfl)
          exact if_congr Iff.rfl (congrArg _ (off' β β' _ ne)) (off β β' _ ne)
    · intro x _ lt
      rcases x with _ | _ | _ | _ | _ | l | _ | a' | _ <;> simp only [matching, plain, hiddenAs_self]
      · exact congrArg _ (off' β β' (.mask l) nofun)
      · rfl
      · have z : a' ≠ a := fun z => by subst z; exact absurd (lt.trans_le early) (lt_irrefl _)
        exact congrArg (fun f => ((number f : ℕ) : Dial)) (funext fun c => congrArg _ (off' β β' (.cell a' c) fun c' e => z (by cases e; rfl)))
      · rfl
  let G (x : F.kit.cells.Gate) := F.kit.cells.wires () (Sum.elim 0 A) (.inr x)
  have same (β) : Sum.elim (Sum.elim β A) G = F.kit.cells.wires () (Sum.elim β A) :=
    Circuit.solves ok.layered.2 () _ _ (fun _ => rfl) fun y => (Circuit.wires_gate ok.layered.2 () _ y).trans (blindTo 0 β G y)
  obtain ⟨num, add, j, odd⟩ := not_linear p.row
  have v (n) (hn : n < 4) := (congrArg ((F.kit.verdict j).value ()) (same (bitsOf p.row n))).trans (ok.verdict b (bitsOf p.row n) j)
  have three : ∀ c : Bit, c + c + c = c := by decide
  refine odd ?_
  have s := lin_three (F.kit.verdict j) (Sum.elim (Sum.elim (bitsOf p.row 0) A) G) (Sum.elim (Sum.elim (bitsOf p.row 1) A) G) (Sum.elim (Sum.elim (bitsOf p.row 2) A) G)
  rw [show Sum.elim (Sum.elim (bitsOf p.row 0) A) G + Sum.elim (Sum.elim (bitsOf p.row 1) A) G + Sum.elim (Sum.elim (bitsOf p.row 2) A) G =
      Sum.elim (Sum.elim (bitsOf p.row 3) A) G from funext fun | .inl (.inl i) => congrFun add i | .inl (.inr _) | .inr _ => three _,
    v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega), num 0 (by omega), num 1 (by omega), num 2 (by omega), num 3 (by omega), E0] at s
  exact s

end MoulinTables.Two.Run.Controls
