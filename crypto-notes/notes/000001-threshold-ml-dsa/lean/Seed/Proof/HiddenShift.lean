import Seed.Proof.HiddenAlg
import Seed.Proof.HiddenIdeal
/-! # The shift of hidden pads

On a path with last state σ, the shift adds ζ to P_v(0). The pad of address (s, v, j, h) gains Δ(j) λ(h) ζ, where Δ is
1 at 0 and 0 at the corrupt parties and voters of the row, and λ is 1 at 0 and 0 on a set C that holds the exposed
parties. Masks move so that check values stay, and honest polynomials gain Δ(i) λ(X) ζ. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Hide
open Classical Finset Common HiddenAlg
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P}

abbrev Amounts (p : Setup F S U V P) := S → (v : V) → p.Pad v
variable (σ : p.State K) (C : S → Finset F) (ζ : Amounts p) (z : More p K Y)
/-- The parties whose points of P_v the adversary has. -/
def known (s : S) (v : V) : Finset F := {j ∈ p.committee s | p.party s j ∈ σ.corrupt ∨ (s, v, j) ∈ σ.votes}
def coinAt (s : S) : p.Coin := (σ.deal s).elim 0 fun D => coin (patch z) s D 0
/-- P_v(0) in the ideal game. -/
def value (s : S) (v : V) : p.Pad v := (σ.deal s).elim 0 fun D => point (patch z) s D v 0
def unit (s : S) (v : V) : p.Pair v := (ζ s v, -p.mac v (coinAt σ z s) (ζ s v))
def amount (s : S) (v : V) (j : F) : p.Pair v :=
  if j ∈ p.committee s then (vanish (known σ s v)).eval j • unit σ ζ z s v else 0
def rowAmount (s : S) (j : F) : p.Row := (fun v => amount σ ζ z s v j, 0)
def shift : More p K Y where
  ω := { z.ω with coef := fun s i k => z.ω.coef s i k + (vanish (C s)).coeff (k.val + 1) • rowAmount σ ζ z s i }
  key := z.key
  pad s v j h := z.pad s v j h + (vanish (C s)).eval h • amount σ ζ z s v j

theorem coin_shift (s : S) (D : p.Deal) : coin (patch (shift σ C ζ z)) s D = coin (patch z) s D := by
  funext x
  refine sum_congr rfl fun i _ => ?_
  unfold dealt
  split_ifs
  · rfl
  · simp [honest, Prod.snd_sum, patch, shift, rowAmount]
theorem coinAt_shift : coinAt σ (shift σ C ζ z) = coinAt σ z := by
  funext s; simp only [coinAt, coin_shift]
theorem amount_add (ζ' : Amounts p) (s : S) (v : V) (j : F) :
    amount σ (ζ + ζ') z s v j = amount σ ζ z s v j + amount σ ζ' z s v j := by
  unfold amount
  split_ifs
  · rw [← smul_add]; congr 1; simp [unit, add_comm]
  · simp
theorem amount_zero {ζ : Amounts p} {s : S} {v : V} (h : ζ s v = 0) (j : F) : amount σ ζ z s v j = 0 := by
  simp [amount, unit, h]
theorem shift_zero : shift σ C 0 z = z := by
  have : ∀ s v j, amount σ 0 z s v j = 0 := fun s v j => amount_zero σ z rfl j
  have e : ∀ s j, rowAmount σ 0 z s j = 0 := fun s j => by simp only [rowAmount, this]; rfl
  simp [shift, this, e]
theorem shift_shift (ζ' : Amounts p) : shift σ C ζ' (shift σ C ζ z) = shift σ C (ζ + ζ') z := by
  have a : ∀ s v j, amount σ ζ' (shift σ C ζ z) s v j = amount σ ζ' z s v j := fun s v j => by
    simp only [amount, unit, coinAt_shift]
  have b : ∀ s j, rowAmount σ ζ' (shift σ C ζ z) s j = rowAmount σ ζ' z s j := fun s j => by simp only [rowAmount, a]
  have c : ∀ s j, rowAmount σ (ζ + ζ') z s j = rowAmount σ ζ z s j + rowAmount σ ζ' z s j := fun s j => by
    simp only [rowAmount, amount_add, Prod.mk_add_mk, add_zero]; rfl
  rw [shift]
  simp only [a, b]
  simp only [shift, c, amount_add, smul_add, add_assoc]

/-- The shift fits the state σ. -/
structure Fit : Prop where
  zero : ∀ s, 0 ∉ p.committee s
  inv : Inv σ
  card : ∀ s v, ζ s v ≠ 0 → #(C s) ≤ p.f s ∧ #(known σ s v) < p.T s
  exposed : ∀ s, σ.exposed s ⊆ C s
  tail : ∀ s, ∀ h ∈ σ.exposedTail s, h ∈ C s ∨ ∀ v, (ζ s v).2 = 0

variable {σ C ζ} (m : Fit σ C ζ) {s : S} {v : V} {i j h : F} {D : p.Deal}
include m
theorem Fit.amount_known (hj : p.party s j ∈ σ.corrupt ∨ (s, v, j) ∈ σ.votes) : amount σ ζ z s v j = 0 := by
  unfold amount
  split_ifs with hc
  · rw [vanish_mem (show j ∈ known σ s v from mem_filter.2 ⟨hc, hj⟩) fun e => m.zero s (e ▸ hc), zero_smul]
  · rfl
theorem Fit.row_known (hj : p.party s j ∈ σ.corrupt) : rowAmount σ ζ z s j = 0 := by
  simp only [rowAmount, m.amount_known z (.inl hj)]; rfl
theorem Fit.vanish_tail (hh : h ∈ σ.exposedTail s) (hC : h ∈ C s) : (vanish (C s)).eval h = 0 :=
  vanish_mem hC fun e => m.zero s (e ▸ (mem_filter.1 (m.inv.wipes.cor s hh)).1)
theorem Fit.vanish_exposed (hh : h ∈ σ.exposed s) : (vanish (C s)).eval h = 0 :=
  m.vanish_tail (m.inv.wipes.sub s hh) (m.exposed s hh)

theorem Fit.honest (i x : F) : honest (patch (shift σ C ζ z)) s i x =
    honest (patch z) s i x + (vanish (C s)).eval x • rowAmount σ ζ z s i := by
  have e : Setup.honest (patch (shift σ C ζ z)) s i x = Setup.honest (patch z) s i x +
      (1 + ∑ k : Fin (p.f s), x ^ (k.val + 1) * (vanish (C s)).coeff (k.val + 1)) • rowAmount σ ζ z s i := by
    simp only [Setup.honest, truePad_patch]
    have : ((fun v => (shift σ C ζ z).pad s v i 0, (patch (shift σ C ζ z)).part s i) : p.Row) =
        (fun v => z.pad s v i 0, (patch z).part s i) + rowAmount σ ζ z s i := by
      simp only [shift, vanish_zero, one_smul, rowAmount, Prod.mk_add_mk, add_zero]; rfl
    rw [this, add_smul, one_smul, sum_smul]
    simp only [patch, shift, smul_add, sum_add_distrib, smul_smul]
    abel
  rw [e]
  by_cases hz : ∀ v, ζ s v = 0
  · have : rowAmount σ ζ z s i = 0 := by simp only [rowAmount, amount_zero σ z (hz _)]; rfl
    simp [this]
  · obtain ⟨v, hv⟩ := not_forall.1 hz
    rw [vanish_eval_eq (m.card s v hv).1]

theorem Fit.dealt (hD : σ.deal s = some D) (i x : F) : dealt (patch (shift σ C ζ z)) s D i x =
    dealt (patch z) s D i x + (vanish (C s)).eval x • rowAmount σ ζ z s i := by
  unfold Setup.dealt
  split_ifs with hi
  · rw [m.row_known z (mem_filter.1 ((m.inv.deal s D hD).2.2.2 hi)).2, smul_zero, add_zero]
  · exact m.honest z i x

theorem Fit.column (hD : σ.deal s = some D) (v : V) (j x : F) : column (patch (shift σ C ζ z)) s D v j x =
    column (patch z) s D v j x + (vanish (C s)).eval x • (vanish (known σ s v)).eval j • unit σ ζ z s v := by
  obtain ⟨h1, h2, h3, -⟩ := m.inv.deal s D hD
  have low : through D.base (fun i => (vanish (known σ s v)).eval i • (vanish (C s)).eval x • unit σ ζ z s v) j =
      (vanish (known σ s v)).eval j • (vanish (C s)).eval x • unit σ ζ z s v := by
    by_cases hz : ζ s v = 0
    · simp [unit, hz, through]
    · exact through_poly (poly_eval _ _)
        (h3 ▸ Nat.succ_le_of_lt ((natDegree_vanish _).trans_lt (m.card s v hz).2)) j
  rw [smul_comm, ← low, Setup.column, Setup.column, ← through_add]
  refine through_congr (fun i hi => ?_) j
  rw [m.dealt z hD, smul_comm]
  simp [rowAmount, amount, h1 (h2 hi)]

theorem Fit.value (hD : σ.deal s ≠ none) (v : V) : value σ (shift σ C ζ z) s v = value σ z s v + ζ s v := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hD
  simp [Hide.value, hD, point, m.column z hD, vanish_zero, unit]

omit m in
theorem check_move (hD : σ.deal s = some D) (y : p.Pair v) (a : F) :
    check (patch (shift σ C ζ z)) s D v (y + a • unit σ ζ z s v) = check (patch z) s D v y := by
  simp [check, coin_shift, unit, coinAt, hD, add_assoc]

/-- The call reads no seed, tail or test. -/
def Plain : p.Call K → Prop
  | .hashSeed .. | .tail .. | .testSeed .. | .testTail .. => False
  | _ => True

theorem Fit.answer {τ : p.State K} (g : Grows τ σ) (b b' : Bool) {x : p.Call K} (hx : Plain x) :
    answer b (shift σ C ζ z) τ x = answer b' z τ x := by
  cases x with
  | hashPad s v j h k =>
    simp only [Hide.answer]
    split_ifs with ho
    · have : (vanish (C s)).eval h • amount σ ζ z s v j = 0 := by
        rcases g.open ho with hk | hv
        · unfold name at hk
          split_ifs at hk
          · rw [m.amount_known z (.inl hk), smul_zero]
          · rcases hk with hk | hk
            · rw [m.amount_known z (.inl hk), smul_zero]
            · rw [m.vanish_exposed hk, zero_smul]
        · rw [m.amount_known z (.inr hv), smul_zero]
      simp only [patch, shift, this, add_zero]
    · rfl
  | inspect s h =>
    have cf : h ∈ σ.exposedTail s → (patch (shift σ C ζ z)).coef s h = (patch z).coef s h := fun hh => by
      funext k
      simp only [patch, shift, m.row_known z (mem_filter.1 (m.inv.wipes.cor s hh)).2, smul_zero, add_zero]
    have hh := fun i => m.honest z (s := s) i h
    simp only [Hide.answer, reply]
    split_ifs with h1 h2
    · have := g.exposed s h1
      simp only [hh, m.vanish_exposed this, zero_smul, add_zero, cf (m.inv.wipes.sub s this)]
      rfl
    · have := g.exposedTail s h2
      simp only [cf this, hh]
      rcases m.tail s h this with hC | hz
      · simp only [m.vanish_tail this hC, zero_smul, add_zero]
      · congr 2
        funext i
        split_ifs with hi
        · simp [tailsOf, rowAmount, amount, hi, unit, hz]
        · rfl
    · rfl
  | deal s D' =>
    simp only [Hide.answer, reply]
    refine Option.map_congr fun D hD => ?_
    funext v j h
    split_ifs with hc
    · simp only [trueFile, truePad_patch, m.column z (g.deal s D hD)]
      simp only [shift, amount, if_pos (mem_sdiff.1 hc.1).1, add_sub_add_right_eq_sub]
    · rfl
  | fix s X' =>
    simp only [Hide.answer, reply]
    refine Option.bind_congr fun D hD => Option.map_congr fun X _ => Prod.ext (coin_shift ..) ?_
    have hD := g.deal s D hD
    funext v j x
    dsimp only
    split_ifs with h1 h2
    · have e : (Setup.dealt (patch (shift σ C ζ z)) s D j x).1 v = (Setup.dealt (patch z) s D j x).1 v +
          ((vanish (C s)).eval x * (vanish (known σ s v)).eval j) • unit σ ζ z s v := by
        simp [m.dealt z hD, rowAmount, amount, (m.inv.deal s D hD).1 h1, smul_smul]
      rw [e, check_move z hD, m.column z hD, smul_smul, add_sub_add_right_eq_sub]
    · rw [m.column z hD, smul_smul, check_move z hD]
    · rfl
  | hashKey => rfl
  | corrupt => rfl
  | secret => rfl
  | erase => rfl
  | vote => rfl
  | _ => exact hx.elim
end Seed.Setup.Hide
