import Aggregate.Inner.Proof.BoolHalf.CircWit
import Aggregate.Inner.Proof.Program.Wit
import Aggregate.Inner.Proof.RingCheckBase.Wit
import Aggregate.Inner.Proof.Tables.Pinned
import Aggregate.Inner.Proof.Verifier.LiveWit
import Aggregate.Inner.Proof.Verifier.TopWit
/-! # A table that the inner verifier accepts

The key rows are zero, one slot is set, and each hypothesis of the inner proof's theorems holds at the pinned tables.
No key gives these rows. -/
open Aggregate.Iop.Decode Aggregate.Iop.Fields Aggregate.Iop.Inner.BoolProof Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Tables

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap pub eachCirc remap_remap with_words)
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt
open scoped Classical

namespace Aggregate.Iop.Mod.TablesWitness

section Items
open Aggregate.Iop.Inner.Prog
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem check1_items {n s lr0 x : ℕ} (hn : 0 < n) (hs : 0 < s) (hs' : s ≤ 2 ^ n) (hx : x < 2 ^ 23)
    (π : Fin 2) : Check1 pinned (valsA β n π (items β n x)) n s (onF π) (inv32 π) (slots β n lr0 0) ↔
      onF π * (1 - x) * inv32 π = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : ∑ j ∈ range s, eqZ (m + 1) (0 : ℕ → F π) j = 1 := by
    rw [sum_congr rfl fun j hj => eqZ_zero ((mem_range.1 hj).trans_le hs')]
    simp [hs]
  rw [valsA_items β hn, chal_items β hx, Check1,
    rounds_zero _ 0 fun k c => by simp [ValsA.slotStep]]
  simp only [ValsA.ls, seg_zero, Int.cast_zero, mul_zero, sum_const_zero, e1, ValsA.et,
    prod_range_succ', sum_range_succ' (fun u => (0 : F π) ^ u),
    sum_range_succ' fun u => (0 : F π) ^ u * inv32 π]
  simp [eq_comm]

theorem checks_items (l : InnerStmt) {n s : ℕ} (lr0 hc nq : ℕ) (hn : 0 < n) (hC : Count pinned l n s) :
    Checks pinned β l n lr0 hc nq s (items β n 1) 0 0 := by
  intro π
  have h1 := hC.1
  have h64 : pinned.s0 = 64 := rfl
  refine ⟨(check1_items β hn (by omega) hC.2 (by norm_num) π).2 (by simp), ?_, ?_, ?_⟩
  · rw [valsB_items, Check2, rounds_zero _ 0 fun k c => by simp [ValsB.regStep]]
    simp
  · rw [valsB_items, valsA_items β hn, Check3]
    refine (sum_eq_zero fun key _ => ?_).symm
    unfold ehat
    split_ifs with hb
    · have : (l.bm.filter (· < key)).card < l.bm.card :=
        card_lt_card (filter_ssubset.2 ⟨key, hb, lt_irrefl _⟩)
      have h2 := hC.2
      have h3 : l.slot pinned key < 2 ^ n ∧ l.slot pinned key ≠ 0 := by unfold InnerStmt.slot; omega
      rw [eqZ_zero h3.1, if_neg h3.2, mul_zero]
    · exact mul_zero _
  · rw [valsB_items, ValsB.Check4]
    simp [ValsB.lk, fInt, c2Bit, wordNat_zero]

end Items

open Aggregate.Iop.Fields (K E4)
open Aggregate.Iop.Decode.Spare

def index : InnerStmt := ⟨fun _ _ _ _ => 0, {1}, fun _ => m, 0⟩

def msg : ℕ → ℕ → BitVec 64 := fun j i => if j < 65 then sw m i else 0

noncomputable def tab (n : ℕ) : Tab K := fun c r =>
  if c < 64 ∧ r < 2 ^ (n + 7) ∧ r % 2 ^ n < 65 then Fields.word (z (128 * c + r / 2 ^ n)).toNat else 0

theorem words_tab {n i : ℕ} (hi : i < 2 ^ n) :
    Inner.words Fields.β n 7 (tab n) i = if i < 65 then z else fun _ => 0 := by
  funext j
  unfold Inner.words
  by_cases hj : j < 2 ^ 13
  · have e1 : (i + 2 ^ n * (j % 2 ^ 7)) % 2 ^ n = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have e2 : (i + 2 ^ n * (j % 2 ^ 7)) / 2 ^ n = j % 2 ^ 7 := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, zero_add]
    have e3 : i + 2 ^ n * (j % 2 ^ 7) < 2 ^ (n + 7) := by
      have : j % 2 ^ 7 ≤ 127 := by omega
      have := Nat.mul_le_mul_left (2 ^ n) this
      rw [pow_add]; omega
    have e4 : 128 * (j / 2 ^ 7) + j % 2 ^ 7 = j := by omega
    rw [if_pos hj]
    simp only [slot, tab, e1, e2, e4]
    by_cases h : i < 65
    · rw [if_pos ⟨by omega, e3, h⟩, if_pos h]
      exact ofNat_wordNat _
    · rw [if_neg fun h' => h h'.2.2, if_neg h, MachWit.wordNat_zero]
      rfl
  · rw [if_neg hj]
    split_ifs
    · have hl : (slotA ++ slotB).length = 32 := by decide +kernel
      rw [z, ofLanes32, List.getD_eq_default _ _ (by rw [hl]; omega)]
      simp
    · rfl

structure Is (S : Statement) : Prop where
  fits : S.Fits
  lr0 : S.pins.lr0 = 7
  rows : S.pins.g₀.logMsg = S.pins.n + 7
  big : 65 ≤ 2 ^ S.pins.n
  ids : S.ids₁ = range 64
  inner : S.l = index
  count : S.M.s = 65
  words : S.msg = msg

variable {S : Statement}

theorem on_tab (h : Is S) : On S.pins.g₀ S.ids₁ (tab S.pins.n) := fun c k hk => if_neg fun h' => by
  rcases hk with hk | hk
  · exact hk (h.ids ▸ mem_range.2 h'.1)
  · exact absurd h'.2.1 (not_lt.2 (h.rows ▸ hk))

theorem slots_tab (h : Is S) {i : ℕ} (hi : i < 2 ^ S.pins.n) :
    S.old.slotsOf (tab S.pins.n) i = if i < 65 then z else fun _ => 0 := by
  rw [← Base.words_eq h.fits (on_tab h), h.lr0, words_tab hi]

theorem slots_low (h : Is S) {i : ℕ} (hi : i < 65) : S.old.slotsOf (tab S.pins.n) i = z := by
  rw [slots_tab h (hi.trans_le h.big), if_pos hi]

theorem slot_one : index.slot pinned 1 = 64 := by decide

theorem circuit (h : Is S) : S.parts.Circuit (tab S.pins.n) := by
  intro j hj
  change (S.old.bool8.inSlot j).check (Inner.words Fields.β S.pins.n S.pins.lr0 (tab S.pins.n) j)
  rw [h.lr0, words_tab (n := S.pins.n) hj]
  by_cases h1 : j < 65
  · have e : S.old.bool8.inSlot j = slotCirc m := by
      rw [← with_words]
      show remap eachCirc _ _ = _
      rw [eachCirc, remap_remap, remap_remap]
      congr 1
      · funext p k
        by_cases hp : p ∈ pub <;> simp [hp, h1, Statement.bool8, Statement.old, h.count, h.words, msg]
      · funext r
        simp [h1, Statement.bool8, Statement.old, h.count]
    rw [e, if_pos h1]; exact check_ok
  · have e : S.old.bool8.inSlot j = remap eachCirc (fun _ _ => 0) fun _ => 0 := by
      show remap eachCirc _ _ = _
      congr 1
      · funext p k
        simp [h1, Statement.bool8, Statement.old, h.count, h.words, msg]
      · funext r
        simp [h1, Statement.bool8, Statement.old, h.count]
    rw [e, if_neg h1]; exact BoolProof.zero_slot _

theorem mulX_zero (g : ℕ → ℤ) (u : ℕ) : mulX 256 (fun _ => 0) g u = 0 := by simp [mulX]

theorem tr_zero {u : ℕ} (hu : u < 256) : bits (blk z) 252 4 u = 0 :=
  sum_eq_zero fun e he => by rw [(spare_ok.2.2 u hu).2.2 e (mem_range.1 he), mul_zero]

theorem held_zero (ρ : ℕ) {u : ℕ} (hu : u < 256) : held (blk z) ρ u = 0 := by
  have p := (spare_ok.2.2 u hu).1
  unfold held
  split_ifs <;> simp [c1, c2, loD, hiD, Z, LiveWit.bits_zero hu, p]

theorem low_zero : ∀ x < 400, blk z x = 0 := by decide +kernel

theorem ring (h : Is S) : S.parts.Ring (tab S.pins.n) := by
  change Ring pinned S.l _ ∧ DigestRows pinned S.l _
  rw [h.inner]
  refine ⟨fun i hi => ?_, fun π _ ρ hρ u hu => ?_⟩
  · obtain rfl : i = 1 := mem_singleton.1 hi
    rw [slot_one, slots_low h (by norm_num)]
    refine ⟨⟨fun _ _ => 0, fun k hk u hu => ⟨?_, ?_⟩⟩, fun u hu => ?_⟩
    · rw [((spare_ok.2.2 u hu).2.1 k hk).1]
      show q - 1 ≡ 32 * 0 - 1 [ZMOD q]
      decide
    · simp only [index, mulX_zero, sum_const_zero, add_zero, sub_zero, Int.ModEq.refl]
    · simp only [index, tr_zero hu, sub_zero, Int.ModEq.refl]
  · have hρ' : ρ < 107 := hρ
    rw [slots_low h (by omega : ρ / 2 < 65), held_zero ρ hu]
    simp only [index, Shape.dot, mulX_zero, sum_const_zero, Int.ModEq.refl]

theorem tie (h : Is S) : S.parts.Tie (tab S.pins.n) := by
  change Clear pinned S.l _
  rw [h.inner]
  intro ρ hρ y hy
  have hρ' : ρ < 128 := hρ
  rw [slots_low h (by omega), low_zero _ (by unfold start; omega)]
  simp [index]

theorem filled (h : Is S) : Filled pinned S.pins.n 65 (S.old.slotsOf (tab S.pins.n)) := by
  intro j hj _ u hu
  rw [slots_tab h hj]
  by_cases h1 : j < 65
  · rw [if_pos h1, if_pos h1]
    exact ⟨fun k hk => by rw [((spare_ok.2.2 u hu).2.1 k hk).1]; decide, by rw [tr_zero hu]⟩
  · rw [if_neg h1, if_neg h1]
    exact ⟨fun k hk => by rw [(FrontProof.zero_slot u hu).1 k hk]; rfl, by rw [(FrontProof.zero_slot u hu).2]⟩

theorem tab_ne (h : Is S) : tab S.pins.n ≠ 0 := by
  intro h0
  have h1 := slots_low h (i := 0) (by norm_num)
  have h2 : S.old.slotsOf (tab S.pins.n) 0 = fun _ => 0 := by
    funext j
    simp [h0, Statement.slotsOf, slots, slot, MachWit.wordNat_zero]
  have h3 := ((spare_ok.2.2 0 (by norm_num)).2.1 0 (by norm_num)).1
  rw [← h1, h2, (FrontProof.zero_slot 0 (by norm_num)).1 0 (by norm_num)] at h3
  exact absurd h3 (by decide)

theorem messages (h : Is S) : S.Messages := by
  intro i hi k _
  rw [h.inner] at hi ⊢
  obtain rfl : i = 1 := mem_singleton.1 hi
  rw [h.words, slot_one]; rfl

theorem commits (g : Inner.Group) (a : Tab K) :
    Commits cm g (range 64) a fun x i => enc g.logMsg (a i) (cm x) := fun _ _ _ _ => rfl

theorem numbers {c : Pins × Tabs} (hc : c ∈ pinnedClasses) : c.1.lr0 = 7 ∧
    c.1.g₀.logMsg = c.1.n + 7 ∧ 65 ≤ 2 ^ c.1.n ∧ c.1.g₀.kappa = 6 ∧ 0 < c.1.n := by
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem tables {c : Pins × Tabs} (hc : c ∈ pinnedClasses) (l : InnerStmt) (hl : l.bm = {1})
    (w : ℕ → ℕ → BitVec 64) : 65 < 2 ^ (c.1.n + 1) ∧ l.bm ⊆ range (2 ^ c.1.n) ∧
      range 64 ⊆ range (2 ^ c.1.g₀.kappa) ∧ (pinnedInner c (range 64) l 65 w).Counted := by
  obtain ⟨-, -, h3, h4, -⟩ := numbers hc
  exact ⟨by rw [pow_succ]; omega, by rw [hl]; exact singleton_subset_iff.2 (mem_range.2 (by omega)),
    by rw [h4]; rfl, by change 65 = 64 + l.bm.card; rw [hl]; rfl, h3⟩

attribute [local irreducible] Statement.parts Statement.slotsOf Statement.data tab Filled On
  Commits in
/-- Each hypothesis of `PinnedLiveStmt` holds on zero key rows, with one set offset and its message, so the inner verifier
at the pinned tables accepts this table. -/
theorem pinned_accepts : ∀ c ∈ pinnedClasses, ∃ (l : InnerStmt) (s : ℕ) (msg : ℕ → ℕ → BitVec 64)
    (a f₁ : Tab K),
    let S := pinnedInner c (range 64) l s msg
    l.bm ⊆ range (2 ^ c.1.n) ∧ range 64 ⊆ range (2 ^ c.1.g₀.kappa) ∧ l.bm.Nonempty ∧ S.Messages ∧
      S.Counted ∧ On c.1.g₀ (range 64) a ∧ a ≠ 0 ∧ Commits cm c.1.g₀ (range 64) a f₁ ∧
      S.parts.Circuit a ∧ S.parts.Ring a ∧ S.parts.Tie a ∧ Filled pinned c.1.n s (S.old.slotsOf a) ∧
      a ∈ S.old.list f₁ ∧ ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ))
        (fun out => ∀ x ∈ out, x.Holds S.old.data) (S.parts.tree f₁) := by
  intro c hc
  obtain ⟨n1, n2, n3, -⟩ := numbers hc
  obtain ⟨t1, t2, t3, t4⟩ := tables hc index rfl msg
  have h : Is (pinnedInner c (range 64) index 65 msg) :=
    ⟨(pinned_tables c hc _ _ _ _ t1 t2 t3).1, n1, n2, n3, rfl, rfl, rfl, rfl⟩
  have hf := commits c.1.g₀ (tab c.1.n)
  exact ⟨index, 65, msg, tab c.1.n, _, t2, t3, singleton_nonempty 1, messages h, t4, on_tab h,
    tab_ne h, hf, circuit h, ring h, tie h, filled h, pinned_live c hc _ _ _ _ _ _ t2 t3 t4
      (on_tab h) (tab_ne h) hf (circuit h) (ring h) (tie h) (filled h)⟩

def absent : InnerStmt := ⟨fun _ _ _ _ => 16, {1}, fun _ => [], 0⟩

theorem absent_not_good (T : ℕ → ℕ → BitVec 64) : ¬ Good pinned absent T := by
  intro h
  have h1 := (h.ring 1 (by simp [absent])).2 0 (by norm_num)
  have a := TopWit.plane_le (blk (T (absent.slot pinned 1))) (252 + 0) 0
  have b := TopWit.plane_le (blk (T (absent.slot pinned 1))) (252 + 1) 0
  have c := TopWit.plane_le (blk (T (absent.slot pinned 1))) (252 + 2) 0
  have d := TopWit.plane_le (blk (T (absent.slot pinned 1))) (252 + 3) 0
  simp only [bits, sum_range_succ, sum_range_zero, Int.ModEq] at h1
  change (16 - _) % 8380417 = 0 % 8380417 at h1
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
  omega

theorem zero_mem (h : S.Fits) : (0 : Tab K) ∈ S.old.list 0 := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  have e : {x : Fin (2 ^ (S.pins.g₀.logMsg + S.pins.g₀.rate)) |
      ∀ c ∈ S.ids₁, enc S.pins.g₀.logMsg ((0 : Tab K) c) (cm x) = (0 : Tab K) x c} =
      Set.univ := Set.eq_univ_of_forall fun x c _ => by simp [enc]
  refine le_of_le_of_eq (Base.numbers h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  refine Eq.trans ?_ (congrArg Set.ncard e).symm
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Each hypothesis of `PinnedStmt` and of `BaseStmt` holds at the pinned tables, and none is empty there: the count is
true, an offset is set, the list holds a table, and the program runs in both halves. -/
theorem base_hypotheses_pinned : ∀ c ∈ pinnedClasses, ∃ (l : InnerStmt) (s : ℕ)
    (msg : ℕ → ℕ → BitVec 64) (f₁ : Tab K) (t : Items K) (b : Tab K),
    let S := pinnedInner c (range 64) l s msg
    s < 2 ^ (c.1.n + 1) ∧ l.bm ⊆ range (2 ^ c.1.n) ∧ range 64 ⊆ range (2 ^ c.1.g₀.kappa) ∧
      S.Fits ∧ S.Counted ∧ Means pinned S.M S.l S.pins.t ∧
      Solves pinned 6 S.M S.l S.pins.t S.pins.g₁ ∧ S.Messages ∧ l.bm.Nonempty ∧
      (S.old.list f₁).Nonempty ∧ (∀ a ∈ S.old.list f₁,
        ¬ (Good pinned S.l (S.old.slotsOf a) ∧ Clear pinned S.l (S.old.slotsOf a))) ∧
      ∀ π, S.M.Runs t b π := by
  intro c hc
  obtain ⟨t1, t2, t3, t4⟩ := tables hc absent rfl TopWit.stuck.msg
  have h := pinned_tables c hc (range 64) absent 65 TopWit.stuck.msg t1 t2 t3
  have hn := h.1.2.2.2.1
  obtain ⟨b, -, -, hr⟩ := (h.2 t4).2 (Prog.items _ _ 1) 0 0 (fun _ _ _ => rfl)
    (checks_items _ absent _ _ _ (hn ▸ (numbers hc).2.2.2.2) (hn ▸ t4))
  exact ⟨absent, 65, TopWit.stuck.msg, 0, _, b, t1, t2, t3, h.1, t4, (h.2 t4).1, (h.2 t4).2,
    fun _ _ _ _ => rfl, singleton_nonempty 1,
    ⟨0, zero_mem h.1⟩,
    fun _ _ => fun h => absent_not_good _ h.1, Base.runs hr⟩

end Aggregate.Iop.Mod.TablesWitness
