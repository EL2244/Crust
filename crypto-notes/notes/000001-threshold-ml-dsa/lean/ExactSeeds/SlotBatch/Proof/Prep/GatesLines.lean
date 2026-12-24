import ExactSeeds.SlotBatch.Proof.Prep.GatesWorld
import ExactSeeds.Prep.Proof.GatesChain
/-! # Gates for the lines of a slot, their folds and the digits that open -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Gates
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Proof (bit_num num_bit bit_div bit_mod bit_of_lt)
open ExactSeeds.Prep.Gates
open ExactSeeds.Prep.Sizes (carries schedule)
open SlotBatch.Proof.Batch (hiddenBits_le)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {Λ : D.Pattern} {r : BatchReq N} {s : D.base.σ}
variable (Λ r s) in
/-- The world of slot `s`. -/
abbrev here : World := world ⟨Λ.group r, s⟩
variable {S : Finset (Gate (here Λ r s))}
/-- The entered bits of a group of lines. -/
def group (v : In D.n D.ι → Bit) (c : Stock) (g : ℕ) (d : D.ι) (i : ℕ) : Bit :=
  D.at' (fun g => if h : i < 23 then v ((c, g, d), ⟨i, h⟩) else 0) g
theorem bit_line (r : BatchReq N) (v : In D.n D.ι → Bit) (c : Stock) (l : ℕ) :
    bit (D.line r v c l) = (D.chain (D.spot r c l)).bits c.width (group v c (D.spot r c l / D.M)) ∧
      D.line r v c l ≤ (D.chain (D.spot r c l)).most c.width := by
  obtain ⟨T, e, le, -⟩ := ExactSeeds.Proof.rows c.width D.ι (D.chain (D.spot r c l)) (group v c (D.spot r c l / D.M))
  have : D.line r v c l = T := by
    change num _ ((D.chain (D.spot r c l)).bits _ (group v c (D.spot r c l / D.M))) = T
    rw [e, num_bit, Nat.mod_eq_of_lt (le.trans_lt (Nat.lt_size_self _))]
  rw [this, e]
  exact ⟨rfl, le⟩
variable (b Λ r s) in
/-- The lines of a stock in the slot. -/
abbrev mine (c : Stock) : Finset ℕ := {l ∈ range (b c) | Λ.line r c l = s}
/-- The digits of all lines of the slot are known, one in each round. -/
def Lined (T : Finset (Gate (here Λ r s))) : Prop :=
  ∀ c l, Λ.line r c l = s → Skew T (D.times.enter c.family) fun ω => bit (D.line ω.s.r ω.v c l)
theorem lines (hb : D.Within b) (steady : Λ.Steady) : Builds S (∑ c : Stock,
    #((mine b Λ r s c).image fun l => D.spot r c l / D.M) • (carries D.chain c.width, carries D.chain c.width)) Lined := by
  refine (Builds.univ fun c => (Builds.all ((mine b Λ r s c).image fun l => D.spot r c l / D.M) fun g hg =>
    chains (τ := D.times.enter c.family) D.chain c.width (W := here Λ r s) (v := fun ω => group ω.v c g) fun d i _ => ?_).mono
      (sum_const _).le).imp fun T _ h c l hl i => ?_
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hg
    by_cases a : D.spot r c l / D.M < D.n ∧ i < 23
    · exact (Known.input (W := here Λ r s) ⟨((c, ⟨_, a.1⟩, d), ⟨i, a.2⟩), (mem_filter.1 hl).2⟩ (Nat.le_add_right ..)).congr fun ω =>
        (dif_pos a.1).trans (dif_pos a.2)
    · refine .of_zero fun ω => ?_
      simp only [group, Design.at']
      split_ifs with h₁ h₂
      exacts [absurd ⟨h₁, h₂⟩ a, rfl, rfl]
  · have line (ω : Case D) := (bit_line ω.s.r ω.v c l).1.trans (by rw [(steady ω.s.r r).2.2])
    by_cases a : D.spot r c l / D.M ∈ (mine b Λ r s c).image fun l => D.spot r c l / D.M
    · exact (h c _ a _ i).congr fun ω => congrFun (line ω) i
    · refine (Known.const ((D.chain (D.spot r c l)).bits c.width 0 i)).congr fun ω => ?_
      refine (congrFun (line ω) i).trans (congrArg (Chain.bits c.width · _ i) ?_)
      funext d j
      simp only [group, Design.at']
      split_ifs with h₁ h₂
      · refine ω.clean _ fun ⟨⟨l', lt, e⟩, _⟩ => a (mem_image.2 ⟨l', mem_filter.2 ⟨mem_range.2 (lt.trans_le (hb _ ω.fits c)), ?_⟩, ?_⟩)
        all_goals rw [(steady ω.s.r r).2.2] at e
        exacts [(congrArg (Λ.group r c) e).trans hl, e]
      all_goals rfl

/-! ## The folds -/

variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Within b) (h : Lined S)
theorem bit_top (r : ℕ → Bit) (d : Bit) : bit (topDigits r d) 0 = d ∧ bit (topDigits r d) 1 = r 21 + r 20 * (1 + d) ∧
    bit (topDigits r d) 2 = r 22 + r 21 * (1 + (r 21 + r 20 * (1 + d))) := by
  exact (by decide : ∀ d y z : Bit, bit (d.val + 2 * y.val + 4 * z.val) 0 = d ∧ bit (d.val + 2 * y.val + 4 * z.val) 1 = y ∧
    bit (d.val + 2 * y.val + 4 * z.val) 2 = z) _ _ _
include hT hb h in
/-- The folds of nonce lines, and their tops. -/
theorem nonces : Builds S (#(mine b Λ r s .nonce) • (20, 20)) fun T => (∀ l e, Λ.line r .nonce l.val = s → Opens T (.top l e)) ∧
    ∀ l ∈ mine b Λ r s .nonce, ∀ i < 20, Known T 44 fun ω => ω.x.digits l i := by
  have line (l) (m : Λ.line r .nonce l = s) : Skew S 1 fun ω => bit (D.line ω.s.r ω.v .nonce l) := by
    simpa [hT, schedule, Stock.family] using h .nonce l m
  refine ((Builds.all _ fun l hl => foldLarge (line l (mem_filter.1 hl).2)).mono (sum_const _).le).imp fun T sub k =>
    ⟨fun l e m => ?_, fun l hl => (k l hl).1⟩
  have pub : (here Λ r s).Public 44 fun ω => l.val < D.lines ω.s.r := (public_request 44).map fun r => l.val < D.lines r
  have top (e : ℕ) (he : e < 3) : (here Λ r s).Public (45 + e) fun ω => bit (ω.x.top l) e := by
    simpa [hT, schedule] using public_topBit (z := ⟨Λ.group r, s⟩) l he
  change Known T (D.times.top + e - 1) fun ω => bit (ω.x.top l) e
  rw [hT]
  by_cases hl : l.val < b .nonce
  swap
  · refine .of_zero fun ω => ?_
    rw [show ω.x.top l = 0 from if_neg fun a => hl (lt_of_lt_of_le a (hb _ ω.fits .nonce))]
    exact bit_of_lt (Nat.two_pow_pos _)
  have form (ω : Case D) : ω.x.top l = if l.val < D.lines ω.s.r then topDigits (bit (D.line ω.s.r ω.v .nonce l))
    (bit (D.line ω.s.r ω.v .nonce l) 20 + carry (below 23 (bit (D.line ω.s.r ω.v .nonce l))) (summandQ (bit (D.line ω.s.r ω.v .nonce l))) 0 20) else 0 := rfl
  have t (i) (hi : i ≤ 22) : Known T 44 fun ω => bit (D.line ω.s.r ω.v .nonce l) i := ((line l m i).up sub).mono (by omega)
  have step (i e : ℕ) (hi : i ≤ 21) (he : e < 2) : Known T (45 + e) fun ω => if l.val < D.lines ω.s.r then
      bit (D.line ω.s.r ω.v .nonce l) (i + 1) + bit (D.line ω.s.r ω.v .nonce l) i * (1 + bit (ω.x.top l) e) else 0 :=
    .ite (pub.mono (by omega)) (((t _ (by omega)).mono (by omega)).add
      (((t i (by omega)).mono (by omega)).mul_pub ((top e (by omega)).map (1 + ·)))) .zero
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  fin_cases e
  · refine (Known.ite pub (k l (mem_filter.2 ⟨mem_range.2 hl, m⟩)).2 .zero).congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [(bit_top ..).1, zero _]
  · refine (step 20 0 (by omega) (by omega)).congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [by rw [(bit_top ..).1]; exact (bit_top ..).2.1, zero _]
  · refine (step 21 1 (by omega) (by omega)).congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [by rw [(bit_top ..).2.1]; exact (bit_top ..).2.2, zero _]

include hN in
theorem small_le (r : BatchReq N) (v : In D.n D.ι → Bit) {c : Stock} (hc : c.width = 10) (l : ℕ) :
    (D.line r v c l + 1024) / 2 ^ 10 ≤ 19 :=
  (Nat.div_le_div_right (Nat.add_le_add_right (hc ▸ (bit_line r v c l).2) _)).trans (hN.2.2 _).2
include hT hN hb h in
/-- The folds of digit lines, and their tops in two stages. -/
theorem digits : Builds S (∑ u, #(mine b Λ r s (.digit u)) • (15, 15)) fun T =>
    (∀ u l e, Λ.line r (.digit u) l.val = s → Opens T (.high u l e)) ∧
    ∀ u, ∀ l ∈ mine b Λ r s (.digit u), Flat T 20 fun ω => bit (ω.x.ten u l) := by
  have line (u l) (m : Λ.line r (.digit u) l = s) : Skew S 1 fun ω => bit (D.line ω.s.r ω.v (.digit u) l) := by
    simpa [hT, schedule, Stock.family] using h (.digit u) l m
  refine (Builds.univ fun u => (Builds.all (mine b Λ r s (.digit u)) fun l hl => foldSmall (line u l (mem_filter.1 hl).2) fun ω =>
    (Nat.div_le_div_right (Nat.le_add_right ..)).trans (small_le hN ω.s.r ω.v (c := .digit u) rfl l)).mono (sum_const _).le).imp
    fun T _ k => ?_
  have ten (u l) (hl : l ∈ mine b Λ r s (.digit u)) : Flat T 20 fun ω => bit (ω.x.ten u l) := fun i =>
    (Known.cond (p := i < 10) (fun hi => (k u l hl i).mono (by omega)) fun _ => .zero).congr fun ω => congrFun (bit_mod _ 10) i
  have shown {τ} (le : 20 ≤ τ) (u) (l : Fin D.n) (m : Λ.line r (.digit u) l.val = s) (e) {p : Case D → Prop} (hp : (here Λ r s).Public τ p)
      (hl : ∀ ω, p ω → l.val < D.digits ω.s.r u) : Known T τ fun ω => if p ω then bit (ω.x.ten u l) e else 0 := by
    by_cases a : l.val < b (.digit u)
    · exact .ite hp ((ten u l (mem_filter.2 ⟨mem_range.2 a, m⟩) e).mono le) .zero
    · exact .of_zero fun ω => if_neg fun c => a ((hl ω c).trans_le (hb _ ω.fits (.digit u)))
  have zero (e) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
  have form (ω : Case D) (u l) : ω.x.shown u l = if l < D.digits ω.s.r u then (if ω.x.ten u l / 64 = 0 then none
    else some (ω.x.ten u l / 2 ^ hiddenBits D.batch ω.s.r ω.x.shown (u, l))) else none := shown_form ω.x u l
  refine ⟨fun u l e m => ?_, ten⟩
  · change Known T (D.times.high - 1) fun ω => bit ((ω.x.shown u l).getD 0) (6 - hiddenBits D.batch ω.s.r ω.x.shown (u, l) + e)
    rw [hT]
    refine (shown le_rfl u l m (6 + e) ((public_request 20).map fun r => l.val < D.digits r u) fun _ => id).congr fun ω => ?_
    have c := form ω u l
    have hb := hiddenBits_le (G := D.batch) ω.s.r ω.x.shown (u, l)
    generalize hiddenBits D.batch ω.s.r ω.x.shown (u, l) = w at c hb ⊢
    rw [c]
    split_ifs with a c
    · exact (zero _).trans ((zero _).symm.trans (c ▸ bit_div _ 6 e))
    · rw [Option.getD_some, bit_div, ← add_assoc, Nat.add_sub_cancel' hb]
    · exact zero _
end ExactSeeds.SlotBatch.Prep.Gates
