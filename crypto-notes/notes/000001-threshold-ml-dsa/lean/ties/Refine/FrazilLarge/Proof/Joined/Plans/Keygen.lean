import Refine.FrazilLarge.Proof.Joined.Plans.Batch
import Refine.FrazilLarge.Proof.Profile.Table
/-! # The plans of key generation -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
open Refine.Frazil.Joined (Lively digitsOf)
open Refine.Frazil.Tables (Fit)
open frazil_large.profile (Profile)
open Generation (wiresOf nine)
variable {c : Program} {j : ℕ} {p : Profile}

theorem wires_facts (hp : Listed p) : 2 ≤ p.terms.slots.val ∧ p.terms.slots.val ≤ 17 ∧ 0 < wiresOf p ∧ wiresOf p ≤ 356 ∧
    704 ≤ p.terms.slots.val * wiresOf p ∧ (p.absent → 4 ∣ wiresOf p) := by
  obtain ⟨x, hx, -⟩ := hp.row
  have e := hp.terms.2.2.1
  unfold wiresOf valuesOf upTo
  rcases FrazilLarge.Proof.table_mem hx with a | a | a | a | a <;> rw [e, a.1, a.2.1] <;> cases p.absent <;> simp
theorem ite_bind' {α β γ : Type} {b : Prop} [Decidable b] (x : Script.Calls α) (f : α → Script.Calls β) (y : Script.Calls β) (g : β → Script.Calls γ) :
    (if b then x >>= fun a => f a >>= g else y >>= g) = (if b then x >>= f else y) >>= g := by split <;> simp only [bind_assoc]
/-- Each count is half of the one before, from n down to m. -/
def Halving : ℕ → List ℕ → ℕ → Prop
  | n, [], m => n = m
  | n, h :: l, m => n = 2 * h ∧ 0 < h ∧ Halving h l m

variable [W : Fact Words64]
theorem nine_facts : Fit nine 4 ∧ nine.bits.val = 40 ∧ Lively nine 4 (digitsOf 4) := by
  have e : nine.cells.val = _ := vec_val (by simp)
  refine ⟨⟨by simp [e], by decide, ?_⟩, rfl, Frazil.Joined.lively_of ?_⟩
  · simp only [Frazil.Tables.other, e]; decide +kernel
  · simp only [Frazil.Tables.Proof.read, e]; decide +kernel
theorem levels {m : ℕ} : ∀ (l : List ℕ) {n j : ℕ} {c : Program} {lt eq : Wire}, Halving n l m → n ≤ 128 → St c j → j + l.length * 6 < 262144 →
    Lane .Bit n c lt → (l ≠ [] → Lane .Bit n c eq) → Does (Generation.levels l lt eq) c (j + l.length * 6) (Lane .Bit m)
  | [], _, _, _, _, _, a, _, h, _, x, _ => ret h (by omega) (a ▸ x)
  | k :: l, _, j, c, lt, eq, ⟨rfl, k0, a⟩, hn, h, hj, x, y => by
    have y := y (by simp)
    rw [List.length_cons] at hj ⊢
    unfold Generation.levels
    refine next (part h (u := 1) (by omega) x k0 (by omega) (by omega)) fun d1 low s1 g1 p1 => ?_
    refine next (part s1 (u := 1) (by omega) (g1.has x) k0 (by omega) (by omega)) fun d2 high s2 g2 p2 => ?_
    refine next (part s2 (u := 1) (by omega) ((g1.trans g2).has y) k0 (by omega) (by omega)) fun d3 top s3 g3 p3 => ?_
    refine next (keep s3 (u := 1) (by omega) (.inr rfl) (by simpa using ⟨able_lanes p3, able_lanes ((g2.trans g3).has p1)⟩)
      (by simpa using able_lanes (g3.has p2)) k0 (by simp; omega)) fun d4 lt s4 g4 p4 => ?_
    split
    · exact next (ret (R := fun d _ => d = d4) s4 le_rfl rfl) fun _ _ s5 _ e =>
        weak (levels l a (by omega) s5 (by omega) (e ▸ p4.1) (absurd ‹_›)) (by omega) fun _ _ _ q => q
    · refine next (part s4 (u := 1) (by omega) ((((g1.trans g2).trans g3).trans g4).has y) k0 (by omega) (by omega)) fun d5 z s5 g5 p5 => ?_
      exact next (keep s5 (u := 1) (by omega) (.inl (by simp)) (by simpa using ⟨able_lanes ((g4.trans g5).has p3), able_lanes p5⟩) (by simp) k0
        (by simp; omega)) fun d6 eq s6 g6 p6 => weak (levels l a (by omega) s6 (by omega) ((g5.trans g6).has p4.1) fun _ => p6.1) (by omega)
        fun _ _ _ q => q

variable (hp : Listed p) (ht : c.plan.terms = p.terms) (h : St c j)
include hp ht h
theorem first (hj : j + 3000 < 262144) : Does (Generation.first p) c (j + 3000) fun d w => d.plan.steps.val ≠ [] ∧ (List.Forall₂ (Out d)
    ([w.packed, w.equal, w.stored, w.gamma, w.spread, w.rho, w.seed] ++ w.masks.val ++ w.bits.val)
    ([(.Wide, wiresOf p), (.Wide, 2816), (.Wide, if p.absent then 704 else 2816), (.Wide, 128), (.Wide, 1), (.Wide, p.terms.slots.val), (.Bit, 32),
      (.Wide, wiresOf p), (.Wide, 12), (.Q, wiresOf p), (.Q, wiresOf p), (.Q, wiresOf p), (.Q, wiresOf p), (.Q, 12)] ++ List.replicate 64 (.Bit, 1)) ∧
    w.masks.val.length = 7) := by
  obtain ⟨z1, z2, k0, kl, big, four⟩ := wires_facts hp
  obtain ⟨fit, nb, lv⟩ := nine_facts
  have top : p.terms.slots.val * wiresOf p ≤ 17 * 356 := Nat.mul_le_mul z2 kl
  have held (t ρ) (e : ¬ Widens t := by simp [Widens]) : heldIn t ρ = ρ := if_neg e
  unfold Generation.first
  dsimp only
  generalize wiresOf p = n at *
  refine next (bits k0 (by omega) h (by omega) (by omega) (by omega)) fun d1 fair s1 g1 p1 => ?_
  refine next (digitForms k0 (by omega) s1 fit (by omega) p1.2 (by omega)) fun d2 y s2 g2 p2 => ?_
  refine next (raised k0 (by omega) s2 (.inr rfl) (by simp [bitsOf]; omega) (fun t ht => ⟨p2.2.1 t ht, .inl (p2.2.2 lv t ht)⟩) (by simp) (by omega))
    fun d3 r s3 g3 p3 => ?_
  rw [p2.1] at s3 p3
  refine next (keep s3 (u := 1) (by omega) (.inl (List.ne_nil_of_length_pos (by omega))) (fun a ha => (p3.2 a ha).able) (by simp) k0 (by rw [p3.1]; omega))
    fun d4 packed s4 g4 p4 => ?_
  have t4 : d4.plan.terms = p.terms := (((g1.trans g2).trans g3).trans g4).terms.trans ht
  refine next (byValues s4 (u := 2) (by omega) (fine_linear (able_lanes p4.1)) (by simp) trivial (s := .Equal) (n := 4 * (p.terms.slots.val * n))
    (by simp only [gives, lanes, t4]; congr 1; ring) (by omega) (by simp [Script.linear, Build.starSize]; omega)) fun d5 all s5 g5 p5 => ?_
  rw [held _ _] at p5
  refine next (part s5 (u := 1) (by omega) p5.1 (by omega) (by omega) (by omega)) fun d6 equal s6 g6 p6 => ?_
  have stored : Does (if p.absent then do Script.part (← Script.byValues (Script.linear packed) .Rows) 0 704 else pure equal) d6 (j + 2100)
      fun d w => Out d w (.Wide, if p.absent then 704 else 2816) := by
    split
    · refine next (byValues s6 (u := 1) (by omega) (fine_linear (able_lanes ((g5.trans g6).has p4.1))) (by simp) ⟨by simp, four ‹_›⟩ (s := .OneLanes)
        (n := p.terms.slots.val * n) ?_ (by omega) (by simp [Script.linear, Build.starSize]; omega)) fun d7 x s7 _ p7 =>
        weak (part s7 (u := 1) (by omega) p7.1 (by omega) (by omega) (by omega)) (by omega) fun _ _ _ q => ⟨_, held .Rows .Wide ▸ q⟩
      simp only [gives, lanes, (g5.trans g6).terms, t4]
      exact congrArg _ (Nat.div_eq_of_eq_mul_left (by norm_num) (by ring))
    · exact ret s6 (by omega) ⟨_, p6⟩
  rw [ite_bind']
  refine next stored fun d7 stored s7 g7 p7 => ?_
  refine next (sum s7 (u := 1) (by omega) _ (by simp) (by simpa using g7.has p6) (.inr rfl) (by simp) (by simp)) fun d8 s s8 g8 p8 => ?_
  refine next (part s8 (u := 1) (by omega) p8 (by omega) (by omega) (by omega)) fun d9 s₁ s9 g9 p9 => ?_
  refine next (part s9 (u := 1) (by omega) (g9.has p8) (by omega) (by omega) (by omega)) fun e0 s₂ r0 f0 q0 => ?_
  refine next (sum r0 (u := 1) (by omega) _ (by simp) (by simpa using q0) (.inr rfl) (by simp) (by simp)) fun e1 twelve r1 f1 q1 => ?_
  refine next (join r1 (u := 1) (k := 256 * 11) (by omega) (by simp) (.cons ((f0.trans f1).has p9) (.cons q1 .nil)) rfl (by simp)) fun e2 both r2 f2 q2 => ?_
  refine next (byValues r2 (u := 1) (by omega) (fine_star q2 ((((g9.trans f0).trans f1).trans f2).has p8) (by simp) (.inl rfl) (.inl rfl) (.inr rfl)
    (by omega) (by omega) (.inl rfl)) (by simp) (.inr rfl) rfl (by omega) ?_) fun e3 whole r3 f3 q3 => ?_
  · simp [Script.star, Build.starSize, word_val (n := 256) (by omega), word_val (n := 11) (by omega)]
  rw [held _ _] at q3
  refine next (part r3 (u := 1) (by omega) q3.1 (by omega) (by omega) (by omega)) fun e4 low r4 f4 q4 => ?_
  refine next (every _ (fun d (a : Wire × Wire) => Has d.plan a.1 .Wide 1 .Equal ∧ Has d.plan a.2 .Wide 1 .Equal) 1 _ r4 (by simp; omega)
    (fun g p => ⟨g.has p.1, g.has p.2⟩) fun i hi d m g s hm => map (part s hm ((f4.trans g).has q3.1) one_pos
      (by have := List.mem_range'_1.1 hi; omega) (by omega)) le_rfl fun _ _ _ q => ⟨q, q⟩) fun e5 squares r5 f5 q5 => ?_
  rw [List.length_range'] at r5 q5
  refine next (byValues r5 (u := 1) (by omega) (fine_linear (able_equal (f5.has q4))) (by simp) (.inl rfl) rfl (by omega)
    (by simp [Script.linear, Build.starSize])) fun e6 gamma r6 f6 q6 => ?_
  refine next (byValues r6 (u := 1) (by omega) (fine_products (List.ne_nil_of_length_pos (by omega)) (by omega) fun a ha =>
    ⟨able_equal (f6.has (q5.2 a ha).1), able_equal (f6.has (q5.2 a ha).2)⟩) (by simp) (.inl rfl) rfl (by omega)
    (by simp [Script.products, Build.starSize, vec_val (l := squares) (by omega), q5.1])) fun e7 spread r7 f7 q7 => ?_
  refine next (every _ (fun d (x : Wire × Wire × Wire) => Lane .Bit 1 d x.1 ∧ Pair .Wide 1 d x.2) 10 _ r7 (by simp; omega)
    (fun g p => ⟨g.has p.1, g.pair p.2⟩) fun i hi d m _ s hm => drawnBit one_pos (by omega) s (List.mem_range.1 hi) hm) fun e8 drawn r8 f8 q8 => ?_
  rw [List.length_range] at r8 q8
  have g48 : Go d4 e8 := (((((g5.trans g6).trans g7).trans g8).trans g9).trans (((f0.trans f1).trans f2).trans f3)).trans
    ((((f4.trans f5).trans f6).trans f7).trans f8)
  have ld : (drawn.map (·.2)).length = 64 := by simpa using q8.1
  refine next (byValues r8 (u := 1) (ρ := .Wide) (k := 1) (by omega) (fine_products (List.ne_nil_of_length_pos (by omega)) (by omega) fun a ha => ?_) (by simp)
    (by simp [LargeEngine.Takes]) (s := .OneLanes) (n := p.terms.slots.val) (by simp only [gives, g48.terms, t4, mul_one]) (by omega)
    (by simp only [Script.products, Build.starSize, vec_val (l := drawn.map (·.2)) (by omega), ld]; simp; omega)) fun e9 ρ r9 f9 q9 => ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact (q8.2 y hy).2.able
  refine next (each _ (fun d (x : Ring × Bool) w => Out d w (x.1, if x.2 then 12 else n)) 1 _ r9 (by simp; omega) Go.out fun x hx d m g s hm => ?_)
    fun b0 masks u0 v0 w0 => ?_
  · have two : 1 < d.plan.terms.slots.val := by rw [((g48.trans f9).trans g).terms, t4]; omega
    have : x.1 ≠ .Huge := by revert x; simp
    split
    · exact weak (chosen s hm (.inr rfl) two this (by omega) (by omega)) le_rfl fun _ _ _ q => ⟨_, q⟩
    · exact weak (chosen s hm (.inl rfl) two this k0 (by omega)) le_rfl fun _ _ _ q => ⟨_, q⟩
  have lm : masks.length = 7 := w0.length_eq.symm
  refine next (source u0 (u := 1) (by simp; omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun b1 seed u1 v1 w1 => ret u1 (by simp) ?_
  have x9 := v0.trans v1
  have x8 := f9.trans x9
  have x7 := f8.trans x8
  have x6 := f7.trans x7
  have y7 := ((g8.trans g9).trans (((f0.trans f1).trans f2).trans f3)).trans (((f4.trans f5).trans f6).trans x6)
  rw [held _ _] at q6 q7 q9
  simp only [vec_val (l := masks) (by omega), vec_val (l := drawn.map (·.1)) (by simp; omega)]
  have wm : List.Forall₂ (Out b1) masks (List.map (fun x : Ring × Bool => (x.1, if x.2 then 12 else n)) _) :=
    List.forall₂_map_right_iff.2 (w0.flip.imp fun _ _ => v1.out)
  refine ⟨(g48.trans x8).steps p4.2, List.rel_append (.cons ⟨_, (g48.trans x8).has p4.1⟩ (.cons ⟨_, (g7.trans y7).has p6⟩
    (.cons (y7.out p7) (.cons ⟨_, x6.has q6.1⟩ (.cons ⟨_, x7.has q7.1⟩ (.cons ⟨_, x9.has q9.1⟩ (.cons ⟨_, w1⟩ wm))))))) ?_, lm⟩
  refine List.forall₂_iff_get.2 ⟨by simp [q8.1], fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_replicate]
  exact ⟨_, x8.has (q8.2 _ (List.getElem_mem _)).1⟩
theorem second (hj : j + 100 < 262144) : Does (Generation.second p) c (j + 100) fun d w => d.plan.steps.val ≠ [] ∧
    List.Forall₂ (Out d) w [(.Q, valuesOf p * wiresOf p), (.Q, 1280), (.Bit, 2)] := by
  obtain ⟨z1, z2, k0, kl, big, -⟩ := wires_facts hp
  have top : p.terms.slots.val * wiresOf p ≤ 17 * 356 := Nat.mul_le_mul z2 kl
  have t := hp.seated.turns_le
  have held (t ρ) (e : ¬ Widens t := by simp [Widens]) : heldIn t ρ = ρ := if_neg e
  rw [valuesOf, Nat.mul_assoc]
  unfold Generation.second
  generalize wiresOf p = n at *
  refine next (given h (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d1 gap s1 g1 p1 => ?_
  refine next (given s1 (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d2 picks s2 g2 p2 => ?_
  refine next (given s2 (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d3 x s3 g3 p3 => ?_
  refine next (given s3 (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d4 y s4 g4 p4 => ?_
  refine next (byValues s4 (u := 2) (by omega) (fine_linear (able_lanes (((g2.trans g3).trans g4).has p1))) (by simp) trivial (s := .Equal)
    (n := 4 * (p.terms.slots.val * n)) (by simp only [gives, lanes, (((g1.trans g2).trans g3).trans g4).terms, ht]; congr 1; ring) (by omega)
    (by simp [Script.linear, Build.starSize]; omega)) fun d5 key s5 g5 p5 => ?_
  rw [held _ _] at p5
  have stored : Does (if p.absent then do Script.byValues (Script.linear (← Script.part key 0 1280)) (.Same .OnePlain) else Script.turns p picks key)
      d5 (j + 40) fun d w => Out d w (.Q, 1280) := by
    split
    · exact next (part s5 (u := 1) (by omega) p5.1 (by omega) (by omega) (by omega)) fun d6 z s6 _ p6 =>
        weak (byValues s6 (u := 1) (by omega) (fine_linear (able_equal p6)) (by simp) (.inl rfl) rfl (by omega) (by simp [Script.linear, Build.starSize]))
          (by omega) fun _ _ _ q => ⟨_, held (.Same .OnePlain) .Q ▸ q.1⟩
    · exact weak (turns s5 hp.seated (((g3.trans g4).trans g5).has p2) p5.1 (by omega) (by omega)) (by omega) fun _ _ _ q => ⟨_, q.1⟩
  rw [ite_bind']
  refine next stored fun d6 stored s6 g6 p6 => ?_
  have x6 := ((g4.trans g5).trans g6).has p3
  have y6 := (g5.trans g6).has p4
  refine next (sum s6 (u := 1) (by omega) _ (by simp) (by simpa using x6) (.inl rfl) (by simp) (by simp)) fun d7 a s7 g7 p7 => ?_
  refine next (keep s7 (u := 1) (by omega) (.inl (by simp)) (by simpa using ⟨able_lanes (g7.has y6), able_lanes p7⟩) (by simp) (by omega) (by simp))
    fun d8 lt s8 g8 p8 => ?_
  refine next (sum s8 (u := 1) (by omega) _ (by simp) (by simpa using ⟨(g7.trans g8).has x6, (g7.trans g8).has y6⟩) (.inl rfl) (by simp) (by simp))
    fun d9 eq s9 g9 p9 => ?_
  refine next (levels (m := 2) _ (by simp [Halving]) le_rfl s9 (by simp; omega) (g9.has p8.1) fun _ => p9) fun e z r f q => ret r (by simp) ?_
  have g := ((g7.trans g8).trans g9).trans f
  exact ⟨(g6.trans g).steps p5.2, .cons ⟨_, (g6.trans g).has p5.1⟩ (.cons (g.out p6) (.cons ⟨_, q⟩ .nil))⟩

end Refine.FrazilLarge.Plans
