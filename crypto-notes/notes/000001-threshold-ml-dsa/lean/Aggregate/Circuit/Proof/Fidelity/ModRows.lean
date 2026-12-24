import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.ModJoint
import Aggregate.Circuit.Proof.Fidelity.RowsAll
import Aggregate.Inner.Proof.BoolHalf.Wit
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Follow Aggregate.Iop.Fidelity.Rows Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Mod.Fidelity.Rows

open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner
open Aggregate.Iop.Fidelity.Rows hiding RankStartOk RankEndOk spec_prefixSum rankEnd_ok rankStart_ok t_r7 rest t_rows fo_rest fo_machine rankStart prefixSum rankEnd r7 rows machine_ok claim_of wire_of
open Aggregate.Iop.Fidelity.Top hiding MachineOk LinksOk Agree PartsOk

section Parts
variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E) (σ : ℕ → K) (sp : ℕ) (M : Rm K) (kw0 kw1 : List (ℕ × ℕ))

def RankStartOk : Prop :=
  ∀ (chi : Lc R) (bits sb : List (Lc R)),
    Spec X σ (Rows.rankStart X.O (shapeOf M kw0 kw1) sp chi bits sb) fun step => Bits φ σ M bits sb →
      let χ := val φ σ chi
      let b : ℕ → E := fun x => if x ∈ M.bm then 1 else 0
      let s : ℕ → E := bitsOf M.s
      let p : ℕ → E := fun x => χ ^ 2 ^ sp * ∏ y ∈ range x, (1 + b y * (χ + 1))
      bits.length = 2 ^ M.n ∧ sb.length = M.n + 1 ∧ (∀ i < M.n, s M.n * s i = 0) ∧
        p (2 ^ M.n) = ∏ i ∈ range (M.n + 1), (1 + s i * (χ ^ 2 ^ i + 1)) ∧
        Rows.Lists φ σ step (2 ^ M.n) fun x => p x + p (x + 1)

def RankEndOk : Prop :=
  ∀ (chi chip claim : Lc R) (step bits sb : List (Lc R)) (pt v : Pt R),
    Spec X σ (Rows.rankEnd X.O sp chi chip step bits sb claim (toList M.n pt) v) fun _ =>
      ∀ d : ℕ → E, Bits φ σ M bits sb → bits.length = 2 ^ M.n → sb.length = M.n + 1 →
      Rows.Lists φ σ step (2 ^ M.n) d → val φ σ chi ≠ 1 →
      (∀ i < M.n, (bitsOf M.s M.n : E) * bitsOf M.s i = 0) →
      let χ := val φ σ chi
      let χ' := val φ σ chip
      let q := pv φ σ pt
      ((χ + 1)⁻¹ * ∑ x ∈ range (2 ^ M.n), eqv M.n q x * d x +
        χ' * ∑ x ∈ range (2 ^ M.n), eqv M.n q x * χ' ^ x * (1 + if x ∈ M.bm then 1 else 0)) *
          val φ σ (v 0) +
      (∑ x ∈ range M.s, eqv M.n q x * χ ^ x +
        (∏ i ∈ range sp, (1 + q i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico sp M.n, (1 + q i)) * val φ σ (v 1) =
      val φ σ claim

end Parts

section Rank
variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem spec_prefixSum (sp n s : ℕ) (pt : Pt R) (chi : Lc R) (sb : List (Lc R)) (hn : sp ≤ n)
    (hs : s < 2 ^ (n + 1)) :
    Spec X σ (Rows.prefixSum X.O sp (toList n pt) chi sb) fun c =>
      (∀ i ≤ n, Fidelity.vals φ σ sb i = bitsOf s i) →
      (∀ i < n, (bitsOf s n : E) * bitsOf s i = 0) →
      val φ σ c = ∑ x ∈ range s, eqv n (pv φ σ pt) x * val φ σ chi ^ x +
        (∏ i ∈ range sp, (1 + pv φ σ pt i * (1 + val φ σ chi ^ 2 ^ i))) *
          ∏ i ∈ Ico sp n, (1 + pv φ σ pt i) := by
  unfold Rows.prefixSum
  refine (spec_eachFold _ (Pairs φ σ (val φ σ chi)) _ _ fun d x _ a _ => pairs_step _ d x a).bind fun f =>
    (spec_products (φ := φ) f.2).bind fun pre => (spec_below (φ := φ) _ f.2 pre sb).bind fun r =>
    (V.mulAdd φ _ _ _).bind fun all => (V.prod φ _).bind fun above => (V.mulAdd φ _ _ _).mono
    fun c _ hc ha hall hr hpre hf hb hz => ?_
  obtain ⟨-, hl, hf⟩ := hf (pairs_nil chi)
  rw [V.length_toList] at hl hf hr hall
  set q := pv φ σ pt
  set χ := val φ σ chi
  have f0 : ∀ k < n, val φ σ (f.2.getD k ([], [])).1 = 1 + q k := fun k hk => by
    rw [(hf k hk).1, V.vals_toList φ pt hk]
  have f1 : ∀ k < n, val φ σ (f.2.getD k ([], [])).2 = q k * χ ^ 2 ^ k := fun k hk => by
    rw [(hf k hk).2, V.vals_toList φ pt hk]
  have hp : ∀ j ≤ n, Fidelity.vals φ σ pre j = ∏ k ∈ range j, (1 + q k + q k * χ ^ 2 ^ k) := fun j hj => by
    rw [hpre j (hl ▸ hj)]
    exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [f0 k (by omega), f1 k (by omega)]
  have hlow : val φ σ r.1 = ∑ x ∈ range (s % 2 ^ n), eqv n q x * χ ^ x := by
    rw [hr, sum_below (V.two φ X)]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [hb k hk.le, f0 k hk, hp k hk.le, prod_congr rfl fun i hi => by
      rw [hb i (mem_Ico.1 hi).2.le, f0 i (mem_Ico.1 hi).2, f1 i (mem_Ico.1 hi).2]]
  have htop : val φ σ all = ∑ x ∈ range s, eqv n q x * χ ^ x := by
    rw [hall, hlow]
    change Fidelity.vals φ σ sb n * Fidelity.vals φ σ pre n + _ = _
    rw [hb n le_rfl, hp n le_rfl]
    by_cases b : s.testBit n
    · obtain rfl : s = 2 ^ n := Nat.eq_of_testBit_eq fun i => by
        rcases lt_trichotomy i n with h | rfl | h
        · have := hz i h
          simp only [bitsOf, b, if_true, one_mul, ite_eq_right_iff, one_ne_zero, imp_false,
            Bool.not_eq_true] at this
          rw [this, Nat.testBit_two_pow_of_ne h.ne']
        · rw [b, Nat.testBit_two_pow_self]
        · rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right two_pos h)),
            Nat.testBit_two_pow_of_ne h.ne]
      simp [bitsOf, sum_all]
    · have : s < 2 ^ n := Nat.lt_pow_two_of_testBit s fun i hi => by
        rcases hi.eq_or_lt with rfl | h
        · simpa using b
        · exact Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right two_pos h))
      simp [bitsOf, b, Nat.mod_eq_of_lt this]
  rw [hc, htop, ha, add_comm]
  change _ + Fidelity.vals φ σ pre sp * _ = _
  rw [hp sp hn, prod_Ico_eq_prod_range, List.length_drop, List.length_map, hl]
  congr 2
  · exact prod_congr rfl fun k _ => by ring
  · refine prod_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [V.vals_drop, V.vals_map φ _ _ _ (by omega), ← List.getD_eq_getElem _ ([], []), f0 _ (by omega)]

variable [Algebra (ZMod 2) K] {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)} {sp : ℕ}

theorem rankEnd_ok (hn : sp ≤ M.n) (hs : M.s < 2 ^ (M.n + 1)) : RankEndOk X φ σ sp M := by
  intro chi chip claim step bits sb pt v
  unfold Rows.rankEnd
  refine (spec_rankLeft (φ := φ) _ pt chi chip step bits).bind fun a =>
    (spec_scope (spec_prefixSum (φ := φ) sp _ M.s pt chi sb hn hs)).bind fun b => (V.mul φ _ _).bind fun d =>
    (V.mul φ _ _).bind fun x => (V.mulAdd φ _ _ _).bind fun y => (V.assertEq φ _ _).mono
    fun _ h1 he hy hx hd hb ha D hB hbl _ hD hχ hz => ?_
  dsimp only
  have e1 : ∀ x ∈ range (2 ^ M.n), Fidelity.vals φ σ step x = D x := fun x hx => hD.2 x (mem_range.1 hx)
  have e2 : ∀ x ∈ range (2 ^ M.n), Fidelity.vals φ σ bits x = if x ∈ M.bm then 1 else 0 :=
    fun x hx => hB.1 x (mem_range.1 hx)
  rw [← he, hy, hx, hd, hb hB.2 hz, ha hbl hχ, V.val_one φ h1, one_mul, add_comm,
    sum_congr rfl fun x hx => congrArg (eqv M.n (pv φ σ pt) x * ·) (e1 x hx),
    sum_congr rfl fun x hx => congrArg
      (fun z => eqv M.n (pv φ σ pt) x * val φ σ chip ^ x * (1 + z)) (e2 x hx)]

theorem rankStart_ok : RankStartOk X φ σ sp M kw0 kw1 := by
  intro chi bits sb
  unfold Rows.rankStart
  refine (spec_need _).bind fun _ => ?_
  refine (V.seqAt _ (fun x (_ : Unit) => val φ σ (Tree.ofList sb M.n) * val φ σ x = 0) (sb.take M.n)
    fun x _ => (V.mul φ _ x).bind fun z => (V.assertZero φ z).mono fun _ _ h hz => by
      simp only [shapeOf] at hz; rw [← hz]; exact h).bind
    fun _ => ?_
  refine (spec_turns (fun x _ => Fidelity.sq X.O x) (fun d x => val φ σ x = val φ σ chi ^ 2 ^ d.length)
    (List.range sp) (fun d i rest b _ => (V.sq φ b).mono fun c _ h hb => by
      rw [h, hb, List.length_append, List.length_singleton, ← pow_mul, pow_succ])
    (List.range sp) [] chi rfl).bind fun p => ?_
  refine (spec_ranks (φ := φ) chi p bits).bind fun r => (spec_powers (φ := φ) chi sb).bind fun c =>
    (V.assertEq φ r.1 c.2).bind fun _ => .pure fun h1 he hc hr hp hz hn hB => ?_
  simp only [shapeOf, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨hbl, hsl⟩ := hn
  have hp' : val φ σ p = val φ σ chi ^ 2 ^ sp := by rw [hp (by simp)]; simp
  have hb : ∀ y < 2 ^ M.n, Fidelity.vals φ σ bits y = if y ∈ M.bm then 1 else 0 := hB.1
  have hs : ∀ i ≤ M.n, Fidelity.vals φ σ sb i = bitsOf M.s i := hB.2
  have hP : ∀ j ≤ 2 ^ M.n, val φ σ p * ((bits.take j).map fun d => 1 + val φ σ d * (val φ σ chi + 1)).prod =
      val φ σ chi ^ 2 ^ sp * ∏ y ∈ range j, (1 + (if y ∈ M.bm then 1 else 0) * (val φ σ chi + 1)) := by
    intro j hj
    rw [prod_take_vals bits (fun v => 1 + v * (val φ σ chi + 1)) (by omega), hp']
    exact congrArg _ (prod_congr rfl fun y hy => by rw [hb y (by have := mem_range.1 hy; omega)])
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have key : val φ σ r.1 =
      val φ σ chi ^ 2 ^ sp * ∏ y ∈ range (2 ^ M.n), (1 + (if y ∈ M.bm then 1 else 0) * (val φ σ chi + 1)) := by
    rw [hr1, ← hP _ le_rfl, ← hbl, List.take_length]
  dsimp only
  refine ⟨hbl, hsl, fun i hi => ?_, ?_, ⟨by rw [hr2, hbl], fun x hx => ?_⟩⟩
  · have := (hz.2 i (by simp [hsl]; omega) (by rw [hz.1]; simp [hsl]; omega))
    rw [List.getElem_take] at this
    rw [← hs M.n le_rfl, ← hs i hi.le, V.vals_getElem φ (i := i) (show i < sb.length by omega)]
    exact this
  · rw [← key, he, hc h1, hsl]
    exact prod_congr rfl fun i hi => by rw [hs i (by have := mem_range.1 hi; omega)]; ring
  · show Fidelity.vals φ σ r.2.reverse x = _
    rw [hr3 x (by rw [hbl]; exact hx)]
    beta_reduce
    rw [hP x hx.le, hP (x + 1) hx]

end Rank

section Run
variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)} {sp : ℕ}

variable [Fintype E]

section Steps
variable (H : Steps X σ)
include H

theorem t_r7 (h1 : RankStartOk X φ σ sp M kw0 kw1) (h2 : RankEndOk X φ σ sp M) (chi chip : Lc R)
    (bits sb : List (Lc R)) : SpecT X σ (Rows.r7 X.O (shapeOf M kw0 kw1) sp chi chip bits sb) fun m o m' =>
      Bits φ σ M bits sb → val φ σ chi ≠ 1 → ∀ η' : E,
      let ww : ℕ → E := fun w => if w < 5 then η' ^ w else 0
      let e₁ : ℕ → E := fun k => if k < M.n then pv φ σ o.1 k else 0
      let e₂ : ℕ → E := fun k => if k < 2 then 0 else if k < M.n + 2 then pv φ σ o.1 (k - 2)
        else bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))
      Runs X (Mach.r7 sp M (val φ σ chi) (val φ σ chip) η') (r7Steps X φ M) m
        (M.onC3 (M.region 2 e₁ ww) M.k64 (η' ^ 5) e₁ (pv φ σ o.2 0),
          M.onC3 (M.region 0 e₂ ww) M.k64 (η' ^ 5) e₂ (pv φ σ o.2 1)) m' := by
  refine monoT (bindT (liftT (h1 chi bits sb)) fun step =>
    bindT (rounds_exact φ _ _ (fun c => ok_poly H 2 (by omega) c) _ []) fun o => bindT (t_readEs H 2)
    fun v => bindT (liftT (h2 chi chip o.1 step bits sb o.2 (ofList v))) fun _ => pureT _) ?_
  rintro - m _ _ ⟨step, _, ⟨a1, rfl⟩, o, m1, ⟨a2, -⟩, v, m2, ⟨l1, d1⟩, _, _, ⟨a3, rfl⟩, rfl, rfl⟩ hb hc η'
    ww e₁ e₂
  obtain ⟨b1, b2, b3, b4, b5⟩ := a1 hb
  rw [val_nil] at a2
  exact chk ⟨b3, b4⟩ (Runs.bind a2 (d1.runs l1 (chk (a3 _ hb b1 b2 b5 hc b3) (runs_ret rfl))))

end Steps

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

noncomputable def rest (sp : ℕ) (M : Rm K) (ch : ℕ → E) (b : Inner.B2 E) (lo : Inner.LinkOut E) (t : Items K) :
    Prot (Machine E) :=
  (M.r2 b.pt b.lt).bind fun g => (M.r3 g.1 g.2.1).bind fun c => (M.r45 b lo c).bind fun f =>
  (M.r6 ch f.2.1 f.2.2.1).bind fun x => (Mach.r7 sp M (ch 9) (ch 10) (ch 11)).bind fun r =>
  ret ⟨lo.link0, lo.onC2, ![x.1, x.2, f.1, M.r8 t (ch 12), r.1, r.2],
    ![g.2.2, f.2.2.2, ⟨3, skip M.lc c.pa, c.lp, c.va⟩, lo.omega]⟩

theorem t_rows (hsp : sp ≤ M.n) (hM : M.Ok) (hW : Rows.Words X M kw0 kw1) (hC : CopyOk X φ σ M kw0 kw1) (ch : Chal R)
    (b : Top.B2 R) (g : GClaims R) (c0 c1 bits sb : List (Lc R)) :
    SpecT X σ (Rows.rows X.O (shapeOf M kw0 kw1) sp ch b g c0 c1 bits sb) fun m o m' =>
      ∀ (c : ℕ → E) (lo : Inner.LinkOut E) (t : Items K), (∀ i < 9, c i ≠ 0) → c 9 ≠ 1 →
      Rows.Lists φ σ ch.eta 9 c → val φ σ ch.chi = c 9 → val φ σ ch.chip = c 10 → val φ σ ch.etap = c 11 →
      Rows.Lists φ σ ch.zeta (M.lclear + 1) (fun k => c 12 ^ 2 ^ k) →
      (∀ k < M.n + 2, lo.gPt k = Fidelity.vals φ σ g.g.1 k) → lo.half = Fidelity.vals φ σ g.g.1 (M.n + 2) →
      (∀ k < M.n, lo.gkPt k = Fidelity.vals φ σ g.gk.1 k) → lo.half = Fidelity.vals φ σ g.gk.1 M.n →
      lo.gVal = val φ σ g.g.2 → lo.gkVal = val φ σ g.gk.2 → Region φ σ M t 0 c0 → Region φ σ M t 1 c1 →
      Bits φ σ M bits sb → ∃ s, Runs X (rest sp M c (valB2 φ σ b) lo t) (r2Steps X φ M ++ (r3Steps X φ M ++
        (r45Steps X φ M ++ (r6Steps X φ M ++ r7Steps X φ M)))) m s m' ∧ s.link0 = lo.link0 ∧
        s.onC2 = lo.onC2 ∧ List.Forall₂ (Rows.Shows φ σ M) o.c3 (List.ofFn s.onC3) ∧ ∃ w1 w2 w3,
        o.wires = [w1, w2, w3] ∧ Rows.Leaves φ σ w1 (s.wires 0) 1 (M.lmc + 5) M.lc ∧
        Rows.Leaves φ σ w2 (s.wires 1) 2 (M.lc + 4) M.lv1 ∧ Rows.Leaves φ σ w3 (s.wires 2) 3 (M.lc + 4) (M.l3 + 1) ∧
        s.wires 3 = lo.omega := by
  have H : Steps X σ := Transcript.steps
  refine monoT (bindT (t_r2 φ H hM _ _) fun x => bindT (cells_ok (φ := φ) H x.1 x.2.1) fun c =>
    bindT (t_r45 φ H hM b g c) fun f => bindT (t_r6 φ H hM (table_ok φ hM hW.2.2.2.1) _ _ _) fun t =>
    bindT (t_r7 φ H (rankStart_ok (sp := sp)) (rankEnd_ok (sp := sp) hsp hM.stmt.1) _ _ bits sb) fun r =>
    bindT (liftT (spec_scope (bindM (alg_rankClaims φ hW ch.etap r.1 r.2) fun y =>
      bindM (hC (ofList ch.zeta) c0 c1) fun z => pureM _))) fun l => pureT _) ?_
  rintro - m _ _ ⟨x, m1, ⟨g', a1, a2, a3, a4⟩, ce, m2, ⟨c', b1, b2, b3, b4, b5, b6, -, b8⟩, f, m3, hf, t, m4, ht,
    r, m5, hr, _, _, ⟨⟨y, hy, z, hz, rfl⟩, rfl⟩, rfl, rfl⟩ c lo it e1 e2 e3 e4 e5 e6 e7 g1 g2 g3 g4 g5 g6 r0 r1 hb
  obtain ⟨limb, f1, f2⟩ := hf lo c' g1 g2 g3 g4 g5 g6 b2 (b4 _ (by omega)) b6 b8
  obtain ⟨six, t1, t2, t3⟩ := ht c e3 e1
  have r2 := hr hb (e4 ▸ e2) (c 11)
  rw [e4, e5] at r2
  rw [e6] at hy
  rw [← a2, ← a3] at b1
  refine ⟨_, Runs.bind a1 (Runs.bind b1 (Runs.bind f2 (Runs.bind t1 (Runs.map _ r2)))), rfl, rfl, ?_,
    _, _, _, rfl, a4, ⟨rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
      ⟨V.length_toList _ _, fun k hk => V.vals_toList φ _ hk⟩, rfl⟩,
    ⟨rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
      ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans (congrFun b6 k).symm⟩, b3.symm⟩, rfl⟩
  · exact .cons t2 (.cons t3 (.cons f1 (.cons (hz it _ (fun k hk => e7.2 k (by omega)) r0 r1)
      (.cons hy.1 (.cons hy.2 .nil)))))
  · change val φ σ (if k < M.lc then ce.xp k else ce.xp (k + 1)) = if k < M.lc then c'.xp k else c'.xp (k + 1)
    split_ifs
    exacts [(b4 k (by omega)).symm, (b4 (k + 1) (by omega)).symm]
  · change val φ σ (if k < M.lc then ce.pa k else ce.pa (k + 1)) = if k < M.lc then c'.pa k else c'.pa (k + 1)
    rw [b5]; exact apply_ite _ _ _ _

section Laws
variable [Fintype K] [Nonempty K] {lb : R → ℕ → R} (L : Laws X lb) (N : Named X φ)
include L N

theorem fo_rest (hM : M.Ok) (ch b lo t) : Follows (rest (E := E) sp M ch b lo t) (r2Steps X φ M ++
    (r3Steps X φ M ++ (r45Steps X φ M ++ (r6Steps X φ M ++ r7Steps X φ M)))) := by
  have B := Rows.bij φ N
  have h3 := hM.sizes.2.2.2.2.1
  have plain := fo_plainRound X φ lb L B
  refine Follows.bind (.msgE fun lm => (fo_denseWith X φ lb L B E [4] _ _ _ _ _ (by omega)
    (N.lawU_first.law rfl)).bind fun _ => .more 4 (fo_rounds plain _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _)) fun g => (cells_follow N _ _).bind fun c => Follows.bind
    (Follows.drawE (N.lawU_vec _) fun _ => fo_rounds plain _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _) fun f => Follows.bind ((fo_tree4 X φ lb L B _ _ _ _
      hM.sizes.2.2.2.1).bind fun _ => fo_check fun _ => .msgE fun _ => Follows.drawE N.lawU_first
      fun _ => fo_check fun _ => .ret _) fun x => Follows.map _ (fo_check fun _ =>
    fo_rounds (fo_polyRound X φ lb L B 2) _ _ fun _ => .msgE fun _ => fo_check fun _ => .ret _)

theorem fo_machine (hM : M.Ok) (g : Inner.Group) (t : Items K) :
    Follows (Mach.machine (E := E) sp M (XLink.xlink M.n g) t) (machineSteps X φ M) :=
  Follows.ground N (now := List.replicate 14 4) (N.lawU_vec 14) fun _ => fo_check fun _ => Follows.bind
    (fo_rounds (fo_polyRound X φ lb L (Rows.bij φ N) 4) _ _ fun _ => .msgE fun _ =>
      fo_check fun _ => .ret _) fun _ =>
    (fo_xlink X φ lb L (Rows.bij φ N) _ _ _ _ _).bind fun _ => fo_rest φ L N hM _ _ _ _

end Laws

end Run

section All
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {p : Top.Pins} {Z : Statement}

theorem claim_of (hZ : Z.Fits) (hp : Rows.Agree p Z.old) {x : C3Claim R} {c : Inner.Claim E4}
    (h : Rows.Shows φ σ Z.M x c) : IsClaim φ σ Z.pins.g₁ (Top.onC3 p x) c := by
  obtain ⟨⟨wc, h1, h2⟩, h3, h4, h5⟩ := h
  obtain ⟨-, hM, -, -, -, hc, hk, -⟩ := hZ
  have hh : p.half + 1 = Z.M.kappa := hp.nums.2.2.1
  have hk' : p.kept.map ((shapeOf Z.M [] []).cols.getD · 0) = Z.M.kept := hp.kept.1
  have hl : p.kept.length = Z.M.kept.length := by rw [← hk', List.length_map]
  have hb : Z.M.kept.length ≤ 2 ^ p.half := by
    have := hM.sizes.2.2.2.2.2.2.2.2.2.2.1; rwa [← hh] at this
  refine ⟨⟨?_, fun i hi => ?_⟩, vals_of h3, hc ▸ vals_of h4, h5.symm⟩
  · simp only [resize, List.length_take, List.length_append, List.length_replicate, List.length_map]
    rw [← hk, ← hh, pow_succ]; omega
  rw [← hk, ← hh, pow_succ] at hi
  change _ = Fidelity.vals φ σ (resize _ _) i
  rw [h1, resize, V.vals_take, if_pos (by omega), V.vals_append, V.vals_append, List.length_append,
    List.length_replicate, List.length_map, V.vals_replicate_nil, V.vals_replicate_nil]
  simp only [Rm.onC3, ← hh, Nat.add_sub_cancel]
  by_cases a : i < 2 ^ p.half
  · rw [if_neg (by omega), if_pos (by omega), if_pos a]
  by_cases b : i - 2 ^ p.half < p.kept.length
  · rw [if_pos ⟨by omega, hl ▸ b⟩, if_pos (by omega), if_neg a, V.vals_map φ _ _ _ b, ← hk',
      List.getD_eq_getElem _ _ (by simpa using b), List.getElem_map]
    exact (h2.2 _ (hp.kept.2 _ (List.getElem_mem b))).symm
  · rw [if_neg (by omega), if_neg (by omega)]

theorem wire_of {w : Wire R} {c : Leaving E4} {k : Fin 5} (h : Rows.Leaves φ σ w c k (Z.old.data.rb k) (Z.old.data.cb k)) :
    IsWire φ σ Z.old.data k w c := ⟨h.1, vals_of h.2.1, vals_of h.2.2.1, h.2.2.2.symm⟩

theorem machine_ok {lb : R → ℕ → R} {P G : Type} {Y : Top.Parts R P G} {kw0 kw1 : List (ℕ × ℕ)}
    (T : Tied X φ lb) (hZ : Z.Fits) (hp : Rows.Agree p Z.old) (hW : Rows.Words X Z.M kw0 kw1)
    (y1 : Y.draw = Rows.draw X.O (shapeOf Z.M kw0 kw1)) (y2 : Y.r1 = r1 X.O (shapeOf Z.M kw0 kw1))
    (y3 : Y.link = Link.verify X.O Z.M.n) (y4 : Y.rows = Rows.rows X.O (shapeOf Z.M kw0 kw1) 6) :
    Joint.MachineOk X φ σ p Y Z (machineSteps X φ Z.M) := by
  intro c0 c1 bits sb
  have H : Steps X σ := Transcript.steps
  have hM := hZ.2.1
  have hn := hZ.2.2.2.1
  obtain ⟨n1, n2, n3, n4⟩ : p.gR0 = Z.M.grind ∧ p.lr = Z.M.lr ∧ p.half + 1 = Z.M.kappa ∧
      p.piRows = Z.pins.g₁.logMsg - 1 - Z.pins.n := hp.nums
  have hs : 6 ≤ Z.pins.n ∧ Z.pins.n + 1 ≤ Z.pins.g₁.logMsg ∧ Z.pins.g₁.logMsg - 1 - Z.pins.n ≤ 8 := by
    have := hZ.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> decide
  unfold Top.machine
  rw [y1, y2, y3, y4, n1, n2]
  refine monoT (bindT (H.grind _) fun _ => bindT (t_draw φ H) fun ch => bindT (scopeT_spec (t_r1 φ H ch))
    fun b => bindT (scopeT_spec (Link.leads_xlink (φ := φ) H (Paths.round_claims H) Z.M.n Z.pins.g₁ _ _ _
      (by omega))) fun lo => bindT (scopeT_spec (t_rows φ (sp := 6) (by omega) hM hW (copy_ok hW (weights_ok φ)) ch b _ c0 c1 bits sb))
    fun o => pureT _) ?_
  rintro - m _ _ ⟨_, m1, a0, ch, m2, ⟨l, l1, d1, e1, e2, e3, e4, e5, e6, e7⟩, b, m3, ⟨b1, b2⟩, lo, m4, hl, o, m5,
    ho, rfl, rfl⟩ t r0 r1 hc
  have h11 := hM.sizes.1
  obtain ⟨lo', x1, x2⟩ := hl (fun k => if k < 11 then (valB2 φ σ b).pt k else (valB2 φ σ b).pt Z.M.lr,
    val φ σ b.ll, val φ σ b.nl) ⟨fun k hk => by
      change _ = Fidelity.vals φ σ _ k
      rw [V.vals_append, List.length_take, b1, min_eq_left (by omega), V.vals_take, V.vals_drop]
      dsimp only
      split_ifs with c
      · rfl
      · rw [show k - 11 = 0 by omega]; rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := x2.bases
  obtain ⟨s, s1, s2, s3, s4, w1, w2, w3, s5, s6, s7, s8, s9⟩ := ho _ lo' t e1.1 e1.2 e2 e3 e4 e5 e6
    (fun k hk => (if_pos hk).symm.trans (g1.2 k (by omega)))
    ((if_neg (lt_irrefl _)).symm.trans (g1.2 (Z.M.n + 2) (by omega)))
    (fun k hk => (if_pos hk).symm.trans (g2.2 k (by omega)))
    ((if_neg (lt_irrefl _)).symm.trans (g2.2 Z.M.n (by omega))) g3 g4 (region_of r0) (region_of r1)
    (bits_of hn hc)
  obtain ⟨j1, j2, j3⟩ := Link.leaves_joint p Z.old x2 (by omega) (by omega) (by omega)
    (by rw [← hZ.2.2.2.2.2.2.1, n3])
  have r1' := b2 _ e7
  rw [show Fidelity.vals φ σ ch.eta 0 = _ from e2.2 0 (by omega)] at r1'
  refine ⟨s, ?_, hn ▸ s2 ▸ j1, s3 ▸ j2, ?_, by simp [s5], fun k => ?_⟩
  · change Runs X (Mach.machine 6 Z.M (XLink.xlink Z.pins.n Z.pins.g₁) t) _ _ _ _
    rw [← hn]
    refine Draws.ground T.named a0 d1 l1 ?_
    rw [point_vec l1]
    exact chk e1 (Runs.bind r1' (Runs.bind x1 s1))
  · rw [List.forall₂_map_left_iff]; exact s4.imp fun _ _ h => claim_of hZ hp h
  · rw [s5]; fin_cases k
    exacts [wire_of s6, wire_of s7, wire_of s8, (s9 ▸ j3 :)]

end All

end Aggregate.Iop.Mod.Fidelity.Rows

namespace Aggregate.Iop.Mod.Fidelity.Joint

open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

theorem rows_all : RowsStmt := fun _ _ _ _ φ _ Z T hZ =>
  ⟨fun _ _ _ _ _ _ _ hp hW y1 y2 y3 y4 => Rows.machine_ok T hZ hp hW y1 y2 y3 y4, fun t => by
    change Follows (Mach.machine 6 Z.M (XLink.xlink Z.pins.n Z.pins.g₁) t) _
    rw [← hZ.2.2.2.1]
    exact Rows.fo_machine (sp := 6) φ T.laws T.named hZ.2.1 _ t⟩

end Aggregate.Iop.Mod.Fidelity.Joint
