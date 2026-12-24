import Aggregate.Flat3.Witness.Opening
import Aggregate.Registered.Proof.OpenShape
import Aggregate.Registered.Proof.TreesRounds
open Aggregate.Iop.Fields

/-! # The registered form: honest data pass the zerocheck and the opening -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner
open Aggregate.Flat (cat)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K)

/-- Let all slots meet the circuit, and let both claims be true. Then some prover passes each round with a chance above
2^-27, and ends on the true claim. -/
def BooleanLive : Prop := ∀ (E : Type) [Field E] [Algebra K E] [Fintype E] [CharP E 2] (Y : E) (n s lo : ℕ) (w : ℕ → W)
  (l : Link E) (p₁ : ℕ → E) (v₁ : E) (Z : ℕ → ℕ → W) (R : PointClaim E → Prop), LinearIndependent K ![1, Y] → s ≤ 2 ^ n →
  (∀ i j, 2 ^ 13 ≤ j → Z i j = 0) → OnBlock n l Z → Sampled n p₁ v₁ Z →
  (∀ j < 2 ^ n, ((bool8 Y s w).inSlot j).check (Z j)) →
  (∀ zo q, R ⟨drop lo zo, drop 13 q, cat lo zo q, BoolProof.zh n Z zo q⟩) →
  ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R (boolean Y n s lo w l p₁ v₁)
/-- Let both words commit tables, the first not zero, and let all four claims be true. Then some prover passes each
round of the opening with a chance above 2^-27. -/
def OpenLive : Prop := ∀ (E : Type) [Field E] [Algebra K E] [Fintype E] [CharP E 2] (c : Coins E), c.Ok →
  3 < Fintype.card E → ∀ y ∈ c.classes, (∀ g ∈ y.pow, g ≤ 26) → ∀ s ≤ 2 ^ y.n, ∀ (a b f₁ f₂ : Tab K) (o : PointClaim E) (p : ℕ → E) (v : E)
  (k r : OnEntries E) (ws : ℕ → ℕ → ℕ → E), On y.t₁.group (range (y.cols s)) a → a ≠ 0 →
  On y.t₂.group (range (2 ^ y.t₂.kappa)) b → Commits Fields.cm y.t₁.group (range (y.cols s)) a f₁ →
  Commits Fields.cm y.t₂.group (range (2 ^ y.t₂.kappa)) b f₂ → (∀ x t, ws 1 x t = algebraMap K E (f₁ x t)) →
  (∀ x t, ws 2 x t = algebraMap K E (f₂ x t)) → o.Holds Fields.β y.t₁.group a → y.Sampled₂ p v (y.entry b) →
  k.Holds (y.n + 6) (y.entry b) → r.Holds (y.n + 6) (y.entry b) →
  ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (fun _ => True) ((y.opening s o p v k r).tree ws)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2]
section
open Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
variable {Y : E} {n s : ℕ} {w : ℕ → W} {Z : ℕ → ℕ → W}
theorem closing_passes (hY : LinearIndependent K ![1, Y]) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : s ≤ 2 ^ n) (lo : ℕ)
    (l : Link E) (p₁ : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) {R : PointClaim E → Prop}
    (hR : ∀ q, R ⟨drop lo zo, drop 13 q, cat lo zo q, zh n Z zo q⟩) : ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R
    (closing Y n s lo w l p₁ z rt zo zt zy (fun k => fT (bool8 Y s w) n Z ((bool8 Y s w).lag z) zo zt zy k.castSucc)
      (cbT (bool8 Y s w) n Z ((bool8 Y s w).lag z) rt zo)
      ![mT n Z (Bool8.linkWeight 10 l) zo, mT n Z ((bool8 Y s w).sampleWeight (drop n p₁)) zo]) := by
  have hB := bool8_ok s w hY
  set B := bool8 Y s w
  refine nd_all slim0 slim1 fun a => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => a 6 * Bool8.linkWeight 10 l p + a 5 * B.sampleWeight (drop n p₁) p
  have hk : AffOn (Set.Iio 19) kn :=
    ((aff_link (by norm_num) l).const_mul _).add ((aff_sample B _).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) 0 (a 5)
    (Bool8.linkWeight 10 l) 0 (B.sampleWeight (drop n p₁))
  simp only [zero_mul, add_zero] at tot
  exact Flat.Zero.ending_passes hk (fun q x => by rw [mv_eq Y s w hs, mul_add]; rfl) slim0 slim1 hR tot

theorem booleanLive : BooleanLive := by
  intro E _ _ _ _ Y n s lo w l p₁ v₁ Z R hY hs hZ c₀ c₁ hc hR
  have close := fun z rt zo zt zy => closing_passes (w := w) hY hZ hs lo l p₁ z rt zo zt zy (hR zo)
  rw [onBlock_iff] at c₀
  rw [sampled_iff Y s w] at c₁
  unfold boolean
  set B := bool8 Y s w
  refine nd_all slim0 slim1 fun r => ?_
  obtain ⟨gs, hgs⟩ := Flat.Zero.skip_true (bool8_ok s w hY) hc (point r)
  refine nd_send gs (nd_all slim0 slim1 fun zu => Flat.Zero.middle_passes slim0 slim1
    (qh_ok n Z ![zu.2 0, zu.2 1, 0] l.pl p₁ 0 (Bool8.linkWeight 10 l) (B.sampleWeight (drop n p₁)) 0) (hgs _) ?_
    (fun zo => ![mT n Z (Bool8.linkWeight 10 l) zo, mT n Z (B.sampleWeight (drop n p₁)) zo]) (fun zo => ?_)
    fun _ _ _ => close _ _ _ _ _)
  · rw [qh_total, c₀, c₁]
    show _ = zu.2 0 * _ + zu.2 1 * _ + 0 * _
    rw [zero_mul, add_zero]
  · show zu.2 0 * _ * _ + zu.2 1 * _ * _ + 0 * _ * _ = _
    rw [zero_mul, zero_mul, add_zero]
    rfl

end

open Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Open.Live
open Aggregate.Flat3 (Word' check_bind ground_bind pass_le rounds_of_bind row_flat)
attribute [local irreducible] Compressed.chance

/-- The word holds the table `T`, and the claim on it is true. -/
def True' (A : Word' E) (word : ℕ → ℕ → E) (T : ℕ → E) : Prop := AffOn (Set.Iio A.code.n) A.w ∧ Sized A.code.n T ∧
  A.h = Open.val A.code.n A.w T ∧ ∀ x < A.code.N, A.fold (word x) = enc A.code.n T (Open.pts E Fields.cm x)

variable (hQ : (1 / 2 ^ 27 : ℚ) < 1 - 3 / (Fintype.card E : ℚ))
include hQ

theorem switched_live {S : Type} {R : S → Prop} (t : Table) (hk1 : 1 ≤ t.kappa) {ids : Finset ℕ}
    (hids : ids ⊆ range (2 ^ t.kappa)) {a f : Tab K} (ha : On t.group ids a) (hf : Commits Fields.cm t.group ids a f)
    {word : ℕ → ℕ → E} (hw : ∀ x j, word x j = algebraMap K E (f x j)) (pr pc : ℕ → E) {k : Word' E × E → Prot S}
    (hk : ∀ A x T, A.code = t.code → True' A word T → (a ≠ 0 → T ≠ 0) → ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R (k (A, x))) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R
      ((switched Fields.β t ids pr pc (slices Fields.β t.code.n t.kappa pr pc a)).bind k) := by
  refine draw_live (by norm_num) hQ _ fun ch => ?_
  show ¬ Doomed _ _ ((Prot.bind _ _).bind k)
  have aw := aff_ringWeight (t.code.n + t.kappa) ch (Open.mix t.code.n pr fun b => pc (b - t.code.n))
  rw [bind_assoc', ← doomed_then (by norm_num) _ _ _ _ 0, Nat.sub_add_cancel hk1, ringClaim_slices, ← val_mix aw 0]
  refine rounds_live (by norm_num) hQ _ aw _ _ 0 0 _ (fun u hu => by simp [flat, not_lt.2 hu]) fun pt' x _ _ hz =>
    hk (leftBy t ids pr pc ch _ pt') x _ rfl ⟨aff_mix aw _ pt', sized_foldAll _ _ _ _, rfl, fun r hr => ?_⟩
      fun h0 => hz (flat_ne_zero (g := t.group) hids ha h0)
  exact (sum_congr rfl fun col _ => by rw [hw]; rfl).trans (row_flat (g := t.group) hids ha hf pt' hr)

theorem joined_live {κ : ℚ} {t₀ t₁ : Table} {lv rest g gs} (ok : OpeningOk (Fintype.card E) κ t₀ t₁ (lv :: rest) (g :: gs))
    {A G : Word' E} (eA : A.code = t₀.code) (eG : G.code = t₁.code) {ws : ℕ → ℕ → ℕ → E} {T T' : ℕ → E}
    (hA : True' A (ws 1) T) (hG : True' G (ws 2) T') (h0 : T ≠ 0) (zj : E) (hs' : ∀ a ∈ g :: gs, a ≤ 26) :
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (fun _ => True) ((joined Fields.cm 1 2 3 (g :: gs) (lv :: rest) A G zj).tree ws) := by
  obtain ⟨⟨-, -, c₀, c₁, hn⟩, -, hg, hf1, hf, -, -, -, -, hnext⟩ := ok
  rw [← eA] at c₀ hn hf hnext
  rw [← eG] at c₁ hn
  set n := A.code.n
  let U (u : ℕ) : E := if u < 2 ^ n then T u else T' (u - 2 ^ n)
  have hU : Sized (n + 1) U := fun u hu => by
    have := Nat.pow_le_pow_right two_pos hn
    rw [pow_succ] at hu
    exact (if_neg (by omega)).trans (hG.2.1 _ (by omega))
  have low : ∀ u < 2 ^ n, U u = T u := fun u hu => if_pos hu
  have high : (fun u => U (u + 2 ^ n)) = T' := funext fun u => by simp [U]
  have U0 : U ≠ 0 := fun e => h0 (funext fun u => by
    by_cases hu : u < 2 ^ n
    · exact (low u hu).symm.trans (congrFun e u)
    · exact hA.2.1 u (not_lt.1 hu))
  have hs : n + 1 - lv.fold + lv.fold = n + 1 := Nat.sub_add_cancel hf
  let nw (x j : ℕ) := enc (n + 1 - lv.fold) (fun k => U (k + 2 ^ (n + 1 - lv.fold) * j)) (Open.pts E Fields.cm x)
  refine nd_send (nw, ()) (draw_live (by norm_num) hQ _ fun zd => ?_)
  refine nd_send (Open.val (n + 1) (oodTerm (n + 1) zd 1) U) ?_
  show ¬ Doomed _ _ ((Iop.after (ground g _ ret) _).tree (Function.update ws 3 nw))
  rw [Local.tree_after, ground_bind]
  refine nd_ground (by omega) Set.univ (by norm_num) (by rw [chance_univ, mul_one]; exact slim_pass (hs' g List.mem_cons_self)) fun d _ => ?_
  show ¬ Doomed _ _ ((Iop.after (Flat3.bind _ _ _ 0) _).tree _)
  have haff := aff_joined (cm := Fields.cm) hn hA.1 hG.1 zj zd d
  have gap := gap_joined hn hA.1 hG.1 zj zd d cantor_ok c₀.2.2.2.2.2.1 c₁.2.2.2.2.2.1 (ws 1) (ws 2)
    (Open.val (n + 1) (oodTerm (n + 1) zd 1) U) U
  rw [high, Live.val_congr _ low, ← hA.2.2.1, ← hG.2.2.1, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
    sum_eq_zero fun i _ => by
      rw [hA.2.2.2 _ (d.1.1 i).2, show enc n U _ = enc n T _ from sum_congr rfl fun u hu => by rw [low u (mem_range.1 hu)],
        CharTwo.add_self_eq_zero, mul_zero],
    sum_eq_zero fun i _ => by rw [hG.2.2.2 _ (d.1.2 i).2, CharTwo.add_self_eq_zero, mul_zero]] at gap
  simp only [mul_zero, add_zero] at gap
  rw [Local.tree_after, Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
    ← CharTwo.add_eq_zero.1 gap, ← val_mix haff 0]
  refine mt (rounds_of_bind (by norm_num) _ _ _ 0 0) ?_
  have := rounds_live (R := fun _ : PUnit => True) (by norm_num) hQ (n + 1 - lv.fold) haff
  refine (by simpa only [hs] using this _ lv.fold 0 0 U : _ → _ → _) hU fun pt' _ _ hb hz => ?_
  rw [Local.tree_after, check_bind]
  refine nd_check ⟨fun e => (hb n (by omega) (by omega)).2 (CharTwo.add_eq_zero.1 e).symm,
    fun b h1 h2 => (hb b h1 (by omega)).1⟩ ?_
  exact Flat3.boundaries_live cantor_ok (by norm_num) hQ gs rest 3 _ _ (foldAll _ lv.fold pt' U) hnext
    (fun a ha => pass_le ((hs' a (List.mem_cons_of_mem _ ha)).trans (by norm_num)) ▸ slim_pass (hs' a (List.mem_cons_of_mem _ ha))) (aff_mix haff _ pt') (sized_foldAll _ _ _ _) (hz U0) rfl
    fun x _ => by rw [Function.update_self]; exact (enc_foldAll _ _ _ _ _).symm
omit hQ

theorem openLive : OpenLive := by
  intro E _ _ _ _ c h h3 y hy hp s hs a b f₁ f₂ o p v k r ws ha h0 hb hf₁ hf₂ w₁ w₂ ho c₀ c₁ c₂
  have hQ : (1 / 2 ^ 27 : ℚ) < 1 - 3 / (Fintype.card E : ℚ) := by simpa using slim_lt h3 le_rfl
  obtain ⟨lv, rest, g, gs, e, e', ok⟩ := Coins.shape h hy
  obtain ⟨-, -, hl, h2, -⟩ := h.2 y hy
  rw [Sys.opening, e, e', openingOf, Local.tree_after]
  generalize hcs : (![_, _, _] : Fin 3 → Claim E) = cs
  have all : ∀ t, claimVal Fields.β y.t₂.group (padNine cs t) b = (padNine cs t).val := fun t => by
    unfold padNine
    split
    · subst hcs
      obtain ⟨t, -⟩ := t
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by dsimp only at *; omega
      · refine (y.claim_iff h2 b _ _ _ _).2 (Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_) c₀)
        rw [← word_bits, mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _
      exacts [(y.claim_iff h2 b _ _ _ _).2 c₁, (y.claim_iff h2 b _ _ _ _).2 c₂]
    · simp [claimVal]
  refine nd_send (slices Fields.β y.t₁.code.n y.t₁.kappa o.prow o.pcol a) ?_
  show ¬ Doomed _ _ (Prot.bind (check _ _) _)
  rw [check_bind, bind_assoc']
  refine nd_check ((point_holds _ y.t₁.group o a).1 ho) (switched_live hQ _ ok.1.1
    (range_subset_range.2 (y.cols_le hl hs)) ha hf₁ w₁ _ _ fun A u T eA hA hT => ?_)
  have hw := aff_alignW y.t₂.group (padNine cs) u
  set m := 6 + y.t₂.kappa + y.t₂.code.n
  have start : ∑ t : Fin 3, u ^ t.val * (cs t).val = Open.val (0 + m)
      (fun r => alignW y.t₂.group (padNine cs) u (Open.mix (0 + m) r 0))
      (fun v => if v < 2 ^ m then bitsTab E Fields.β y.t₂.kappa b v else 0) := by
    rw [zero_add, ← val_nine]
    refine Eq.trans ?_ (val_mix hw 0 _).symm
    refine Eq.trans ?_ (Live.val_congr _ (T' := bitsTab E Fields.β y.t₂.kappa b) fun v hv => if_pos hv).symm
    exact (sum_congr rfl fun t _ => by rw [all]).trans (val_align _ y.t₂.group _ u b).symm
  rw [bind_assoc']
  show ¬ Doomed _ _ (Prot.bind (Flat3.bind 0 m (∑ t : Fin 3, u ^ t.val * (cs t).val) 0) _)
  rw [start]
  refine mt (rounds_of_bind (by norm_num) _ _ _ 0 0) (rounds_live (by norm_num) hQ 0 hw _ _ 0 0 _
    (fun v hv => if_neg (by rw [zero_add] at hv; omega)) fun pt _ _ _ _ => ?_)
  refine nd_send (slices Fields.β y.t₂.code.n y.t₂.kappa (drop (6 + y.t₂.kappa) pt) (drop 6 pt) b) ?_
  show ¬ Doomed _ _ (Prot.bind (check _ _) _)
  rw [check_bind, Prot.map, bind_assoc']
  refine nd_check ?_ (switched_live hQ _ ok.1.2.1 Subset.rfl hb hf₂ w₂ _ _ fun G zj T' eG hG _ =>
    joined_live hQ ok eA eG hA hG (hT h0) zj (e' ▸ hp))
  dsimp only
  rw [val_zero, ext_foldAll, align_nine]
  refine congrArg _ (Eq.trans ?_ (ext_bitsTab _ y.t₂.group b pt))
  exact sum_congr rfl fun v hv => congrArg _ (if_pos (mem_range.1 hv))

/-- Controls on the numbers. One bit less of grinding at any boundary before the last misses the target, and the columns that the first
level leaves out lie above both tables. -/
theorem lines_tight : ∀ x ∈ [(2 ^ 256, (1 / 2 ^ 203 : ℚ), classes3), (2 ^ 192, 1 / 2 ^ 142, classes1)], ∀ y ∈ x.2.2,
    (∀ l ∈ List.range y.levels.length, ¬ OpeningOk x.1 x.2.1 y.t₁ y.t₂ y.levels (y.pow.modify l (· - 1))) ∧
    ∀ lv ∈ y.levels.head?, y.width 1 0 3 * 2 ^ (y.first.n + 1 - lv.fold) = 2 ^ y.first.n + 2 ^ y.second.n := by
  decide +kernel

end Aggregate.Registered
