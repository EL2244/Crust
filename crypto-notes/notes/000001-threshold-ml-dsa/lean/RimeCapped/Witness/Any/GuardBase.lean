import RimeCapped.Witness.Any.Asked
import RimeCapped.Witness.GuardBase
/-! # All oracles in one table: short masks are rare, and no two points meet -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
open scoped ENNReal
set_option exponentiation.threshold 2048
variable {G : Sharing} {α β : Type} {D : Draws G}

variable (D) in
def laws : (z : Point G) → PMF (Ans D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr c) => c.law
theorem pr_onH (p : Code D Prop) : Pr (onH p) = (mean (lawWith (ro (laws D)) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Pr, law_eq_lazy, onH, aside, lazy_aside, lazy_eq_lawWith, ← mean_ind_true, mean_map]
  congr 3
  · congr 2; funext z; rcases z with _ | _ | _ <;> rfl
  · funext z; rcases z with _ | _ <;> rfl
/-- Answers that extend a table, on the points that it holds. -/
def Ora.over (T : Tab (Ans D)) : Ora D :=
  ⟨fun y => (T (.inl y)).getD 0, fun c => (T (cell c)).getD (c.law D).support_nonempty.some, fun i l x => (T (secret (.tag i l x))).getD 0,
    fun i l x => (T (secret (.mask i l x))).getD 0, {z | T z ≠ none}⟩
theorem over_gives {T : Tab (Ans D)} {z v} (k : T z = some v) : (Ora.over T).gives z v := by
  rcases z with y | c | _ | ⟨i, l, x⟩ | ⟨i, l, x⟩
  · show v = (T (.inl y)).getD 0; rw [k]; rfl
  · show v = (T (cell c)).getD _; rw [k]; rfl
  · trivial
  · show v = (T (secret (.tag i l x))).getD 0; rw [k]; rfl
  · show v = (T (secret (.mask i l x))).getD 0; rw [k]; rfl
theorem over_fits {T : Tab (Ans D)} (g : Grows (laws D) (fun _ => none) T) : (Ora.over T).Fits := fun c => by
  show (T (cell c)).getD _ ∈ _
  rcases k : T (cell c) with _ | v
  · exact Set.Nonempty.some_mem _
  · exact (g.2 _ v k).resolve_left nofun
variable {h : Host D} {𝒜 : Input G → Lead D α} {E : View G α → Prop}
/-- An event that needs a bad table has at most the chance of a bad table. -/
theorem odds_le_bad {Bad : Tab (Ans D) → Prop} {δ : ℝ} (h0 : 0 ≤ δ)
    (bad : mean (lawWith (ro (laws D)) (watch h 𝒜 fun v => pure (E v)) fun _ => none) (fun r => ind (Bad r.2)) ≤ .ofReal δ)
    (k : ∀ T, (Ora.over T).Fits → ¬ Bad T → ∀ v, Ends (.over T) h 𝒜 v → ¬ E v) : odds D h 𝒜 (fun v => pure (E v)) ≤ δ := by
  rw [odds_eq, pr_onH]
  refine ENNReal.toReal_le_of_le_ofReal h0 ((mean_ind_mono _ fun r m t => by_contra fun n => ?_).trans bad)
  obtain ⟨v, e, c⟩ := can_watch (O := .over r.2) ((can_of_ro m).2.mono fun z v k => ⟨over_gives k, by simp [Ora.over, k]⟩)
  exact k r.2 (over_fits (can_of_ro m).1) n v e (can_pure.1 c ▸ t)
theorem half_pow (n : ℕ) : (1 / 2 ^ n : ℝ≥0∞) = .ofReal (1 / 2 ^ n) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem half_mono {a b : ℕ} (k : a ≤ b) : (1 / 2 ^ b : ℝ≥0∞) ≤ 1 / 2 ^ a := ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two k) _

/-! ## Short masks -/
theorem card_masked : Fintype.card Masked = (2 ^ 20) ^ (5 * 256) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem mean_all {n : ℕ} [Fintype β] [Nonempty β] (S : Finset β) :
    mean (unif (Fin n → β)) (fun m => ind (∀ p, m p ∈ S)) ≤ (#S ^ n : ℕ) / (Fintype.card β ^ n : ℕ) := by
  have := mean_unif_set {m : Fin n → β | ∀ p, m p ∈ S} (#S ^ n) (by
    rw [show {m : Fin n → β | ∀ p, m p ∈ S} = ((Fintype.piFinset fun _ => S : Finset (Fin n → β)) : Set _) from Set.ext fun m => by simp,
      Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin])
  rwa [Fintype.card_fun, Fintype.card_fin] at this
theorem half_all {n k : ℕ} [Fintype β] [Nonempty β] (S : Finset β) (hk : 0 < k) (hS : #S ≤ k) (c : Fintype.card β = k * 2) :
    mean (unif (Fin n → β)) (fun m => ind (∀ p, m p ∈ S)) ≤ 1 / 2 ^ n := by
  refine (mean_all S).trans ((ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.pow_le_pow_left hS n)) _).trans_eq ?_)
  rw [c, mul_pow, Nat.cast_mul, Nat.cast_pow 2, Nat.cast_ofNat,
    ← ENNReal.mul_div_mul_left 1 (2 ^ n) (c := (k ^ n : ℕ)) (Nat.cast_ne_zero.2 (Nat.pow_pos hk).ne') (ENNReal.natCast_ne_top _), mul_one]
theorem near_zero (N b : ℕ) [NeZero N] : ∃ S : Finset (ZMod N), #S ≤ 2 * b + 1 ∧ ∀ x : ZMod N, x.valMinAbs.natAbs ≤ b → x ∈ S := by
  refine ⟨univ.filter (·.valMinAbs.natAbs ≤ b), ?_, fun x h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  refine (card_le_card_of_injOn (t := Icc (-b : ℤ) b) ZMod.valMinAbs (fun x hx => ?_) fun x _ y _ e => ZMod.injective_valMinAbs e).trans ?_
  · have := (mem_filter.1 hx).2
    exact mem_coe.2 (mem_Icc.2 (by omega))
  · rw [Int.card_Icc]; omega
theorem mean_short : mean (unif Masked) (fun m => ind (reach m ≤ 2 ^ 17)) ≤ 1 / 2 ^ (5 * 256) := by
  obtain ⟨S, hS, mem⟩ := near_zero (2 ^ 20) (2 ^ 17)
  exact (mean_ind_mono _ fun m _ hm p => mem _ (size_le_iff.1 hm p)).trans
    (half_all (k := 2 ^ 19) S (by norm_num) (hS.trans (by norm_num)) (ZMod.card _))
theorem big_masked : 2 ^ 256 ≤ Fintype.card Masked := by
  rw [card_masked]
  exact (Nat.pow_le_pow_right two_pos (show 256 ≤ 5 * 256 by norm_num)).trans (Nat.pow_le_pow_left (show 2 ≤ 2 ^ 20 by norm_num) _)
/-- No mask that was read is short. -/
def Long (O : Ora D) : Prop := ∀ i l x, secret (.mask i l x) ∈ O.dom → 2 ^ 17 < reach (O.mask i l x)
def short : (z : Point G) → Ans D z → Prop | .inr (.inr (.mask ..)), v => reach v ≤ 2 ^ 17 | _, _ => False
theorem odds_rare (calls : (watch h 𝒜 fun v => pure (E v)).Calls (fun _ => true) (2 ^ 36))
    (k : ∀ O : Ora D, O.Fits → Long O → ∀ v, Ends O h 𝒜 v → ¬ E v) : odds D h 𝒜 (fun v => pure (E v)) ≤ 1 / 2 ^ 1200 := by
  refine odds_le_bad (Bad := fun T => ∃ z v, T z = some v ∧ short z v) (by positivity) ?_ fun T f n => k _ f fun i l x m => ?_
  · refine (ro_rare (laws D) (ε := 1 / 2 ^ (5 * 256)) (fun z => ?_) _ calls.law _).trans ?_
    · have none {z} : mean (laws D z) (fun _ => ind False) ≤ 1 / 2 ^ (5 * 256) := by rw [mean_const, ind_neg id]; exact zero_le
      rcases z with _ | _ | _ | _ | _
      exacts [none, none, none, none, mean_short]
    · rw [ind_neg (by simp), zero_add, half_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 m
    rw [← show v = _ from over_gives e]
    exact not_le.1 fun c => n ⟨_, v, e, c⟩

/-! ## Points that meet -/
/-- The values that must not meet. Each other point is marked by itself. -/
inductive Mark (G : Sharing) | bytes (y : Bytes) | digest (d : Dig) | tag (t : Tag) | mask (m : Masked) | self (z : Point G)
def mark : (z : Point G) → Ans D z → Mark G
  | .inl _, v => .bytes (take 64 v)
  | .inr (.inl (.view3 ..)), v | .inr (.inl (.tag ..)), v | .inr (.inl (.mask ..)), v => .digest v
  | .inr (.inr (.tag ..)), v => .tag v | .inr (.inr (.mask ..)), v => .mask v
  | z, _ => .self z
theorem mark_self {z x : Point G} {w : Ans D z} (e : .self x = mark z w) : x = z := by
  rcases z with _ | c | _ | _ | _
  · cases e
  · cases c <;> cases e <;> rfl
  all_goals cases e
  rfl
theorem mean_point [Fintype α] [Nonempty α] (f : α → β) (inj : Injective f) (y) (big : 2 ^ 256 ≤ Fintype.card α) :
    mean (unif α) (fun v => ind (f v = y)) ≤ 1 / 2 ^ 256 := by
  refine (mean_unif_set {v | f v = y} 1 (Set.encard_le_one_iff.2 fun _ _ a b => inj (a.trans b.symm))).trans ?_
  rw [Nat.cast_one]
  exact ENNReal.div_le_div_left (by exact_mod_cast big) _
theorem mean_mark (x z : Point G) (w : Ans D z) (ne : x ≠ z) : mean (laws D x) (fun v => ind (mark x v = mark z w)) ≤ 1 / 2 ^ 256 := by
  have self : mean (laws D x) (fun _ => ind (.self x = mark z w)) ≤ 1 / 2 ^ 256 := by rw [mean_const, ind_neg (mt mark_self ne)]; exact zero_le
  have dig : mean (unif Dig) (fun v => ind (.digest v = mark z w)) ≤ 1 / 2 ^ 256 :=
    (mean_dig _ (fun _ _ => Mark.digest.inj) _).trans (half_mono (by norm_num))
  rcases x with _ | c | _ | _ | _
  · refine (mean_take_set 64 (by norm_num) {y | .bytes y = mark z w} 1
      (Set.encard_le_one_iff.2 fun _ _ a b => Mark.bytes.inj (a.trans b.symm))).trans ?_
    rw [Nat.cast_one]; exact half_mono (by norm_num)
  · cases c
    exacts [self, self, self, self, self, self, self, self, dig, dig, dig]
  · exact self
  · exact mean_point _ (fun _ _ => Mark.tag.inj) _ (by simp)
  · exact mean_point _ (fun _ _ => Mark.mask.inj) _ big_masked
/-- The value that O gives at a point. -/
def Ora.val (O : Ora D) : (z : Point G) → Ans D z | .inl y => O.H y | .inr z => O.fixed z
/-- No two points that were read meet. -/
def Distinct (O : Ora D) : Prop := ∀ z ∈ O.dom, ∀ z' ∈ O.dom, mark z (O.val z) = mark z' (O.val z') → z = z'
theorem mark_val {O : Ora D} {z v} (k : O.gives z v) : mark z (O.val z) = mark z v := by
  rcases z with _ | _ | _ | _ | _
  exacts [congrArg _ k.symm, congrArg _ k.symm, rfl, congrArg _ k.symm, congrArg _ k.symm]
theorem odds_apart (calls : (watch h 𝒜 fun v => pure (E v)).Calls (fun _ => true) (2 ^ 36))
    (k : ∀ O : Ora D, O.Fits → Distinct O → ∀ v, Ends O h 𝒜 v → ¬ E v) : odds D h 𝒜 (fun v => pure (E v)) ≤ 1 / 2 ^ 180 := by
  refine odds_le_bad (Bad := fun T => ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ mark z v = mark z' v') (by positivity) ?_
    fun T f n => k _ f fun z m z' m' e => by_contra fun ne => ?_
  · refine (ro_birthday (laws D) mark mean_mark _ calls.law (fun _ => none) (s₀ := 0) (by simp [Tab.size, Tab.dom])).trans ?_
    rw [ind_neg (by simp), zero_add, Nat.cast_zero, zero_add, half_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · obtain ⟨v, a⟩ := Option.ne_none_iff_exists'.1 m
    obtain ⟨v', a'⟩ := Option.ne_none_iff_exists'.1 m'
    exact n ⟨z, z', v, v', ne, a, a', (mark_val (over_gives a)).symm.trans (e.trans (mark_val (over_gives a')))⟩
namespace Distinct
variable {O : Ora D} (d : Distinct O)
include d
theorem hash {y y'} (m : .inl y ∈ O.dom) (m' : .inl y' ∈ O.dom) (e : take 64 (O.H y) = take 64 (O.H y')) : y = y' :=
  Sum.inl.inj (d _ m _ m' (congrArg Mark.bytes e))
theorem view {a b c a' b' c'} (m : cell (.view3 a b c) ∈ O.dom) (m' : cell (.view3 a' b' c') ∈ O.dom)
    (e : O.C (.view3 a b c) = O.C (.view3 a' b' c')) : b = b' ∧ c = c' := by
  cases d _ m _ m' (congrArg Mark.digest e); exact ⟨rfl, rfl⟩
/-- Equal tags from i to l were read on one view. -/
theorem tags {vw vw' i l} (m : TagRead O vw i l) (m' : TagRead O vw' i l) (e : O.tagOf vw i l = O.tagOf vw' i l) : vw = vw' := by
  have := Keyed.tag.inj (Sum.inr.inj (Sum.inr.inj (d _ m.2 _ m'.2 (congrArg Mark.tag e))))
  cases d _ m.1 _ m'.1 (congrArg Mark.digest this.2.2); rfl
/-- Equal masks of one pair were read on one view. -/
theorem masks {vw vw' j j' ct ct' c c' i l} (m : cell (.mask vw j ct c) ∈ O.dom) (m' : cell (.mask vw' j' ct' c') ∈ O.dom)
    (k : secret (.mask i l (O.C (.mask vw j ct c))) ∈ O.dom) (k' : secret (.mask i l (O.C (.mask vw' j' ct' c'))) ∈ O.dom)
    (e : O.mask i l (O.C (.mask vw j ct c)) = O.mask i l (O.C (.mask vw' j' ct' c'))) : vw = vw' := by
  have := Keyed.mask.inj (Sum.inr.inj (Sum.inr.inj (d _ k _ k' (congrArg Mark.mask e))))
  cases d _ m _ m' (congrArg Mark.digest this.2.2); rfl
end Distinct
end RimeCapped.Any.Wit
