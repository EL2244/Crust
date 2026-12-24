import SeedEngine.Witness.ProgramPlainOk
import SeedEngine.Proof.HonestRefusal
import SeedEngine.Proof.HonestIdeal
import SeedEngine.Proof.HonestFigures
import SeedEngine.Proof.Game.Top

/-! # An honest batch with a link, folds and a test that can fail

The first of the two plain programs tests a note of party 0, which is 1 if the padded term of this party at the sum place lies under
`2¹³`. So each plan for it is refused on some replies. If party 0 is honest, its padded term is uniform, and the batch passes but
for a chance under 1/1000, in the real world and in the ideal world. -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Common Setting Sizes Proof.Honest
open scoped ENNReal

variable (Z : Sizes)

/-- A plan with any known streams and private values. -/
def plan (known : (G Z).Table) (x : Fin Z.N → ZMod 2) : (G Z).Plan where
  prog := first Z
  known := known
  lasting _ _ := some (0, 0)
  priv := x
  salt _ := 0
  name ν := (ν, none)
  source _ b := (0, b)
  first _ y := y
  entry _ _ _ := 0
  rule _ _ m := ∑ j, m j
  write _ m := Fintype.equivFin _ m
  lead := 0

variable {Z}

theorem plan_fits (known x w) : (plan Z known x).Fits (profile (parse Z) w) where
  parse _ _ := rfl
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ _ _ := rfl
  shared s l v y k := by cases k; exact ⟨Subring.zero_mem _, 0, by simp, by simp, by simp⟩
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

/-- On all streams some padded terms make the test fail. -/
theorem plan_refused (known x t) : ∃ a, (plan Z known x).Refused t a := by
  have two : 1 < Z.N := by have := Z.many; have := Z.one; omega
  let o : Fin Z.N := ⟨1, two⟩
  have o0 : o ≠ 0 := fun k => by simpa [o] using congrArg Fin.val k
  let h := (plan Z known x).hand t
  let S : ZMod q := ∑ j, (first Z).privately j ((first Z).own j h (x j)) 0 ((first Z).early j (Program.held j t)) .total +
    (first Z).summed h 0 .total
  let d : Fin Z.N → (G Z).Replies := fun j => update 0 .total (if j = o then S else 0)
  let a : (G Z).Replies := fun y => match y with
    | .total => ∑ j, if j ∈ (univ : Finset (Fin Z.N)) then cut (d j .total) else 0
    | .void => (1 : ZMod 2)
    | y => (first Z).truth h x 0 y
  have b (e e' : (G Z).Replies) : (first Z).before 1 e = (first Z).before 1 e' := funext fun y => by cases y <;> rfl
  refine ⟨a, .inl ⟨1, le_rfl, by show 1 ≤ 5; decide, ⟨d, fun j y k => ?_, fun y hy => ?_⟩, ?_⟩⟩
  · by_cases e : y = .total
    · subst e
      exact absurd ⟨⟨_, _, _, _, _, _, rfl, rfl⟩, mem_univ _⟩ k
    · exact update_of_ne e _ _
  · cases y with
    | gate => exact absurd hy (by show ¬ 2 ≤ 1; decide)
    | shown => exact absurd hy (by show ¬ 3 ≤ 1; decide)
    | total =>
      refine ⟨?_, rfl⟩
      have : ∑ j, d j .total = S := by simp [d]
      refine this.trans ?_
      show _ + Kind.pr _ ((first Z).linear _ 1 none h ((first Z).before 1 0)) =
        _ + Kind.pr _ ((first Z).linear _ 1 none h ((first Z).before 1 _))
      rw [b 0]
      rfl
    | void =>
      show (1 : ZMod 2) = if ZMod.val (n := q) (d 0 .total) < 2 ^ 13 then 1 else 0
      simp [d, o0.symm]
    | tag => exact congrArg (fun e => Kind.pr _ ((first Z).form _ 1 none h e - (first Z).masked .tag none h)) (b 0 _)
    | _ => rfl
  · show ¬ (1 : ZMod 2) = 0
    decide

/-- The tie holds on replies of honest code, so a refusal is a note 1. -/
theorem void_of_refused {known x t a} (h : (plan Z known x).Refused t a) : a .void ≠ (0 : ZMod 2) := by
  rcases h with ⟨r, one, -, -, no⟩ | ⟨fl, -, no⟩
  · exact fun e => no ((if_pos (Nat.lt_succ_of_le one)).trans e)
  · obtain ⟨d, -, hd⟩ := follows_iff.1 fl
    have st : (first Z).Stands ((plan Z known x).hand t) x ((first Z).inView a) 0 := fun p value r => by
      have := (hd p ((first_shape (Z := Z) 2).places p).2).other (fun _ _ k => by cases r.symm.trans k)
        fun _ _ _ _ _ k => by cases r.symm.trans k
      exact (if_pos (by simp only [Program.target, r])).trans this
    have e₁ (i : Fin 23) := wire_stands (P := first Z) (p := Place.digit i) (r := 2) Z.bit_exact st rfl (by decide : 1 < 2)
    have e₂ : (first Z).num ((plan Z known x).hand t) ((first Z).inView a) 0 () =
        number (Modulus.large 9).weight ((Modulus.large 9).preimage (pieces (·.R) (Program.held (G := G Z) 0 t))) :=
      congrArg (number gammaWeight) (funext fun i => Proof.Game.Errors.decide_up (G := G Z) (e₁ i))
    refine absurd (funext fun ⟨⟨⟩, ⟨⟩⟩ => (first_gap _ _).trans ?_) no
    erw [e₂, (Proof.largeFits 9).onto, ZMod.natCast_zmod_val]
    exact sub_self _

/-- **The chance of a refusal** is at most `2¹³ / q` if party 0 is honest. -/
theorem plan_refusal (h0 : 0 ∉ Z.corrupt) (known x w) : (plan Z known x).refusal (profile (parse Z) w) ≤ 2 ^ 13 / q := by
  obtain ⟨l, hl⟩ : ∃ l, l ∉ insert 0 Z.corrupt := by
    refine exists_mem_notMem_of_card_lt_card (s := insert 0 Z.corrupt) (t := univ) ?_ |>.imp fun _ k => k.2
    have := card_insert_le 0 Z.corrupt
    have := (card_le_card Z.within).trans_eq Z.plus.2
    have := Z.many
    have := Z.one
    rw [card_univ, Fintype.card_fin]
    omega
  rw [mem_insert, not_or] at hl
  refine refusal_le (E := fun hid rid => ZMod.val (n := q)
    (paddedOf (plan Z known x) hid (plan Z known x).salt ⟨rid, []⟩ 0 0 (.prog .total)) < 2 ^ 13) (fun hid r hr k => ?_) fun rid => ?_
  · obtain ⟨u, b, e⟩ := first_note (p := plan Z known x) (x := Place.void) (Z.setting_ok _) (first_shape w) (plan_fits known x w)
      rfl rfl r hr
    by_contra n
    exact void_of_refused k (e.trans (if_neg n))
  · refine (padded_uniform (p := plan Z known x) (v := ⟨rid, []⟩) (y := .prog .total) h0 hl.2 (Fin.pos_iff_ne_zero.2 hl.1) nofun rfl
      (mem_univ _) (mem_univ _) fun v => ind (ZMod.val (n := q) v < 2 ^ 13)).le.trans ?_
    refine (mean_unif_set {v : ZMod q | v.val < 2 ^ 13} (2 ^ 13) ?_).trans (le_of_eq ?_)
    · refine (Set.encard_le_encard_of_injOn (f := ZMod.val) (t := Set.Iio (2 ^ 13)) (fun _ k => k) (ZMod.val_injective q).injOn).trans ?_
      rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, card_range]
    · rw [← Nat.card_eq_fintype_card, Nat.card_zmod]
      norm_num

theorem three (f : (G Z).Rg → ℝ) {b : ℝ} (h : ∀ c, f c ≤ b) : ∑ c, f c ≤ 3 * b := by
  have : (univ : Finset (G Z).Rg) = {.two, .odd (), .more ()} := by ext c; cases c <;> simp
  rw [this, sum_insert (by simp), sum_pair (by simp)]
  linarith [h .two, h (.odd ()), h (.more ())]

theorem inv_residues (c : (G Z).Rg) : 1 / (residues ((G Z).ring c).Λ : ℝ) ≤ 1 / 2 ^ 252 :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Z.setting_sizes _).2.2.2.2.2 c)

theorem blocks_le (c : (G Z).Rg) : ((first Z).blocks c).length ≤ 6 := ((first_shape (Z := Z) 2).blocks c).1

theorem node_le : (first Z).nodeChance ≤ .ofReal (1 / 2 ^ 243) := by
  have each (c : (G Z).Rg) : (((first Z).blocks c).length : ℝ≥0∞) * (15 / residues ((G Z).ring c).Λ) =
      .ofReal (((first Z).blocks c).length * (15 * (1 / residues ((G Z).ring c).Λ))) := by
    rw [mul_one_div, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast (Proof.Game.residues_mem _).1)]
    simp
  rw [Program.nodeChance, sum_congr rfl fun c _ => each c, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ((three _ (b := 6 * (15 * (1 / 2 ^ 252))) fun c => ?_).trans (by norm_num))
  have := inv_residues c
  have : (((first Z).blocks c).length : ℝ) ≤ 6 := by exact_mod_cast blocks_le c
  gcongr

theorem calls_le (known x) : (plan Z known x).calls ≤ 2 ^ 26 := by
  have a : Fintype.card ((s : (G Z).S) × (G Z).Las s) ≤ 4 := by
    refine (Fintype.card_le_of_surjective (fun i : Fin 4 => (⟨![.bit, .res, .tag, .word] i, ()⟩ : (s : Row4) × Unit)) ?_).trans_eq
      (Fintype.card_fin 4)
    rintro ⟨_ | _ | _ | _, ⟨⟩⟩
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have b : Fintype.card Place ≤ 30 := by
    refine (Fintype.card_le_of_surjective (Sum.elim Place.digit
      (![.bit, .product, .gate, .shown, .total, .void, .tag] : Fin 7 → Place)) ?_).trans_eq (by simp)
    rintro (i | _ | _ | _ | _ | _ | _ | _)
    exacts [⟨.inl i, rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inr 2, rfl⟩, ⟨.inr 3, rfl⟩, ⟨.inr 4, rfl⟩, ⟨.inr 5, rfl⟩, ⟨.inr 6, rfl⟩]
  have c : (first Z).last ≤ 12 := by
    have : (first Z).height ≤ 6 := Finset.sup_le fun c _ => blocks_le c
    have : (first Z).depth = 5 := rfl
    rw [Program.last_eq_closing rfl]
    unfold Program.closing
    split_ifs <;> omega
  have n : Fintype.card (Fin Z.N) ≤ 255 := (Fintype.card_fin _).trans_le Z.few
  change 2 + Fintype.card ((s : (G Z).S) × (G Z).Las s) + Fintype.card (Fin Z.N) * (4 + Fintype.card Place) +
    ((first Z).last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 10)) ≤ _
  rw [show parts 10 = 55 from rfl]
  calc _ ≤ 2 + 4 + 255 * (4 + 30) + (12 + 1) * ((255 + 1) * (2 + 255 * 55)) := by gcongr
    _ ≤ _ := by norm_num

theorem link_le (n : Names) : (Z.setting n).perLink ≤ 1 / 2 ^ 190 := by
  have odd : residues FieldF = q ^ 11 := residues_galoisField q 11
  exact (Proof.perLink _).1 ⟨residues_galoisField 2 256, ⟨(), ⟨rfl, odd⟩, fun _ => rfl⟩, rfl, (Z.setting_sizes n).2.2.2.1,
    (Z.setting_sizes n).2.2.2.2.1⟩

set_option exponentiation.threshold 600 in
theorem bound_le {n : ℕ} (hn : n ≤ 2 ^ 26) :
    bound (profile (parse Z) (Z.N + 1)) ⟨n, n, n, n, 1⟩ (2 ^ 252) 1 ≤ 1 / 2 ^ 189 := by
  have few := Z.few
  have a : Counts.calls ⟨n, n, n, n, 1⟩ (G Z) ≤ 2 ^ 40 := by
    change n + (2 + (Fintype.card (Fin Z.N) + 1) * parts 10) * n ≤ _
    rw [Fintype.card_fin, show parts 10 = 55 from rfl]
    calc _ ≤ 2 ^ 26 + (2 + (255 + 1) * 55) * 2 ^ 26 := by gcongr
      _ ≤ _ := by norm_num
  have b : Counts.all ⟨n, n, n, n, 1⟩ (profile (parse Z) (Z.N + 1)) ≤ 2 ^ 49 :=
    calc _ = (1 + (Z.N + 1)) * Counts.calls ⟨n, n, n, n, 1⟩ (G Z) + n := rfl
      _ ≤ (1 + (255 + 1)) * 2 ^ 40 + 2 ^ 26 := by gcongr
      _ ≤ _ := by norm_num
  have a' : (Counts.calls ⟨n, n, n, n, 1⟩ (G Z) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast a
  have b' : (Counts.all ⟨n, n, n, n, 1⟩ (profile (parse Z) (Z.N + 1)) : ℝ) ≤ 2 ^ 49 := by exact_mod_cast b
  have n' : (n : ℝ) ≤ 2 ^ 26 := by exact_mod_cast hn
  have c : (profile (parse Z) (Z.N + 1)).perCall ≤ 14 * (3 * (1 / 2 ^ 252)) :=
    mul_le_mul_of_nonneg_left (three _ inv_residues) (by norm_num)
  have c' := Proof.Game.perCall_nonneg (X := profile (parse Z) (Z.N + 1))
  have d : (G Z).perLink ≤ 1 / 2 ^ 190 := link_le _
  unfold bound
  rw [(Z.setting_sizes _).2.2.2.1, (Z.setting_sizes _).2.2.2.2.1, Nat.cast_pow 2 512, Nat.cast_pow 2 256, Nat.cast_pow 2 252,
    Nat.cast_ofNat, Nat.cast_one, one_mul, one_mul]
  refine le_trans (b := 3 * (2 ^ 49 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 26 * (1 / 2 ^ 256 + 1 / 2 ^ 252) + 2 ^ 40 * (14 * (3 * (1 / 2 ^ 252))) +
    1 / 2 ^ 190) (by gcongr) (by norm_num)

/-- **The batch passes but for a chance under 1/1000,** in both worlds, for any known streams and private values, if party 0 is
honest. The program has a link and folds, and on all streams some replies of honest code are refused. -/
theorem first_passes (h0 : 0 ∉ Z.corrupt) (known x) :
    let X := profile (parse Z) (Z.N + 1)
    let p := plan Z known x
    p.prog.Linked ∧ p.prog.Folds .two ∧ p.Fits X ∧ (∀ t, ∃ a, p.Refused t a) ∧ p.refusal X ≤ 2 ^ 13 / q ∧
      mean ((real X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) < 1 / 1000 ∧
      ∃ M, X.Ok M ∧ mean ((ideal X M).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) < 1 / 1000 := by
  intro X p
  obtain ⟨ok, M, hX⟩ := plain_ok Z
  have no := plan_refusal h0 known x (Z.N + 1)
  have all : p.prog.nodeChance + p.refusal X + .ofReal (1 / 2 ^ 189) < 1 / 1000 := by
    have e : (2 ^ 13 / q : ℝ≥0∞) = .ofReal (2 ^ 13 / 8380417) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp [q]
    have e' : (1 / 1000 : ℝ≥0∞) = .ofReal (1 / 1000) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    refine (add_le_add_left (add_le_add node_le (no.trans_eq e)) _).trans_lt ?_
    rw [e', ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  refine ⟨singleton_nonempty _, nofun, plan_fits .., plan_refused _ _, no,
    ((passesMostly _ ok X _ p (first_good Z _) (plan_fits ..)).trans le_self_add).trans_lt all, M, hX, ?_⟩
  exact ((passesIdeal_of Proof.Game.realizes _ ok X M hX (2 ^ 252) 1 Nat.one_le_two_pow (fun c _ => (Z.setting_sizes _).2.2.2.2.2 c)
    (.inl rfl) p (plan_fits ..)).trans (add_le_add_right (ENNReal.ofReal_le_ofReal (bound_le (calls_le ..))) _)).trans_lt all

end SeedEngine.Witness.Pair
