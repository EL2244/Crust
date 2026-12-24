import MoulinHelped.Adaptive.Proof.SolveMake
import MoulinHelped.Adaptive.Witness.RunsPhase
import MoulinHelped.Adaptive.Witness.Tie.Party
/-! # A key whose shares lie on a line with a chosen slope, in the static game -/
open Common Common.Hop Shared.Gauss MoulinHelped.Correct
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Sharp
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More MoulinHelped.Witness.Keyed MoulinHelped.Witness.Across
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)

theorem lays_up {G : Setup} {α β : Type} {f : α → β} {p : Program Affine α} {m seen₀ seen} {γ γ' : List (Broadcast G)} {a : α} {last : ℕ → β → Prop}
    (hw : walk p m seen₀ γ = some (a, seen, γ')) (h : (p.up f).Lays (m true) last) : ∃ k, last k (f a) := by
  induction p generalizing m seen₀ γ with
  | done b =>
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, -, -⟩ := hw
    exact ⟨_, h⟩
  | fail => simp [walk] at hw
  | step c k ih =>
    rcases γ with _ | ⟨r₀, γ⟩
    · simp [walk] at hw
    obtain ⟨h1, h2⟩ := Adaptive.tagged_results (c.map (·.up)) m ((List.range c.length).map fun j => (r₀.sum j).1) (by simp)
    simp only [Adaptive.results, Adaptive.up_assign] at h1 h2
    exact ih _ hw (by rw [h2]; exact h _ h1)
attribute [local irreducible] keygenProgram Adaptive.keygenProgram in
/-- Each coefficient of the key is a kept value plus a constant. -/
theorem key_cell {G : Setup} {r : Row} {e m seen₀ seen} {γ γ' : List (Broadcast G)} {out} (hm : m true = 5665)
    (hw : walk (keygenProgram r (cell true) e) m seen₀ γ = some (out, seen, γ')) {k : ℕ} (hk : k < 2816) :
    ∃ y : Moulin.Fp, out.shared .key k = cell true (5665 + k) + y • 1 := by
  let _ : Adaptive.Bad := ⟨fun _ => False⟩
  obtain ⟨_, tied, half, bits, h, -, -, e⟩ := lays_up (f := (·.up)) hw (by rw [Adaptive.up_keygen, hm]; exact Adaptive.Patch.lays_making r e)
  obtain ⟨y, hy⟩ := h.1 k (by omega)
  exact ⟨y, ((congrFun (congrFun e .key) k).trans (if_pos hk)).trans hy⟩

/-- The first dealer adds lines through 0 with the slopes D to its polynomials of the kept deal. -/
def tilt (T : Table (trio 1)) (D : Fin (2 ^ 21) → Twin) : Table (trio 1) :=
  fun i j u => if i = p₀ ∧ u = .point true then T i j u + ((trio 1).point j : Twin) • D else T i j u
theorem dealers_three : mk0.dealers = [p₀, p₁, p₂] := by simp only [Task.dealers, Task.holders, Task.parties, trio_on_zero, Fin.sort_univ]; rfl
theorem holders_three (b) : mk0.dealtTo b = [p₀, p₁, p₂] := by
  cases b
  · exact dealers_three
  · simp only [Task.dealtTo, Task.receivers, Task.parties, trio_on_zero, Fin.sort_univ, if_true]; rfl
theorem seeded_three (b) (i : Party (trio 1)) : (mk0.seeded b i).toFinset = univ.erase i := by
  have : mk0.degree b = 1 := by cases b <;> rfl
  rw [Task.seeded, holders_three, dealers_three, ite_self, this]
  revert i; decide
theorem all_seeded (b) (i j : Party (trio 1)) : ¬ mk0.Unseeded b i j := fun h =>
  h.2.2.2 (List.mem_toFinset.1 (seeded_three b i ▸ mem_erase.2 ⟨h.2.2.1, mem_univ _⟩))
theorem nth_tilt (a D : Fin (2 ^ 21) → Twin) (x : Twin) : nth (a + x • D) = nth a + x • nth D := funext fun k => by
  simp only [nth, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp
theorem points_tilt (T D δ) (j : Party (trio 1)) (b : Bool) : mk0.plan.points mk0 j (own' mk0 (tilt T D) δ j) b = mk0.plan.points mk0 j (own' mk0 T δ j) b +
    if b then ((trio 1).point j : Twin) • cut (mk0.plan.count mk0 b) (fun n => nth D (n / mk0.width)) else 0 := by
  have got (i) : (if i = j then (own' mk0 (tilt T D) δ j).curve mk0 j b ((trio 1).point j) else nth (tilt T D i j (.point b))) =
      (if i = j then (own' mk0 T δ j).curve mk0 j b ((trio 1).point j) else nth (T i j (.point b))) +
        if i = p₀ ∧ b then ((trio 1).point j : Twin) • nth D else 0 := by
    by_cases h : i = p₀ ∧ b
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos (And.intro rfl rfl)]
      split_ifs with e
      · subst e
        have l := through_curve (x := (trio 1).point) (s := univ.erase p₀) (trio_point_inj.mono (by simp)) (fun a _ => trio_point_le a) (f := 1) (by decide)
          (fun k => if k = 1 then nth D else 0) ((trio 1).point p₀)
        simp only [curve, sum_range_succ, range_zero, sum_empty, zero_ne_one, if_false, if_true, smul_zero, zero_add, pow_one, through] at l
        simp only [PartyState.curve, own', ownOf, seeded_three, tilt, and_self, if_true, nth_tilt, through, smul_add, sum_add_distrib, l]
      · simp only [tilt, and_self, if_true, nth_tilt]
    · have e (l) : tilt T D i l (.point b) = T i l (.point b) := if_neg fun u => h ⟨u.1, by cases u.2; rfl⟩
      rw [if_neg h, add_zero]
      split_ifs with u
      · subst u; simp only [PartyState.curve, own', ownOf, e]
      · rw [e]
  have mem : j ∈ mk0.dealtTo b := by rw [holders_three]; clear got; revert j; decide
  simp only [Plan.points, if_pos mem, all_seeded, if_false, Plan.outputs]
  funext n
  have s (i) : (own' mk0 (tilt T D) δ j).streams i = (tilt T D j i, tilt T D i j) := rfl
  have s' (i) : (own' mk0 T δ j).streams i = (T j i, T i j) := rfl
  simp only [s, s', got, Pi.add_apply, mul_add, sum_add_distrib]
  cases b
  · simp
  · have one : ∑ i ∈ mk0.dealers.toFinset, ((trio 1).point i : Twin) ^ (n % mk0.width) * (if i = p₀ then ((trio 1).point j : Twin) • nth D else 0) (n / mk0.width) =
        ((trio 1).point j : Twin) * nth D (n / mk0.width) := by
      rw [sum_eq_single_of_mem p₀ (by rw [dealers_three]; decide) fun i _ h => by simp [h]]
      rw [if_pos rfl, show (trio 1).point p₀ = 1 from rfl]; simp
    simp only [cut, and_true, one, if_true, Pi.smul_apply, smul_eq_mul]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp
theorem curve_one (c : ℕ → Vals) (e : ℕ) : curve 1 c e = c 0 + (e : Twin) • c 1 := by simp [curve, sum_range_succ]
theorem avoid {F : Type} [_root_.Field F] (two : (2 : F) ≠ 0) (a b : F) : ∃ d, a + d ≠ 0 ∧ b + d ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and_or, ne_eq, not_not] at h
  rcases h 0 with x | x <;> rcases h 1 with y | y <;> rcases h 2 with z | z <;>
    first | exact one_ne_zero (by linear_combination y - x) | exact two (by linear_combination z - x) | exact one_ne_zero (by linear_combination z - y)
/-- A table with the totals of the key s, whose kept points behind the shares of the key lie on lines with slopes other than 0. -/
theorem tilted (s : Pair) (δ : Row → ℕ → Pair) : ∃ (T : Table (trio 1)) (v : Vals), ¬ Find.Bad mk0 (Find.totals mk0 (own' mk0 T δ)) ∧
    (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sgKey s n) ∧
    mk0.plan.points mk0 p₁ (own' mk0 T δ p₁) true - mk0.plan.points mk0 p₀ (own' mk0 T δ p₀) true = v ∧
    (v 5665).1 = 100 ∧ (∀ k < 2816, (v (5665 + k)).1 ≠ 0) ∧ ∀ k < 1280, (v k).2 ≠ 0 := by
  obtain ⟨T, hb, hT⟩ := make_values shifts (planned _ (trio_ok 1) mk0 mk0_ok rfl) δ (sgKey s) sgKey_ne
  obtain ⟨c, hc⟩ := Find.points_onCurve (trio_ok 1) mk0_ok rfl (agree_ownOf mk0 T (dithOf mk0 δ))
  choose a ha using fun g => avoid (F := Moulin.Fp) (by decide +kernel) (c true 1 (2 * g)).1 (c true 1 (2 * g + 1)).1
  choose a' ha' using fun g => avoid (F := Fq) (by decide +kernel) (c true 1 (2 * g)).2 (c true 1 (2 * g + 1)).2
  let D : Fin (2 ^ 21) → Twin := fun g => (if g.val = 2832 then 100 - (c true 1 5665).1 else a g, a' g)
  let E (b : Bool) : Vals := if b then cut (mk0.plan.count mk0 b) (fun n => nth D (n / mk0.width)) else 0
  have hc' (b j) (hj : j ∈ mk0.dealtTo b) : mk0.plan.points mk0 j (own' mk0 (tilt T D) δ j) b =
      curve mk0.f (fun m => c b m + if m = 0 then 0 else E b) ((trio 1).point j) := by
    rw [points_tilt, show mk0.plan.points mk0 j (own' mk0 T δ j) b = _ from hc b j hj, show mk0.f = 1 from rfl, curve_one, curve_one]
    cases b <;> simp [E, add_assoc]
  have e : Find.totals mk0 (own' mk0 (tilt T D) δ) = Find.totals mk0 (own' mk0 T δ) := by
    rw [Find.totals_eq (trio_ok 1) mk0_ok rfl hc', show Find.totals mk0 (own' mk0 T δ) = _ from Find.totals_eq (trio_ok 1) mk0_ok rfl hc]
    simp
  have w : mk0.width = 2 := by rw [Task.width, dealers_three]; rfl
  have k : mk0.plan.count mk0 true = (13179, 2757) := rfl
  have n (i : ℕ) (h : i < 2 ^ 21) : nth D i = (if i = 2832 then 100 - (c true 1 5665).1 else a i, a' i) := dif_pos h
  have E₁ (i) (h : i < 13179) : (E true i).1 = if i / 2 = 2832 then 100 - (c true 1 5665).1 else a (i / 2) := by
    simp only [E, if_true, cut, k, w]; rw [if_pos h, n _ (by omega)]
  have E₂ (i) (h : i < 2757) : (E true i).2 = a' (i / 2) := by
    simp only [E, if_true, cut, k, w]; rw [if_pos h, n _ (by omega)]
  have f₀ := hc' true p₀ (by rw [holders_three]; decide)
  have f₁ := hc' true p₁ (by rw [holders_three]; decide)
  rw [show mk0.f = 1 from rfl, curve_one] at f₀ f₁
  rw [show (trio 1).point p₀ = 1 from rfl] at f₀
  rw [show (trio 1).point p₁ = 2 from rfl] at f₁
  clear_value E
  have first : ((c true 1 + E true) 5665).1 = 100 := by rw [Pi.add_apply, Prod.fst_add, E₁ _ (by norm_num), if_pos (by norm_num)]; ring
  have half (i : ℕ) : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
  refine ⟨tilt T D, c true 1 + E true, by rw [e]; exact hb, by rw [e]; exact hT, ?_, first, fun i hi => ?_, fun i hi => ?_⟩
  · rw [f₀, f₁]; simp [two_smul]; abel
  · rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [add_zero, first]; decide +kernel
    · rw [Pi.add_apply, Prod.fst_add, E₁ _ (by omega), if_neg (by omega)]
      rcases half (5665 + i) with u | u
      exacts [by have := (ha ((5665 + i) / 2)).1; rwa [← u] at this, by have := (ha ((5665 + i) / 2)).2; rwa [← u] at this]
  · rw [Pi.add_apply, Prod.snd_add, E₂ _ (by omega)]
    rcases half i with u | u
    exacts [by have := (ha' (i / 2)).1; rwa [← u] at this, by have := (ha' (i / 2)).2; rwa [← u] at this]
attribute [local irreducible] keygenProgram in
theorem key_tilted (g : Oracles) (s : Pair) (hs : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ xs, ∃ z : Play (trio 1), ∃ key c, PathN g Play.init xs z ∧ Shares g key s c z.2.1 ∧ (c 1 0).1 = 100 ∧
      (∀ k < 2816, (c 1 k).1 ≠ 0) ∧ ∀ k < 1280, (c 1 k).2 ≠ 0 := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, v, bad, hT, hv, s₀, s₁, s₂⟩ := tilted s δ
  obtain ⟨N, κ, he⟩ := make_early planned mk0 rfl T δ keyR hδ hnonce rfl bad (program_sure_key mk0 0 rfl _ hT)
  have hold : mk0.parties = univ := trio_on_zero
  have hA := agree_ownOf mk0 T (dithOf mk0 δ)
  have hR := replies_true mk0 (own' mk0 T δ) keyR (N := N) fun _ => ⟨rfl, empty_subset _⟩
  have hown (j) := keepOn_eq (G := trio 1) rfl 0 T δ keyR he.long κ j
  have hz : KeyKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) s := key_out (i := p₀) (trio_ok 1) rfl mk0_ok hA hR (he.done _) hs hb hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => hown j
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ⟨p₀, mem_univ _⟩ hs hz
  obtain ⟨c, hc0, tags, hc⟩ := key_shared g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl hs hz
  have hl := key_late_of' (fun _ => wide_zero g) hnf (fun j => ⟨8, by omega, hst j⟩) (fun j => ⟨9, le_rfl, hrep j⟩) hhome
  replace hc := fun j => hc j (by rw [hold]; exact mem_univ _)
  obtain ⟨xs, w, sM, hp, -, -, st, -, -, hfrom⟩ := key_fits_from he hl
  obtain ⟨r₂, out, seen, γ, -, hκ, -, hw, -⟩ := pass_walk _ mk0 _ _ p₀ κ (trio_ok 1) mk0_ok rfl rfl hA hR (he.done _)
  obtain ⟨R, hR'⟩ : ∃ R, firstLate g mk0 univ (keepK T δ keyR N (fun _ => κ) fun _ => 0) (D mk0 T δ keyR N) = R := ⟨_, rfl⟩
  have sh (j) : c 0 + ((trio 1).point j : Twin) • c 1 = shareOf R ((mk0.plan.ended mk0 out r₂).out j (own' mk0 T δ j) +
      Pi.single .pad (padOver j mk0.parties (own' mk0 T δ j).streams .online)) := by
    rw [← curve_one, ← show _ = curve 1 c _ from hc j, hR', show keepK T δ keyR N (fun _ => κ) (fun _ => 0) j = _ from hown j, hκ]
  have slope : c 1 = (c 0 + ((trio 1).point p₁ : Twin) • c 1) - (c 0 + ((trio 1).point p₀ : Twin) • c 1) := by
    rw [show (trio 1).point p₀ = 1 from rfl, show (trio 1).point p₁ = 2 from rfl]; simp [two_smul]
  rw [sh, sh] at slope
  have fst (o : OutputShares) (k) (hk : k < 2944) : (shareOf R o k).1 = (o .key k).1 := by
    simpa only [shareOf, cut, if_pos hk] using congrArg (fun v : Vals => (v k).1) (cut_keyTagged R.sum o)
  have snd (o : OutputShares) (k) (hk : k < 1280) : (shareOf R o k).2 = (o .tieMask k).2 + ((R.sum k).1.valMinAbs : ℤ) + (R.sum k).2 := by
    simpa only [shareOf, cut, if_pos hk] using congrArg (fun v : Vals => (v k).2) (cut_keyTagged R.sum o)
  have low (k) (hk : k < 2816) : (c 1 k).1 = (v (5665 + k)).1 := by
    obtain ⟨y, hy⟩ := key_cell (r := mk0.row) rfl hw hk
    rw [slope, ← hv]
    simp only [Pi.sub_apply, Prod.fst_sub, fst _ k (by omega)]
    simp only [Plan.ended, Pi.add_apply, Plan.eval, hy,
      Pi.single_eq_of_ne (show Output.key ≠ .pad by nofun), Pi.zero_apply, add_zero]
    exact add_sub_add_right_eq_sub (_ : Moulin.Fp) _ _
  have high (k) (hk : k < 1280) : (c 1 k).2 = (v k).2 := by
    rw [slope, ← hv]
    simp only [Pi.sub_apply, Prod.snd_sub, snd _ k hk]
    simp only [Plan.ended, Pi.add_apply, if_true, show mk0.attempts = 0 from rfl, show k < 1301 by omega,
      and_self, Pi.single_eq_of_ne (show Output.tieMask ≠ .pad by nofun), Pi.zero_apply, add_zero, add_sub_add_right_eq_sub]
  refine ⟨xs, _, key, c, hp, ⟨hl.home, ⟨hs, hT0⟩, hc0, tags, fun j v => ⟨fun m => (hfrom _ m).trans (hc j), ?_⟩⟩, (low 0 (by norm_num)).trans s₀,
    fun k hk => low k hk ▸ s₁ k hk, fun k hk => high k hk ▸ s₂ k hk⟩
  rintro rfl
  obtain ⟨v, hv⟩ := st j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  exact ((hfrom _ hv).trans (hc j) : v = _) ▸ hv
end MoulinHelped.Witness.Sharp
