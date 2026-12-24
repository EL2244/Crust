import Moulin.IdealSigner.Proof.Strong.Commit
import Moulin.IdealSigner.Proof.Released.Hidden
/-! # A verdict or a coin that was never shown, and the step from the first simulator to the third -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure val)
open Moulin.Proof.Chain (eCell swapped eMatrix)
open Shared.Gauss.Core (support_fixed highOf)
open Released (Slot Both drop laid Fine joint draws factor late lastUnwritten spareStart val_defer val_le_one lazy_bound mean_draws_at
  coin_misses pure_ind one_le_swapped fixed_mu' fixed_sample)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest
set_option exponentiation.threshold 6000

/-! ## The two verdicts at a fixed hash -/
def Valid (H : Bytes → Out) (k : PK) (m : Bytes) (s : Sig) : Prop := okAt H k m s ∧ weight s.h ≤ 55
def point (H : Bytes → Out) (k : PK) (m : Bytes) (s : Sig) : Bytes := muAt H k m ++ w1Encode (highOf H k s)
variable {g : Fixed} {T : Table}
theorem fixed_accepts (k m s) : fixed g (accepts T.read 55 k m s) = .pure (Valid (seenH g T) k m s) := by
  simp only [accepts, fixed_bind, fixed_verify (read_at g T), fixed_ok, PMF.pure_bind, fixed_pure]; rfl
theorem fixed_recompute (k m s) : fixed g (recompute T.read k m s) =
    .pure (muAt (seenH g T) k m, highOf (seenH g T) k s, sampleInBall (seenH g T s.ct)) := by
  simp only [recompute, fixed_bind, fixed_mu' (read_at g _), read_at, PMF.pure_bind, fixed_pure]; rfl
def WinsAt (H : Bytes → Out) (o : Output × Sig) (key : Option (PK × Vec 6 Fq)) (l : List Entry) : Prop := ∃ k ∈ key,
  (∃ f ∈ o.1.forgery, Valid H k.1 f.1 f.2 ∧ (New .mu l ⟨f.1, muAt H k.1 f.1, f.2.ct⟩ ∨ Valid H k.1 f.1 o.2 ∧ o.2.ct = f.2.ct ∧ o.2 ≠ f.2)) ∨
    ∃ x ∈ o.1.guesses, ValidKey k.1.A k.2 x
theorem fixed_strong (o key l) : fixed g (wins T.read .mu o key l) = .pure (decide (WinsAt (seenH g T) o key l)) := by
  unfold wins WinsAt
  rcases key with _ | ⟨pk, t⟩
  · simp [fixed_pure]; rfl
  · rcases o.1.forgery with _ | ⟨m, s⟩ <;>
      simp [fixed_bind, fixed_pure, fixed_accepts, fixed_mu' (read_at g T), PMF.pure_map] <;> rfl
def FreeAt (H : Bytes → Out) (T : Table) (o : Output × Sig) (key : Option (PK × Vec 6 Fq)) : Prop := ∃ k ∈ key,
  (∃ f ∈ o.1.forgery, (Valid H k.1 f.1 f.2 ∧ T (point H k.1 f.1 f.2) = none) ∨ (Valid H k.1 f.1 o.2 ∧ T (point H k.1 f.1 o.2) = none) ∨
    Valid H k.1 f.1 f.2 ∧ Valid H k.1 f.1 o.2 ∧ o.2.ct = f.2.ct ∧ o.2 ≠ f.2 ∧ highOf H k.1 f.2 = highOf H k.1 o.2) ∨
  ∃ x ∈ o.1.guesses, ValidKey k.1.A k.2 x
theorem free_of (o : Output × Sig) (u : Kept) (h : FreeAt (seenH g u.2.1.2) u.2.1.2 o u.2.1.1.key) : fixed g (free o u) = .pure true := by
  obtain ⟨i, ⟨σ, T⟩, D⟩ := u
  obtain ⟨⟨pk, t⟩, (hk : σ.key = _), h⟩ := h
  obtain ⟨⟨f, gs⟩, s'⟩ := o
  have un (o : Output) : fixed g (lastUnwritten o i.1 (σ, T)) = .pure ((∃ f ∈ o.forgery, Valid (seenH g T) pk f.1 f.2 ∧
      T (point (seenH g T) pk f.1 f.2) = none) ∨ ∃ x ∈ o.guesses, ValidKey pk.A t x) := by
    simp only [lastUnwritten, hk, Option.elim]
    rcases o.forgery with _ | ⟨m, s⟩ <;> simp [fixed_bind, fixed_pure, fixed_accepts, fixed_recompute, point, PMF.pure_map]
    rfl
  simp only [free, selected, select, lastTwin, hk, Option.elim, fixed_bind, un, PMF.pure_bind, fixed_pure]
  rcases f with _ | ⟨m, s⟩
  · simp only [fixed_pure, PMF.pure_bind]
    refine congrArg _ (@decide_eq_true _ (_) (.inl (.inr ?_)))
    rcases h with ⟨_, c, -⟩ | h
    · cases c
    · split_ifs <;> exact h
  simp only [fixed_bind, fixed_accepts, fixed_recompute, PMF.pure_bind, fixed_pure]
  refine congrArg _ (@decide_eq_true _ (_) ?_)
  rcases h with ⟨_, ⟨⟩, h | h | h⟩ | h
  · rw [if_pos (.inl ⟨_, rfl, h⟩)]; exact .inl (.inl ⟨_, rfl, h⟩)
  · split_ifs with c
    · exact .inl (c.imp_right fun ⟨_, c, _⟩ => nomatch c)
    · exact .inl (.inl ⟨_, rfl, h⟩)
  · exact .inr h
  · exact .inl (.inr (by split_ifs <;> exact h))

variable (C : Caps) (G : Both)
theorem hidden_misses {p : PMF (Fp × Bool)} (h : .ofReal 0.393 ≤ mean p fun x => ind (x.2 = false)) {φ : Hidden → ℝ≥0∞}
    (e : ∀ x : Hidden, x.1.2 = false → 1 ≤ φ x) : .ofReal 0.393 ≤ mean (hidden p) φ := by
  simp only [hidden, mean_bind, mean_map]
  refine h.trans (mean_mono _ fun y _ => le_mean _ fun z _ => ?_)
  by_cases c : y.2 = false
  exacts [(ind_le_one _).trans (e (y, z) c), (ind_neg c).trans_le zero_le]
/-- A point is unwritten with chance 0.393, unless it is the pick of a released attempt. -/
theorem Ghost.Inv.spares {g C} {j : Ghost} (I : j.Inv g C) (y : Bytes) :
    .ofReal 0.393 ≤ mean (draws blankHidden j.law j.l) (fun W => ind (j.upper g W y = none)) ∨
    ∃ a k, j.own y = some (a, k) ∧ first (plainH g) (j.vals a) = some k ∧ ∀ e ∈ j.B.opened a, e ∈ j.B.released := by
  have low : ENNReal.ofReal 0.393 ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
  rcases e : j.own y with _ | ⟨a, k⟩
  · exact .inl (low.trans (le_mean _ fun W _ => (ind_pos (by simp [Ghost.upper, dead, e])).ge))
  have m := (I.owned y a k e).1
  obtain ⟨τ, -, f⟩ := I.inside a m
  let φ (x : Hidden) := mean (draws blankHidden j.law j.l) fun W => ind (j.upper g (update W a x) y = none)
  have un (x : Hidden) (h : ¬ (x.1.2 = true ∧ (marks (plainH g) x.2.1 (j.vals a) x.2.2 k).isSome)) : 1 ≤ φ x :=
    le_mean _ fun W _ => (ind_pos (by simp only [Ghost.upper, dead, e, Option.bind_some, update_self, if_neg h]; rfl)).ge
  have no (x : Hidden) (h : x.1.2 = false) : 1 ≤ φ x := un x fun c => by rw [h] at c; exact nomatch c.1
  rw [mean_draws_at _ I.nodup m]
  revert f
  rcases τ.stage with _ | _ | _ | _
  · exact nofun
  · rintro ⟨f, -⟩; rw [f]
    exact .inl (hidden_misses (by rw [joint, mean_bind]; exact le_mean _ fun v _ => coin_misses _ v) no)
  · rintro ⟨f, -⟩; rw [f]; exact .inl (hidden_misses (coin_misses ..) no)
  rintro ⟨⟨v, b⟩, f, rel⟩
  rw [f]
  cases b
  · exact .inl (hidden_misses (by rw [mean_pure]; exact low.trans (ind_pos rfl).ge) no)
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (rel rfl).1
  by_cases c : k = l
  · exact .inr ⟨a, k, rfl, c ▸ hl, (rel rfl).2⟩
  obtain ⟨s, hs⟩ := spared hl c
  refine .inl ?_
  simp only [hidden, mean_bind, mean_map, mean_pure, mean_unif_prod]
  refine le_trans ?_ (mean_mono _ (g := fun z => ind (z = s)) fun z _ => le_mean _ fun u _ => ?_)
  · rw [mean_ind_eq, unif_apply, Fintype.card_bool, ENNReal.le_inv_iff_mul_le, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · by_cases c : z = s
    · exact (ind_le_one _).trans (un ((v, true), z, u) fun d => by rw [c, hs] at d; exact nomatch d.2)
    · exact (ind_neg c).trans_le zero_le
theorem carried_last (o : Output × Sig) (j : Ghost) (I : j.Inv (drop G) C) : fixed (drop G) (bookLast o j.left) true ≤
    factor C j.σ.log.length * mean (j.right (drop G)) (midFin G o) + slack C j.σ.log.length := by
  rw [bookLast, fixed_strong]
  refine pure_le fun ⟨k, hk, w⟩ => le_add_right ?_
  set H := seenH (drop G) j.T with hH
  have fin (W) : ind (FreeAt H (j.upper (drop G) W) o j.σ.key) ≤ midFin G o (j.at (drop G) W) := by
    by_cases c : FreeAt H (j.upper (drop G) W) o j.σ.key
    swap; · exact (ind_neg c).trans_le zero_le
    rw [midFin, lowLast, fixed_map, free_of o _ (by simp only [Ghost.at, I.seen]; exact c), PMF.pure_map,
      show decide (Fine (j.at (drop G) W).1.1.1.1.2) = true from decide_eq_true I.fine]
    exact (ind_le_one _).trans (PMF.pure_apply_self _).ge
  have main : .ofReal 0.393 ≤ mean (j.right (drop G)) (midFin G o) := by
    have low : ENNReal.ofReal 0.393 ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
    rw [mean_right]
    refine le_trans ?_ (mean_mono _ fun W _ => fin W)
    rcases w with ⟨f, hf, ok, w⟩ | w
    swap; · exact low.trans (le_mean _ fun W _ => (ind_pos ⟨k, hk, .inr w⟩).ge)
    have ct {s y a i} (v : Valid H k.1 f.1 s) (e : y = point H k.1 f.1 s) (c : j.own y = some (a, i)) : s.ct = take 48 (j.vals a i) := by
      have := ((ok_iff ..).1 v.1).2
      rw [← mu_eq, show _ ++ _ = y from e.symm, hH, seenH, (I.owned y a i c).2.1] at this; exact this
    rcases I.spares (point H k.1 f.1 f.2) with h | ⟨a, i, own, pick, rel⟩
    · exact h.trans (mean_ind_mono _ fun W _ n => ⟨k, hk, .inl ⟨f, hf, .inl ⟨ok, n⟩⟩⟩)
    rcases w with new | ⟨ok', same, ne⟩
    · obtain ⟨m, -, mu, r, len, at', hmu⟩ := I.owned _ a i own
      obtain ⟨e, he, c⟩ := I.entry a m i pick
      have : muAt H k.1 f.1 = mu := (List.append_inj at' (by rw [mu_eq, len]; exact Shared.Gauss.Core.length_muOf ..)).1
      exact (new e (rel e he) ⟨(hmu e he).trans this.symm, c.trans (ct ok rfl own).symm⟩).elim
    rcases I.spares (point H k.1 f.1 o.2) with h | ⟨a', i', own', pick', -⟩
    · exact h.trans (mean_ind_mono _ fun W _ n => ⟨k, hk, .inl ⟨f, hf, .inr (.inl ⟨ok', n⟩)⟩⟩)
    obtain rfl : a = a' := by_contra fun n => I.apart a (I.owned _ a i own).1 a' (I.owned _ a' i' own').1 n i i'
      ((ct ok rfl own).symm.trans (same.symm.trans (ct ok' rfl own')))
    obtain rfl : i = i' := Option.some.inj (pick.symm.trans pick')
    have := w1Encode_injective (List.append_cancel_left (I.once _ _ _ own own'))
    exact low.trans (le_mean _ fun W _ => (ind_pos ⟨k, hk, .inl ⟨f, hf, .inr (.inr ⟨ok, ok', same, ne, this⟩)⟩⟩).ge)
  have p : ENNReal.ofReal 0.393 ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  rw [← ENNReal.inv_mul_cancel p ENNReal.ofReal_ne_top, factor]
  exact mul_le_mul' (le_mul_of_one_le_right' (one_le_pow₀ one_le_swapped)) main
theorem slack_ne_top (n) : slack C n ≠ ⊤ := by unfold slack; finiteness
theorem booked_le (A : Adversary) : (booked C).chance A ≤
    (factor C 0).toReal * redrawn C true A + (slack C 0 + .ofReal eMatrix).toReal := by
  obtain ⟨p, e, hp⟩ := on_eq A bookStart (bookHost C) bookLast
  obtain ⟨p', e', hp'⟩ := redrawn_eq C true A
  rw [booked, e, e']
  refine lazy_bound (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by norm_num)).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.add_ne_top.2 ⟨slack_ne_top C 0, ENNReal.ofReal_ne_top⟩) fun G => ?_
  rw [hp, hp', midValue, bookStart, spareStart, fixed_map, fixed_map, mean_map, mean_map, ← add_assoc, ← mean_mul, ← mean_add_const]
  have one (o s) : fixed (drop G) (bookLast o s) true ≤ 1 := PMF.coe_le_one _ _
  refine (mean_le_add_bad _ (B := fun y => ¬ Fine y.2.1.1.1.2) (fun _ => val_le_one one _ _) fun y hy f => ?_).trans (add_le_add le_rfl ?_)
  · obtain ⟨u, i, σ, T⟩ := y
    cases support_fixed (E := fun y : Unit × Held => y.2.2 = (State.empty, fun _ => none)) _ (p := simStart real) (fun _ _ _ => rfl) _ hy
    let j : Ghost := ⟨i, .empty, fun _ => none, .empty, [], fun _ => .pure blankHidden, fun _ => none, default⟩
    have := val_defer (h := fun x s => fixed (drop G) (bookHost C x s)) (h' := mid C true G) Ghost.left (Ghost.right (drop G))
      (fun j => factor C j.σ.log.length) (fun j => slack C j.σ.log.length) (Ghost.Inv (drop G) C) one (carried_last C G)
      (fun x => steps C G x) (A ()) j
      ⟨not_not.1 f, sound_empty .., List.nodup_nil, rfl, nofun, fun _ _ _ => nofun, nofun, nofun, nofun, nofun⟩
    have a : j.at (drop G) (fun _ => blankHidden) = ((i, (State.empty, fun _ => none), fun _ => (0, false)), 0, fun _ => none) := rfl
    rwa [mean_right, draws, mean_pure, a] at this
  · simp only [simStart, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure, mean_const]
    rw [mean_unif_prod]; dsimp only; rw [mean_const, mean_ind]
    exact le_of_eq_of_le (congrArg _ (Set.ext fun _ => not_forall)) Proof.Test.matrices
theorem spares : Spares := fun C A v M hQ hv hM ⟨e0, e1, x0, x1⟩ => by
  have s0 := Hop.chance_nonneg (spare C real free) A
  have r0 : 0 ≤ redrawn C true A := Hop.chance_nonneg _ _
  have a := (Proof.Chain.near_le r0 (redrawn_near C A v M hv hM) (unredrawn C A)).trans
    ((pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) x0) (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl e1)) x1) 2).trans
      (Proof.Chain.root_le s0 (by positivity) le_rfl))
  have sw := Proof.Chain.swapped_nonneg
  have f : (factor C 0).toReal ≤ 2.5446 := by
    rw [factor, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal sw]
    exact (mul_le_mul_of_nonneg_left (Proof.Chain.swapped_le ((Nat.sub_le ..).trans (hQ.trans (by norm_num)))) (by norm_num)).trans (by norm_num)
  have d : (slack C 0 + .ofReal eMatrix).toReal ≤ 1 / 2 ^ 199 + 1 / 2 ^ 250 := by
    have c0 : 0 ≤ eCell := by unfold eCell; positivity
    have m0 : 0 ≤ eMatrix := by unfold eMatrix; positivity
    have one : swapped ≤ 1.000001 := by simpa using Proof.Chain.swapped_le (k := 1) (by norm_num)
    have q : (C.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hQ
    rw [ENNReal.toReal_add (slack_ne_top C 0) ENNReal.ofReal_ne_top, slack, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal sw,
      ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal m0, Nat.sub_zero]
    have q' : ((16 * C.attempts : ℕ) : ℝ) ≤ 16 * 2 ^ 60 := by push_cast; linarith
    have : (C.attempts : ℝ) * (swapped * ((16 * C.attempts : ℕ) * eCell) + 16 * ((16 * C.attempts : ℕ) / 2 ^ (8 * 48))) ≤
        2 ^ 60 * (1.000001 * (16 * 2 ^ 60 * eCell) + 16 * (16 * 2 ^ 60 / 2 ^ (8 * 48))) :=
      mul_le_mul q (add_le_add (mul_le_mul one (mul_le_mul_of_nonneg_right q' c0) (mul_nonneg (Nat.cast_nonneg _) c0) (by norm_num))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q' (by positivity)) (by norm_num)))
        (add_nonneg (mul_nonneg sw (mul_nonneg (Nat.cast_nonneg _) c0)) (by positivity)) (by norm_num)
    exact (add_le_add this le_rfl).trans (by norm_num [eCell, eMatrix])
  have t : 2.5446 * (2 ^ 21 * (1 / 2 ^ 4996)) + (1 / 2 ^ 199 + 1 / 2 ^ 250) ≤ (1 / 2 ^ 198 - 1 / 2 ^ 200 : ℝ) := by norm_num
  have := (booked_le C A).trans (add_le_add (mul_le_mul f a r0 (by norm_num)) d)
  unfold late
  generalize (2 ^ 21 * (1 / 2 ^ 4996) : ℝ) = u at *; generalize (1 / 2 ^ 199 + 1 / 2 ^ 250 : ℝ) = u' at *
  generalize (1 / 2 ^ 198 : ℝ) = u'' at *; generalize (1 / 2 ^ 200 : ℝ) = u''' at *
  nlinarith
end Moulin.IdealSigner.Strong
