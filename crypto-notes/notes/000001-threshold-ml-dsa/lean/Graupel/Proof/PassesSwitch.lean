import Graupel.Proof.PassesExact
import Graupel.Proof.PassesRound
open Graupel.Proof.Noise Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Passes
open Classical Graupel.Proof.Noise Graupel.Proof.Noise.Moves
open Graupel.Proof.Rows hiding Name

theorem cuts_zero {n : Noise.Name} {l s d : ℕ} {f : RingSk} {D : Fin d → RingSk} (h : Cuts n l s f D) : Cuts n l s 0 (0 : Fin d → RingSk) :=
  let ⟨a, b, hd, cover, _⟩ := h; ⟨a, b, hd, cover, fun _ _ _ _ => by simp⟩
theorem keyTerm_zero (n : Noise.Name) (d : ℕ) : keyTerm n (0 : Fin d → RingSk) = 0 := funext fun σ => by simp [keyTerm]
theorem gathered_zero (G n s) (c : RingSk × RingSk) (d : ℕ) : gathered G n s c (0 : Fin d → RingSk) = (specials s).prod • c := by simp [gathered]
theorem twin_image (j n) : Twin (.image j n) := fun G ws x r => by
  by_cases h : Exact (ws j)
  · obtain ⟨s, main, kind, l, e, sub, claim, d, D, cuts, -, -⟩ := r
    refine ⟨{ x with c := (specials x.special).prod • (n.map (ws j).c.1, 0), key := 0 }, ⟨s, main, kind, l, e, sub, claim, d, 0,
      by rw [h.2.1, map_zero]; exact cuts_zero cuts, congs_of_eq (gathered_zero ..).symm, (keyTerm_zero ..).symm⟩, fun _ => ?_,
      rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    obtain ⟨v, sharp, c⟩ := h.low s
    refine ⟨l ▸ h.1, smul_zero _, rfl, n.map v, ?_, ?_⟩
    · rw [claim]
      split_ifs with t
      · rwa [map_switch t]
      · exact sharp.image _
    · have := cong_map n.map c
      rw [map_mul, map_pow, map_tp autos_held, ← l, ← e] at this
      simpa only [← nsmul_eq_mul, Prod.smul_fst] using raised this
  · exact ⟨x, r, fun k => absurd k h, .rfl⟩
theorem product_exact {ws : ℕ → Wire} {l e : ℕ} : ∀ t : List (ℕ × ℕ), (∀ j ∈ t.map (·.1) ++ t.map (·.2),
    (ws j).Settled ∧ l ≤ (ws j).level ∧ (ws j).e = e ∧ Exact (ws j)) →
    let c := (t.map fun j => ((ws j.1).c.1 * (ws j.2).c.1, (ws j.1).c.1 * (ws j.2).c.2 + (ws j.1).c.2 * (ws j.2).c.1)).sum
    ∃ V, c.2 = 0 ∧ Sharp (t.foldr (fun j k => ((ws j.1).claim.mul (ws j.2).claim).add k) (.known 0 0)) V ∧
      Cong (chainPrimes.take l) (Rows.tp ^ e * (Rows.tp ^ e * c.1)) V
  | [], _ => ⟨0, rfl, ⟨funext fun σ => (map_zero σ).symm, rfl, rfl, rfl, rfl⟩, cong_of_eq (by simp)⟩
  | j :: t, fit => by
    obtain ⟨V, a, b, c⟩ := product_exact t fun i hi => fit i (by
      simp only [List.map_cons, List.mem_append, List.mem_cons] at hi ⊢; tauto)
    obtain ⟨s1, l1, e1, x1⟩ := fit j.1 (by simp)
    obtain ⟨s2, l2, e2, x2⟩ := fit j.2 (by simp)
    obtain ⟨v1, p1, c1⟩ := x1.low s1
    obtain ⟨v2, p2, c2⟩ := x2.low s2
    refine ⟨v1 * v2 + V, by simp [a, x1.2.1, x2.2.1], (p1.mul p2).add b, ?_⟩
    convert cong_add (cong_mul (cong_mono c1 fun p => take_mono l1) (cong_mono c2 fun p => take_mono l2)) c using 1
    simp only [List.map_cons, List.sum_cons, Prod.fst_add, e1, e2]; ring
theorem twin_product (t n) : Twin (.product t n) := fun G ws x r => by
  by_cases h : ∀ j ∈ t, (ws j.1).c.2 = 0
  · obtain ⟨kind, sub, fit, claim, d, D, cuts, -, -⟩ := r
    have zero : (t.map fun j => (ws j.1).c.2 * (ws j.2).c.2).sum = 0 :=
      List.sum_eq_zero (List.forall_mem_map.2 fun j hj => by rw [h j hj, zero_mul])
    refine ⟨{ x with key := 0, c := (specials x.special).prod • Rows.tp ^ x.e • (t.map fun j => ((ws j.1).c.1 * (ws j.2).c.1,
      (ws j.1).c.1 * (ws j.2).c.2 + (ws j.1).c.2 * (ws j.2).c.1)).sum }, ⟨kind, sub, fit, claim, d, 0, by rw [zero, mul_zero]; exact cuts_zero cuts,
      congs_of_eq (gathered_zero ..).symm, (keyTerm_zero ..).symm⟩, ⟨fun _ => rfl, fun exact => ?_⟩,
      rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
    obtain ⟨V, a, b, c⟩ := product_exact (l := x.level) (e := x.e) t fun j hj => ⟨(fit j hj).1, (fit j hj).2.2.1, (fit j hj).2.2.2.1, by
      rcases List.mem_append.1 hj with hj | hj <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exacts [(exact i hi).1, (exact i hi).2]⟩
    refine ⟨cuts.1.trans (shaped n).1, by simp only [Prod.smul_snd, a, smul_zero], rfl, V, claim ▸ b, ?_⟩
    simpa only [← nsmul_eq_mul, Prod.smul_fst, smul_eq_mul] using raised c
  · exact ⟨x, r, ⟨fun k => absurd k h, fun k => absurd (fun j hj => (k j hj).1.2.1) h⟩, .rfl⟩
def lowered (w : Wire) (d : ℕ) (r c : RingSk × RingSk) : Wire := let top := (dropped w.level d ++ specials w.special).prod
  ⟨w.level - d, 0, w.e, w.sub, c, w.claim.down (dropped w.level d).prod w.e (fun σ => σ r.1 / top) (fun σ => σ r.2 / top)
    (fun σ => w.key σ / top) w.sub, 0⟩
theorem high {w : Wire} {d p : ℕ} (hp : p ∈ dropped w.level d ++ specials w.special) : p ∈ Noise.primes w.level w.special :=
  primes_split w.level d w.special ▸ List.mem_append_right _ hp
theorem down_exact {w : Wire} (h : Exact w) (d : ℕ) :
    ∃ r c, w.c - r = (dropped w.level d ++ specials w.special).prod • c ∧ Low w.e (lowered w d r c) := by
  obtain ⟨low, flat, idle, v, sharp, near⟩ := h
  have pos := prod_pos fun p => high (w := w) (d := d)
  obtain ⟨a, b, ab⟩ := tp_coprime (fun p hp => high (d := d) (List.mem_append_left _ hp)) w.e
  obtain ⟨y, short⟩ := shortened w.e (b * v)
  have same : v - (dropped w.level d).prod * (b * v - Rows.tp ^ w.e * y) = Rows.tp ^ w.e * (a * v + (dropped w.level d).prod * y) := by
    linear_combination -v * ab
  generalize b * v - Rows.tp ^ w.e * y = u, a * v + (dropped w.level d).prod * y = z at short same
  have rest : Cong (Noise.primes w.level w.special) (Rows.tp ^ w.e * (w.c.1 - (specials w.special).prod * z))
      (((dropped w.level d ++ specials w.special).prod : ℕ) * u) := fun p hp => by
    convert near p hp using 1
    rw [List.prod_append, Nat.cast_mul]; linear_combination ((specials w.special).prod : RingSk) * same
  obtain ⟨c, hc⟩ : (((dropped w.level d ++ specials w.special).prod : ℕ) : RingSk) ∣ w.c.1 - (specials w.special).prod * z :=
    (Rows.prod_dvd_iff _ _ (List.nodup_append.1 (primes_split w.level d w.special ▸ primes_nodup low w.special)).2.1
      fun p hp => primes_prime (high hp)).2 fun p hp => by
        have one := tp_coprime (ps := [p]) (by simpa using high hp) w.e
        rw [List.prod_singleton] at one
        exact one.symm.dvd_of_dvd_mul_left ((dvd_sub_left ((Nat.cast_dvd_cast (List.dvd_prod hp)).mul_right u)).1 (rest p (high hp)))
  have centre (σ : Emb) : 1 / ((dropped w.level d).prod : ℕ) * w.claim.a σ - σ Rows.tp ^ w.e *
      (σ ((specials w.special).prod * z) / ((dropped w.level d ++ specials w.special).prod : ℕ)) = σ u := by
    have := congrArg σ same
    rw [List.prod_append] at pos ⊢
    have a : ((dropped w.level d).prod : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right pos).ne'
    have b : ((specials w.special).prod : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left pos).ne'
    simp only [sharp.a, map_sub, map_mul, map_pow, map_natCast, Nat.cast_mul] at this ⊢
    field_simp
    linear_combination this
  refine ⟨((specials w.special).prod * z, 0), (c, 0), Prod.ext (hc.trans (nsmul_eq_mul ..).symm) (by simp [flat]),
    ⟨(Nat.sub_le ..).trans low, rfl, rfl, u, ⟨funext centre, ?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩,
    fun σ => (congrArg norm (centre σ)).trans_le (short σ)⟩
  iterate 4 (funext σ; simp [lowered, Claim.down, Claim.scale, sharp.b, sharp.g, sharp.e, sharp.f2, idle])
  have hp : p ∈ chainPrimes.take (w.level - d) := primes_zero _ ▸ hp
  refine (top_coprime (s := w.special) low d hp).dvd_of_dvd_mul_left ?_
  convert rest p (primes_split w.level d w.special ▸ List.mem_append_left _ hp) using 1
  simp only [lowered, hc, specials_zero]; push_cast; ring
theorem down_any (w : Wire) (d : ℕ) : ∃ r c, w.c - r = (dropped w.level d ++ specials w.special).prod • c ∧ ∀ σ : Emb,
    ‖(lowered w d r c).claim.a σ‖ ≤ ‖w.claim.a σ‖ / (dropped w.level d).prod + 760 * ‖σ Rows.tp‖ ^ w.e ∧
      ‖(lowered w d r c).claim.b σ‖ ≤ ‖w.claim.b σ‖ / (dropped w.level d).prod + 760 * ‖σ Rows.tp‖ ^ w.e := by
  have pos := prod_pos fun p => high (w := w) (d := d)
  obtain ⟨r1, ⟨c1, e1⟩, s1⟩ := rounded _ w.c.1 pos
  obtain ⟨r2, ⟨c2, e2⟩, s2⟩ := rounded _ w.c.2 pos
  have part {r : RingSk} (σ : Emb) (s : ‖σ r‖ ≤ 760 * ((dropped w.level d ++ specials w.special).prod : ℕ)) (a : ℂ) :
      ‖1 / ((dropped w.level d).prod : ℕ) * a - σ Rows.tp ^ w.e * (σ r / ((dropped w.level d ++ specials w.special).prod : ℕ))‖ ≤
        ‖a‖ / (dropped w.level d).prod + 760 * ‖σ Rows.tp‖ ^ w.e := by
    refine (norm_sub_le ..).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
    · rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.2 pos)).2 s) (by positivity)
  refine ⟨(r1, r2), (c1, c2), Prod.ext (e1.trans (nsmul_eq_mul ..).symm) (e2.trans (nsmul_eq_mul ..).symm),
    fun σ => ⟨part σ (s1 σ) _, ?_⟩⟩
  simp only [lowered, Claim.down, Claim.scale, Pi.mul_apply]
  split_ifs
  · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
    exact le_add_of_nonneg_right (by positivity)
  · exact part σ (s2 σ) _
theorem twin_down (j e l d) : Twin (.down j e l d) := fun G ws x ⟨he, hl, hd, _, _, _, _, hx⟩ => by
  subst he hl hx
  have made {r c : RingSk × RingSk} (e : (ws j).c - r = (dropped (ws j).level d ++ specials (ws j).special).prod • c) :
      (Step.down j (ws j).e (ws j).level d).Runs G ws (lowered (ws j) d r c) :=
    ⟨rfl, rfl, hd, r, c, congs_of_part e, congs_of_eq e.symm, rfl⟩
  by_cases h : Exact (ws j)
  · obtain ⟨r, c, part, low⟩ := down_exact h d
    refine ⟨_, made part, ⟨fun σ => ⟨(low.2 σ).trans (le_add_of_nonneg_left (by positivity)), ?_⟩, fun _ => low⟩,
      rfl, rfl, rfl, rfl, id, rfl, rfl⟩
    rw [low.1.2.2.2.choose_spec.1.b, Pi.zero_apply, norm_zero]; positivity
  · obtain ⟨r, c, part, small⟩ := down_any (ws j) d
    exact ⟨_, made part, ⟨small, fun k => absurd k h⟩, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
end Graupel.Proof.Passes
