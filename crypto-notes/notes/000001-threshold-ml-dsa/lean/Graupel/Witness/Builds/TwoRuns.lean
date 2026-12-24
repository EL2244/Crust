import Graupel.Witness.Builds.Rounding
/-! # Graupel: two runs of the circuit that divide in different ways -/
noncomputable section
namespace GraupelTwoRuns
open Graupel Graupel.Proof Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Shapes (strict strict_eq all_of_worst Loose)
set_option maxRecDepth 100000
def moved (o : Wire) (e : ℕ) (δ : RingSk) : Wire :=
  { o with c := o.c + (δ, 0), claim := { o.claim with a := fun σ => o.claim.a σ + σ Rows.tp ^ e * σ δ } }
theorem top_ne (l d s : ℕ) : (((dropped l d ++ specials s).prod : ℕ) : ℂ) ≠ 0 := by
  have all : ∀ p ∈ chainPrimes, p ≠ 0 := by decide +kernel
  refine Nat.cast_ne_zero.2 (List.prod_ne_zero fun h => ?_)
  rcases List.mem_append.1 h with h | h
  · exact all 0 (List.mem_of_mem_take (List.mem_of_mem_drop h)) rfl
  · exact all 0 (List.mem_of_mem_drop (List.mem_of_mem_take h)) rfl
/-- A division may drop any part of the right class: each shift of the result is a result too. -/
theorem down_any {G : Ground} {ws : ℕ → Wire} {o : Wire} {x e l d : ℕ} (δ : RingSk)
    (h : (Step.down x e l d).Runs G ws o) : (Step.down x e l d).Runs G ws (moved o e δ) ∧ o.e = e := by
  obtain ⟨h1, h2, h3, r, c, a, b, rfl⟩ := h
  refine ⟨⟨h1, h2, h3, r - (dropped l d ++ specials (ws x).special).prod • (δ, 0), c + (δ, 0), ?_, ?_, ?_⟩, rfl⟩
  · have k (p) (hp : p ∈ dropped l d ++ specials (ws x).special) (y : RingSk) :
        (p : RingSk) ∣ (dropped l d ++ specials (ws x).special).prod • y := by
      rw [nsmul_eq_mul]
      exact Dvd.dvd.mul_right (Nat.cast_dvd_cast (List.dvd_prod hp)) y
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have := (a.1 p hp).add (k p hp δ)
      convert this using 1
      simp only [Prod.fst_sub, Prod.smul_fst]; abel
    · have := a.2 p hp
      convert this using 1
      simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero]
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have := b.1 p hp
      convert this using 1
      simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add, smul_add]; abel
    · have := b.2 p hp
      convert this using 1
      simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_add, smul_add]; abel
  · have ne := top_ne l d (ws x).special
    simp only [moved, Claim.down, Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero, Prod.fst_sub, Prod.smul_fst]
    congr 2
    funext σ
    rw [map_sub, map_nsmul, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ ne]
    ring
theorem runs_congr {G : Ground} {ws ws' : ℕ → Wire} {o : Wire} {t : Step} (h : t.Runs G ws o)
    (same : ∀ j ∈ t.inputs, ws' j = ws j) : t.Runs G ws' o := by
  cases t with
  | absorb x a => have := same x (by simp [Step.inputs]); simpa only [Step.Runs, this] using h
  | seed | sbar => exact h
  | sum t k => exact Loose.congr (G := G) (t := .sum t k) h same
  | image x n => exact Loose.congr (G := G) (t := .image x n) h same
  | product t n => exact Loose.congr (G := G) (t := .product t n) h same
  | extend x => exact Loose.congr (G := G) (t := .extend x) h same
  | down x e l d => exact Loose.congr (G := G) (t := .down x e l d) h same
  | raise x k => exact Loose.congr (G := G) (t := .raise x k) h same
  | widen x k => exact Loose.congr (G := G) (t := .widen x k) h same
  | fold x => exact Loose.congr (G := G) (t := .fold x) h same
  | cover x => exact Loose.congr (G := G) (t := .cover x) h same
/-- Step i covers wire j, step j divides, and no other step reads i or j. -/
def fitsAt (j i n : ℕ) (t : Step) : Bool :=
  (bif n.beq i then (match t with | .cover x => x.beq j | _ => false) else t.inputs.all fun x => !(x.beq i) && !(x.beq j)) &&
  (bif n.beq j then (match t with | .down .. => true | _ => false) else true)
def walk (j i : ℕ) (P : Program) : ℕ → Bool := P.rec (fun n => i.blt n) fun t _ rest n =>
  fitsAt j i n t && strict (n + 1) rest
theorem walk_sound {j i : ℕ} : ∀ (P : Program) n, walk j i P n = true → i < n + P.length ∧ ∀ m : Fin P.length, fitsAt j i (n + m) P[m] = true
  | [], n, h => ⟨by simpa [walk] using h, fun m => m.elim0⟩
  | t :: P, n, h => by
    have h : fitsAt j i n t = true ∧ walk j i P (n + 1) = true := by simpa only [walk, strict_eq, Bool.and_eq_true] using h
    obtain ⟨a, b⟩ := walk_sound P (n + 1) h.2
    refine ⟨by simp only [List.length_cons]; omega, fun m => ?_⟩
    refine Fin.cases h.1 (fun m => ?_) m
    simpa [add_assoc, add_comm 1] using b m
def others : List ℕ := [outputs.x 0, outputs.x 1, outputs.holder] ++ (List.finRange 7).map outputs.heads ++
  (List.finRange 6).map fun k => outputs.u k.succ
def lone (E : Env) : Bool := strict (outputs.u 0) fun i => strict (i - 1) fun j => j.blt i &&
  others.all (fun x => !(x.beq i) && !(x.beq j)) && walk j i (program E.C E.α) 0
theorem lone_u : ∀ E, lone E = true := all_of_worst (by decide +kernel)
open Function
theorem nb {x y : ℕ} : x.beq y = false ↔ x ≠ y := by rw [← Bool.not_eq_true, Nat.beq_eq]
attribute [local irreducible] outputs program sample
def wider (o : Wire) (δ : RingSk) : Wire :=
  { o with c := o.c + (δ, 0), claim := { o.claim with e := fun σ => o.claim.e σ + ‖σ Rows.tp ^ 4 * σ δ‖ } }
def shifted (ws : ℕ → Wire) (j i : ℕ) (δ : RingSk) : ℕ → Wire := update (update ws j (moved (ws j) 4 δ)) i (wider (ws i) δ)
theorem off {ws j i δ} (x : ℕ) (a : x ≠ i) (b : x ≠ j) : shifted ws j i δ x = ws x := by
  rw [shifted, update_of_ne a, update_of_ne b]
theorem ati {ws j i δ} : shifted ws j i δ i = wider (ws i) δ := by rw [shifted, update_self]
theorem shift {G : Ground} {P : Program} {ws : ℕ → Wire} {j i : ℕ} (δ : RingSk) (lt : j < i) (w : walk j i P 0 = true)
    (runs : Runs G P ws) (four : (ws i).e = 4) : Runs G P (shifted ws j i δ) := by
  obtain ⟨hi, fit⟩ := walk_sound P 0 w
  simp only [zero_add] at hi fit
  have atj : shifted ws j i δ j = moved (ws j) 4 δ := by rw [shifted, update_of_ne lt.ne, update_self]
  have cov : P[(⟨i, hi⟩ : Fin P.length)] = .cover j := by
    have := fit ⟨i, hi⟩
    generalize P[(⟨i, hi⟩ : Fin P.length)] = t at this
    cases t <;> simp_all [fitsAt]
  have ri : (Step.cover j).Runs G ws (ws i) := cov ▸ (runs ⟨i, hi⟩).2
  obtain ⟨h1, h2, h3⟩ := ri
  have l : (ws i).level = (ws j).level := (congrArg Wire.level h1).trans rfl
  have s : (ws i).special = (ws j).special := (congrArg Wire.special h1).trans rfl
  have e : (ws i).e = (ws j).e := (congrArg Wire.e h1).trans rfl
  have u : (ws i).sub = (ws j).sub := (congrArg Wire.sub h1).trans rfl
  have c : (ws i).c = (ws j).c := (congrArg Wire.c h1).trans rfl
  intro m
  refine ⟨(runs m).1, ?_⟩
  by_cases em : m.val = i
  · obtain rfl : m = ⟨i, hi⟩ := Fin.ext em
    rw [cov]
    show (Step.cover j).Runs G _ (shifted ws j i δ i)
    rw [ati]
    refine ⟨?_, ?_, ?_⟩
    · rw [atj]; simp only [wider, moved, l, s, e, u, c]
    · rw [atj]
      refine ⟨h2.1, h2.2.1, fun σ => ⟨?_, (h2.2.2 σ).2.1, (h2.2.2 σ).2.2⟩⟩
      have a := (h2.2.2 σ).1
      have b := norm_sub_le ((ws i).claim.a σ - (ws j).claim.a σ) (σ Rows.tp ^ 4 * σ δ)
      rw [sub_sub] at b
      simp only [wider, moved]
      linarith
    · rw [atj]; exact h3
  · have f := fit m
    have ne : (m.val.beq i) = false := nb.2 em
    simp only [fitsAt, ne, cond_false, Bool.and_eq_true, List.all_eq_true] at f
    have same : ∀ x ∈ P[m].inputs, shifted ws j i δ x = ws x := fun x hx => by
      have := f.1 x hx
      exact off x (nb.1 (by simpa using this.1)) (nb.1 (by simpa using this.2))
    by_cases ej : m.val = j
    · have r := (runs m).2
      have g := f.2
      rw [show m.val.beq j = true by simpa using ej, cond_true] at g
      rw [ej, atj]
      rw [ej] at r
      generalize P[m] = t at r g same
      cases t with
      | down x e' l' d =>
        obtain ⟨a, b⟩ := down_any δ r
        have : e' = 4 := by rw [← b, ← e, four]
        subst this
        exact runs_congr a same
      | _ => simp at g
    · rw [off _ em ej]; exact runs_congr (runs m).2 same
open Graupel.Proof.Passes in
theorem above_u' {k : Claim} (h : Sized k (11 * 10 ^ 13) (11 * 10 ^ 13) (10 ^ 12 + 2 ^ 52)) : k.norm (lam 1) / Q ≤ float bits.u := by
  have := norm_le (by norm_num) (by norm_num) (by norm_num) zero_le_one h lam_one
  rw [div_le_iff₀ q6_pos, show bits.u = 0x3960000000000000 from rfl, float_u, q6_eq]
  exact this.trans (by norm_num)
open Graupel.Proof.Passes in
/-- Two runs of one block with the same stored bounds, the same ciphertexts of the nonces and of 1 - b, and wires for u that differ
by any δ of size up to 2 ^ 52 in the first half. -/
theorem two_runs (C : Short) (G : Ground) (sw : Switch) (brief : Brief C) (derives : Derives G ∧ Turned G) (rounds : Rounds G sw)
    (δ : RingSk) (small : ∀ σ : Emb, ‖σ δ‖ ≤ 2 ^ 52) : ∃ (A : Answers) (ws : ℕ → Wire), Made (program C 0) outputs A G ws sw (fun _ => bits) ∧
      ∃ (l : Fin 7 → Challenge → RQ × RQ) (ws' : ℕ → Wire), Made (program C 0) outputs ⟨A.x, l, A.b⟩ G ws' sw (fun _ => bits) ∧
        (ws' (outputs.u 0)).c = (ws (outputs.u 0)).c + (δ, 0) ∧ ∀ k, ws' (outputs.heads k) = ws (outputs.heads k) := by
  obtain ⟨ws, runs, final, extra⟩ := tight_run C 0 G
  obtain ⟨u, x, heads, holder⟩ := sizes brief runs extra
  choose part hp using Rows.elt_surjective
  have lo := lone_u ⟨C, 0⟩
  simp only [lone, strict_eq, Bool.and_eq_true, List.all_eq_true] at lo
  obtain ⟨⟨lt, oth⟩, w⟩ := lo
  have lt : outputs.u 0 - 1 < outputs.u 0 := by simpa using lt
  let ws' := shifted ws (outputs.u 0 - 1) (outputs.u 0) δ
  have keep (y) (hy : y ∈ others) : ws' y = ws y := off y (nb.1 (by simpa using (oth y hy).1)) (nb.1 (by simpa using (oth y hy).2))
  have kx (g) (hg : g < 2) : ws' (outputs.x g) = ws (outputs.x g) := keep _ (by interval_cases g <;> simp [others])
  have kh (k) : ws' (outputs.heads k) = ws (outputs.heads k) := keep _ (by simp [others])
  have ko : ws' outputs.holder = ws outputs.holder := keep _ (by simp [others])
  have ku (k : Fin 6) : ws' (outputs.u k.succ) = ws (outputs.u k.succ) := keep _ (by simp [others])
  have k0 : ws' (outputs.u 0) = wider (ws (outputs.u 0)) δ := ati
  have runs' : Runs G (program C 0) ws' := shift δ lt w runs (final.2.1 0).1.2.2.2.1
  let O := outputs
  have small2 (g : Fin 8) : g.val / 4 < 2 := by omega
  have src : ∀ (k : Fin 7) j, (nonceSource k j).1 < 2 := by decide
  refine ⟨⟨fun g => (ringElement (part (ws (O.x (g / 4))).c.1 (.ofNat 4 g)), ringElement (part (ws (O.x (g / 4))).c.2 (.ofNat 4 g))),
      fun k => ctL sw (fun k => (ws (O.heads k)).c) (ws (O.u k)).c G.gamma k, ctB sw (ws O.holder).c⟩, ws,
    ⟨derives.1, derives.2, runs, rounds, final, fun g => ⟨_, _, Prod.ext (hp _).symm (hp _).symm, rfl⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun k => ⟨above_u (u k), (above_short (heads k).sized).1 k, (above_short holder.sized).2.1 k,
      fun j => (above_short (x _ (src k j)).sized).2.2 k j⟩⟩,
    fun k => ctL sw (fun k => (ws' (O.heads k)).c) (ws' (O.u k)).c G.gamma k, ws',
    ⟨derives.1, derives.2, runs', rounds, ⟨fun g hg => ?_, fun k => ⟨?_, ?_⟩, ?_⟩, fun g => ?_, fun _ _ => rfl, fun _ _ => ?_, fun k => ⟨?_, ?_, ?_, fun j => ?_⟩⟩,
    by rw [k0]; rfl, kh⟩
  · simpa only [Final, kx g hg] using final.1 g hg
  · refine Fin.cases ?_ (fun k => ?_) k
    · have := (final.2.1 0).1
      simp only [Final, k0] at this ⊢
      exact this
    · simpa only [Final, ku k] using (final.2.1 k.succ).1
  · simpa only [Final, kh k] using (final.2.1 k).2
  · simpa only [Final, ko] using final.2.2
  · rw [kx _ (small2 g)]; exact ⟨_, _, Prod.ext (hp _).symm (hp _).symm, rfl⟩
  · rw [ko]
  · refine Fin.cases ?_ (fun k => ?_) k
    · rw [k0]
      refine above_u' fun σ => ?_
      obtain ⟨a, b, c, d, e, f⟩ := u 0 σ
      refine ⟨a, b, c, add_nonneg d (norm_nonneg _), ?_, f⟩
      have := small σ
      simp only [wider, norm_mul, norm_pow]
      have p : 0 ≤ ‖σ Rows.tp‖ ^ 4 := by positivity
      nlinarith
    · rw [ku k]; exact above_u (u k.succ)
  · rw [kh k]; exact (above_short (heads k).sized).1 k
  · rw [ko]; exact (above_short holder.sized).2.1 k
  · rw [kx _ (src k j)]; exact (above_short (x _ (src k j)).sized).2.2 k j
open Classical Graupel.Rejection
def spike (i : Fin 256) : Parts := Pi.single 0 (Pi.single ⟨i, by omega⟩ (2 ^ 52))
theorem spike_small (i : Fin 256) (σ : Emb) : ‖σ (RingSk.element (spike i))‖ ≤ 2 ^ 52 := by
  rw [RingSk.element, partsValue, Finset.sum_eq_single 0 (fun a _ ne => by simp [spike, Pi.single_eq_of_ne ne]) (by simp),
    Finset.sum_eq_single ⟨i, by omega⟩ (fun k _ ne => by simp [spike, Pi.single_eq_of_ne ne]) (by simp)]
  have z : ‖σ RingSk.zeta5‖ = 1 := norm_root σ (by norm_num) Rows.zeta5_prim
  have x : ‖σ (RingSk.ofOk RingOk.X)‖ = 1 := by
    have h : σ (RingSk.ofOk RingOk.X) ^ 256 = -1 := by rw [← map_pow, ← map_pow, RingOk.X_half, map_neg, map_one, map_neg, map_one]
    have := congrArg norm h
    rw [norm_pow, norm_neg, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have a : ‖σ (RingSk.ofOk RingOk.zeta7)‖ = 1 := norm_root σ (by norm_num) up7_prim
  have b : ‖σ (RingSk.ofOk RingOk.zeta11)‖ = 1 := norm_root σ (by norm_num) up11_prim
  simp only [spike, Pi.single_eq_same, map_zsmul, norm_smul, map_mul, map_pow, norm_mul, norm_pow, z, x, a, b, one_pow, mul_one, Int.norm_eq_abs]
  norm_num
theorem weigh_spike (i j : Fin 256) : weigh 1 (spike i) j = if j = i then 2 ^ 52 else 0 := by
  rw [weigh, Finset.sum_eq_single 0 (fun a _ ne => by simp [spike, Pi.single_eq_of_ne ne]) (by simp),
    Finset.sum_eq_single 0 (fun t _ ne => ?_) (by simp)]
  · simp only [spike, Pi.single_eq_same, Pi.one_apply, one_mul, Pi.single_apply, Fin.ext_iff]
    simp
  · have : t.val ≠ 0 := fun h => ne (Fin.ext h)
    simp only [spike, Pi.single_eq_same, Pi.one_apply, one_mul, Pi.single_apply, Fin.ext_iff]
    rw [if_neg (by omega)]
theorem weigh_add (W) (v w : Parts) (j) : weigh W (v + w) j = weigh W v j + weigh W w j := by
  simp only [weigh, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem first_small {e : Coefficients} (h : ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2 ≤ (2 ^ (-118.55 : ℝ) * Q) ^ 2) : |e 0| ≤ 2 ^ 45 := by
  rw [finsum_eq_sum_of_fintype, ← Two.Rows.wide_sq] at h
  have h := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h
  have a := Two.Rows.le_wide e
  have b := Bind.abs_le_norm e 0
  have t : (2 : ℝ) ^ (-118.55 : ℝ) ≤ 1 / 2 ^ 118 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-118.55 : ℝ) ≤ -((118 : ℕ) : ℝ) by norm_num)).trans_eq (by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  rw [Passes.q6_eq] at h
  have : |(e 0 : ℝ)| ≤ 2 ^ 45 := by
    have : (2 : ℝ) ^ (-118.55 : ℝ) * 164050502856966476885512268697044973636617432048641 ≤ 16 * 2 ^ 45 :=
      (mul_le_mul_of_nonneg_right t (by norm_num)).trans (by norm_num)
    linarith
  exact_mod_cast this
/-- EachRuns is met by two builds that pass a block on each table, and whose encryptions of v differ in the phase by about 2 ^ 52 at
X ^ 0, on all keys but a set of chance 2 ^ (-130.91). Two last stages on one input differ there by at most 2 ^ 46 (first_small). -/
theorem differs : ∃ E : Evaluator, Builds.EachRuns E ∧ (∀ i, E.switch i = Table.timesLockSecret) ∧ ∃ (α : Streams) (c : Challenge),
    GoodChallenge c ∧ (∀ T, E.passes (E.eval T α)) ∧ ∀ κ : Keys, Fine κ.below → ∃ z : ℤ, 2 ^ 51 ≤ |z| ∧ |z| ≤ 2 ^ 53 ∧
    coefficients (phase κ.ok (E.valueAt 1 κ.table (E.eval κ.table α) 0 c) - phase κ.ok (E.valueAt 0 κ.table (E.eval κ.table α) 0 c)) 0 = (z : ZQ) := by
  obtain ⟨C, fits, short⟩ := Evaluator.brief
  choose G' sw' lifts' derives' rounds' using fun T : Table => Wit.lifts _ lowBand bandDamping T.below
  have good := Sign.cok_chal
  generalize Sign.Ball.chal = c at good
  obtain ⟨i, hi⟩ : ∃ i, |c i| = 1 := by
    obtain ⟨⟨o, rfl⟩, -, -, -, w⟩ := good
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (w ▸ (by norm_num : 0 < 49))
    have := (Finset.mem_filter.1 hi).2
    refine ⟨i, ?_⟩
    rcases Common.sampleInBall_trit o i with h | h | h <;> simp_all
  choose A₀ ws₀ made₀ l₀ ws₁ made₁ hu₀ hh₀ using fun T : Table => two_runs C (G' T) (sw' T) short (derives' T) (rounds' T) _ (spike_small i)
  let bounds (b : Table × Streams) : Fin 7 → Bits := if b.2 = 0 then fun _ => Passes.bits else Evaluator.failing
  let E : Evaluator := { Evaluator.answering (fun b => A₀ b.1) bounds with valueAt := fun i _ b => if i = 1 then l₀ b.1 else (A₀ b.1).l }
  refine ⟨E, fun j => ⟨E.valueAt j, fun _ _ _ _ _ => rfl, C, bounds, fits, fun _ => .rfl, fun T α p => ?_⟩, fun _ => rfl, 0, c, good, fun T => ?_, fun κ fine => ?_⟩
  · have p : ∀ k, (bounds (.above T, α) k).Pass := p
    obtain rfl : α = 0 := by
      by_contra ne
      simp only [bounds, if_neg ne] at p
      exact Evaluator.fails p
    have b : bounds (.above T, 0) = fun _ => Passes.bits := if_pos rfl
    show ∃ G ws sw, Lifts T G ∧ Made (program C 0) outputs ⟨(A₀ (.above T)).x, if j = 1 then l₀ (.above T) else (A₀ (.above T)).l, (A₀ (.above T)).b⟩ G ws sw (bounds (.above T, 0))
    rw [b]
    split_ifs
    exacts [⟨_, _, _, lifts' (.above T), made₁ (.above T)⟩, ⟨_, _, _, lifts' (.above T), made₀ (.above T)⟩]
  · show ∀ k, (bounds (T, 0) k).Pass
    simp only [bounds, if_true]
    exact fun _ => Passes.passing.1
  · have lifts := lifts' κ.table
    have derives := derives' κ.table
    have rounds := rounds' κ.table
    have made := made₀ κ.table
    have made' := made₁ κ.table
    have hu := hu₀ κ.table
    have hh := hh₀ κ.table
    show ∃ z : ℤ, _ ∧ _ ∧ coefficients (phase κ.ok (l₀ κ.table 0 c) - phase κ.ok ((A₀ κ.table).l 0 c)) 0 = (z : ZQ)
    generalize G' κ.table = G at *
    generalize sw' κ.table = sw at *
    generalize A₀ κ.table = A at *
    generalize l₀ κ.table = l at *
    generalize ws₀ κ.table = ws at *
    generalize ws₁ κ.table = ws' at *
    have same : Up.Held.added κ.below.table 0 = κ.below.table := by simp [Up.Held.added]
    obtain ⟨rows, bd⟩ := Join.twice G _ (fine.2 0 G rfl (by rw [same]; exact lifts)) derives.1 derives.2
    have K := (Join.trace.2.2.2.2.2 G _ sw 0 bd rounds).1
    choose part hp using Rows.elt_surjective
    have has (x : RingSk) : Cong (primes 6 0) x (RingSk.element (part x)) := fun p _ => by rw [hp, sub_self]; exact dvd_zero _
    obtain ⟨J, e, q0, s0⟩ := K (fun k => (ws (outputs.heads k)).c) (ws (outputs.u 0)).c _ _ _ c (fun k => has _) (has _) (has _) good
    obtain ⟨J', e', q1, s1⟩ := K (fun k => (ws (outputs.heads k)).c) ((ws (outputs.u 0)).c + (RingSk.element (spike i), 0)) _
      (part (Hidden.phase { hidden κ.below with rows } false (ws (outputs.u 0)).c) + spike i) _ c (fun k => has _)
      (fun p _ => by
        rw [Rows.elt_add, hp]
        simp only [Hidden.phase, Prod.fst_add, Prod.snd_add, add_zero]
        exact ⟨0, by ring⟩) (has _) good
    have l0 := made.label 0 c
    have l1 := made'.label 0 c
    simp only [hh, hu] at l1
    have a0 := first_small s0
    have a1 := first_small s1
    refine ⟨-(c i * 2 ^ 52) + e' 0 - e 0, ?_, ?_, ?_⟩
    · rcases (abs_eq zero_le_one).1 hi with h | h <;> rw [h, le_abs] <;> obtain ⟨b0, b1⟩ := abs_le.1 a0 <;> obtain ⟨b2, b3⟩ := abs_le.1 a1 <;> first | (left; linarith) | (right; linarith)
    · rcases (abs_eq zero_le_one).1 hi with h | h <;> rw [h, abs_le] <;> obtain ⟨b0, b1⟩ := abs_le.1 a0 <;> obtain ⟨b2, b3⟩ := abs_le.1 a1 <;> constructor <;> linarith
    · show coefficients (phase κ.ok (l 0 c) - phase κ.ok (A.l 0 c)) 0 = _
      have l0 : A.l 0 c = _ := l0
      have l1 : l 0 c = _ := l1
      rw [l0, l1]
      have s : (Ideal.Quotient.mk _ (Hidden.S2 { hidden κ.below with rows }) : RQ) = ringElement κ.ok := by
        rw [ringElement]; dsimp only [Noise.hidden, Keys.below]
      rw [s] at q0 q1
      rw [phase, phase, q0, q1]
      have scalar (y : ℤ) : coefficients ((y : ℤ) : RQ) 0 = y := by
        rw [← map_intCast (algebraMap ZQ RQ), Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, Actual.coef_one, smul_eq_mul, mul_one]
      have none (J) : coefficients (junk J) 0 = 0 := (Two.Actual.junk_met (H := Two.Actual.Wit.idle lowBand
        bandDamping) (t := 0) (n := 0) (bad := ∅) J).1
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, scalar, none, Actual.coef_red, weigh_add, weigh_spike, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      push_cast
      ring
end GraupelTwoRuns
namespace Graupel.Builds
open Graupel.Proof.Noise
theorem twoRuns : TwoRuns := by
  obtain ⟨E, runs, -, α, c, good, pass, all⟩ := GraupelTwoRuns.differs
  exact ⟨rough E ∅, runs, mixed E ∅ runs, α, c, good, pass, le_trans (MeasureTheory.measure_mono (t := {κ : Keys | ¬ Fine κ.below})
    fun κ bad fine => bad (all κ fine)) Evaluator.fine_rare⟩
end Graupel.Builds
