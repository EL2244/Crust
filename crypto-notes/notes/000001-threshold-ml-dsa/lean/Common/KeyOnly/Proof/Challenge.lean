import Common.KeyOnly.Statement.Challenge
import Common.KeyOnly.Proof.Varying
/-! # Errors that read the key and the challenges: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {key : PMF Key} {χ : PMF Pair} {good : Key → Prop} {κ c D y : ℝ}

/-- One slope serves all keys and functions, and for each function the offsets have a small mean. -/
theorem tangent_on {l : List Reading} (ok : ∀ s ∈ l, ∀ g, (s.on g).Ok key) (hy : 0 < y) : 0 < chain (l.map (·.avg)) y ∧
    (∀ g k x, 0 ≤ x → 0 ≤ chain (l.map fun s => (s.on g).at k) x) ∧ ∃ (c D : ℝ) (d : (Seed → Out) → Key → ℝ), 0 ≤ c ∧ 0 ≤ D ∧
      (∀ g k, 0 ≤ d g k) ∧ (∀ g, mean key (fun k => .ofReal (d g k)) ≤ .ofReal D) ∧
      (∀ g k x, 0 ≤ x → chain (l.map fun s => (s.on g).at k) x ≤ c * x + d g k) ∧
      c * y + D = chain (l.map (·.avg)) y := by
  induction l with
  | nil => exact ⟨hy, fun _ _ _ h => h, 1, 0, fun _ _ => 0, zero_le_one, le_rfl, fun _ _ => le_rfl, fun _ => (mean_const ..).le,
      fun _ _ x _ => by simp [chain], by simp [chain]⟩
  | cons s l ih =>
    obtain ⟨pos, nonneg, c, D, d, hc, hD, hd, avg, line, touch⟩ := ih fun s hs => ok s (List.mem_cons_of_mem _ hs)
    obtain ⟨hF, h0, h1, he⟩ := (ok s List.mem_cons_self fun _ => 0).1
    have err (g k) : 0 ≤ s.error g k := (ok s List.mem_cons_self g).2.1 k
    have bnd (g) : mean key (fun k => .ofReal (s.error g k)) ≤ .ofReal s.bound := (ok s List.mem_cons_self g).2.2
    change 0 < s.factor at hF; change 0 < s.power at h0; change s.power ≤ 1 at h1; change 0 ≤ s.bound at he
    set u := chain (l.map (·.avg)) y
    have up : 0 < u ^ s.power := Real.rpow_pos_of_pos pos _
    have key' (t : ℝ) (ht : 0 ≤ t) : t ^ s.power ≤ s.power * (u ^ s.power / u) * t + (1 - s.power) * u ^ s.power := by
      have := Real.geom_mean_le_arith_mean2_weighted h0.le (sub_nonneg.2 h1) (div_nonneg ht pos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow ht pos.le, div_le_iff₀ up] at this
      refine this.trans (le_of_eq ?_); field_simp
    have h1' := sub_nonneg.2 h1
    set a := s.factor * (s.power * (u ^ s.power / u))
    set b := s.factor * ((1 - s.power) * u ^ s.power)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    refine ⟨show 0 < s.factor * u ^ s.power + s.bound by positivity, fun g k x hx => ?_, a * c, a * D + b + s.bound,
      fun g k => a * d g k + b + s.error g k, by positivity, by positivity,
      fun g k => by have := hd g k; have := err g k; positivity, fun g => ?_, fun g k x hx => ?_, ?_⟩
    · have := nonneg g k x hx; have := err g k
      show 0 ≤ s.factor * chain _ x ^ s.power + s.error g k; positivity
    · have e (k) : ENNReal.ofReal (a * d g k + b + s.error g k) =
          .ofReal a * .ofReal (d g k) + .ofReal b + .ofReal (s.error g k) := by
        rw [ENNReal.ofReal_add (by have := hd g k; positivity) (err g k), ENNReal.ofReal_add (by have := hd g k; positivity) hb,
          ENNReal.ofReal_mul ha]
      simp only [e, mean_add, mean_mul, mean_const]
      rw [ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_mul ha]
      gcongr
      exacts [avg g, bnd g]
    · have p := mul_le_mul_of_nonneg_left (key' _ (nonneg g k x hx)) hF.le
      have p' := mul_le_mul_of_nonneg_left (line g k x hx) ha
      show s.factor * chain _ x ^ s.power + s.error g k ≤ _
      simp only [a, b] at p' ⊢; linarith
    · show _ = s.factor * u ^ s.power + s.bound
      have : c * y = u - D := by linarith
      rw [mul_assoc a c, this]; simp only [a, b]; field_simp; ring
variable {F : Signer} {C : Caps} (A : Forger F) {l : List Reading}
theorem swapReading (ok : ∀ s ∈ l, ∀ g, (s.on g).Ok F.key)
    (close : ∀ g k, good k → CloseAt F C g k (chain (l.map fun s => (s.on g).at k))) (hκ : 0 ≤ κ)
    (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) (hy : 0 < y)
    (bound : κ * (World.rom.nma true χ 55 (toNma F A) + Pr (clashing F χ A) + 1 / 2 ^ 512) ≤ y) :
    Pr (written F C A) ≤ chain (l.map (·.avg)) y + spoilt F good := by
  obtain ⟨-, -, c, D, d, hc, hD, hd, avg, line, touch⟩ := tangent_on ok hy
  have h := lift_real (key := F.key) (good := good) (p := written F C A) (p₁ := forging F χ A) (p₂ := clashing F χ A)
    (p₃ := looping χ) hc hκ hD fun g => by
      rw [fixed_written, fixed_forging, fixed_clashing, fixed_looping, ← mean_add, ← mean_add]
      refine (affine_mean (good := good) ratio hc (hd fun ct => g (List.ofFn ct)) (avg _) (fun _ => measure_le_one ..)
        (b := fun k => mean (simRun F A g k.pub) fun r => ind (wins g k.pub.pk r.1 r.2.2)) (fun _ => mean_ind_ne_top _ _)
        fun k hk => ?_).trans (by gcongr; exact mean_mono _ fun k _ => sim_le F A g k.pub)
      rw [← sim_eq]
      exact (close _ k hk (around g F k.pub.pk A)).trans (line _ k _ ENNReal.toReal_nonneg)
  rw [forging_eq] at h
  have e := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (looping_le (χ := χ)) _) hκ) bound) hc
  unfold spoilt; linarith
theorem ordinaryReading : OrdinaryReading := by
  intro F C χ good l κ y A v N w ok close hκ ratio hε light sends bounds hy bound
  refine near_mono (near_bare C A (p := fun b => if b then written F C A else game F C A) false (fun b g => ?_)
    (some_key.map (·, F.start, [])) (profile_relaying C (toRedraw F C).last) (steps_relaying C light.step _ fun a s =>
      (Prog.Calls.accepts calls_look ..).map.mono (by omega)) hε sends bounds) (swapReading A ok close hκ ratio hy ?_)
  · cases b
    · exact played_false ..
    · exact played_true ..
  · have := clash_le A χ (F.simStart, [], fun _ => none) (simHost F) (·.2.1) (·.2.2) (fun _ _ _ => rfl) rfl
      (spends_simHost light.sim) sends bounds
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right this _) _) hκ) bound
theorem swapStrictReading {X : Sparing F} {excused} (ok : ∀ s ∈ l, ∀ g, (s.on g).Ok F.key)
    (close : ∀ g k, good k → CloseStrictAt C X excused g k (chain (l.map fun s => (s.on g).at k))) (hκ : 0 ≤ κ)
    (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) (hy : 0 < y) (bound : κ * Pr (unarmed X χ A (netHost C X)) ≤ y) :
    Pr (strictWritten C excused A) ≤ chain (l.map (·.avg)) y + spoilt F good := by
  obtain ⟨-, -, c, D, d, hc, hD, hd, avg, line, touch⟩ := tangent_on ok hy
  have h := lift_real (key := F.key) (good := good) (p := strictWritten C excused A) (p₁ := unarmed X χ A (netHost C X))
    (p₂ := pure False) (p₃ := pure False) hc hκ hD fun g => by
      rw [fixed_false, add_zero, add_zero, fixed_unarmed]
      simp only [strictWritten, fixed_bind, fixed_sample, bind_true, fixed_writing, mean_map', fixed_accepts (fixed_read g _),
        fixed_recompute (fixed_read g _), PMF.pure_bind, fixed_pure, pure_true, fixed_netHost]
      refine affine_mean ratio hc (hd fun ct => g (List.ofFn ct)) (avg _) (fun _ => mean_ind_le_one ..)
        (fun _ => mean_ind_ne_top _ _) fun k hk => ?_
      have h := (close (fun ct => g (List.ofFn ct)) k hk (aroundStrict A g k.pub.pk)).trans (line _ k _ ENNReal.toReal_nonneg)
      rwa [← mean_ind (E := fun r : (Prop × Bytes × High) × F.State × ℕ => r.1.1 ∧ F.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2),
        ← mean_ind (E := fun r : (Prop × Bytes × High) × X.Sim × ℕ × Armed => r.1.1 ∧ r.1.2 ∉ r.2.2.2), aroundStrict,
        lawWith_map, lawWith_map, mean_map', mean_map'] at h
  rw [pr_false, add_zero, add_zero] at h
  have e := mul_le_mul_of_nonneg_left bound hc
  unfold spoilt; linarith
theorem releasedReading : ReleasedReading := by
  intro F C X excused χ good fine l κ y A v N w ok close hκ ratio hε step step' fix fit sends bounds hy n n' bound
  refine near_mono (near_bare C A (p := fun b => if b then strictWritten C excused A else strict F C excused A) false
    (fun b g => ?_) (some_key.map (·, F.start, [])) (profile_relaying C (lastStrict excused)) (steps_relaying C step _ fun a s =>
      (Prog.Calls.recompute calls_look ..).bind fun _ => (Prog.Calls.accepts calls_look ..).map) hε sends bounds)
    (swapStrictReading A ok close hκ ratio hy
      (le_trans (mul_le_mul_of_nonneg_left (net_le C A hε step' fix fit sends bounds) hκ) bound))
  cases b
  · exact strict_false ..
  · exact strict_true ..
end Common.KeyOnly
