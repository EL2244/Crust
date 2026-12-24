import Cost.Proof.Flurry.Solvers
import Cost.Proof.Leak.All
import Cost.Proof.Range.Top
import Flurry.Main
/-! # The counted claim on Flurry, its numbers and its quantum reading -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Cost.Range (blocks blocks')
variable {F : Form} {g : ℕ}

theorem shell_mono (G : Setting) (qS qD v : ℕ) (b : Losses) {y y' : ℝ} (h : y ≤ y') (h0 : 0 ≤ √(qD ^ 2 / 2 ^ 385 + mine G qS * qS / 2 ^ 384 + b.seedE + b.factorE +
    (1 + 1 / 2 ^ 77) ^ (G.U + v) * (b.point + Real.exp (v / 2 ^ 97) * (v / 2 ^ 220 + y)) + G.N * qS / 2 ^ 256 + b.pairE) + (b.seedX + b.factorX) + b.pairX := by positivity) :
    shell G qS qD v b y ≤ shell G qS qD v b y' := by
  unfold shell guarded
  gcongr
theorem hashing_mono {r : Rules} {m : ℕ} {p p' x y : ℝ} (h : Near p p' (r.hideX 1 m (1 / 2 ^ 256)) (r.hideE 1 m (1 / 2 ^ 256))) (l : p' ≤ x) (l' : x ≤ y) :
    Setup.hashing r m x ≤ Setup.hashing r m y :=
  pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans (le_trans h (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))) (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl) 2
/-- The simulator's samplers move the advantage of the solver for a key by little. -/
theorem key_close {f : Sampler} {ε : ℝ} (n : f.Near ε) (E : Event F.G) {𝒜 : Player F.G (Forgery F.G)} {k qD v : ℕ} (h : Sends 𝒜 k qD v) (τ : ℕ) :
    |World.rom.mlwe65 (Leak.solver F.large (toLeak E 𝒜 τ)) - World.rom.mlwe65 (Leak.solver F.large (keyBy f E 𝒜 τ))| ≤ 2 * (((F.N + 3) * k + 1) * ε) := by
  have c (a b) : Sampled.Close (((F.G.N + 3) * k + 1) * ε) (Leak.solver F.large (toLeak E 𝒜 τ) a b) (Leak.solver F.large (keyBy f E 𝒜 τ) a b) :=
    Sampled.Close.after fun x => ((Sampled.close_play n a.2 (Sampled.few_leaking a.2 τ _) h _).serve _ _).map _
  have r {β : Type} (χ : PMF β) (g : Rho × Mat → β → Vec 6 Fq) := (Sampled.Close.after (X := World.rom.matrix) fun a =>
    Sampled.Close.after (X := sample χ) fun s => c a (g a s)).pr World.rom.env
  have r1 := r Stock.key fun a => Common.image a.2
  have r2 := r (unif _) fun _ t => t
  show |(_ - _) - (_ - _)| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add r1 r2).trans_eq (two_mul _).symm)
set_option exponentiation.threshold 600 in
theorem precision_ge (x : Caps) {N : ℕ} (hN : N ≤ 128) : Leak.inexact x.v + 2 * (((N + 3) * (2 * x.qS : ℕ) + 1) * (1 / 2 ^ 512)) ≤ precision x := by
  have n : (N : ℝ) ≤ 128 := by exact_mod_cast hN
  have v : (0 : ℝ) ≤ x.v := by positivity
  have s : (0 : ℝ) ≤ x.qS := by positivity
  have a : ((N : ℝ) + 3) * x.qS ≤ 131 * x.qS := by nlinarith
  have b : (x.v : ℝ) + 1 ≤ (x.v + 1) ^ 2 := by nlinarith
  have c : (1 : ℝ) ≤ (x.v + 1) ^ 2 := by nlinarith
  unfold Leak.inexact cutting precision
  push_cast
  rw [show ((N : ℝ) + 3) * (2 * x.qS) = 2 * ((N + 3) * x.qS) by ring]
  generalize ((x.v : ℝ) + 1) ^ 2 = y at *; generalize ((N : ℝ) + 3) * x.qS = z at *
  norm_num; linarith
set_option exponentiation.threshold 600 in
theorem precision_sum (x : Caps) {U : ℕ} (hS : x.qS ≤ 2 ^ 64) (hU : U + x.v ≤ 2 ^ 64) : 1.64 * (U * (2 * precision x)) ≤ 1 / 2 ^ 260 := by
  have u : (U : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : U ≤ 2 ^ 64)
  have v : (x.v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : x.v ≤ 2 ^ 64)
  have s : (x.qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  unfold precision
  calc _ ≤ 1.64 * ((2 : ℝ) ^ 64 * (2 * (((2 ^ 64 + 1) ^ 2 + 2 ^ 64) / 2 ^ 460))) := by gcongr
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 600 in
theorem tail_le : (1 : ℝ) / 2 ^ 155 + 1 / 2 ^ 260 ≤ 1 / 2 ^ 154 := by norm_num
theorem unforgeable_of (hS : ∀ F [Fine F], StepCode F (fun _ => True) (2 ^ 18)) (hD : ∀ F [Fine F], FrontCode F true) (hC : ∀ F [Fine F], CertifiedCode F)
    (kit : ∀ F [Fine F], KitCode F) (hM : ∀ F [Fine F], SimCode F) (laws : ∀ F [Fine F], SimLaws F) (hT : ∀ F [Fine F], TailCode F)
    (hE : ∀ F [Fine F], EufProgram F) (hK : ∀ F [Fine F], KemProgram F) (hI : ∀ F [Fine F], MsisProgram F) : Unforgeable := fun F ok => by
  have : Fine F := ⟨ok⟩
  obtain ⟨h1, h2, h3, -, -⟩ := id ok
  choose D sD hD' using hE F
  choose B sB hB using hK F
  obtain ⟨M, sM, hM'⟩ := hI F
  obtain ⟨f, near, hL⟩ := lattice_programs (hS F) (hD F) (hC F) (kit F) (hM F) (laws F) (hT F) Leak.start_code
  have : Nonempty Reduction := ⟨M⟩
  choose! K Z sK hK' using hL
  let S : Family F := ⟨D, B, M, K, Z⟩
  refine ⟨S, ⟨sD, sB, sM, sK⟩, fun g t qI w x A ht bd hA => ?_⟩
  have far := add_le_add (sum_le_sum (s := F.G.Cᶜ) fun p _ => (hD' p g t w x A ht hA).2)
    (sum_le_sum (s := pairs F.G) fun y _ => add_le_add_left (hB y g t w x A ht hA).2 (failure F.kit.kem))
  have two : (if 1 < w then World.rom.msis65 (Strong.toMsis (toIdeal (strings F.G F.kit) A)) else 0) ≤ twins S g A := by
    unfold twins; split_ifs; exacts [(hM' g t w x A ht hA).2, le_rfl]
  have out (κ : ℝ) (h : 0 ≤ κ) : outer (strings F.G F.kit) A κ ≤ outside S g A + κ * twins S g A := add_le_add far (mul_le_mul_of_nonneg_left two h)
  have ap := strings_apart F.G F.kit (h3.trans (by decide))
  have both (s : Sends (toIdeal (strings F.G F.kit) A) (2 * x.qS) x.qD x.v) (τ) (hτ : τ ∈ range F.U) :
      |World.rom.mlwe65 (toKey 25 (if F.large then 6 else 7.5) Strong.Past (Strong.wrap (toIdeal (strings F.G F.kit) A)) τ) - mlwe S g A τ| ≤ precision x ∧
      World.rom.stmsis65 (Strong.toSis (toIdeal (strings F.G F.kit) A) τ) ≤ sis S g A τ + precision x := by
    obtain ⟨-, e₁, e₂⟩ := hK' τ (mem_range.1 hτ) g t w x A ht hA
    have s' := Strong.sends_wrap s
    have a := Leak.key_near F.large F.N F.T F.U F.C h1 h2 (h3.trans_lt (by decide)) Strong.Past _ τ x.v hA.1.2.1 ((laws F).2 _ _ _ _ _ τ s')
    have b := key_close near Strong.Past s' τ
    have c := (Sampled.samplersServe F.G f _ near (2 * x.qS) x.qD x.v τ).2 w _ s
    have d := precision_ge x h3
    have p : 0 ≤ Leak.inexact x.v := by unfold Leak.inexact cutting; positivity
    have p' : (0 : ℝ) ≤ ((F.N + 3) * (2 * x.qS : ℕ) + 1) * (1 / 2 ^ 512) := by positivity
    rw [e₁] at b; rw [e₂] at c
    refine ⟨((abs_sub_le _ _ _).trans (add_le_add a b)).trans d, ?_⟩
    unfold sis
    have := (abs_le.1 c).2
    change _ ≤ ((F.N + 3) * (2 * x.qS : ℕ) + 1) * (1 / 2 ^ 512 : ℝ) at this
    linarith
  have lat (l : F.large) (s : Sends (toIdeal (strings F.G F.kit) A) (2 * x.qS) x.qD x.v) :
      Setup.lattice (toKey 25 6) Strong.toSis (strings F.G F.kit) A ≤ lattice S g A + F.U * (2 * precision x) := by
    refine (sum_le_sum fun τ hτ => (?_ : _ ≤ |mlwe S g A τ| + sis S g A τ + 2 * precision x)).trans (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; rfl)
    obtain ⟨a, b⟩ := both s τ hτ
    rw [if_pos l] at a
    have := abs_sub_abs_le_abs_sub (World.rom.mlwe65 (toKey 25 6 Strong.Past (Strong.wrap (toIdeal (strings F.G F.kit) A)) τ)) (mlwe S g A τ)
    linarith
  have N0 : 0 < F.G.N := (parties (F := F)).1
  have pp : 0 ≤ F.U * (2 * precision x) := by unfold precision; positivity
  refine ⟨⟨fun ζ hζ => ⟨fun p => (hD' p g t w x A ht hA).1 ζ hζ, fun y => (hB y g t w x A ht hA).1 ζ hζ⟩, (hM' g t w x A ht hA).1,
    fun τ hτ => (hK' τ hτ g t w x A ht hA).1⟩, fun r hr => ?_, fun l hD hU n hn hq => ?_, fun l hD hU Y n d h c e hY hq hd hc => ?_⟩
  · obtain ⟨fit, keeps, wide⟩ := Rows.rowsFit.1 F.large F.N F.T F.U F.C h1 h2 (h3.trans_lt (by decide))
    obtain ⟨s, s'⟩ := Setup.counts F.G _ _ (strings F.G F.kit) qI w A x.qS x.qD x.v r N0 bd hA.2.1 hr
    refine (Main.unforgeable F.G _ _ _ fit keeps _ _ _ qI ap bd w A x.qS x.qD x.v r hA.2.1 hr).trans (add_le_add far (hashing_mono
      (Setup.ideals F.G _ _ (strings F.G F.kit) qI w A x.qS x.qD x.v r N0 bd hA.2.1 hr) (Main.strong F.G _ _ _ fit keeps w _ _ _ _ _ s s') ?_))
    rw [Strong.terms, _root_.Flurry.terms, deferred, if_pos wide]
    refine add_le_add two (shell_mono F.G _ _ _ _ (sum_le_sum fun τ hτ => ?_))
    obtain ⟨a, b⟩ := both s τ hτ
    have := (abs_le.1 a).2
    have r₁ : 0 ≤ rounding x.v := (Real.exp_pos _).le
    have r₂ : 0 ≤ splitting 25 (if F.large then 6 else 7.5) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (add_le_add (by linarith) (mul_le_mul_of_nonneg_left (add_le_add_left b _) r₁)) (mul_nonneg r₁ r₂)
  · have s := (Setup.counts F.G _ _ (strings F.G F.kit) qI w A x.qS x.qD x.v _ N0 bd hA.2.1 ((Hop.rulesMeet _ _ _ _ _).1 A n hn)).1
    have := precision_sum x hA.1.1 hU; have := lat l s; have := out 1 zero_le_one
    obtain ⟨large, N, T, U, L, C, k⟩ := F
    obtain rfl : large = true := l
    have := Main.figures N T U C h1 h2 h3 _ _ _ qI ap bd w n x.qS x.qD x.v A hA.2.1 hn (by rwa [ownCalls, ← Nat.add_assoc, ← Nat.add_assoc] at hq) hA.1.1 hD hU
    linarith
  · subst e
    have s := (Setup.counts F.G _ _ (strings F.G F.kit) qI w _ x.qS x.qD x.v _ N0 bd hA.2.1 ((Hop.rulesMeet _ _ _ _ _).2 Y n d h hY)).1
    have := precision_sum x hA.1.1 hU; have := lat l s; have := out 1.01 (by norm_num)
    obtain ⟨large, N, T, U, L, C, k⟩ := F
    obtain rfl : large = true := l
    have := Main.quantumFigures N T U C h1 h2 h3 _ _ _ qI ap bd w n d h x.qS x.qD x.v c Y hY hA.2.1 hq hd hc hA.1.1 hD hU
    have : (1 : ℝ) / 2 ^ 155 + 1 / 2 ^ 260 ≤ 1 / 2 ^ 154 := tail_le
    linarith
theorem steps_claim : StepCounts := fun F ⟨_, _, hN, _, _⟩ hL g h qD v => by
  have l := Nat.mul_le_mul hL (show 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * (2 ^ 20 * 9) by unfold toll; omega)
  have t (j k : ℕ) (e : j / 1088 + 2 = k) : toll g j ≤ 2 ^ 20 * k := e ▸ Nat.mul_le_mul_right _ h
  have a := t (2 ^ 17) 122 (by decide); have b := t (4 * 2 ^ 19 + 2 ^ 21) 3857 (by decide); have c := t (2 * (2 ^ 26 + 2 ^ 19) + 2 ^ 20) 125291 (by decide)
  have n₁ := Nat.mul_le_mul (show F.N + 2 ≤ 130 by omega) (show 2 * 2 ^ 32 + 2 ^ 7 * toll g (4 * 2 ^ 19 + 2 ^ 21) + 2 ^ 15 * 2 ^ 19 ≤ 2 ^ 40 - 2 ^ 38 - 2 ^ 37 - 2 ^ 36 by omega)
  have n₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) (show F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + 2 ^ 31 + 2 ^ 7 * toll g (2 ^ 17) + 2 * 2 ^ 32 +
    2 ^ 5 * toll g (4 * 2 ^ 19 + 2 ^ 21) + 2 ^ 12 * 2 ^ 19 ≤ 2 ^ 42 by omega)
  have n₃ := Nat.mul_le_mul (show F.N + (2 ^ 10 + 1) ^ 2 ≤ 2 ^ 21 by omega) (show 2 ^ 34 + 2 ^ 16 * (2 ^ 26 + 2 ^ 19) + 2 ^ 14 * toll g (2 * (2 ^ 26 + 2 ^ 19) + 2 ^ 20) ≤ 2 ^ 51 by omega)
  refine ⟨?_, ?_, by decide⟩ <;> (simp only [steps]; omega)
theorem factor_claim : Factor := by
  refine ⟨fun b hb m m' => ?_, fun n r h => by simp only [lookUnits, perms]; omega, fun p h => by omega⟩
  simp only [commitUnits, blocks, blocks']
  obtain ⟨c, d, e, e₁, e₂, e₃, h₁, h₂, h₃⟩ : ∃ c d e, (512 + 24 * m + b * m' + 1087) / 1088 = c ∧ (25 * m + 1087) / 1088 = d ∧ (23 * m' + 1087) / 1088 = e ∧
      512 + 24 * m + b * m' ≤ 1088 * c ∧ 1088 * d ≤ 25 * m + 1087 ∧ 1088 * e ≤ 23 * m' + 1087 := ⟨_, _, _, rfl, rfl, rfl, by omega, by omega, by omega⟩
  rw [e₁, e₂, e₃]; clear e₁ e₂ e₃
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have one : c = 1 ∧ (d = 0 ∨ d = 1) ∧ (e = 0 ∨ e = 1 ∨ e = 2) ∨ c = 2 ∨ 3 ≤ c := by rcases hb with rfl | rfl | rfl | rfl <;> omega
  rcases hb with rfl | rfl | rfl | rfl <;> rcases one with ⟨rfl, rfl | rfl, rfl | rfl | rfl⟩ | rfl | _ <;> split_ifs <;> exact ⟨by omega, by omega, by omega⟩
theorem shapes_claim : Shapes := fun F ok E => by
  have : Fine F := ⟨ok⟩
  have dig (x : Dig) : (bits 513).Holds (code x) := Nat.le_of_succ_le_succ (Nilas.dig_size x)
  have pad (x : Cover) : (Range.cover 23).Holds (code x) := by
    have := Nilas.entries_holds (t := .bits 23) (fun y : ZMod (2 ^ 23) => Nilas.bits_holds (Nat.size_le.2 (ZMod.val_lt y))) (List.ofFn (upper x))
    rw [List.length_ofFn] at this
    exact ⟨Nilas.Entries.holds (X := Vec 6 Fq) (plain x), this⟩
  have seven (i : Party F.G) : (bits 7).Holds (code i) := Nat.size_le.2 (i.isLt.trans_le (parties (F := F)).2)
  have seed (x : Seed) : (bits 385).Holds (code x) := Nat.le_of_succ_le_succ ((Cost.Small.out x).trans (by decide +kernel) : (code x).size ≤ 386)
  have word (y : Bytes) (ℓ) (e : 8 * y.length ≤ ℓ) : (bits (ℓ + 1)).Holds (code y) := ((Ladder.shapes (Range.bare 0)).2.1 y ℓ e).2.2
  refine ⟨⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, ⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, ?_, fun ℓ y e => ⟨rfl, word y ℓ e⟩,
    fun ℓ h i sd e => ⟨rfl, rfl, ⟨rfl, word h ℓ e, seven i⟩, seed sd⟩, fun k i sd => ⟨rfl, rfl, ⟨rfl, dig k, seven i⟩, seed sd⟩⟩
  · have l := Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)
    have kind {j : ℕ} (e₁ : t.left = known (num 1)) (e₂ : t.right.left = known (num j)) : ∃ z, x = .inr z ∧ (code z).fst = num j ∧ t.right.right.Holds (code z).snd := by
      rw [e₁] at l
      obtain y | z := x
      · exact absurd (num.inj l.1) (by decide)
      · have := Shape.sides (p := (code z).fst) (q := (code z).snd) (by cases z <;> exact l.2)
        rw [e₂] at this; exact ⟨z, rfl, this⟩
    simp only [ownLent] at e
    split at e <;> cases e <;> obtain ⟨z, rfl, ez, hz⟩ := kind (by assumption) (by assumption) <;> cases z <;> have := num.inj ez <;> first | omega | skip
    · rename_i h y _
      replace h : t.right.right.left = known (num 0) := by assumption
      have := (Shape.sides (p := (code y).fst) (q := (code y).snd) (by cases y <;> exact hz)).1
      rw [h] at this
      cases y <;> first | exact ⟨dig r.1, pad r.2⟩ | exact absurd (num.inj this) (by simp)
    · exact pad r
  · have l := (Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)).1
    simp only [hashLent] at e
    split at e <;> cases e
    rename_i h; rw [h] at l
    obtain x | x := x
    exacts [Nat.le_of_succ_le_succ (out_size r).le, absurd (num.inj l) (by decide)]
  · rintro ((x | y | _) | _ | _ | _ | _) h <;> try cases h
    · cases x
      exacts [⟨1, by decide, _, rfl, rfl, rfl⟩, ⟨2, by decide, _, rfl, rfl, rfl⟩, ⟨3, by decide, _, rfl, rfl, rfl⟩, ⟨4, by decide, _, rfl, rfl, rfl⟩,
        ⟨5, by decide, _, rfl, rfl, rfl⟩, ⟨6, by decide, _, rfl, rfl, rfl⟩]
    · exact ⟨0, by decide, _, rfl, rfl⟩
theorem call_inj {G : Setting} : Injective (code (α := Call G)) := fun x y e => by
  cases x <;> cases y <;> first | rfl | (have h := tag_ne e; simp at h; done) | (have h := code_inj (pair.inj e).2; (try simp only [Prod.mk.injEq] at h); simp [h])
theorem call_tag {G : Setting} (x : Call G) : ∃ j < 16, (code x).fst = num j := by cases x <;> exact ⟨_, by simp, rfl⟩
theorem coding_claim : Coding := fun F ok => by
  have : Fine F := ⟨ok⟩
  refine ⟨fun x y e => ?_, fun y h => ?_, fun w x y e => ?_, Faithful.inj, fun _ => Faithful.inj, strings_apart _ _ (ok.2.2.1.trans (by decide)), size_instance,
    fun e c k he hc => ?_, ?_, fun sk m => Range.leaves_wider (fun _ h => h.trans (by decide)) (Gyre.sign_short _ F.L sk.1 sk.2 m)⟩
  · have tag (z : Call F.G) {j : ℕ} {v : Val} (h : code z = pair (num j) v) : j < 16 := by
      obtain ⟨i, l, u⟩ := call_tag z; rw [h] at u; exact num.inj u ▸ l
    cases x <;> cases y <;> first
      | exact congrArg _ (call_inj e) | exact absurd (tag _ e) (by simp) | exact absurd (tag _ e.symm) (by simp) | (have h := tag_ne e; simp at h; done) | skip
    · have h := code_inj (α := Bytes × (Party F.G → Instance) × (Party F.G → Bytes)) (pair.inj e).2; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · have h := code_inj (α := Party F.G × (Party F.G → Bytes × Sig)) (pair.inj e).2; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · exact congrArg _ (code_inj (α := ℕ) (pair.inj e).2)
    · have h := code_inj (α := Party F.G × Bytes) (pair.inj e).2; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · refine reply_inj ⟨0, 0, 0, 0, (code y).size, 0⟩ y (h.elim (fun h => by simp [bad, h]) fun h => ?_)
    have b : Brief (code y).size y := by
      cases y <;> first | exact le_rfl | trivial | skip
      rename_i j c _; intro i
      have := part_le (l := List.ofFn (c : Fin F.N → Bytes × Sig)) (List.mem_ofFn.2 ⟨i, rfl⟩)
      change _ ≤ _ + (_ + (code (List.ofFn (c : Fin F.N → Bytes × Sig))).size + 1) + 1
      change (code (c i).1).size + (code (α := Sig) (c i).2).size + 1 ≤ _ at this; omega
    simp [bad, h, b]
  · obtain ⟨⟨r, ⟨_, _, _⟩, msg, m, few, sig⟩, V, v⟩ := x; obtain ⟨⟨r', ⟨_, _, _⟩, msg', m', few', sig'⟩, V', v'⟩ := y
    obtain ⟨e₁, e⟩ := pair.inj e; obtain ⟨e₂, e⟩ := pair.inj e; obtain ⟨e₃, e⟩ := pair.inj e; obtain ⟨e₄, e⟩ := pair.inj e; obtain ⟨e₅, e₆⟩ := pair.inj e
    have k := code_inj (α := Rho × Mat × Vec 6 (Fin 1024)) e₂
    have a₄ := code_inj (α := List Sig) e₄
    obtain rfl := code_inj (α := Vouch F.G) e₁; obtain rfl := code_inj (α := Bytes) e₃; obtain rfl := code_inj (α := Finset (Party F.G)) e₅
    obtain rfl : v = v' := (inferInstance : Faithful (Fin F.N → Sig)).inj e₆
    simp only [Prod.mk.injEq] at k a₄
    obtain ⟨rfl, rfl, rfl⟩ := k
    obtain rfl : m = m' := by simpa using congrArg List.length a₄
    obtain rfl := List.ofFn_injective a₄; rfl
  · have : (code k).size ≤ 258 := (Cost.Small.out k).trans (by decide +kernel)
    unfold Small at he hc; change (code e).size + ((code c).size + (code k).size + 1) + 1 ≤ _; omega
  · rintro (y | z) r; exacts [(out_size r).le.trans (by decide), answer_size z r]
theorem small_calls (laws : ∀ F [Fine F], SimLaws F) : SmallCalls := fun F ok => have : Fine F := ⟨ok⟩; (laws F).2
open Superposed in
theorem lifts_claim : Lifts := fun F w Q' I' α' R' _ _ _ _ _ M A more o k ok g T j q d h i hg hi hA => by
  intro E hM
  have wide : Law.Pointwise Move.isHash (Sum.elim o fun _ => true) k (around (F := F) (w := w) R' E M I' α').host := fun y s hy =>
    let ⟨f, p, e⟩ := hM.2 y s hy; ⟨f, plain_wider (by rintro (z | z) u; exacts [u, rfl]) p, e⟩
  have fee (z : Q' ⊕ ℕ × Val) : g ≤ E.toll (z.map code id) := by
    have t (n : ℕ) : g ≤ toll g n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    cases z; exacts [(t _).trans (Nat.le_add_right _ _), t _]
  have along {β : Type} : ∀ {p : Cost.Low R' β} {k m}, Law.Plain (Sum.elim o fun _ => false) p k →
      Along E (2 ^ 17) (fun z => !Sum.elim o (fun _ => false) z) p m fun _ j => j = m := fun {p} => by
    induction p with
    | ret => exact fun _ => rfl
    | draw => exact fun u => u.elim
    | ask z f ih => exact fun u r _ => by beta_reduce; rw [u.1]; exact ih r (u.2.2 r)
  have within (s : Val) : Superposed.Within Move.Reply R' E (2 ^ 17) (Sum.elim o fun _ => false) M (Move.isHash (G := F.G) (I := stock F.L) (K := F.kit.kem)) s := fun y hy => by
    obtain ⟨f, p, e⟩ := hM.2 y s hy
    have e' : (·, s) <$> (keeps Move.Reply R' E M).ans s y = (·, s) <$> f :=
      Eq.trans (bind_bind (link E M.ans (.pair (code y) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)) ((if_pos hy).symm.trans e)
    exact along (k := k) (plain_unmap (f := (·, s)) (e' ▸ plain_map _ p))
  exact ⟨Superposed.lifted hA wide, lives hA wide hM.1 hi hg fun z _ => fee z, usual _ _ _ I' Q' α' Move.Reply R' _ M _ _ k i A j q d h _ _ _ hA (Superposed.lifted hA wide)
    ((lives (c := Sum.elim o fun _ => false) hA wide hM.1 hi hg fun z _ => fee z).imp fun s _ => within s)⟩
end Cost.Flurry
