import LowerBounds.Aggregate.Lasting.Proof.Transfer
import LowerBounds.Aggregate.Lasting.Proof.Aimed
/-! # The games with lasting keys, and the size bound for ML-DSA-65 -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Lasting
variable {K P Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} (A : Lasting K Y W C S M D Kp Z Rn B N L)

theorem agree_parts {ω : (Fin N → Kp) × A.Ω} {T T' : Served Y D Kp Z Rn B N L} {H H' : D × W → C} {r : A.R}
    {σ : Fin N → Option S} (h : Alg3.Agree (A.allReads ω T H H' r σ) T T') :
    Alg3.Agree ((A.setup ω).reads H T) T T' ∧
    Alg3.Agree ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).reads H' T.hashes) T.hashes T'.hashes ∧
    Alg3.Agree ((A.ver ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T.hashes)).reads H
      T.hashes) T.hashes T'.hashes :=
  ⟨⟨fun u hu => h.1 u (List.mem_append_left _ hu), fun v hv => h.2 v (List.mem_append_left _ hv)⟩,
    ⟨fun u hu => h.1 (.inl u) (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_left _ hu, rfl⟩)),
      fun v hv => h.2 v (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_left _ hv, rfl⟩))⟩,
    ⟨fun u hu => h.1 (.inl u) (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_right _ hu, rfl⟩)),
      fun v hv => h.2 v (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_right _ hv, rfl⟩))⟩⟩

/-- Only set-up calls the signers. -/
theorem asked_setup {ω : (Fin N → Kp) × A.Ω} {T : Served Y D Kp Z Rn B N L} {H H' : D × W → C} {r : A.R}
    {σ : Fin N → Option S} {x : Fin N × D} (h : .inl (.inr x) ∈ A.allReads ω T H H' r σ) :
    .inl (.inr x) ∈ (A.setup ω).reads H T := by
  refine (List.mem_append.1 h).resolve_right fun c => ?_
  obtain ⟨y | y, -, e⟩ := List.mem_map.1 c <;> simp at e

theorem setup_le {R : ℕ} (hR : A.Reads R) (ω H T) : ((A.setup ω).reads H T).length ≤ R :=
  (List.sublist_append_left _ _).length_le.trans (hR ω T H H (Classical.arbitrary _) fun _ => none)

/-- The verifier's verdict and the named signers, when the aggregator gets `σ` and sees the challenge oracle `H'`. -/
def verdict (ω : (Fin N → Kp) × A.Ω) (T : Served Y D Kp Z Rn B N L) (H H' : D × W → C) (r : A.R)
    (σ : Fin N → Option S) : Bool × Finset (Fin N) :=
  ((A.ver ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T.hashes)).eval H T.hashes,
    A.named ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T.hashes))

theorem verdict_congr {ω : (Fin N → Kp) × A.Ω} {T T' : Served Y D Kp Z Rn B N L} {H H' : D × W → C} {r : A.R}
    {σ : Fin N → Option S} (h : Alg3.Agree (A.allReads ω T H H' r σ) T T') :
    A.verdict ω T' H H' r σ = A.verdict ω T H H' r σ := by
  obtain ⟨a1, a2, a3⟩ := A.agree_parts h
  unfold verdict
  rw [Alg3.eval_congr _ _ a1, Alg3.eval_congr _ _ a2, Alg3.eval_congr _ _ a3]

variable [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn] [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z]
  [Nonempty B] [Nonempty M] (G : Signer K P Y W C S) (pick : A.St → Fin N → F → M)

theorem succeeds_congr {n Q QV len : ℕ} (m : Fin N → M) (z : A.Game F) (T)
    (h : Alg3.Agree (A.allReads z.ω.1 z.ω.2 z.H z.H z.r ((A.scheme.listed m).sigs G z)) z.ω.2 T)
    (hs : (A.scheme.listed m).Succeeds G n Q QV len (A.withT z T z.ys)) : (A.scheme.listed m).Succeeds G n Q QV len z := by
  obtain ⟨a1, a2, a3⟩ := A.agree_parts h
  have e : (A.scheme.listed m).sigs G (A.withT z T z.ys) = (A.scheme.listed m).sigs G z := rfl
  unfold Scheme.Succeeds Scheme.Accepts Scheme.trace Scheme.vq Scheme.out Scheme.st at hs ⊢
  rw [e] at hs
  generalize (A.scheme.listed m).sigs G z = σ at *
  simp only [scheme, withT, Alg3.run_fix, id] at hs ⊢
  rwa [Alg3.eval_congr _ _ a1, Alg3.eval_congr _ _ a2, Alg3.eval_congr _ _ a3, Alg3.asked_congr _ id id _ a2,
    Alg3.asked_congr _ id id _ a3, Alg3.asked_congr _ (·, z.ω.2) _ _ a1] at hs

theorem after_congr (z : A.Game F) (T ys) (h : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T) :
    A.after (A.withT z T ys) = A.after z := by
  simp only [after, Scheme.st, scheme, withT, Alg3.run_fix]
  rw [Alg3.eval_congr _ _ h]

theorem aim_congr (z : A.Game F) (T ys) (h : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T) :
    A.aim pick (A.withT z T ys) = A.aim pick z := by
  funext j
  simp only [aim, Scheme.st, scheme, withT, Alg3.run_fix]
  rw [Alg3.eval_congr _ _ h]

theorem after_derive (z : A.Game F) (d) : A.after (A.derive z d) = A.after z := rfl

theorem mu_congr (z : A.Game F) (T ys) (h : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T) :
    A.mu (A.withT z T ys) = A.mu z := by
  funext j
  rw [mu, A.after_congr z T ys h]
  rfl

omit [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn] [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z]
  [Nonempty B] [Nonempty M] A in
theorem reads_congr {X U V O : Type} (H : X → C) {T T' : (U → B) × (V → Y)} (p : Alg3 X C U B V Y O)
    (h : Alg3.Agree (p.reads H T) T T') : p.reads H T' = p.reads H T := by
  induction p with
  | ret o => rfl
  | hash x k ih => exact ih _ h
  | seed u k ih =>
    simp only [Alg3.reads, h.1 u (by simp [Alg3.reads])]
    rw [ih _ ⟨fun u hu => h.1 u (by simp [Alg3.reads, hu]), fun v hv => h.2 v (by simp [Alg3.reads, hv])⟩]
  | mask v k ih =>
    simp only [Alg3.reads, h.2 v (by simp [Alg3.reads])]
    rw [ih _ ⟨fun u hu => h.1 u (by simp [Alg3.reads, hu]), fun v hv => h.2 v (by simp [Alg3.reads, hv])⟩]

theorem old_congr (z : A.Game F) (T ys) (h : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T) :
    A.Old (A.withT z T ys) ↔ A.Old z := by
  have e : (A.setup (A.withT z T ys).ω.1).reads (A.withT z T ys).H (A.withT z T ys).ω.2 =
      (A.setup z.ω.1).reads z.H z.ω.2 := reads_congr _ _ h
  rw [Old, A.mu_congr z T ys h, e, Old]

theorem old_or_picked (j : Fin N) (z : A.Game F) {d : D} (h : ∃ l, .inl (.inr (l, update (A.mu z) j d l)) ∈
      (A.setup z.ω.1).reads z.H z.ω.2) :
    A.Old z ∨ .inl (.inr (j, d)) ∈ (A.setup z.ω.1).reads z.H z.ω.2 := by
  obtain ⟨l, hl⟩ := h
  by_cases e : l = j
  · subst e
    rw [update_self] at hl
    exact .inr hl
  · rw [update_of_ne e] at hl
    exact .inl (.inr ⟨l, hl⟩)

variable [Fintype W] [Fintype C] [Fintype F] [Nonempty C] [Nonempty F]

/-- Set-up seldom asks a signer for the digest of the message that the framing party picks later. -/
theorem Pr_picked {R : ℕ} (hR : ∀ ω H T, ((A.setup ω).reads H T).length ≤ R) {ν : ℝ} 
    (hF : A.scheme.FreshAfter (fun st => pick st.1) ν) (j : Fin N) :
    (Pr fun z : A.Game F => .inl (.inr (j, A.digest z.ω.1 j (A.aim pick z j z.f))) ∈ (A.setup z.ω.1).reads z.H z.ω.2) ≤ R * ν := by
  let g : Fin R → A.Game F → D := fun t z =>
    ((((A.setup z.ω.1).reads z.H z.ω.2)[t.val]?.bind Sum.getLeft?).bind Sum.getRight?).elim (A.mu z j) Prod.snd
  let l : Lens (A.Game F) ((A.scheme.Ω × (D × W → C)) × F) :=
    ⟨fun z => ((z.ω, z.H), z.f), fun z p => { z with ω := p.1.1, H := p.1.2, f := p.2 }, by simp, by simp, by simp⟩
  have one : ∀ t, (Pr fun z : A.Game F => A.digest z.ω.1 j (A.aim pick z j z.f) = g t z) ≤ ν := fun t =>
    l.Pr_le fun z => (Pr_mono fun p hp => hp).trans (hF j fun ω => g t { z with ω := ω.1, H := ω.2 })
  refine (Pr_mono fun z hz => ?_).trans ((Pr_exists_fin _).trans ((sum_le_sum fun t _ => one t).trans (by simp)))
  obtain ⟨t, ht, e⟩ := List.mem_iff_getElem.1 hz
  exact ⟨⟨t, ht.trans_le (hR ..)⟩, by simp only [g, List.getElem?_eq_getElem ht, e]; rfl⟩

/-- A scheme that is sound for lasting keys is sound for uniform keys and private nonces. -/
theorem sound_after {R T Q QV len : ℕ} {δ ε κ ν : ℝ} (hR : A.Reads R) (hS : A.Sound G pick T Q QV len δ ε κ)
    (hF : A.scheme.FreshAfter (fun st => pick st.1) ν) {u v : ℝ} (hu : 2 * (N * ((N + R) / Fintype.card Z)) ≤ u)
    (hv : N * ((N + R) / Fintype.card B) ≤ v) :
    A.scheme.SoundAimed G (fun st => pick st.1) (fun st => A.list st.1) L T Q QV len (δ + u + (κ + u + v))
      (ε + u + (κ + u + R * ν + v)) ∧ A.scheme.DistinctAfter (fun st => A.list st.1) (κ + u) := by
  have old : Pr (A.Old (F := F)) ≤ κ + u :=
    (A.untie A.Old (fun z => (A.setup z.ω.1).reads z.H z.ω.2) (fun _ => A.setup_le hR ..)
      fun z T h _ _ hz => (A.old_congr z T _ h).2 hz).trans (add_le_add hS.new hu)
  refine ⟨⟨?_, fun j => ?_⟩, ?_⟩
  · have h := A.transfer (F := F) A.mu (fun z => ¬ (A.scheme.listed (A.after z)).Succeeds G T Q QV len z)
      (fun z => A.allReads z.ω.1 z.ω.2 z.H z.H z.r ((A.scheme.listed (A.after z)).sigs G z))
      (fun z T' ys hT => A.mu_congr z T' ys (A.agree_parts hT).1) (fun z => hR ..)
      fun z T' hT hz hz' => hz (by
        rw [A.after_congr z T' _ (A.agree_parts hT).1] at hz'
        exact A.succeeds_congr G _ z T' hT hz')
    have h2 := h.trans (add_le_add (add_le_add le_rfl hu) (add_le_add
      ((Pr_mono fun z hz => show A.Old z from .inr (hz.imp fun _ => A.asked_setup)).trans old) hv))
    rw [Pr_not, Pr_not] at h2
    exact le_trans (by linarith) (sub_le_iff_le_add.1 (sub_le_comm.1 (le_trans h2 (add_le_add (add_le_add
      (sub_le_comm.1 hS.complete) le_rfl) le_rfl))) |> sub_le_iff_le_add.2)
  · let Hs := fun (z : A.Game F) (m : Fin N → M) (s : S) =>
      update z.H (A.digest z.ω.1 j (m j), G.point (G.pub (A.key z.ω.1 j)) s) (G.hash s)
    have fr : ∀ (pick : F → M) (z : A.Game F) m, (A.scheme.listed m).Framed G pick j z ↔
        ∃ s, A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) = some s ∧ pick z.f ≠ m j ∧
          (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
            (A.verdict z.ω.1 z.ω.2 z.H (Hs z m s) z.r (update ((A.scheme.listed m).sigs G z) j (some s))) := fun pick z m => by
      simp only [Scheme.Framed, verdict, scheme, Alg3.run_fix, id, Hs]
      rfl
    let rd := fun z : A.Game F =>
      A.allReads z.ω.1 z.ω.2 z.H ((A.scheme.sigOn G z j (A.digest z.ω.1 j (A.aim pick z j z.f))).elim z.H (Hs z (A.after z))) z.r
        (update ((A.scheme.listed (A.after z)).sigs G z) j (A.scheme.sigOn G z j (A.digest z.ω.1 j (A.aim pick z j z.f))))
    have h := A.transfer (fun z => update (A.mu z) j (A.digest z.ω.1 j (A.aim pick z j z.f)))
      (fun z => (A.scheme.listed (A.after z)).Framed G (A.aim pick z j) j z) rd (Q := R)
      (fun z T' ys hT => by rw [A.mu_congr z T' ys (A.agree_parts hT).1, A.aim_congr pick z T' ys (A.agree_parts hT).1]; rfl)
      (fun z => hR ..) fun z T' hT hz => by
        rw [A.after_congr z T' _ (A.agree_parts hT).1, A.aim_congr pick z T' _ (A.agree_parts hT).1]
        obtain ⟨s, h1, h2, h3⟩ := (fr _ z _).1 hz
        simp only [rd, h1, Option.elim] at hT
        exact (fr _ _ _).2 ⟨s, h1, h2, (congrArg (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
          (A.verdict_congr hT)).mpr h3⟩
    exact h.trans (add_le_add (add_le_add (hS.unframed j) hu) (add_le_add
      ((Pr_mono fun z hz => A.old_or_picked j z (hz.imp fun _ => A.asked_setup)).trans
        ((Pr_or _ _).trans (add_le_add old (A.Pr_picked pick (A.setup_le hR) hF j)))) hv))
  · let l : Lens (A.Game F) (A.scheme.Ω × (D × W → C)) :=
      ⟨fun z => (z.ω, z.H), fun z p => { z with ω := p.1, H := p.2 }, by simp, by simp, by simp⟩
    exact (l.Pr_get _).symm.trans_le ((Pr_mono fun z hz => show A.Old z from .inl hz).trans old)
end Lasting

namespace MLDSA
open Common
set_option exponentiation.threshold 7000
variable {M Ω₀ : Type} [Nonempty M] {N L : ℕ} (A : LastingDesign M N L) (e : A.Ω ≃ Tables M × Ω₀)

/-- The world inside the coins of a scheme with lasting keys. -/
def lastingWorld : Lens A.scheme.Ω (World N M) where
  get ω := World.of ω.1.1 (e ω.1.2).1
  set ω v := ((fun j => (v.rho j, v.s1 j, v.s2 j), e.symm ((v.expandA, v.ball, v.tr, v.mu), (e ω.1.2).2)), ω.2)
  get_set ω v := by simp [World.of]
  set_get ω := by simp [World.of]; rfl
  set_set ω v v' := by simp only [Equiv.apply_symm_apply]; rfl

theorem StockLasting.holds (h : StockLasting A e) : Holds A.scheme (lastingWorld A e) :=
  ⟨fun ω => h.key ω.1, fun ω => h.digest ω.1, fun _ _ => rfl⟩

theorem arith_lasting (δ ε κ : ℝ) {n k r c v x y z : ℝ} (n0 : 0 ≤ n) (k0 : 0 ≤ k) (r0 : 0 ≤ r) (c0 : 0 ≤ c)
    (nn : n ≤ n * n) (b1 : n * y ≤ n * v) (b2 : n * x ≤ n * (k * c)) (b4 : z ≤ n * (n + k) * c) (b5 : n * z ≤ n * (n * (n + k) * c)) :
    1 - δ - (n + 2) * κ - n * (ε + v) - n * (4 * n + 8) * (n + k + r) * c ≤
      1 - (δ + n * (n + r) * c + (κ + n * (n + r) * c + n * (n + r) * c) + z) - (κ + n * (n + r) * c) -
        n * (ε + n * (n + r) * c + (κ + n * (n + r) * c + r * c + n * (n + r) * c) + z + c + (y + x + (k + n) * c)) := by
  nlinarith [mul_le_mul_of_nonneg_right nn c0, mul_nonneg (mul_nonneg n0 n0) c0, mul_nonneg (mul_nonneg n0 k0) c0, mul_nonneg (mul_nonneg n0 r0) c0,
    mul_nonneg (mul_nonneg (mul_nonneg n0 n0) k0) c0, mul_nonneg (mul_nonneg (mul_nonneg n0 n0) r0) c0]

theorem size65_lasting_holds : Size65Lasting := by
  intro M Ω₀ X _ _ _ N L A e pick family T Q QV R len δ ε κ hN hL hX hp hS hR hSound p hp0
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have nr : (0 : ℝ) ≤ N * (N + R) := by positivity
  have hw := hS.holds A e
  have hF := hw.freshAfter pick hX hp fun st => family st.1
  obtain ⟨hH, hD⟩ := A.sound_after signer _ hR hSound hF (u := N * (N + R) * (1 / 2 ^ 253))
    (v := N * (N + R) * (1 / 2 ^ 253)) (by
      rw [card_Rho, ← mul_div_assoc, div_eq_mul_one_div, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) nr) (by
      rw [card_Dig, ← mul_div_assoc, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by norm_num) nr)
  have key := A.scheme.size_aimed signer _ _ Q hN (by positivity) (by positivity) hH hD hF hw.spread hw.returns
  have e1 : Real.logb 2 (1 / (1 / 2 ^ 6140)) = 6140 := by
    rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [e1] at key
  have l0 : (L : ℝ) ≤ 13107 := by exact_mod_cast hL
  have a0 : (L : ℝ) * (1 / 2 ^ 295) ≤ 1 / 2 ^ 253 := (mul_le_mul_of_nonneg_right l0 (by positivity)).trans (by norm_num)
  have a1 : (L : ℝ) * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) ≤ 1 / 2 ^ 54 :=
    (add_le_add_left (mul_le_mul_of_nonneg_right l0 (by positivity)) _).trans (by norm_num)
  have a2 : (L : ℝ) * Q * (1 / 2 ^ 6000) ≤ Q * (1 / 2 ^ 253) := by
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right l0 (by positivity)).trans (by norm_num)) q0
  have c0 : (0 : ℝ) ≤ 1 / 2 ^ 253 := by positivity
  have a4 : (N : ℝ) * (L * (1 / 2 ^ 295) + L * Q * (1 / 2 ^ 6000)) ≤ N * (N + Q) * (1 / 2 ^ 253) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp
    · have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h
      rw [mul_assoc (N : ℝ), add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (a0.trans (le_mul_of_one_le_left c0 n1)) a2) n0
  have := arith_lasting δ ε κ n0 q0 r0 c0 (by exact_mod_cast Nat.le_mul_self N) (mul_le_mul_of_nonneg_left a1 n0) (mul_le_mul_of_nonneg_left a2 n0)
    a4 (mul_le_mul_of_nonneg_left a4 n0)
  rw [mul_one_div ((N : ℝ) * (4 * N + 8) * (N + Q + R)) ((2 : ℝ) ^ 253)] at this
  have hl := Long.mono (key (hp0.trans_le this)) hp0 this
  exact ⟨hl, fun h8 => ⟨fun hq => bytes (k := 0) hl hN h8 (by norm_num) (by omega),
    fun hq => bytes (k := 64) hl hN h8 (by norm_num) hq⟩⟩
end MLDSA
end LowerBounds.Aggregate
