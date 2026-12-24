import LowerBounds.Aggregate.History.Proof.Fold
/-! # Hedged signers after a history

The exchange of `Hedged.transfer`, where the signed digests may depend on the places of the two tables that the run reads. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} (A : Hedged K Y W C S M D Ks Rn B N L)
  [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B] [Nonempty Y] [Nonempty B]
  [Fintype W] [Fintype C] [Fintype F] [Nonempty Rn] [Nonempty C] [Nonempty F]

theorem transfer_read (d : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → Fin N → D)
    (E : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → Prop) (rd : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → List _) {Q : ℕ}
    (hd : ∀ z T ys, Alg3.Agree (rd z) z.ω.2 T → d (A.withT z T ys) = d z)
    (hQ : ∀ z, (rd z).length ≤ Q) (hE : ∀ z T, Alg3.Agree (rd z) z.ω.2 T → E z → E (A.withT z T z.ys)) :
    Pr E ≤ (Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) => E (A.derive p.1 p.2 (d p.1))) +
      N * (N + Q) * (1 / Fintype.card Rn + 1 / Fintype.card B) := by
  let Z := (Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn)) × (Fin N → B)
  let l1 : Lens Z (Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) :=
    ⟨fun w => w.1.1, fun w z => ((z, w.1.2), w.2), by simp, by simp, by simp⟩
  let l2 : Lens Z (Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn)) :=
    ⟨fun w => w.1, fun w p => (p, w.2), by simp, by simp, by simp⟩
  let lR : Fin N → Lens Z Rn := fun j =>
    ⟨fun w => w.1.2 j, fun w t => ((w.1.1, update w.1.2 j t), w.2), by simp, by simp, by simp⟩
  let lB : Fin N → Lens Z B := fun j => ⟨fun w => w.2 j, fun w t => (w.1, update w.2 j t), by simp, by simp, by simp⟩
  let SR : Fin N → Z → Finset Rn := fun j w =>
    (univ.erase j).image w.1.2 ∪ ((rd w.1.1).filterMap fun x => x.getLeft?.map fun u => u.2.1).toFinset
  let SB : Fin N → Z → Finset B := fun j w =>
    (univ.erase j).image w.2 ∪ ((rd w.1.1).filterMap fun x => x.getRight?.map fun v => v.1).toFinset
  have size : ∀ {T : Type} (j : Fin N) (v : Fin N → T) (z) (g : _ → Option T),
      ((((univ.erase j).image v ∪ ((rd z).filterMap g).toFinset).card : ℕ) : ℝ) ≤ N + Q := fun j v z g => by
    have h1 : ((univ.erase j).image v).card ≤ N := card_image_le.trans ((card_erase_le).trans (by simp))
    have h2 := (List.toFinset_card_le ((rd z).filterMap g)).trans ((List.length_filterMap_le g _).trans (hQ z))
    exact_mod_cast (card_union_le _ _).trans (add_le_add h1 h2)
  have img : ∀ {T : Type} (j : Fin N) (v : Fin N → T) (t : T),
      (univ.erase j).image (update v j t) = (univ.erase j).image v := fun j v t =>
    image_congr fun i hi => update_of_ne (ne_of_mem_erase (mem_coe.1 hi)) _ _
  have hR : (Pr fun w : Z => ∃ j, (lR j).get w ∈ SR j w) ≤ N * ((N + Q) / Fintype.card Rn) :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (lR j).Pr_hit (SR j) (fun w t => by simp only [SR, lR, img])
      fun w => size j _ _ _).trans (by simp))
  have hB : (Pr fun w : Z => ∃ j, (lB j).get w ∈ SB j w) ≤ N * ((N + Q) / Fintype.card B) :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (lB j).Pr_hit (SB j) (fun w t => by simp only [SB, lB, img])
      fun w => size j _ _ _).trans (by simp))
  let π : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → (Fin N → Rn) → Fin N → Ks × Rn × D := fun z rnd j =>
    (A.stored z.ω.1 j, rnd j, d z j)
  let τ : (Fin N → B) → Fin N × Fin L → B × Fin L := fun b x => (b x.1, x.2)
  let Φ : Z → Z := fun w =>
    ((A.withT w.1.1 (extend (π w.1.1 w.1.2) w.2 w.1.1.ω.2.1, extend (τ w.2) (fun x => w.1.1.ys x.1 x.2) w.1.1.ω.2.2)
      fun j i => w.1.1.ω.2.2 (τ w.2 (j, i)), w.1.2), fun j => w.1.1.ω.2.1 (π w.1.1 w.1.2 j))
  let Ψ : Z → Z := fun w =>
    let b := fun j => w.1.1.ω.2.1 (π w.1.1 w.1.2 j)
    ((A.withT w.1.1 (extend (π w.1.1 w.1.2) w.2 w.1.1.ω.2.1, extend (τ b) (fun x => w.1.1.ys x.1 x.2) w.1.1.ω.2.2)
      fun j i => w.1.1.ω.2.2 (τ b (j, i)), w.1.2), b)
  have inj : ∀ {T : Type} (v : Fin N → T) (s : Fin N → Finset T),
      (¬ ∃ j, v j ∈ (univ.erase j).image v ∪ s j) → Injective v := fun v s h i j e => by
    by_contra hij
    exact h ⟨j, mem_union_left _ (mem_image.2 ⟨i, mem_erase.2 ⟨hij, mem_univ _⟩, e⟩)⟩
  have agree : ∀ z rnd b, (¬ ∃ j, (lR j).get ((z, rnd), b) ∈ SR j ((z, rnd), b)) →
      (¬ ∃ j, (lB j).get ((z, rnd), b) ∈ SB j ((z, rnd), b)) →
      Alg3.Agree (rd z) z.ω.2 (extend (π z rnd) b z.ω.2.1, extend (τ b) (fun x => z.ys x.1 x.2) z.ω.2.2) :=
    fun z rnd b h1 h2 => ⟨fun u hu => by
      refine extend_apply' _ _ _ fun ⟨j, e⟩ => h1 ⟨j, mem_union_right _ (List.mem_toFinset.2 ?_)⟩
      exact List.mem_filterMap.2 ⟨_, hu, by rw [← e]; rfl⟩, fun v hv => by
      refine extend_apply' (f := τ b) (fun x => z.ys x.1 x.2) z.ω.2.2 v fun ⟨x, e⟩ =>
        h2 ⟨x.1, mem_union_right _ (List.mem_toFinset.2 ?_)⟩
      exact List.mem_filterMap.2 ⟨_, hv, by rw [← e]; rfl⟩⟩
  have main : (Pr fun w : Z => E (l1.get w) ∧ (¬ ∃ j, (lR j).get w ∈ SR j w) ∧ ¬ ∃ j, (lB j).get w ∈ SB j w) ≤
      Pr fun w : Z => E (A.derive (l2.get w).1 (l2.get w).2 (d (l2.get w).1)) := by
    refine Pr_le_of_leftInv Φ Ψ ?_ ?_
    · rintro ⟨⟨z, rnd⟩, b⟩ ⟨-, h1, h2⟩
      have hd' := fun ys => hd z _ ys (agree z rnd b h1 h2)
      have i1 : Injective (π z rnd) := fun i j e => inj rnd _ h1 (congrArg (·.2.1) e)
      have i2 : Injective (τ b) := fun x y e =>
        Prod.ext (inj b _ h2 (congrArg Prod.fst e)) (congrArg (fun p : B × Fin L => p.2) e)
      have e1 : π (Φ ((z, rnd), b)).1.1 rnd = π z rnd := funext fun j =>
        congrArg (fun t => (A.stored z.ω.1 j, rnd j, t)) (congrFun (hd' _) j)
      have e2 : (fun j => extend (π z rnd) b z.ω.2.1 (π z rnd j)) = b := funext fun j => i1.extend_apply _ _ _
      show Ψ (Φ ((z, rnd), b)) = ((z, rnd), b)
      simp only [Ψ, show (Φ ((z, rnd), b)).1.2 = rnd from rfl, e1]
      simp only [Φ, withT, e2, extend_back i1, i2.extend_apply]
      rw [show (fun x : Fin N × Fin L => z.ω.2.2 (τ b (x.1, x.2))) = fun x => z.ω.2.2 (τ b x) from rfl, extend_back i2]
      rfl
    · rintro ⟨⟨z, rnd⟩, b⟩ ⟨h0, h1, h2⟩
      have hd' := fun ys => hd z _ ys (agree z rnd b h1 h2)
      have i1 : Injective (π z rnd) := fun i j e => inj rnd _ h1 (congrArg (·.2.1) e)
      have i2 : Injective (τ b) := fun x y e =>
        Prod.ext (inj b _ h2 (congrArg Prod.fst e)) (congrArg (fun p : B × Fin L => p.2) e)
      have key := hE z _ (agree z rnd b h1 h2) h0
      have e3 : d (l2.get (Φ ((z, rnd), b))).1 = d z := hd' _
      rw [e3]
      convert key using 1
      simp only [l2, Φ, derive]
      simp only [withT]
      congr 1
      funext j i
      rw [show (A.stored z.ω.1 j, rnd j, d z j) = π z rnd j from rfl, i1.extend_apply,
        show (b j, i) = τ b (j, i) from rfl, i2.extend_apply]
  rw [← l1.Pr_get E, ← l2.Pr_get fun p => E (A.derive p.1 p.2 (d p.1))]
  refine (Pr_mono fun w hw => ?_).trans ((Pr_or _ _).trans ((add_le_add main ((Pr_or _ _).trans
    (add_le_add hR hB))).trans (le_of_eq (by ring))))
  tauto

/-- The same design on the messages `m`. -/
abbrev listed (m : Fin N → M) : Hedged K Y W C S M D Ks Rn B N L := { A with msg := fun _ => m }

variable (G : Signer K P Y W C S) (pick : F → M) (list : A.St → Fin N → M)

omit [Fintype W] [Fintype C] [Fintype F] [Nonempty Rn] [Nonempty C] [Nonempty F] in
theorem after_congr (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (T ys) {H' σ}
    (h : Alg3.Agree (A.allReads z.ω.1 z.ω.2 z.H H' z.r σ) z.ω.2 T) : A.after list (A.withT z T ys) = A.after list z := by
  simp only [after, Scheme.st, scheme, withT, Alg3.run_fix]
  rw [(A.setup z.ω.1).eval_congr z.H ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩]

theorem hedging_after {R T Q QV len : ℕ} {δ ε : ℝ} (hR : A.Reads R) (hS : A.SoundAfter G pick list T Q QV len δ ε) :
    A.scheme.SoundAfter G pick (fun st => list st.1) L T Q QV len
      (δ + N * (N + R) * (1 / Fintype.card Rn + 1 / Fintype.card B))
      (ε + N * (N + R) * (1 / Fintype.card Rn + 1 / Fintype.card B)) := by
  refine ⟨?_, fun j => ?_⟩
  · have h := A.transfer_read (F := F) (fun z j => A.digest z.ω.1 j (A.after list z j))
      (fun z => ¬ (A.scheme.listed (A.after list z)).Succeeds G T Q QV len z)
      (fun z => A.allReads z.ω.1 z.ω.2 z.H z.H z.r ((A.scheme.listed (A.after list z)).sigs G z))
      (fun z T' ys hT => by rw [A.after_congr list z T' ys hT]; rfl) (fun z => hR ..)
      fun z T' hT hz hz' => hz (by
        rw [A.after_congr list z T' _ hT] at hz'
        exact (A.listed (A.after list z)).succeeds_congr G z T' hT hz')
    rw [Pr_not, Pr_not] at h
    have := hS.complete
    exact le_trans (by linarith) (sub_le_iff_le_add.1 (sub_le_comm.1 (le_trans h (add_le_add (sub_le_comm.1 this) le_rfl))) |>
      sub_le_iff_le_add.2)
  · let Hs := fun (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (m : Fin N → M) (s : S) =>
      update z.H (A.digest z.ω.1 j (m j), G.point (G.pub (A.key z.ω.1 j)) s) (G.hash s)
    have fr : ∀ (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) m, (A.scheme.listed m).Framed G pick j z ↔
        ∃ s, A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) = some s ∧ pick z.f ≠ m j ∧
          (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
            (A.verdict z.ω.1 z.ω.2 z.H (Hs z m s) z.r (update ((A.scheme.listed m).sigs G z) j (some s))) := fun z m => by
      simp only [Scheme.Framed, Hedged.verdict, Hedged.scheme, Alg3.run_fix, id, Hs]
      rfl
    let rd := fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L =>
      A.allReads z.ω.1 z.ω.2 z.H ((A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f))).elim z.H (Hs z (A.after list z))) z.r
        (update ((A.scheme.listed (A.after list z)).sigs G z) j (A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f))))
    have h := A.transfer_read
      (fun z => update (fun l => A.digest z.ω.1 l (A.after list z l)) j (A.digest z.ω.1 j (pick z.f)))
      (fun z => (A.scheme.listed (A.after list z)).Framed G pick j z) rd (Q := R)
      (fun z T' ys hT => by rw [A.after_congr list z T' ys hT]; rfl) (fun z => hR ..)
      fun z T' hT hz => by
        rw [A.after_congr list z T' _ hT]
        obtain ⟨s, h1, h2, h3⟩ := (fr z _).1 hz
        simp only [rd, h1, Option.elim] at hT
        exact (fr _ _).2 ⟨s, h1, h2, (congrArg (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2) (A.verdict_congr hT)).mpr h3⟩
    exact h.trans (add_le_add (hS.unframed j) le_rfl)
end Hedged

namespace MLDSA
open Common
set_option exponentiation.threshold 7000

theorem arith_after (δ ε κ : ℝ) {n k r c u v x y z : ℝ} (n0 : 0 ≤ n) (k0 : 0 ≤ k) (r0 : 0 ≤ r) (c0 : 0 ≤ c)
    (a : u ≤ n * (n + r) * c) (b1 : n * y ≤ n * v) (b2 : n * x ≤ n * (k * c)) (b3 : n * u ≤ n * (n * (n + r) * c))
    (b4 : z ≤ n * (n + k) * c) (b5 : n * z ≤ n * (n * (n + k) * c)) :
    1 - δ - κ - n * (ε + v) - n * (2 * n + 4) * (n + k + r) * c ≤
      1 - (δ + u + z) - κ - n * (ε + u + z + (y + x + (k + n) * c)) := by
  nlinarith [mul_nonneg (mul_nonneg n0 n0) c0, mul_nonneg (mul_nonneg n0 k0) c0, mul_nonneg (mul_nonneg n0 r0) c0,
    mul_nonneg (mul_nonneg (mul_nonneg n0 n0) k0) c0, mul_nonneg (mul_nonneg (mul_nonneg n0 n0) r0) c0]

theorem size65_after : Size65After := by
  intro M Ω₀ _ _ N L A e pick list T Q QV R len δ ε κ hN hL hp hS hR hSound hD p hp0
  have hH := A.hedging_after signer pick list hR hSound
  simp only [card_Rho, card_Dig] at hH
  have key := size_after signer A.scheme pick _ L T Q QV len _ _ _ _ _ _ _ _ hN (by positivity) (by positivity) hH hD
    (digests A e hS hp).fresh (spread A e hS) (returns A e hS)
  have e1 : Real.logb 2 (1 / (1 / 2 ^ 6140)) = 6140 := by
    rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [e1] at key
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have l0 : (L : ℝ) ≤ 13107 := by exact_mod_cast hL
  have a0 : (L : ℝ) * (1 / 2 ^ 295) ≤ 1 / 2 ^ 255 := (mul_le_mul_of_nonneg_right l0 (by positivity)).trans (by norm_num)
  have a1 : (L : ℝ) * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) ≤ 1 / 2 ^ 54 :=
    (add_le_add_left (mul_le_mul_of_nonneg_right l0 (by positivity)) _).trans (by norm_num)
  have a2 : (L : ℝ) * Q * (1 / 2 ^ 6000) ≤ Q * (1 / 2 ^ 255) := by
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right l0 (by positivity)).trans (by norm_num)) q0
  have a3 : (N : ℝ) * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ N * (N + R) * (1 / 2 ^ 255) :=
    mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have c0 : (0 : ℝ) ≤ 1 / 2 ^ 255 := by positivity
  have a4 : (N : ℝ) * (L * (1 / 2 ^ 295) + L * Q * (1 / 2 ^ 6000)) ≤ N * (N + Q) * (1 / 2 ^ 255) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp
    · have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h
      rw [mul_assoc (N : ℝ), add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (a0.trans (le_mul_of_one_le_left c0 n1)) a2) n0
  have := arith_after δ ε κ n0 q0 r0 c0 a3 (mul_le_mul_of_nonneg_left a1 n0) (mul_le_mul_of_nonneg_left a2 n0)
    (mul_le_mul_of_nonneg_left a3 n0) a4 (mul_le_mul_of_nonneg_left a4 n0)
  rw [mul_one_div _ ((2 : ℝ) ^ 255)] at this
  have hl := Long.mono (key (hp0.trans_le this)) hp0 this
  exact ⟨hl, fun h8 => ⟨fun hq => bytes (k := 0) hl hN h8 (by norm_num) (by omega),
    fun hq => bytes (k := 64) hl hN h8 (by norm_num) hq⟩⟩
end MLDSA
end LowerBounds.Aggregate
