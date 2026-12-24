import LowerBounds.Aggregate.Statement.Hedged
import LowerBounds.Aggregate.Proof.Rare
/-! # From hedged nonces to private nonces

Start from the run with private nonces, draw `rnd` and a nonce seed for each signer, and write seeds and nonces into the
two tables. If no call reads a written place, the run is unchanged, and it is now a run with hedged signers. The map
that exchanges written and overwritten values is injective, so it loses no probability. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

theorem Pr_le_of_leftInv {Z : Type} [Fintype Z] (Φ Ψ : Z → Z) {E F : Z → Prop} (hinv : ∀ z, E z → Ψ (Φ z) = z)
    (h : ∀ z, E z → F (Φ z)) : Pr E ≤ Pr F := by
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.2 (card_le_card_of_injOn Φ (fun z hz => ?_) fun a ha b hb e => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢; exact h z hz
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    rw [← hinv a ha, e, hinv b hb]

/-- A fresh uniform value falls in a set of at most `n` values with probability at most `n / |T|`. -/
theorem Lens.Pr_hit {Z T : Type} [Fintype Z] [Fintype T] [Nonempty Z] [Nonempty T] (l : Lens Z T) (S : Z → Finset T)
    (hS : ∀ z t, S (l.set z t) = S z) {n : ℝ} (hn : ∀ z, ((S z).card : ℝ) ≤ n) :
    (Pr fun z => l.get z ∈ S z) ≤ n / Fintype.card T :=
  l.Pr_le fun z => by
    simp only [l.get_set, hS]
    unfold Pr
    refine div_le_div_of_nonneg_right (le_trans (Nat.cast_le.2 (card_le_card fun t ht => ?_)) (hn z)) (by positivity)
    simpa using ht

theorem extend_back {α β γ : Type} {f : α → β} (hf : Injective f) (g : α → γ) (e : β → γ) :
    extend f (fun a => e (f a)) (extend f g e) = e := by
  funext b
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h; rw [hf.extend_apply]
  · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h]

namespace Alg3
variable {X C U B V Y O O' : Type}
theorem run_fix (H : X → C) (T : (U → B) × (V → Y)) (g : O → O') (p : Alg3 X C U B V Y O) :
    (p.fix T g).run H = g (p.eval H T) := by
  induction p with
  | ret o => rfl
  | hash x k ih => exact ih _
  | seed u k ih => exact ih _
  | mask v k ih => exact ih _

/-- The tables `T'` agree with `T` on the listed places. -/
def Agree (l : List (U ⊕ V)) (T T' : (U → B) × (V → Y)) : Prop :=
  (∀ u, .inl u ∈ l → T'.1 u = T.1 u) ∧ ∀ v, .inr v ∈ l → T'.2 v = T.2 v

theorem eval_congr (H : X → C) {T T' : (U → B) × (V → Y)} (p : Alg3 X C U B V Y O) (h : Agree (p.reads H T) T T') :
    p.eval H T' = p.eval H T := by
  induction p with
  | ret o => rfl
  | hash x k ih => exact ih _ h
  | seed u k ih =>
    simp only [eval, h.1 u (by simp [reads])]
    exact ih _ ⟨fun u hu => h.1 u (by simp [reads, hu]), fun v hv => h.2 v (by simp [reads, hv])⟩
  | mask v k ih =>
    simp only [eval, h.2 v (by simp [reads])]
    exact ih _ ⟨fun u hu => h.1 u (by simp [reads, hu]), fun v hv => h.2 v (by simp [reads, hv])⟩

theorem asked_congr (H : X → C) {T T' : (U → B) × (V → Y)} (g g' : O → O') (p : Alg3 X C U B V Y O)
    (h : Agree (p.reads H T) T T') : asked H (p.fix T' g') = asked H (p.fix T g) := by
  induction p with
  | ret o => rfl
  | hash x k ih => exact congrArg (x :: ·) (ih _ h)
  | seed u k ih =>
    simp only [fix, h.1 u (by simp [reads])]
    exact ih _ ⟨fun u hu => h.1 u (by simp [reads, hu]), fun v hv => h.2 v (by simp [reads, hv])⟩
  | mask v k ih =>
    simp only [fix, h.2 v (by simp [reads])]
    exact ih _ ⟨fun u hu => h.1 u (by simp [reads, hu]), fun v hv => h.2 v (by simp [reads, hv])⟩
end Alg3

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} (A : Hedged K Y W C S M D Ks Rn B N L)

/-- The verifier's verdict and the named signers, when the aggregator gets `σ` and sees the challenge oracle `H'`. -/
def verdict (ω : A.Ω) (T : (Ks × Rn × D → B) × (B × Fin L → Y)) (H H' : D × W → C) (r : A.R)
    (σ : Fin N → Option S) : Bool × Finset (Fin N) :=
  ((A.ver ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T)).eval H T,
    A.named ((A.setup ω).eval H T) ((A.agg (A.shown ((A.setup ω).eval H T)) r σ).eval H' T))

theorem verdict_congr {ω : A.Ω} {T T' : (Ks × Rn × D → B) × (B × Fin L → Y)} {H H' : D × W → C} {r : A.R}
    {σ : Fin N → Option S} (h : Alg3.Agree (A.allReads ω T H H' r σ) T T') :
    A.verdict ω T' H H' r σ = A.verdict ω T H H' r σ := by
  unfold verdict
  rw [(A.setup ω).eval_congr H ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩,
    (A.agg _ r σ).eval_congr H' ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩,
    (A.ver _ _).eval_congr H ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩]

variable [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B] [Nonempty Y] [Nonempty B]

/-- The coins with other tables and other nonces. -/
def withT (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (T : (Ks × Rn × D → B) × (B × Fin L → Y))
    (ys : Fin N → Fin L → Y) : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L := { z with ω := (z.ω.1, T), ys := ys }

variable [Fintype W] [Fintype C] [Fintype F] [Nonempty Rn] [Nonempty C] [Nonempty F]

omit [Fintype W] [Fintype C] [Fintype F] [Nonempty Rn] [Nonempty C] [Nonempty F] in
/-- Tables that agree on the places read give the same calls, aggregate and verdict. -/
theorem succeeds_congr (G : Signer K P Y W C S) {n Q QV len : ℕ} (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (T)
    (h : Alg3.Agree (A.allReads z.ω.1 z.ω.2 z.H z.H z.r (A.scheme.sigs G z)) z.ω.2 T)
    (hs : A.scheme.Succeeds G n Q QV len (A.withT z T z.ys)) : A.scheme.Succeeds G n Q QV len z := by
  have a1 : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩
  have a2 : Alg3.Agree ((A.agg (A.shown ((A.setup z.ω.1).eval z.H z.ω.2)) z.r (A.scheme.sigs G z)).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩
  have a3 : Alg3.Agree ((A.ver ((A.setup z.ω.1).eval z.H z.ω.2) ((A.agg (A.shown ((A.setup z.ω.1).eval z.H z.ω.2)) z.r
      (A.scheme.sigs G z)).eval z.H z.ω.2)).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [allReads, hu]), fun v hv => h.2 v (by simp [allReads, hv])⟩
  have e : A.scheme.sigs G (A.withT z T z.ys) = A.scheme.sigs G z := rfl
  unfold Scheme.Succeeds Scheme.Accepts Scheme.trace Scheme.vq Scheme.out Scheme.st at hs ⊢
  rw [e] at hs
  generalize A.scheme.sigs G z = σ at *
  simp only [scheme, withT, Alg3.run_fix, id] at hs ⊢
  rwa [Alg3.eval_congr _ _ a1, Alg3.eval_congr _ _ a2, Alg3.eval_congr _ _ a3, Alg3.asked_congr _ id id _ a2,
    Alg3.asked_congr _ id id _ a3, Alg3.asked_congr _ (·, z.ω.2) _ _ a1] at hs

/-- An event that depends on the tables only through at most `Q` places is at most `ζ` likelier with private nonces. -/
theorem transfer (d : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → Fin N → D) (hd : ∀ z T ys, d (A.withT z T ys) = d z)
    (E : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → Prop) (rd : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → List _) {Q : ℕ}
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
  have main : (Pr fun w : Z => E (l1.get w) ∧ (¬ ∃ j, (lR j).get w ∈ SR j w) ∧ ¬ ∃ j, (lB j).get w ∈ SB j w) ≤
      Pr fun w : Z => E (A.derive (l2.get w).1 (l2.get w).2 (d (l2.get w).1)) := by
    refine Pr_le_of_leftInv Φ Ψ ?_ ?_
    · rintro ⟨⟨z, rnd⟩, b⟩ ⟨-, h1, h2⟩
      have i1 : Injective (π z rnd) := fun i j e => inj rnd _ h1 (congrArg (·.2.1) e)
      have i2 : Injective (τ b) := fun x y e =>
        Prod.ext (inj b _ h2 (congrArg Prod.fst e)) (congrArg (fun p : B × Fin L => p.2) e)
      have e1 : π (Φ ((z, rnd), b)).1.1 rnd = π z rnd := by funext j; simp only [π, Φ, hd]; rfl
      have e2 : (fun j => extend (π z rnd) b z.ω.2.1 (π z rnd j)) = b := funext fun j => i1.extend_apply _ _ _
      show Ψ (Φ ((z, rnd), b)) = ((z, rnd), b)
      simp only [Ψ, show (Φ ((z, rnd), b)).1.2 = rnd from rfl, e1]
      simp only [Φ, withT, e2, extend_back i1, i2.extend_apply]
      rw [show (fun x : Fin N × Fin L => z.ω.2.2 (τ b (x.1, x.2))) = fun x => z.ω.2.2 (τ b x) from rfl, extend_back i2]
      rfl
    · rintro ⟨⟨z, rnd⟩, b⟩ ⟨h0, h1, h2⟩
      have i1 : Injective (π z rnd) := fun i j e => inj rnd _ h1 (congrArg (·.2.1) e)
      have i2 : Injective (τ b) := fun x y e =>
        Prod.ext (inj b _ h2 (congrArg Prod.fst e)) (congrArg (fun p : B × Fin L => p.2) e)
      have key := hE z (extend (π z rnd) b z.ω.2.1, extend (τ b) (fun x => z.ys x.1 x.2) z.ω.2.2) ⟨fun u hu => ?_, fun v hv => ?_⟩ h0
      · convert key using 1
        simp only [l2, Φ, derive, hd]
        simp only [withT]
        congr 1
        funext j i
        rw [show (A.stored z.ω.1 j, rnd j, d z j) = π z rnd j from rfl, i1.extend_apply,
          show (b j, i) = τ b (j, i) from rfl, i2.extend_apply]
      · refine extend_apply' _ _ _ fun ⟨j, e⟩ => h1 ⟨j, mem_union_right _ (List.mem_toFinset.2 ?_)⟩
        exact List.mem_filterMap.2 ⟨_, hu, by rw [← e]; rfl⟩
      · refine extend_apply' (f := τ b) (fun x => z.ys x.1 x.2) z.ω.2.2 v fun ⟨x, e⟩ =>
          h2 ⟨x.1, mem_union_right _ (List.mem_toFinset.2 ?_)⟩
        exact List.mem_filterMap.2 ⟨_, hv, by rw [← e]; rfl⟩
  rw [← l1.Pr_get E, ← l2.Pr_get fun p => E (A.derive p.1 p.2 (d p.1))]
  refine (Pr_mono fun w hw => ?_).trans ((Pr_or _ _).trans ((add_le_add main ((Pr_or _ _).trans
    (add_le_add hR hB))).trans (le_of_eq (by ring))))
  tauto
end Hedged

theorem hedging_holds : Hedging := by
  intro K P Y W C S M D F Ks Rn B _ _ _ _ _ _ _ _ _ _ _ _ _ N L G A pick R n Q QV len δ ε hR hS ζ
  refine ⟨?_, fun j => ?_⟩
  · have h := A.transfer (F := F) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (fun z => ¬ A.scheme.Succeeds G n Q QV len z)
      (fun z => A.allReads z.ω.1 z.ω.2 z.H z.H z.r (A.scheme.sigs G z)) (fun z => hR ..)
      fun z T hT hz hz' => hz (A.succeeds_congr G z T hT hz')
    rw [Pr_not, Pr_not] at h
    have := hS.complete
    simp only [ζ]; linarith
  · let Hs := fun (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (s : S) =>
      update z.H (A.scheme.mu z.ω j, G.point (G.pub (A.key z.ω.1 j)) s) (G.hash s)
    have fr : ∀ z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L, A.scheme.Framed G pick j z ↔
        ∃ s, A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) = some s ∧ pick z.f ≠ A.msg z.ω.1 j ∧
          (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2)
            (A.verdict z.ω.1 z.ω.2 z.H (Hs z s) z.r (update (A.scheme.sigs G z) j (some s))) := fun z => by
      simp only [Scheme.Framed, Hedged.verdict, Hedged.scheme, Alg3.run_fix, id, Hs]
    have h := A.transfer (fun z => update (A.scheme.mu z.ω) j (A.digest z.ω.1 j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => A.scheme.Framed G pick j z)
      (fun z => (A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f))).elim [] fun s =>
        A.allReads z.ω.1 z.ω.2 z.H (Hs z s) z.r (update (A.scheme.sigs G z) j (some s)))
      (Q := R) (fun z => by
        cases A.scheme.sigOn G z j (A.digest z.ω.1 j (pick z.f)) with
        | none => simp
        | some s => exact hR ..)
      fun z T hT hz => by
        obtain ⟨s, h1, h2, h3⟩ := (fr z).1 hz
        simp only [h1, Option.elim] at hT
        exact (fr _).2 ⟨s, h1, h2, (congrArg (fun v : Bool × Finset (Fin N) => v.1 = true ∧ j ∈ v.2) (A.verdict_congr hT)).mpr h3⟩
    have := hS.unframed j
    simp only [ζ]; linarith
end LowerBounds.Aggregate
