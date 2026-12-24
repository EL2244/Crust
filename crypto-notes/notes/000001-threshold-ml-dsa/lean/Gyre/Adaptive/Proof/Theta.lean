import Gyre.Adaptive.Proof.Bump
import Gyre.Engine.Proof.Theta
/-! # The bijection on coins, key and draws, for the set of parties that fall -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {F : Finset (Party p)}

/-- Bijections that touch disjoint coordinates compose, and each keeps its fact, which may also read coordinates that none touches. -/
theorem exists_compose_still {X I C : Type} {T : C → Type} (get : (c : C) → X → T c) (touch : I → C → Prop) (Fact : I → X → X → Prop)
    (Rel : X → X → Prop) (hrefl : ∀ x, Rel x x) (htrans : ∀ x y z, Rel x y → Rel y z → Rel x z) (still : C → Prop) (L : List I)
    (hs : ∀ i ∈ L, ∀ c, still c → ¬ touch i c) (hL : L.Nodup)
    (apart : ∀ i ∈ L, ∀ i' ∈ L, ∀ c, touch i c → touch i' c → i = i')
    (congr : ∀ i ∈ L, ∀ x x' y y', (∀ c, touch i c ∨ still c → get c x = get c y) → (∀ c, touch i c ∨ still c → get c x' = get c y') →
      Fact i x x' → Fact i y y')
    (one : ∀ i ∈ L, ∃ Λ : X ≃ X, ∀ x, (∀ c, ¬ touch i c → get c (Λ x) = get c x) ∧ Fact i x (Λ x) ∧ Rel x (Λ x)) :
    ∃ Θ : X ≃ X, ∀ x, (∀ c, (∀ i ∈ L, ¬ touch i c) → get c (Θ x) = get c x) ∧ (∀ i ∈ L, Fact i x (Θ x)) ∧ Rel x (Θ x) := by
  induction L with
  | nil => exact ⟨Equiv.refl X, fun x => ⟨fun _ _ => rfl, by simp, hrefl x⟩⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨Θ, hΘ⟩ := ih (fun j hj => hs j (.tail _ hj)) hL (fun j hj j' hj' => apart j (.tail _ hj) j' (.tail _ hj')) (fun j hj => congr j (.tail _ hj))
      fun j hj => one j (.tail _ hj)
    obtain ⟨Λ, hΛ⟩ := one i (.head _)
    refine ⟨Θ.trans Λ, fun x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΘ x
    obtain ⟨g1, g2, g3⟩ := hΛ (Θ x)
    have hd : ∀ j ∈ L, ∀ c, touch i c → ¬ touch j c := fun j hj c hc hc' => hi (apart i (.head _) j (.tail _ hj) c hc hc' ▸ hj)
    refine ⟨fun c hc => (g1 c (hc i (.head _))).trans (h1 c fun j hj => hc j (.tail _ hj)), fun j hj => ?_, htrans _ _ _ h3 g3⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact congr j (.head _) _ _ _ _ (fun c hc => h1 c fun j' hj' => hc.elim (hd j' hj' c) (hs j' (.tail _ hj') c)) (fun _ _ => rfl) g2
    · exact congr j (.tail _ hj) _ _ _ _ (fun _ _ => rfl) (fun c hc => (g1 c fun hc' => hc.elim (hd j hj c hc') fun h => hs i (.head _) c h hc').symm) (h2 j hj)

theorem lift_strong (hp : Bound F) (Δ : Type) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p))
    (hh : ∀ i ∈ D, i ∉ F → (h i).bind (·.points) = none ∧ ∃ m ∈ M i, m < p.procs)
    (hc : ∀ i ∈ D, i ∈ F → ∃ k ∈ h i, k.points.isSome ∨ ∃ m ∈ M i, ∀ j ∈ D, j ∉ F → M j ≠ some m)
    (hM : ∀ i ∈ D, ∀ j ∈ D, i ∉ F → j ∉ F → M i = M j → i = j)
    (r : ℕ) (hr : r ≤ p.rows) (hk : ∀ i ∈ D, i ∉ F → ∃ k ∈ h i, k.rows = r)
    (γ : Party p → Ext Fq) (Θ : (Fin (r * (#D - p.f)) → Fq) × Δ ≃ (Fin (r * (#D - p.f)) → Fq) × Δ) :
    ∃ Λ : Coins p × Δ ≃ Coins p × Δ, ∀ ω δ,
      ((fun x => tapeClear (Λ (ω, δ)).1 M D h x.val), (Λ (ω, δ)).2) = Θ (fun x => tapeClear ω M D h x.val, δ) ∧
      (∀ m : Fin p.procs, (∀ i ∈ D, i ∉ F → M i ≠ some m.val) → (Λ (ω, δ)).1 m = ω m) ∧
      (∀ m t, ∃ a : Fq, Coins.of (Λ (ω, δ)).1 m t = ω.of m t + a • bumpCoef F) ∧
      ∀ i ∈ D, i ∉ F → ∀ m ∈ M i, header r (Coins.of (Λ (ω, δ)).1 m) (γ i) = header r (ω.of m) (γ i) := by
  let d := #D - p.f
  have hd : d = #D - p.f := rfl
  have hle : d ≤ #(D \ F) := by
    have := le_card_sdiff F D; have := hp.card; omega
  obtain ⟨A, hA, hAd⟩ := exists_subset_card_eq hle
  have hAD : ∀ i ∈ A, i ∈ D ∧ i ∉ F := fun i hi => mem_sdiff.1 (hA hi)
  obtain ⟨sol, hsol⟩ := exists_solve hp.ok.1 A d hAd
  let amt (e : Fin (r * d) → Fq) (i : Party p) : Rows p Fq :=
    balanced (γ i) fun t => sol (fun g => nth e (t * d + g)) i
  have amt_add (e e' : Fin (r * d) → Fq) (i) : amt (e + e') i = amt e i + amt e' i := by
    simp only [amt]; rw [← balanced_add]; congr 1; funext t
    have : (fun g => nth (e + e') (t * d + g)) = (fun g => nth e (t * d + g)) + fun g => nth e' (t * d + g) := by
      funext g; exact nth_add _ _ _
    rw [this, map_add]; rfl
  let sh : (Fin (r * d) → Fq) →+ Coins p := AddMonoidHom.mk'
    (fun e m t => (∑ i ∈ A, if M i = some m.val then amt e i t else 0) • bumpCoef F) (by
      intro e e'; funext m t
      simp only [Pi.add_apply, ← add_smul, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun i _ => ?_
      split <;> simp [amt_add])
  have sh_of (e) (i) (hi : i ∈ D) (hi' : i ∉ F) (m) (hm : M i = some m) (hm' : m < p.procs) (t) :
      Coins.of (sh e) m t = (if i ∈ A then amt e i t else 0) • bumpCoef F := by
    rw [Coins.of, nth_lt _ _ hm']
    show (∑ j ∈ A, if M j = some m then amt e j t else 0) • bumpCoef F = _
    congr 1
    have hne : ∀ j ∈ A, j ≠ i → (if M j = some m then amt e j t else 0) = 0 := fun j hj hne =>
      if_neg fun hj' => hne (hM j (hAD j hj).1 i hi (hAD j hj).2 hi' (hj'.trans hm.symm))
    by_cases hiA : i ∈ A
    · rw [sum_eq_single_of_mem i hiA hne, if_pos hm, if_pos hiA]
    · rw [if_neg hiA]; exact sum_eq_zero fun j hj => hne j hj fun h => hiA (h ▸ hj)
  have hval (ω : Coins p) (e) : (fun x : Fin (r * d) => tapeClear (ω + sh e) M D h x.val) =
      (fun x : Fin (r * d) => tapeClear ω M D h x.val) + e := by
    funext x
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by have := x.isLt; simp [h0] at this
    have htr : x.val / d < r := Nat.div_lt_of_lt_mul (x.isLt.trans_eq (mul_comm _ _))
    have ht : x.val / d < p.rows := by omega
    have ht' : x.val / d < p.rows + 16 := by omega
    have key : ∀ i ∈ D, (rowPoly (ω + sh e) M h i ⟨_, ht'⟩).eval 0 = (rowPoly ω M h i ⟨_, ht'⟩).eval 0 +
        if i ∈ A then sol (fun g => nth e (x.val / d * d + g)) i else 0 := by
      intro i hi
      by_cases hiC : i ∈ F
      · obtain ⟨k, hk, hk'⟩ := hc i hi hiC
        have : i ∉ A := fun hiA => (hAD i hiA).2 hiC
        rw [if_neg this, add_zero]
        rcases hk' with hk' | ⟨m, hm, hm'⟩
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
          simp only [rowPoly, Option.mem_def.1 hk, hv]
        · have e0 : Coins.of (ω + sh e) m = ω.of m := by
            rw [Coins.of_add]; unfold Coins.of nth; split
            · refine add_eq_left.2 (funext fun t => ?_)
              show (∑ j ∈ A, if M j = some m then amt e j t else 0) • bumpCoef F = 0
              rw [sum_eq_zero fun j hj => if_neg (hm' j (hAD j hj).1 (hAD j hj).2), zero_smul]
            · exact add_zero _
          simp only [rowPoly, Option.mem_def.1 hk, Option.mem_def.1 hm, Option.getD_some, e0]
      · obtain ⟨h1, m, hm, hm'⟩ := hh i hi hiC
        have hr (ω : Coins p) : rowPoly ω M h i ⟨_, ht'⟩ = (ω.of m ⟨_, ht'⟩).poly := by
          unfold rowPoly
          obtain ⟨k, hk, hk'⟩ := hk i hi hiC
          rw [Option.mem_def] at hk
          have : k.points = none := by simpa [hk] using h1
          simp [hk, this, Option.mem_def.1 hm, trim, hk', htr.not_ge]
        rw [hr, hr, Poly.eval_zero_poly, Poly.eval_zero_poly, Coins.of_add, Pi.add_apply, Pi.add_apply,
          sh_of e i hi hiC m hm hm']
        simp [bumpCoef_zero, amt, balanced, ht]
    simp only [tapeClear, tapePoly, eval_finsetSum, eval_mul, eval_C, Pi.add_apply, ← hd, nth_lt _ _ ht']
    rw [sum_congr rfl fun i hi => by rw [key i hi, mul_add], sum_add_distrib]
    congr 1
    have hAD' : A ⊆ D := fun i hi => (hAD i hi).1
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hAD', hsol _ _ (Nat.mod_lt _ hd0), Nat.div_add_mod',
      nth_lt _ _ x.isLt]
  obtain ⟨Λ, hΛ⟩ := exists_lift (fun (ω : Coins p) (x : Fin (r * d)) => tapeClear ω M D h x.val) sh hval Θ
  refine ⟨Λ, fun ω δ => ?_⟩
  obtain ⟨h1, e, he⟩ := hΛ ω δ
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro m hm; rw [he]; funext t
    show ω m t + (∑ i ∈ A, if M i = some m.val then amt e i t else 0) • bumpCoef F = _
    rw [sum_eq_zero fun i hi => if_neg (hm i (hAD i hi).1 (hAD i hi).2), zero_smul, add_zero]
  · intro m t; rw [he, Coins.of_add]
    by_cases hm : m < p.procs
    · exact ⟨_, by rw [Pi.add_apply]; congr 1; unfold Coins.of; rw [nth_lt _ _ hm]; rfl⟩
    · exact ⟨0, by rw [Pi.add_apply]; congr 1; unfold Coins.of; rw [nth_ge _ _ (by omega)]; simp⟩
  · intro i hi hiC m hm
    obtain ⟨-, m', hm1, hm'⟩ := hh i hi hiC
    obtain rfl : m = m' := by rw [Option.mem_def] at hm hm1; simpa [hm] using hm1
    rw [he, Coins.of_add]
    simp only [header]; congr 1; funext k
    have : (fun t => trim r (ω.of m + Coins.of (sh e) m) t k) = (fun t => trim r (ω.of m) t k) +
        fun t => (if i ∈ A then amt e i t else 0) * bumpCoef F k := by
      funext t
      by_cases ht : r ≤ t.val ∧ t.val < p.rows
      · have h0 : (fun g => nth e (t * d + g)) = 0 := funext fun g =>
          nth_ge _ _ ((Nat.mul_le_mul_right d ht.1).trans (Nat.le_add_right _ _))
        simp [trim, ht, amt, balanced, h0]
      · simp only [trim, ht, if_false, Pi.add_apply]; rw [sh_of e i hi hiC m hm hm']; rfl
    rw [this, total_add]
    by_cases hiA : i ∈ A
    · simp only [hiA, if_true, amt, total_balanced, add_zero]
    · have h0 := total_balanced (p := p) (γ i) 0 0
      simp only [mul_zero] at h0
      simp only [hiA, if_false, zero_mul, h0, add_zero]

variable {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) {N : ℕ}
/-- What the bijection of the batch `b` gives, from `x` to `x'`. -/
def Fact (F : Finset (Party p)) (π : Record p) (b : Used p) (x x' : Draws p G N) : Prop := ∀ D h V, b.view = .dealt D h :: V →
  (∀ i m, Deals F b i m → ∀ k ∈ h i, header (rowsOf b.sid) (x'.1.of m) k.gamma = header (rowsOf b.sid) (x.1.of m) k.gamma) ∧
  ∀ s1, (clear Γ H E x'.1 b.sid D h s1).True V → (∀ s2, (clear Γ H E x.1 b.sid D h s2).True V) ∧
    (b.sid.1 = .keygen → ∀ m, materialOf x'.1 b = some m → m = x.2.1.material) ∧
    ∀ name w B, b.sid.1 = .sign name w B → ∀ (j : Fin N) a, π.calls[j.val]? = some (b.sid, a) →
      ∀ r ∈ (readyOf E x'.1 b)[a]?, r = G.ready (E name.rho) (Γ.pub r) (x.2.2 j)
def touches (F : Finset (Party p)) (π : Record p) (b : Used p) : ℕ ⊕ Unit ⊕ Fin N → Prop
  | .inl m => ∃ i, Deals F b i m | .inr (.inl _) => b.sid.1 = .keygen | .inr (.inr j) => ∃ a, π.calls[j.val]? = some (b.sid, a)
def Bumped (F : Finset (Party p)) (x x' : Draws p G N) : Prop := ∀ m t, ∃ a : Fq, x'.1.of m t = x.1.of m t + a • bumpCoef F

theorem tapeClear_congr {ω ω' : Coins p} {M : Members p} {D : Finset (Party p)} {h : Party p → Option (Header p)}
    (hh : ∀ i ∈ D, (∃ k ∈ h i, k.points.isSome) ∨ ∃ m ∈ M i, ω.of m = ω'.of m) : tapeClear ω M D h = tapeClear ω' M D h := by
  funext x
  simp only [tapeClear, tapePoly]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  congr 2; funext t
  rcases hh i hi with ⟨k, hk, hk'⟩ | ⟨m, hm, he⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk'
    simp only [rowPoly, Option.mem_def.1 hk, hv]
  · simp only [rowPoly, Option.mem_def.1 hm, Option.getD_some, he]

/-- A bijection on the extracted values of a batch, lifted to all coins and draws. -/
theorem lift_batch (hp : Bound F) {π : Record p} (hπ : Formed Γ H E F π N) {b : Used p} (hb : b ∈ π.batches) {D h V}
    (hV : b.view = .dealt D h :: V)
    (Θ : (Fin (size b.sid D) → Fq) × KeyDraw × (Fin N → G.Draw) ≃ (Fin (size b.sid D) → Fq) × KeyDraw × (Fin N → G.Draw)) :
    ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      ((fun y => tapeClear (Λ x).1 b.sid.2 D h y.val), (Λ x).2) = Θ (fun y => tapeClear x.1 b.sid.2 D h y.val, x.2) ∧
      (∀ m, (¬ ∃ i, Deals F b i m) → (Λ x).1.of m = x.1.of m) ∧ Bumped G F x (Λ x) ∧
      ∀ i m, Deals F b i m → ∀ k ∈ h i, header (rowsOf b.sid) ((Λ x).1.of m) k.gamma = header (rowsOf b.sid) (x.1.of m) k.gamma := by
  obtain ⟨D', h', V', hV', hT, -, -, hh, hc⟩ := hπ.head b hb
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  obtain ⟨Λ, hΛ⟩ := lift_strong hp (KeyDraw × (Fin N → G.Draw)) b.sid.2 D' h'
    (fun i hi hiC => by
      obtain ⟨⟨k, hk, hk', -⟩, hm⟩ := hh i hi hiC
      exact ⟨by simp [Option.mem_def.1 hk, hk'], hm⟩)
    (fun i hi hiC => by
      obtain ⟨k, hk, c⟩ := hc i hi hiC
      exact ⟨k, hk, c.imp id fun ⟨m, hm, c⟩ => ⟨m, hm, fun j hj hjC e => c b hb j ⟨_, _, _, hV, hj, hjC, e⟩⟩⟩)
    (fun i hi j hj hiC hjC e => by
      obtain ⟨-, m, hm, -⟩ := hh i hi hiC
      exact (hπ.apart b hb b hb i j m ⟨_, _, _, hV, hi, hiC, hm⟩ ⟨_, _, _, hV, hj, hjC, e ▸ hm⟩).2)
    (rowsOf b.sid) (min_le_left _ _) (fun i hi hiC => by
      obtain ⟨⟨k, hk, -, hk'⟩, -⟩ := hh i hi hiC
      exact ⟨k, hk, hk'⟩) (fun i => (h' i).elim 0 (·.gamma)) Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x.1 x.2
  refine ⟨h1, fun m hm => ?_, h3, fun i m hd k hk => ?_⟩
  · unfold Coins.of nth
    split
    · exact h2 _ fun i hi hiC e => hm ⟨i, _, _, _, hV, hi, hiC, e⟩
    · rfl
  · obtain ⟨D'', h'', V'', hV'', hi, hiC, hm⟩ := hd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D'' = D' ∧ h'' = h') ∧ V'' = V' := by simpa [hV] using hV''.symm
    have := h4 i hi hiC m hm
    simpa only [Option.mem_def.1 hk, Option.elim_some] using this

theorem one_key (hp : Bound F) {π : Record p} (hπ : Formed Γ H E F π N) {b : Used p} (hb : b ∈ π.batches)
    (hk : b.sid.1 = .keygen) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ touches F π b c → coord G c (Λ x) = coord G c x) ∧ Fact G H E F π b x (Λ x) ∧ Bumped G F x (Λ x) := by
  obtain ⟨D, h, V, hV, -, l1, l2, -, -⟩ := hπ.head b hb
  rw [hV] at l1 l2
  have locks := clear_locksAt G H E l1 l2
  have hn : 2944 + 11544 ≤ size b.sid D := by
    by_contra hn
    have := (locks 0 0).1
    simp [clear, hk, programIn, hn, Plan.stop_run] at this
  have hclear (ω s1) : clear Γ H E ω b.sid D h s1 = batch (tapeClear ω b.sid.2 D h)
      (keyPrepare fun i => nth (fun y : Fin (size b.sid D) => tapeClear ω b.sid.2 D h y.val) (2944 + i)) (keyRest E) := by
    simp only [clear, hk, programIn, hn, if_true, keygen_eq]
    congr 2; funext i; rw [nth_tape _ _ (by have := i.isLt; omega)]
  obtain ⟨Θ, hΘ⟩ := redraw_key (Δ := Fin N → G.Draw) hn V
  obtain ⟨Λ, hΛ⟩ := lift_batch G H E hp hπ hb hV Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x
  obtain ⟨g1, g2⟩ := hΘ (fun y => tapeClear x.1 b.sid.2 D h y.val) x.2.1 x.2.2
  rw [show (x.2.1, x.2.2) = x.2 from rfl, ← h1] at g1 g2
  refine ⟨?_, fun D' h' V' hV' => ?_, h3⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · exact (hc hk).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (congrFun g1 j)
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h4, fun s1 ht => ?_⟩
  have hp1 : (clear Γ H E (Λ x).1 b.sid D' h' s1).Pass V' := ⟨locks _ _, ht⟩
  rw [hclear] at hp1
  obtain ⟨g3, g4⟩ := g2 (keyRest E) (keyRest E) (pass_congr (fun y hy => nth_tape _ _ (by omega)) hp1)
  refine ⟨fun s2 => ?_, fun _ m hm => g4 m ?_, fun name w B e => by simp [hk] at e⟩
  · rw [hclear]; exact (pass_congr (fun y hy => (nth_tape _ _ (by omega)).symm) g3).2
  · rw [← hm, materialOf, hV]
    congr 3; funext i; exact nth_tape (n := size b.sid D') (tapeClear (Λ x).1 b.sid.2 D' h') (2944 + i.val) (by have := i.isLt; omega)

theorem one_sign (hp : Bound F) {π : Record p} (hπ : Formed Γ H E F π N) {b : Used p} (hb : b ∈ π.batches) {name w B₀}
    (hk : b.sid.1 = .sign name w B₀) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ touches F π b c → coord G c (Λ x) = coord G c x) ∧ Fact G H E F π b x (Λ x) ∧ Bumped G F x (Λ x) := by
  obtain ⟨D, h, V, hV, -, l1, l2, -, -⟩ := hπ.head b hb
  rw [hV] at l1 l2
  have locks := clear_locksAt G H E l1 l2
  have hn : 2944 ≤ size b.sid D := by
    by_contra hn
    have := (locks 0 0).1
    simp [clear, hk, programIn, hn, Plan.stop_run] at this
  obtain ⟨B, hB⟩ : ∃ B, B = min B₀ ((size b.sid D - 2944) / Γ.len) := ⟨_, rfl⟩
  have hBn : 2944 + Γ.len * B ≤ size b.sid D := by
    have := (Nat.mul_le_mul_left Γ.len (hB ▸ min_le_right _ _ : B ≤ (size b.sid D - 2944) / Γ.len)).trans (Nat.mul_div_le _ _)
    omega
  have hprep (τ : ℕ → Fq) : prepareAll Γ (E name.rho) B τ =
      prepareAll Γ (E name.rho) B (nth fun y : Fin (size b.sid D) => τ y.val) := by
    unfold prepareAll; congr 1
    refine List.map_congr_left fun a ha => ?_
    congr 1; funext i
    have := Nat.mul_le_mul_left Γ.len (Nat.succ_le_of_lt (List.mem_range.1 ha))
    have := i.isLt
    rw [nth_tape _ _ (by rw [Nat.mul_succ] at *; omega)]
  have hclear (ω s1) : ∃ k, clear Γ H E ω b.sid D h s1 = batch (tapeClear ω b.sid.2 D h)
      (prepareAll Γ (E name.rho) B (nth fun y : Fin (size b.sid D) => tapeClear ω b.sid.2 D h y.val)) k := by
    simp only [clear, hk, programIn, hn, if_true, sign_eq, ← hB, ← hprep]
    exact ⟨_, rfl⟩
  let S := slots Γ (E name.rho) B V
  have hS : S.Nodup := List.nodup_range.filter _
  let L : List (Fin N) := (List.finRange N).filter fun j => ∃ a, π.calls[j.val]? = some (b.sid, a) ∧ a < S.length
  let σ (j : Fin N) : ℕ := S.getD ((π.calls[j.val]?).elim 0 (·.2)) 0
  have hL (j) : j ∈ L ↔ ∃ a, π.calls[j.val]? = some (b.sid, a) ∧ a < S.length := by simp [L]
  have hσ (j : Fin N) (a) (ha : π.calls[j.val]? = some (b.sid, a)) (ha' : a < S.length) : σ j = S[a] := by
    simp only [σ, ha, Option.elim_some, List.getD_eq_getElem _ _ ha']
  obtain ⟨Θ, hΘ⟩ := redraw_sign G (K := KeyDraw) (E name.rho) hBn V L ((List.nodup_finRange N).filter _) σ
    (fun j hj => by
      obtain ⟨a, ha, ha'⟩ := (hL j).1 hj
      rw [hσ j a ha ha']
      exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem ha')).1)
    (fun j hj j' hj' e => by
      obtain ⟨a, ha, ha'⟩ := (hL j).1 hj
      obtain ⟨a', hb, hb'⟩ := (hL j').1 hj'
      rw [hσ j a ha ha', hσ j' a' hb hb', hS.getElem_inj_iff] at e
      subst e
      exact Fin.ext ((List.getElem?_inj (List.getElem?_eq_some_iff.1 ha).1 hπ.calls.1).1 (ha.trans hb.symm)))
  obtain ⟨Λ, hΛ⟩ := lift_batch G H E hp hπ hb hV Θ
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΛ x
  obtain ⟨g0, g1, g2⟩ := hΘ (fun y => tapeClear x.1 b.sid.2 D h y.val) x.2.1 x.2.2
  rw [show (x.2.1, x.2.2) = x.2 from rfl, ← h1] at g0 g1 g2
  refine ⟨?_, fun D' h' V' hV' => ?_, h3⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) g0
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (g1 j fun hj => hc (((hL j).1 hj).imp fun _ h => h.1))
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h4, fun s1 ht => ?_⟩
  have hp1 : (clear Γ H E (Λ x).1 b.sid D' h' s1).Pass V' := ⟨locks _ _, ht⟩
  obtain ⟨k1, hk1⟩ := hclear (Λ x).1 s1
  rw [hk1] at hp1
  obtain ⟨g3, g4⟩ := g2 k1 k1 (pass_congr (fun y hy => nth_tape _ _ (by omega)) hp1)
  refine ⟨fun s2 => ?_, fun e => by simp [hk] at e, fun name' w' B' e j a hj r hr => ?_⟩
  · obtain ⟨k2, hk2⟩ := hclear x.1 s2
    rw [hk2]; exact (pass_congr (fun y hy => (nth_tape _ _ (by omega)).symm) g3).2
  · obtain ⟨rfl, rfl, rfl⟩ : name = name' ∧ w = w' ∧ B₀ = B' := by simpa [hk] using e
    have hw := walk_of_pass hp1
    have hr' : readyOf E (Λ x).1 b = readyIn (prepareAll Γ (E name.rho) B
        (nth fun y : Fin (size b.sid D') => tapeClear (Λ x).1 b.sid.2 D' h' y.val)).run.2 := by
      rw [← hprep] at hw ⊢
      unfold prepareAll at hw ⊢
      simp only [readyOf, hk, hV, ← hB, hw, Option.getD_some, readyIn]
      congr 1; funext c; cases c <;> rfl
    rw [Option.mem_def, hr'] at hr
    obtain ⟨sl, hs1, hs2⟩ := slot_of_ready G _ _ _ V' hw a r hr
    obtain ⟨ha', hs3⟩ := List.getElem?_eq_some_iff.1 hs1
    refine g4 j ((hL j).2 ⟨a, hj, ha'⟩) r ?_
    rw [hσ j a hj ha', ← hs2, ← hs3]

theorem thetaExists : ThetaExists := by
  intro p Γ G H E N F π hp hπ
  have hkey : ∀ b ∈ π.batches, b.sid.1 = .keygen → b = π.key := fun b hb e => by
    rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · obtain ⟨_, _, _, e'⟩ := hπ.uses b hb
      simp [e] at e'
  obtain ⟨Θ, hΘ⟩ := exists_compose_still (T := fun _ => Rows p (Poly p) ⊕ KeyDraw ⊕ G.Draw) (coord G) (touches F π) (Fact G H E F π)
    (Bumped G F) (fun _ _ _ => ⟨0, by simp⟩) (fun x y z h h' m t => by
      obtain ⟨a, ha⟩ := h m t; obtain ⟨a', ha'⟩ := h' m t
      exact ⟨a + a', by rw [ha', ha, add_smul, add_assoc]⟩)
    (fun c => ∀ b ∈ π.batches, ¬ touches F π b c) π.batches (fun b hb c hc => hc b hb)
    (List.Nodup.of_map _ hπ.nodup)
    (by
      rintro b hb b' hb' (m | _ | j) h h'
      · obtain ⟨i, h⟩ := h; obtain ⟨i', h'⟩ := h'
        exact (hπ.apart b hb b' hb' i i' m h h').1
      · exact (hkey b hb h).trans (hkey b' hb' h').symm
      · obtain ⟨a, h⟩ := h; obtain ⟨a', h'⟩ := h'
        exact List.inj_on_of_nodup_map hπ.nodup hb hb' (congrArg Prod.fst (Option.some.inj (h.symm.trans h'))))
    (fun b hb x x' y y' e e' hf D h V hV => by
      obtain ⟨D', h', V', hV', -, -, -, hh, hc⟩ := hπ.head b hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
      have ht {x y : Draws p G N} (e : ∀ c, touches F π b c ∨ (∀ b ∈ π.batches, ¬ touches F π b c) → coord G c x = coord G c y) :
          tapeClear x.1 b.sid.2 D' h' = tapeClear y.1 b.sid.2 D' h' := tapeClear_congr fun i hi => by
        by_cases hiC : i ∈ F
        · obtain ⟨k, hk, c | ⟨m, hm, c⟩⟩ := hc i hi hiC
          · exact .inl ⟨k, hk, c⟩
          · exact .inr ⟨m, hm, Sum.inl.inj (e (.inl m) (.inr fun b' hb' ⟨i', h⟩ => c b' hb' i' h))⟩
        · obtain ⟨-, m, hm, -⟩ := hh i hi hiC
          exact .inr ⟨m, hm, Sum.inl.inj (e (.inl m) (.inl ⟨i, _, _, _, hV, hi, hiC, hm⟩))⟩
      obtain ⟨f1, f2⟩ := hf D' h' V' hV
      refine ⟨fun i m hd k hk => ?_, fun s1 h1 => ?_⟩
      · rw [← Sum.inl.inj (e (.inl m) (.inl ⟨i, hd⟩)), ← Sum.inl.inj (e' (.inl m) (.inl ⟨i, hd⟩))]; exact f1 i m hd k hk
      have hm : materialOf y'.1 b = materialOf x'.1 b := by simp only [materialOf, hV, ht e']
      have hr : readyOf (Γ := Γ) E y'.1 b = readyOf E x'.1 b := by
        unfold readyOf; rw [hV]; cases b.sid.1 <;> simp only [ht e']
      obtain ⟨f3, f4, f5⟩ := f2 s1 (by rw [clear, ht e']; exact h1)
      refine ⟨fun s2 => by rw [clear, ← ht e]; exact f3 s2, fun hk m hm' => ?_, fun name w B hk j a hj r hr' => ?_⟩
      · rw [← Sum.inl.inj (Sum.inr.inj (e (.inr (.inl ())) (.inl hk)))]; exact f4 hk m (hm ▸ hm')
      · rw [← Sum.inr.inj (Sum.inr.inj (e (.inr (.inr j)) (.inl ⟨a, hj⟩)))]; exact f5 name w B hk j a hj r (hr ▸ hr'))
    (fun b hb => by
      cases hk : b.sid.1 with
      | keygen => exact one_key G H E hp hπ hb hk
      | sign name w B => exact one_sign G H E hp hπ hb hk)
  refine ⟨Θ, fun x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hΘ x
  refine ⟨?_, fun b hb D h V s1 hV ht => ((h2 b hb D h V hV).2 s1 ht).1, fun ht hs => ?_,
    fun b hb ht name w B hk => ?_⟩
  · choose W hW using h3
    have at0 (m t) : (Θ x).1.of m t 0 = x.1.of m t 0 + W m t := by rw [hW]; simp [bumpCoef_zero]
    refine ⟨fun n => W n, funext fun n => funext fun t => ?_, fun n => ?_⟩
    · have := hW n t
      rwa [Coins.of, Coins.of, nth_lt _ _ n.2, nth_lt _ _ n.2] at this
    by_cases hn : ∃ b ∈ π.batches, ∃ i, Deals F b i n
    · obtain ⟨b, hb, i, hd⟩ := hn
      obtain ⟨D, h, V, hV, -, -, -, hh, -⟩ := hπ.head b hb
      refine .inr ⟨b, hb, D, h, V, i, hV, hd, fun k hk => ?_⟩
      obtain ⟨D', h', V', hV', hi, hiF, -⟩ := id hd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
      obtain ⟨⟨k', hk', -, hr⟩, -⟩ := hh i hi hiF
      obtain rfl : k' = k := Option.some.inj ((Option.mem_def.1 hk').symm.trans hk)
      have e := congrArg (·.sigma 0) ((h2 b hb _ _ _ hV).1 i n hd k' hk)
      have e' : (fun t => trim (rowsOf b.sid) ((Θ x).1.of n) t 0) =
          (fun t => trim (rowsOf b.sid) (x.1.of n) t 0) + trim (rowsOf b.sid) (W n) := by
        funext t; simp only [trim, Pi.add_apply]; split <;> simp [at0]
      simp only [header] at e
      rw [e', total_add] at e
      rw [hr]; exact add_eq_left.1 e
    · refine .inl (funext fun t => ?_)
      have e := Sum.inl.inj (h1 (.inl n) fun b hb ⟨i, hi⟩ => hn ⟨b, hb, i, hi⟩)
      have := at0 n t
      rw [e] at this
      exact left_eq_add.1 this
  · obtain ⟨D, h, V, hV, -⟩ := hπ.head _ (.head _)
    rw [hV] at ht
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    rw [hm, ((h2 _ (.head _) D h V hV).2 _ ht).2.1 hπ.key m hm]
  · obtain ⟨D, h, V, hV, -⟩ := hπ.head b (.tail _ hb)
    rw [hV] at ht
    exact ((h2 b (.tail _ hb) D h V hV).2 _ ht).2.2 name w B hk
end Gyre.Adaptive
