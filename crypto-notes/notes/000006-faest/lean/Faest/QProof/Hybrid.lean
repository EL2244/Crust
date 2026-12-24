import Faest.QProof.Deg
import Faest.QProof.RunA
import Faest.Proof.ProbAtMost
/-! The generic hybrid theorem and the resampling step, in the `runA` semantics. -/
namespace Faest
open Prog
variable {m d : Nat} {S : Sig} {α σ : Type}

theorem Tri.trans0 {a b e c c' m : Rat} (h : Tri a b c m) (k : Tri b e c' m) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hb : 0 ≤ b) (he : 0 ≤ e) (hm : 0 ≤ m) : Tri a e (c + c') m := by
  rcases Rat.le_iff_lt_or_eq.1 hc with p | p
  · rcases Rat.le_iff_lt_or_eq.1 hc' with p' | p'
    · exact h.trans k p p' hm
    · subst p'
      exact h.mono Rat.le_refl (k.le_of_zero he) ⟨hc, by grind⟩ ⟨hm, Rat.le_refl⟩
  · subst p
    exact k.mono (h.le_of_zero hb) Rat.le_refl ⟨hc', by grind⟩ ⟨hm, Rat.le_refl⟩

theorem NN_nonneg (LT) (φ : PState m d) : 0 ≤ NN LT φ := Es_nonneg fun _ => qnorm_nonneg _

theorem QF.zero {K : QState d → Rat} (h : QF K) : K (fun _ => 0) = 0 :=
  Rat.le_antisymm (by have := h.le fun _ => 0; rwa [qnorm_zero] at this) (h.nonneg _)

theorem QF.split {β : Type} [Enum β] {K : β → QState d → Rat} (h : ∀ y, QF (K y)) (z : β) (ψ : QState d) :
    K z ψ = lsum Enum.elems fun y => K y fun w => ind (z = y) * ψ w := by
  rw [← lsum_pick' z fun y => K y ψ]
  refine lsum_congr fun y _ => ?_
  by_cases e : z = y
  · simp [ind_true e]
  · simp [ind_false e, (h y).zero]

theorem free_mix {LT : List Query} (B : Fn m) (x : Query) :
    Free (fun q => q ∈ LT ∧ q ∉ (if x ∈ LT then [x] else [])) fun H => mix LT B H x := fun H H' s => by
  unfold mix; split
  · rename_i h; exact s x (by simp [h])
  · rfl

theorem wr_mix {LT : List Query} {ws : Cache m} (h : ∀ e ∈ ws, e.1 ∉ LT) (B H : Fn m) :
    wr ws (mix LT B H) = mix LT (wr ws B) H := by
  funext q
  unfold wr ovr mix
  by_cases k : q ∈ LT
  · have : ws.lookup q = none := by
      rw [List.lookup_eq_none_iff]
      intro e he; simpa using fun z : q = e.1 => h e he (z ▸ k)
    simp [k, this]
  · simp [k]

/-- Push a bound through a classical program that reads at most `n` points of `T`. -/
theorem tri_ev {T : Query → Bool} {LT : List Query} (hT : ∀ x ∈ LT, T x = true) {B : Fn m} {c : Rat}
    {P : α → Prop} {F G : α → Fn m → QState d → Rat} (hF : ∀ a H, QF (F a H)) (hG : ∀ a H, QF (G a H))
    {tm : Nat} (h : ∀ a φ, P a → DegS LT tm φ →
      Tri (E0 LT fun H => F a H (φ H)) (E0 LT fun H => G a H (φ H)) c (NN LT φ))
    (p : Prog (RO m) α) : ∀ (n t : Nat) (φ : PState m d), p.AtMost T n → p.All P → t + n ≤ tm → DegS LT t φ →
    Tri (E0 LT fun H => p.ev (mix LT B H) fun a => F a H (φ H))
      (E0 LT fun H => p.ev (mix LT B H) fun a => G a H (φ H)) c (NN LT φ) := by
  induction p with
  | pure a => exact fun n t φ _ hp ht hφ => h a φ hp (hφ.mono (by omega))
  | unif j k ih =>
    intro n t φ ha hp ht hφ
    have := Tri.avg fun i => ih i n t φ (ha i) (hp i) ht hφ
    simp only [ev_unif, E0, Es_avg] at *
    rwa [avg_const] at this
  | query x k ih =>
    intro n t φ ha hp ht hφ
    have ⟨a1, a2⟩ := atMost_query.1 ha
    have := Tri.lsum (l := Enum.elems) fun y _ => ih y _ _ (onto (fun H => mix LT B H x) y φ) (a2 y) (hp y)
      (show t + (if x ∈ LT then [x] else []).length + _ ≤ tm by
        by_cases e : x ∈ LT
        · have := a1 (hT x e); simp only [e, hT x e, ite_true, List.length_singleton]; omega
        · simp only [e, ite_false, List.length_nil]; split <;> omega)
      (hφ.onto (free_mix B x) y)
    simp only [E0, NN, ← Es_lsum] at this
    have e : ∀ (F : α → Fn m → QState d → Rat), (∀ a H, QF (F a H)) → ∀ H,
        (Prog.query x k : Prog (RO m) α).ev (mix LT B H) (fun a => F a H (φ H)) =
        lsum Enum.elems fun y => (k y).ev (mix LT B H) fun a => F a H (onto (fun H => mix LT B H x) y φ H) :=
      fun F hF H => QF.split (K := fun y ψ => (k y).ev (mix LT B H) fun a => F a H ψ)
        (fun _ => QF.ev _ _ fun a => hF a H) _ _
    have e' : ∀ H, qnorm (φ H) = lsum Enum.elems fun y => qnorm (onto (fun H => mix LT B H x) y φ H) :=
      fun H => QF.split (K := fun _ => qnorm) (fun _ => by
        simpa using QF.mul (d := d) (c := 1) (by decide) (by decide)) _ _
    simp only [E0, NN, e F hF, e G hG]
    rwa [funext e']

/-- Resampling the points `X` behind the back of the state. -/
theorem resample {LT X : List Query} (hX : ∀ x ∈ X, x ∈ LT) (φ : PState m d)
    (F : Fn m → QState d → Rat) (hF : ∀ H, QF (F H)) :
    Tri (E0 LT fun H => F H (φ H)) (E0 LT fun H => Es X (fun H' => F H' (φ H)) H) 2
      (E0 LT fun H => qnorm (qsub (φ H) (PiS X φ H))) := by
  have fr : Free (· ∈ X) (PiS X φ) := fun H H' k => funext fun w => free_Es_self X _ H H' k
  have a1 : Tri (E0 LT fun H => F H (φ H)) (E0 LT fun H => F H (PiS X φ H)) 1
      (E0 LT fun H => qnorm (qsub (φ H) (PiS X φ H))) :=
    Tri.Es fun H => (hF H).close (φ H) (PiS X φ H)
  have a2 : (E0 LT fun H => F H (PiS X φ H)) = E0 LT fun H => Es X (fun H' => F H' (PiS X φ H)) H := by
    unfold E0; rw [← Es_tower hX]
    exact Es_congr fun H => Es_congr_on fun H' s => by rw [fr.same (fun _ k => k) s]
  have a3 : Tri (E0 LT fun H => Es X (fun H' => F H' (PiS X φ H)) H)
      (E0 LT fun H => Es X (fun H' => F H' (φ H)) H) 1 (E0 LT fun H => qnorm (qsub (φ H) (PiS X φ H))) :=
    Tri.Es fun H => by
      have := Tri.Es (L := X) (H := H) fun H' => (hF H').close (PiS X φ H) (φ H)
      rwa [Es_const, qnorm_qsub_comm] at this
  rw [a2] at a1
  have := a1.trans a3 (by decide) (by decide) (Es_nonneg fun _ => qnorm_nonneg _)
  rwa [show (1 : Rat) + 1 = 2 by decide +kernel] at this

theorem inf_avg {Ω : Type} [Enum Ω] {LT : List Query} (hn : LT.Nodup) {t : Nat} {φ : PState m d}
    (hφ : DegS LT t φ) (X : Ω → List Query) (hX : ∀ ω, ∀ x ∈ X ω, x ∈ LT) {p : Rat} (hp0 : 0 ≤ p)
    (hp : ∀ x ∈ LT, avg (fun ω => ind (x ∈ X ω)) ≤ p) :
    avg (fun ω => E0 LT fun H => qnorm (qsub (φ H) (PiS (X ω) φ H))) ≤ p * t * NN LT φ := by
  classical
  have k : ∀ ω, (E0 LT fun H => qnorm (qsub (φ H) (PiS (X ω) φ H))) ≤
      lsum LT fun x => ind (x ∈ X ω) * E0 LT fun H => qnorm (qsub (φ H) (PiS [x] φ H)) := fun ω => by
    have e : PiS (X ω) φ = PiS (LT.filter fun x => decide (x ∈ X ω)) φ := by
      funext H w; exact Es_set (fun x => by simpa using hX ω x) _ _
    rw [e]
    refine Rat.le_trans (piS_le (fun x h => (List.mem_filter.1 h).1) φ _) ?_
    rw [lsum_filter]
    refine lsum_mono fun x _ => ?_
    by_cases h : x ∈ X ω <;> simp [h, ind_true, ind_false, E0]
  refine Rat.le_trans (avg_mono k) ?_
  rw [avg_lsum]
  refine Rat.le_trans (lsum_mono (g := fun x => p * E0 LT fun H => qnorm (qsub (φ H) (PiS [x] φ H)))
    fun x hx => ?_) ?_
  · rw [avg_mul_right]
    exact Rat.mul_le_mul_of_nonneg_right (hp x hx) (Es_nonneg fun _ => qnorm_nonneg _)
  · rw [lsum_mul_left, Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (inf_sum hn hφ _) hp0

/-- Both together: coins `ω` choose the points and the continuation. -/
theorem resample_avg {Ω : Type} [Enum Ω] {LT : List Query} (hn : LT.Nodup) {t : Nat} {φ : PState m d}
    (hφ : DegS LT t φ) (X : Ω → List Query) (hX : ∀ ω, ∀ x ∈ X ω, x ∈ LT) {p r : Rat} (hp0 : 0 ≤ p)
    (hp : ∀ x ∈ LT, avg (fun ω => ind (x ∈ X ω)) ≤ p) (hr : p * t ≤ r * r)
    (F : Ω → Fn m → QState d → Rat) (hF : ∀ ω H, QF (F ω H)) :
    Tri (avg fun ω => E0 LT fun H => F ω H (φ H))
      (avg fun ω => E0 LT fun H => Es (X ω) (fun H' => F ω H' (φ H)) H) (2 * r) (NN LT φ) := by
  refine (Tri.avg fun ω => resample (hX ω) φ (F ω) (hF ω)).scale ?_
  have := inf_avg hn hφ X hX hp0 hp
  have := Rat.mul_le_mul_of_nonneg_right hr (NN_nonneg LT φ)
  grind

/-- `StepOK` with invariants `I` on the base oracle and `J` on the state. -/
def StepI (I : Fn m → Prop) (J : σ → Prop) (LT : List Query) (tmax : Nat) (c : Rat) (d : Nat)
    (h0 h1 : WH S m σ) (q : S.Q) : Prop :=
  ∀ (s : σ) (B : Fn m) (φ : PState m d) (K : S.R q → σ → Fn m → QState d → Rat),
    I B → J s → DegS LT tmax φ → (∀ r s H, QF (K r s H)) →
    Tri (E0 LT fun H => (h0 q s).ev (mix LT B H) fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H))
      (E0 LT fun H => (h1 q s).ev (mix LT B H) fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H))
      c (NN LT φ)

theorem StepOK.stepI {I J LT tmax c} {h0 h1 : WH S m σ} {q} (h : StepOK LT tmax c d h0 h1 q) :
    StepI I J LT tmax c d h0 h1 q := fun s B φ K _ _ => h s B φ K


theorem runA_QF (h : WH S m σ) (A : QProg S m d α) {K : α → σ → Fn m → QState d → Rat}
    (hK : ∀ a s H, QF (K a s H)) (s : σ) (H : Fn m) : QF fun ψ => runA h A s H ψ K := by
  induction A generalizing s H with
  | pure a => exact hK a s H
  | unif n k ih => exact QF.avg fun i => ih i s H
  | query q k ih => exact QF.ev _ _ fun r => ih _ _ _
  | gate U hU k ih =>
    have i := ih s H
    exact ⟨fun ψ => i.nonneg _, fun ψ => Rat.le_trans (i.le _) (hU ψ),
      fun ψ χ => by simp only [runA, applyGate_add]; exact i.tri _ _,
      fun ψ => by simp only [runA, applyGate_neg]; exact i.neg _⟩
  | measure b k ih =>
    have i := ih true s H
    have j := ih false s H
    exact ⟨fun ψ => Rat.add_nonneg (i.nonneg _) (j.nonneg _),
      fun ψ => by have := i.le (cut b true ψ); have := j.le (cut b false ψ); have := qnorm_cut b ψ
                  simp only [runA]; grind,
      fun ψ χ => by simp only [runA, cut_add]; exact (i.tri _ _).add (j.tri _ _),
      fun ψ => by simp only [runA, cut_neg]; rw [i.neg, j.neg]⟩
  | qquery x put hk k ih =>
    have i := ih s H
    exact ⟨fun ψ => i.nonneg _, fun ψ => by have := i.le fun w => ψ (put (H (x w)) w)
                                            rwa [qnorm_put hk] at this,
      fun ψ χ => i.tri (fun w => ψ (put (H (x w)) w)) fun w => χ (put (H (x w)) w),
      fun ψ => i.neg fun w => ψ (put (H (x w)) w)⟩

theorem hybrid (T : Query → Bool) (LT : List Query) (hT : ∀ x ∈ LT, T x = true) (I : Fn m → Prop)
    (J : σ → Prop) (h0 h1 : WH S m σ) (isS pT : S.Q → Bool) (cS tmax : Nat) {c : Rat} (hc : 0 ≤ c)
    (same : ∀ q s, isS q = false → J s → h0 q s = h1 q s)
    (cost : ∀ q s, J s → (h0 q s).AtMost T (if isS q then cS else if pT q then 1 else 0))
    (keep : ∀ q s B, I B → J s →
      (h0 q s).All fun r => (∀ e ∈ r.2.2, e.1 ∉ LT) ∧ I (wr r.2.2 B) ∧ J r.2.1)
    (step : ∀ q, isS q = true → StepI I J LT tmax c d h0 h1 q)
    (K : α → σ → Fn m → QState d → Rat) (hK : ∀ a s H, QF (K a s H))
    (A : QProg S m d α) (n j t : Nat) (s : σ) (B : Fn m) (φ : PState m d)
    (hA : A.AtMost pT T n) (hj : A.AtMost isS (fun _ => false) j) (ht : t + n + j * cS ≤ tmax)
    (hI : I B) (hJ : J s) (hφ : DegS LT t φ) :
    Tri (E0 LT fun H => runA h0 A s (mix LT B H) (φ H) K)
      (E0 LT fun H => runA h1 A s (mix LT B H) (φ H) K) (j * c) (NN LT φ) := by
  have jc : ∀ j : Nat, 0 ≤ (j : Rat) * c := fun j => Rat.mul_nonneg Rat.natCast_nonneg hc
  induction A generalizing n j t s B φ with
  | pure a =>
    exact Tri.of_le (by have := Rat.mul_nonneg (sq_pos (j * c)) (NN_nonneg LT φ); simp only [runA]; grind)
      (Es_nonneg fun _ => (hK _ _ _).nonneg _) (NN_nonneg _ _)
  | unif i k ih =>
    have := Tri.avg fun i => ih i n j t s B φ (hA i) (hj i) ht hI hJ hφ
    simp only [runA, E0, Es_avg] at *
    rwa [avg_const] at this
  | gate U hU k ih =>
    exact (ih n j t s B _ hA hj ht hI hJ (hφ.gate U)).mono Rat.le_refl Rat.le_refl ⟨jc j, Rat.le_refl⟩
      ⟨NN_nonneg _ _, Es_mono fun H => hU _⟩
  | measure b k ih =>
    have := (ih true n j t s B _ (hA true) (hj true) ht hI hJ (hφ.cut b true)).add
      (ih false n j t s B _ (hA false) (hj false) ht hI hJ (hφ.cut b false))
    simp only [runA, E0, NN, ← Es_add, qnorm_cut] at *
    exact this
  | qquery x put hk k ih =>
    have hj' : k.AtMost isS (fun _ => false) j := by simpa [QProg.AtMost] using hj
    have nn : NN LT (fun H w => φ H (put (mix LT B H (x w)) w)) = NN LT φ :=
      Es_congr fun H => qnorm_put hk (mix LT B H) (φ H)
    rw [← nn]
    unfold QProg.AtMost at hA
    split at hA
    · exact ih (n - 1) j (t + 1) s B _ hA.2 hj' (by omega) hI hJ
        (hφ.put put _ _ (fun w => by split <;> simp) fun w => free_mix B (x w))
    · rename_i hx
      exact ih n j (t + 0) s B _ hA hj' ht hI hJ (hφ.put put _ _ (fun w => by
        have : x w ∉ LT := fun e => hx (List.any_eq_true.2 ⟨w, List.mem_finRange w, hT _ e⟩)
        simp [this]) fun w => free_mix B (x w))
  | query q k ih =>
    have key : ∀ n' j', (∀ r, (k r).AtMost pT T n') → (∀ r, (k r).AtMost isS (fun _ => false) j') →
        t + (if isS q then cS else if pT q then 1 else 0) + n' + j' * cS ≤ tmax →
        Tri (E0 LT fun H => runA h0 (.query q k) s (mix LT B H) (φ H) K)
          (E0 LT fun H => (h0 q s).ev (mix LT B H) fun r =>
            runA h1 (k r.1) r.2.1 (wr r.2.2 (mix LT B H)) (φ H) K) (j' * c) (NN LT φ) := by
      intro n' j' a1 a2 a3
      have z := tri_ev hT (B := B) (c := j' * c) (tm := t + (if isS q then cS else if pT q then 1 else 0))
        (P := fun r : S.R q × σ × Cache m => (∀ e ∈ r.2.2, e.1 ∉ LT) ∧ I (wr r.2.2 B) ∧ J r.2.1)
        (F := fun r H ψ => runA h0 (k r.1) r.2.1 (wr r.2.2 (mix LT B H)) ψ K)
        (G := fun r H ψ => runA h1 (k r.1) r.2.1 (wr r.2.2 (mix LT B H)) ψ K)
        (fun r H => runA_QF h0 (k r.1) hK r.2.1 (wr r.2.2 (mix LT B H)))
        (fun r H => runA_QF h1 (k r.1) hK r.2.1 (wr r.2.2 (mix LT B H)))
        (fun r φ' hr hd => by
          simp only [wr_mix hr.1]
          exact ih r.1 n' j' _ r.2.1 (wr r.2.2 B) φ' (a1 _) (a2 _) a3 hr.2.1 hr.2.2 hd)
        (h0 q s) _ t φ (cost q s hJ) (keep q s B hI hJ) (Nat.le_refl _) hφ
      simp only [runA]
      exact z
    unfold QProg.AtMost at hA hj
    cases e : isS q with
    | false =>
      simp only [e, Bool.false_eq_true, ite_false] at hj key
      simp only [runA, ← same q s e hJ]
      split at hA
      · rename_i p; exact key (n - 1) j hA.2 hj (by simp only [p, ite_true]; omega)
      · rename_i p; exact key n j hA hj (by simp only [p]; simpa using ht)
    | true =>
      simp only [e, ite_true] at hj key
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hm : (j' + 1) * cS = j' * cS + cS := Nat.succ_mul _ _
      have k1 := (by
        split at hA
        · exact ⟨n - 1, hA.2, by omega⟩
        · exact ⟨n, hA, by omega⟩ : ∃ n', (∀ r, (k r).AtMost pT T n') ∧ t + cS + n' + j' * cS ≤ tmax)
      obtain ⟨n', b1, b2⟩ := k1
      have k1 := key n' j' b1 hj.2 b2
      have k2 := step q e s B φ (fun r s' H ψ => runA h1 (k r) s' H ψ K) hI hJ (hφ.mono (by omega))
        fun r s' H => runA_QF h1 (k r) hK s' H
      have nn : ∀ h : WH S m σ, 0 ≤ E0 LT fun H => (h q s).ev (mix LT B H) fun r =>
          runA h1 (k r.1) r.2.1 (wr r.2.2 (mix LT B H)) (φ H) K := fun h =>
        Es_nonneg (H := fun _ => 0) fun H => ev_nonneg _ _ fun r =>
          (runA_QF h1 (k r.1) hK r.2.1 (wr r.2.2 (mix LT B H))).nonneg (φ H)
      have := k1.trans0 k2 (jc _) hc
        (nn h0) (nn h1) (NN_nonneg _ _)
      rw [show ((j' + 1 : Nat) : Rat) * c = j' * c + c by push_cast; grind]
      exact this

end Faest
