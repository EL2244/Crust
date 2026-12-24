import Graupel.Statement.Circuit.NoiseBounds
noncomputable section
namespace Graupel.Proof.Noise.Law
open Classical Finset Graupel.Proof.Rows

theorem cauchy {ι : Type} (s : Finset ι) (D E : ι → ℂ) :
    ‖∑ i ∈ s, D i * E i‖ ≤ √(∑ i ∈ s, ‖D i‖ ^ 2) * √(∑ i ∈ s, ‖E i‖ ^ 2) :=
  (norm_sum_le ..).trans ((sum_congr rfl fun i _ => norm_mul (D i) (E i)).trans_le
    (Real.sum_mul_le_sqrt_mul_sqrt s (‖D ·‖) (‖E ·‖)))
theorem cauchy_le {ι : Type} (s : Finset ι) (D E : ι → ℂ) {p q : ℝ} (hp : ∑ i ∈ s, ‖D i‖ ^ 2 ≤ p)
    (hq : ∑ i ∈ s, ‖E i‖ ^ 2 ≤ q) : ‖∑ i ∈ s, D i * E i‖ ≤ √(p * q) := by
  rw [Real.sqrt_mul ((sum_nonneg fun _ _ => sq_nonneg _).trans hp)]
  exact (cauchy s D E).trans (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable {α β : Type} {v : α → ℂ} {l l' : List α} {F F' : ℂ} {q q' : ℝ}
def Far (v : α → ℂ) (l : List α) (F : ℂ) (q : ℝ) : Prop :=
  ∃ c : Fin l.length → ℂ, F = ∑ i, c i * v l[i] ∧ ∑ i, ‖c i‖ ^ 2 ≤ q
theorem far_nil : Far v [] F q ↔ F = 0 ∧ 0 ≤ q :=
  ⟨fun ⟨_, a, b⟩ => ⟨by simpa using a, by simpa using b⟩, fun ⟨a, b⟩ => ⟨0, by simpa using a, by simpa using b⟩⟩
theorem far_cons {h : α} : Far v (h :: l) F q ↔ ∃ c G, F = c * v h + G ∧ Far v l G (q - ‖c‖ ^ 2) := by
  constructor
  · rintro ⟨c, a, b⟩
    change Fin (l.length + 1) → ℂ at c
    change F = ∑ i : Fin (l.length + 1), c i * v (h :: l)[i] at a
    change ∑ i : Fin (l.length + 1), ‖c i‖ ^ 2 ≤ q at b
    rw [Fin.sum_univ_succ] at a b
    exact ⟨c 0, _, a, fun i => c i.succ, rfl, by linarith⟩
  · rintro ⟨c, G, a, d, rfl, b⟩
    refine ⟨(Fin.cons c d : Fin (l.length + 1) → ℂ), ?_, ?_⟩
    · change F = ∑ i : Fin (l.length + 1), (Fin.cons c d : Fin (l.length + 1) → ℂ) i * v (h :: l)[i]
      rw [Fin.sum_univ_succ]; exact a
    · change ∑ i : Fin (l.length + 1), ‖(Fin.cons c d : Fin (l.length + 1) → ℂ) i‖ ^ 2 ≤ q
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
theorem Far.mono (h : Far v l F q) (le : q ≤ q') : Far v l F q' := let ⟨c, a, b⟩ := h; ⟨c, a, b.trans le⟩
theorem Far.nonneg (h : Far v l F q) : 0 ≤ q := let ⟨_, _, b⟩ := h; (sum_nonneg fun _ _ => sq_nonneg _).trans b
theorem Far.append (h : Far v l F q) (h' : Far v l' F' q') : Far v (l ++ l') (F + F') (q + q') := by
  induction l generalizing F q with
  | nil => obtain ⟨rfl, b⟩ := far_nil.1 h; simpa using h'.mono (le_add_of_nonneg_left b)
  | cons x l ih =>
    obtain ⟨c, G, rfl, b⟩ := far_cons.1 h
    exact far_cons.2 ⟨c, G + F', by ring, (ih b).mono (by linarith)⟩
theorem Far.perm (p : l.Perm l') (h : Far v l F q) : Far v l' F q := by
  induction p generalizing F q with
  | nil => exact h
  | cons x _ ih => obtain ⟨c, G, a, b⟩ := far_cons.1 h; exact far_cons.2 ⟨c, G, a, ih b⟩
  | swap x y l =>
    obtain ⟨c, G, rfl, b⟩ := far_cons.1 h
    obtain ⟨c', G', rfl, b'⟩ := far_cons.1 b
    exact far_cons.2 ⟨c', c * v y + G', by ring, far_cons.2 ⟨c, G', rfl, b'.mono (by linarith)⟩⟩
  | trans _ _ ih ih' => exact ih' (ih h)
theorem Far.map {u : β → ℂ} (g : α → β) (e : ∀ x, u (g x) = v x) (h : Far v l F q) : Far u (l.map g) F q := by
  induction l generalizing F q with
  | nil => exact far_nil.2 (far_nil.1 h)
  | cons x l ih => obtain ⟨c, G, a, b⟩ := far_cons.1 h; exact far_cons.2 ⟨c, G, by rw [e]; exact a, ih b⟩
theorem Far.scale (k : ℂ) (h : Far v l F q) : Far v l (k * F) (‖k‖ ^ 2 * q) := by
  obtain ⟨c, rfl, b⟩ := h
  refine ⟨fun i => k * c i, by simp only [mul_sum, mul_assoc], ?_⟩
  simp only [norm_mul, mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
theorem Far.norm_le (h : Far v l F q) {p : ℝ} (hp : ∑ i : Fin l.length, ‖v l[i]‖ ^ 2 ≤ p) : ‖F‖ ≤ √(q * p) := by
  obtain ⟨c, rfl, b⟩ := h
  exact cauchy_le univ c (fun i => v l[i]) b hp

def At (S : RingSk) (w : Seeds) (k : Claim) (σ : Emb) (y : ℂ) : Prop := ∃ d r F : ℂ,
  y = k.a σ + (k.b σ + d) * σ S + F + r + k.seeds w σ ∧ ‖d‖ ≤ k.g σ ∧ ‖r‖ ≤ k.e σ ∧ Far (fun h : Auto => σ (h S)) k.ms F (k.f2 σ)
theorem meets_iff {S w k f} : Meets S w k f ↔ ∀ σ, At S w k σ (f σ) := forall_congr' fun _ =>
  ⟨fun ⟨d, r, c, a, hd, hr, hc⟩ => ⟨d, r, _, a, hd, hr, c, rfl, hc⟩,
    fun ⟨d, r, _, a, hd, hr, c, e, hc⟩ => ⟨d, r, c, e ▸ a, hd, hr, hc⟩⟩
theorem own_le {x : Claim} {σ : Emb} {d : ℂ} (hd : ‖d‖ ≤ x.g σ) : ‖x.b σ + d‖ ≤ x.own σ :=
  (norm_add_le ..).trans (add_le_add le_rfl hd)
end Graupel.Proof.Noise.Law
