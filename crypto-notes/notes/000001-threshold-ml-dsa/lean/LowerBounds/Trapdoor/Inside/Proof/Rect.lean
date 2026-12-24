import LowerBounds.Trapdoor.Inside.Proof.Tables
import Common.Tools.StatDist
/-! # Transcripts: a product of two weights, and few branches

The chance of a transcript between a program and a host is the program's weight times the host's. So given the
transcript, what lies behind the program is independent of the host's state, and its distribution does not depend on the
host. A program that meets few hidden points has few branches. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside
open Classical Function Common
open scoped ENNReal
variable {X B α β σ : Type}

theorem ex_mul_right (p : PMF α) (F : α → ℝ≥0∞) (c : ℝ≥0∞) : (ex p fun x => F x * c) = ex p F * c := by
  simp only [mul_comm _ c, ex_mul_left]
theorem apply_eq_ind (p : PMF α) (a : α) : p a = ex p fun x => ind (x = a) := apply_eq_ex p a

section Host
variable (h : X → σ → PMF (B × σ))
theorem ex_logged_ask (x : X) (k : B → Calls X B α) (s : σ) (F : (α × List (X × B)) × σ → ℝ≥0∞) :
    ex (lawWith (R := fun _ => B) h (logged (.ask x k)) s) F = ex (h x s) fun r =>
      ex (lawWith (R := fun _ => B) h (logged (k r.1)) r.2) fun v => F ((v.1.1, (x, r.1) :: v.1.2), v.2) :=
  (ex_bind _ _ _).trans (congrArg (ex _) (funext fun _ => (congrArg (ex · F) (lawWith_map _ _ _)).trans (ex_map _ _ _)))
theorem ex_logged_draw (q : PMF β) (k : β → Calls X B α) (s : σ) (F : (α × List (X × B)) × σ → ℝ≥0∞) :
    ex (lawWith (R := fun _ => B) h (logged (.draw q k)) s) F =
      ex q fun b => ex (lawWith (R := fun _ => B) h (logged (k b)) s) F := ex_bind _ _ _
theorem ex_logged_ret (a : α) (s : σ) (F : (α × List (X × B)) × σ → ℝ≥0∞) :
    ex (lawWith (R := fun _ => B) h (logged (.ret a)) s) F = F ((a, []), s) := ex_pure _ _
/-- The list does not change the run. -/
theorem ex_logged (p : Calls X B α) (s : σ) (G : α → σ → ℝ≥0∞) :
    (ex (lawWith (R := fun _ => B) h (logged p) s) fun v => G v.1.1 v.2) =
      ex (lawWith (R := fun _ => B) h p s) fun v => G v.1 v.2 := by
  induction p generalizing s with
  | ret a => exact (ex_logged_ret h a s _).trans (ex_pure (a, s) fun v => G v.1 v.2).symm
  | draw q k ih =>
    exact (ex_logged_draw h q k s _).trans ((congrArg (ex q) (funext fun b => ih b s)).trans (ex_bind _ _ _).symm)
  | ask x k ih =>
    exact (ex_logged_ask h x k s _).trans ((congrArg (ex _) (funext fun r : B × σ => ih r.1 r.2)).trans (ex_bind _ _ _).symm)
theorem ex_logged_map (f : α → β) (p : Calls X B α) (s : σ) (F : (β × List (X × B)) × σ → ℝ≥0∞) :
    ex (lawWith (R := fun _ => B) h (logged (f <$> p)) s) F =
      ex (lawWith (R := fun _ => B) h (logged p) s) fun v => F ((f v.1.1, v.1.2), v.2) := by
  induction p generalizing s F with
  | ret a => exact (ex_logged_ret h (f a) s F).trans (ex_logged_ret h a s fun v => F ((f v.1.1, v.1.2), v.2)).symm
  | draw q k ih =>
    exact (ex_logged_draw h q (fun b => f <$> k b) s F).trans
      ((congrArg (ex q) (funext fun b => ih b s F)).trans (ex_logged_draw h q k s _).symm)
  | ask x k ih =>
    exact (ex_logged_ask h x (fun b => f <$> k b) s F).trans
      ((congrArg (ex _) (funext fun r : B × σ => ih r.1 r.2 _)).trans
        (ex_logged_ask h x k s fun v => F ((f v.1.1, v.1.2), v.2)).symm)

/-- The program's weight: the chance that it makes the listed calls on the listed answers, and gives the output. -/
def own : Calls X B α → α × List (X × B) → ℝ≥0∞
  | .ret a, t => ind (t = (a, []))
  | .draw q k, t => ex q fun b => own (k b) t
  | .ask x k, t => match t.2 with
    | [] => 0
    | e :: τ => ind (e.1 = x) * own (k e.2) (t.1, τ)
/-- The host's weight: the mean of `Φ` at its last state, over runs in which it gives the listed answers. -/
def host : List (X × B) → σ → (σ → ℝ≥0∞) → ℝ≥0∞
  | [], s, Φ => Φ s
  | e :: τ, s, Φ => ex (h e.1 s) fun r => ind (r.1 = e.2) * host τ r.2 Φ
theorem ex_product (p : Calls X B α) (s : σ) (t : α × List (X × B)) (Φ : σ → ℝ≥0∞) :
    (ex (lawWith (R := fun _ => B) h (logged p) s) fun v => ind (v.1 = t) * Φ v.2) = own p t * host h t.2 s Φ := by
  induction p generalizing s t with
  | ret a =>
    rw [ex_logged_ret, own]
    by_cases e : t = (a, [])
    · subst e; rfl
    · rw [ind_neg e, ind_neg fun c => e c.symm, zero_mul, zero_mul]
  | draw q k ih => rw [ex_logged_draw, own, ← ex_mul_right]; exact congrArg (ex q) (funext fun b => ih b s t)
  | ask x k ih =>
    rw [ex_logged_ask]
    obtain ⟨o, _ | ⟨⟨x', b⟩, τ⟩⟩ := t
    · simp [own, ex_const]
    · by_cases e : x' = x
      · subst e
        rw [show own (.ask x' k) (o, (x', b) :: τ) = ind (x' = x') * own (k b) (o, τ) from rfl, ind_pos rfl, one_mul, host,
          ← ex_mul_left]
        refine congrArg (ex _) (funext fun r => ?_)
        by_cases c : r.1 = b
        · rw [ind_pos c, one_mul, ← c, ← ih r.1 r.2 (o, τ)]
          refine congrArg (ex _) (funext fun v => ?_)
          congr 2; simp [Prod.ext_iff]
        · simp [c, ex_const]
      · have e' : ¬ x = x' := fun c => e c.symm
        simp [own, e, e', ex_const]

/-- **Few branches.** A program with at most `Q` calls that stops at hidden point number `n + 1` is as narrow as one of
`(Q + 1)^(n + 1)` values, whatever decides which points are hidden. -/
theorem branches {Ω : Type} (W : PMF Ω) (K : Ω → X → Prop) (g : X → B) (idle : α) {c : ℝ≥0∞} (p : Calls X B α) (Q n : ℕ) (s : σ)
    (G : Ω → α × List (X × B) → ℝ≥0∞) (hp : p.Calls (fun _ => true) Q) (hG : ∀ t, (ex W fun ω => G ω t) ≤ c) :
    (ex W fun ω => ex (lawWith (R := fun _ => B) h (logged (capped (K ω) g idle p n)) s) fun v => G ω v.1) ≤
      ((Q + 1) ^ (n + 1) : ℕ) * c := by
  have one : ∀ a b : ℕ, c ≤ (((a + 1) ^ b : ℕ) : ℝ≥0∞) * c := fun a b =>
    le_mul_of_one_le_left' (by exact_mod_cast Nat.one_le_pow _ _ a.succ_pos)
  induction p generalizing Q n s G with
  | ret a => exact (le_of_eq_of_le (congrArg (ex W) (funext fun ω => ex_logged_ret h a s _)) (hG _)).trans (one _ _)
  | draw q k ih =>
    refine le_of_eq_of_le ((congrArg (ex W) (funext fun ω => ex_logged_draw h q (fun b => capped (K ω) g idle (k b) n) s _)).trans
      (ex_comm _ _ _)) ((ex_mono _ fun b => ih b Q n s G (hp b) hG).trans (ex_const _ _).le)
  | ask x k ih =>
    obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by have := hp.1; simp at this; omega⟩
    have hk : ∀ b, (k b).Calls (fun _ => true) Q := fun b => by simpa using hp.2 b
    have hit : (ex W fun ω => ex (lawWith (R := fun _ => B) h
        (logged (if n = 0 then .ret idle else capped (K ω) g idle (k (g x)) (n - 1))) s) fun v => G ω v.1) ≤
        ((Q + 1) ^ n : ℕ) * c := by
      rcases n with _ | n
      · simp only [if_pos, ex_logged_ret]; exact (hG _).trans (one _ _)
      · simp only [if_neg n.succ_ne_zero]; exact ih (g x) Q n s G (hk _) hG
    have miss : (ex W fun ω => ex (lawWith (R := fun _ => B) h
        (logged (.ask x fun b => capped (K ω) g idle (k b) n)) s) fun v => G ω v.1) ≤ ((Q + 1) ^ (n + 1) : ℕ) * c := by
      simp only [ex_logged_ask]
      rw [ex_comm]
      refine (ex_mono _ fun r => ?_).trans (ex_const _ _).le
      exact ih r.1 Q n r.2 (fun ω t => G ω (t.1, (x, r.1) :: t.2)) (hk _) fun t => hG (t.1, (x, r.1) :: t.2)
    have both := add_le_add hit miss
    rw [← ex_add] at both
    refine le_trans (ex_mono _ fun ω => ?_) (both.trans ?_)
    · rw [capped]
      by_cases e : K ω x
      · rw [if_pos e]; exact le_self_add
      · rw [if_neg e]; exact le_add_self
    · rw [← add_mul, ← Nat.cast_add]
      refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
      calc (Q + 1) ^ n + (Q + 1) ^ (n + 1) = (Q + 1) ^ n * (Q + 1 + 1) := by ring
        _ ≤ (Q + 1 + 1) ^ n * (Q + 1 + 1) := by gcongr; omega
        _ = _ := (pow_succ _ _).symm
end Host

section Rect
variable {Z S O : Type}
/-- The distribution with weights `a`, or `d` if they cannot be scaled to one. -/
def scaled (a : S → ℝ≥0∞) (d : PMF S) : PMF S :=
  if h : ∑' s, a s ≠ 0 ∧ ∑' s, a s ≠ ∞ then PMF.normalize a h.1 h.2 else d
/-- If the mass of a pair is a product, the second part given the first follows the factor that reads it. -/
theorem ex_scaled (μ : PMF (Z × S)) (a : Z → S → ℝ≥0∞) (b : Z → ℝ≥0∞) (h : ∀ z s, μ (z, s) = a z s * b z) (d : PMF S)
    (F : Z × S → ℝ≥0∞) : ex μ F = ex (μ.map Prod.fst) fun z => ex (scaled (a z) d) fun s => F (z, s) := by
  rw [ex, ex, ENNReal.tsum_prod']
  congr 1; funext z
  rw [ex, ← ENNReal.tsum_mul_left]
  congr 1; funext s
  have m : μ.map Prod.fst z = (∑' s, a z s) * b z := by rw [map_fst_apply, ← ENNReal.tsum_mul_right]; simp only [h]
  rw [← mul_assoc, h, m]
  congr 1
  unfold scaled
  split_ifs with c
  · rw [PMF.normalize_apply, mul_comm (∑' s, a z s), mul_assoc, mul_comm (a z s) _⁻¹, ← mul_assoc (∑' s, a z s),
      ENNReal.mul_inv_cancel c.1 c.2, one_mul, mul_comm]
  · by_cases c0 : ∑' s, a z s = 0
    · rw [c0, ENNReal.tsum_eq_zero.1 c0 s]; simp
    · have ct : ∑' s, a z s = ∞ := by by_contra n; exact c ⟨c0, n⟩
      have : b z = 0 := by
        by_contra n
        exact PMF.apply_ne_top (μ.map Prod.fst) z (by rw [m, ct, ENNReal.top_mul n])
      simp [this]
/-- **One decoder for all hosts.** Let the masses of two runs share the factor `a` that reads the hidden value. A guess
in the first run is matched by a decoder that reads the public value alone, which does as well in the second run up to
the distance of the public values. -/
theorem one_decoder (N : PMF ((Z × S) × O)) (M : PMF (Z × S)) (a : Z → S → ℝ≥0∞) (c : Z → O → ℝ≥0∞) (b : Z → ℝ≥0∞)
    (hN : ∀ z s o, N ((z, s), o) = a z s * c z o) (hM : ∀ z s, M (z, s) = a z s * b z) (R : S → O → ℝ≥0∞)
    (hR : ∀ s o, R s o ≤ 1) : ∃ d : Z → PMF O, (ex N fun x => R x.1.2 x.2).toReal ≤
      (ex M fun x => ex (d x.1) (R x.2)).toReal + statDist ((N.map Prod.fst).map Prod.fst) (M.map Prod.fst) := by
  refine ⟨fun z => scaled (c z) (N.map Prod.snd), ?_⟩
  rw [ex_scaled N (fun x => c x.1) (fun x => a x.1 x.2) (fun x o => (hN x.1 x.2 o).trans (mul_comm _ _)) (N.map Prod.snd),
    ex_scaled (N.map Prod.fst) a (fun z => ∑' o, c z o) (fun z s => by
      rw [map_fst_apply, ← ENNReal.tsum_mul_left]; simp only [hN]) (M.map Prod.snd), ex_scaled M a b hM (M.map Prod.snd)]
  have := abs_mean_sub_le ((N.map Prod.fst).map Prod.fst) (M.map Prod.fst) (φ := fun z =>
    ex (scaled (a z) (M.map Prod.snd)) fun s => ex (scaled (c z) (N.map Prod.snd)) (R s))
    fun _ => ex_le_one _ fun _ => ex_le_one _ (hR _)
  exact sub_le_iff_le_add'.1 (abs_le.1 this).2
end Rect

end LowerBounds.Trapdoor.Inside
