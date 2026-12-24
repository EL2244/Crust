import Nunatak.Whole.Kmac.Proof.Record
import Nunatak.Whole.Proof.Tools
/-! # From records to bytes

Under a keyed function, the solver answers as the design does until a sampler runs past its bytes. Under a random function, its
answers are those of a random function of the names, as far as the games read them, but for six samplers at each name of a run. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Finset Function Common Common.Channels Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels hiding Label input Streams Within Place streamsOf design answer Item Gave Src unpack pack only
  under_answer_inl under_answer_inr keyed_le Holds record near_record
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {L : ℕ} (d : (Fin 11 → Fq) ≃ G.E) {O H ω τ : Type} {RO : O → Type}

theorem answer_inl (g : (x : O ⊕ H × Bytes × ℕ) → τ → PMF (Two RO (fun _ => Fin 256) x × τ)) (y : O) (past : Prop) (t : τ) :
    under g (answer (L := L) d) (.inl y) (past, t) = (g (.inl y) t).map fun r => (r.1, past, r.2) := by
  simp only [under, answer]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem answer_inr (g : (x : O ⊕ H × Bytes × ℕ) → τ → PMF (Two RO (fun _ => Fin 256) x × τ)) (h : H) (x : Keygen.Name)
    (past : Prop) (t : τ) : under g (answer (L := L) d) (.inr (h, x)) (past, t) =
      (lawWith g (each _ fun j => call (R := Two RO fun _ => Fin 256)
        (.inr (h, addressAt x ((Fintype.equivFin (Places L x)).symm j)))) t).map fun r =>
        (readAt d x (r.1 ∘ Fintype.equivFin _), past ∨ ¬ FitsAt x (r.1 ∘ Fintype.equivFin _), r.2) := by
  simp only [under, answer]
  rw [lawWith_map, PMF.map_comp]; rfl
theorem back {J : Type} [Fintype J] (y : J → Fin 256) : (fun j => y ((Fintype.equivFin J).symm j)) ∘ Fintype.equivFin J = y :=
  funext fun u => congrArg y (Equiv.symm_apply_apply _ u)
variable (g : (x : O) → ω → PMF (RO x × ω))
theorem keyed (K : PairKey → Bytes × ℕ → Fin 256) (D : Prog (O ⊕ H × Keygen.Name) (Two RO fun _ => Raw L × Keygen.KRec G) Prop)
    (w : ω) : Coupled (fun r r' => r'.2.1 ∨ r.1 = r'.1) 1 0
      (lawWith (under g (underKeys (joint L K (design d K)))) D (fun _ => none, w))
      (lawWith (under (under g (underKeys K)) (answer d)) D (False, fun _ => none, w)) := by
  refine run_until (Inv := fun s (t : Prop × (H → Option PairKey) × ω) => s = t.2)
    (Bad := fun t : Prop × (H → Option PairKey) × ω => t.1) ?_ ?_ D rfl
  · rintro (y | ⟨p, x⟩) ⟨past, t⟩ b r hr
    · rw [answer_inl] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact b
    · rw [answer_inr] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inl b
  · rintro (y | ⟨p, x⟩) _ ⟨past, T, w⟩ rfl
    · rw [answer_inl, ← PMF.map_id (under g (underKeys (joint L K (design d K))) _ _), under_keys_inl, under_keys_inl]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => .inr ⟨by rw [r]; rfl, by rw [r]; rfl⟩) le_rfl le_rfl)
    have key : ∀ k, (past ∨ ¬ FitsAt x ((fun j => K k (addressAt x ((Fintype.equivFin (Places L x)).symm j))) ∘ Fintype.equivFin _)) ∨
        joint L K (design d K) k x =
          readAt d x ((fun j => K k (addressAt x ((Fintype.equivFin (Places L x)).symm j))) ∘ Fintype.equivFin _) := fun k => by
      rw [back fun u => K k (addressAt x u)]
      by_cases c : FitsAt (L := L) x fun u => K k (addressAt x u)
      exacts [.inr (readAt_design d K k x c).symm, .inl (.inr c)]
    rw [answer_inr]
    rcases h : T p with _ | k
    · rw [under_keys_none _ _ h, each_unkeyed g K Fintype.card_pos _ h, PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun k _ r => r ▸ (key k).imp_right fun c => ⟨c, rfl⟩) le_rfl le_rfl)
    · rw [under_keys_some _ _ h, each_keyed g K _ h, PMF.pure_map]
      exact Coupled.pure ((key k).imp_right fun c => ⟨c, rfl⟩)
/-- The table of bytes and the table of records agree: no sampler ran past its bytes, and at each handle and name either no byte
was read, or all were and give the record. -/
def Holds (u₁ : Prop × (H × Bytes × ℕ → Option (Fin 256)) × ω) (u₂ : (H × Keygen.Name → Option (Raw L × Keygen.KRec G)) × ω) : Prop :=
  u₁.2.2 = u₂.2 ∧ ¬ u₁.1 ∧ ∀ h x, (u₂.1 (h, x) = none → ∀ u : Places L x, u₁.2.1 (h, addressAt x u) = none) ∧
    ∀ v, u₂.1 (h, x) = some v → ∃ y : Places L x → Fin 256, (∀ u, u₁.2.1 (h, addressAt x u) = some (y u)) ∧ FitsAt x y ∧
      readAt d x y = maskAt x v
/-- The calls at the name of a run. -/
def atRun : O ⊕ H × Keygen.Name → Bool | .inl _ => false | .inr y => y.2.isRight
theorem random_step (x : O ⊕ H × Keygen.Name) (u₁ u₂) (hu : Holds d u₁ u₂) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Holds d r.2 r'.2) 1 ((atRun x).toNat * (6 * Rd.eps))
      (under (under g (keeps (V' := fun _ : H × Bytes × ℕ => Fin 256) fun _ => unif _)) (answer d) x u₁)
      (lawWith (under g (keeps (V' := fun _ : H × Keygen.Name => Raw L × Keygen.KRec G) fun _ => unif _)) (masking x) u₂) := by
  obtain ⟨past, TB, w⟩ := u₁
  obtain ⟨T, w'⟩ := u₂
  obtain ⟨a, h1, h3⟩ := hu
  obtain rfl : w = w' := a
  dsimp only at h1 h3
  rcases x with y | ⟨p, x⟩
  · rw [answer_inl, masking, lawWith_call, under_keeps_inl, under_keeps_inl, PMF.map_comp]
    exact (Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨by rw [r]; rfl, by rw [r]; exact ⟨rfl, h1, h3⟩⟩) le_rfl le_rfl)).mono
      (fun _ _ r => r) le_rfl zero_le
  rw [answer_inr, masking, lawWith_map, lawWith_call]
  rcases hT : T (p, x) with _ | v
  · obtain ⟨put, p1, p2, p3⟩ := each_new g (a := fun j => (p, addressAt x ((Fintype.equivFin (Places L x)).symm j)))
      (fun j j' c => (Fintype.equivFin _).symm.injective (eq_of_heq (Sigma.mk.inj (address_inj (a₁ := ⟨x, _⟩) (a₂ := ⟨x, _⟩)
        (Prod.mk.inj c).2)).2)) (fun j => (h3 p x).1 hT _) w
    rw [p3, under_keeps_none _ _ hT, PMF.map_comp, PMF.map_comp, unif_eq_U]
    refine Coupled.map ((near_from (near_read d x) (push_comp (Fintype.equivFin _).injective)).mono
      (fun y v r => ⟨r.2, rfl, fun c => c.elim h1 fun c => c r.1, fun p' x' => ?_⟩) le_rfl le_rfl)
    dsimp only [comp_apply]
    by_cases c : (p', x') = (p, x)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      rw [@update_self _ _ (_)]
      refine ⟨fun c => absurd c (by simp), fun a c => ⟨_, fun u => ?_, r.1, r.2.trans (congrArg _ (Option.some.inj c))⟩⟩
      have := p1 y (Fintype.equivFin _ u)
      rwa [Equiv.symm_apply_apply] at this
    · rw [@update_of_ne _ _ (_) _ _ c]
      have far : ∀ u, put y (p', addressAt x' u) = TB (p', addressAt x' u) := fun u => p2 _ _ fun j c' => c
        (Prod.ext (Prod.mk.inj c').1 (congrArg Sigma.fst (address_inj (a₁ := ⟨x', u⟩) (a₂ := ⟨x, _⟩) (Prod.mk.inj c').2)))
      exact ⟨fun t u => (far u).trans ((h3 p' x').1 t u), fun a t => ((h3 p' x').2 a t).imp fun y' t' =>
        ⟨fun u => (far u).trans (t'.1 u), t'.2⟩⟩
  · obtain ⟨y, y1, y2, y3⟩ := (h3 p x).2 v hT
    rw [each_old g _ (y := fun j => y ((Fintype.equivFin _).symm j)) (fun j => y1 _), PMF.pure_map, under_keeps_some _ _ hT,
      PMF.pure_map, back]
    exact (Coupled.pure ⟨y3, rfl, fun c => c.elim h1 fun c => c y2, h3⟩).mono (fun _ _ r => r) le_rfl zero_le
theorem random {α : Type} {D : Prog (O ⊕ H × Keygen.Name) (Two RO fun _ => Raw L × Keygen.KRec G) α} {Q : ℕ} (hD : D.Calls atRun Q)
    (u₁ u₂) (hu : Holds d u₁ u₂) : Coupled (fun r r' => r.1 = r'.1 ∧ ¬ r.2.1) 1 (Q * (6 * Rd.eps))
      (lawWith (under (under g (keeps (V' := fun _ : H × Bytes × ℕ => Fin 256) fun _ => unif _)) (answer d)) D u₁)
      (lawWith (under g (keeps (V' := fun _ : H × Keygen.Name => Raw L × Keygen.KRec G) fun _ => unif _)) (D.via masking) u₂) := by
  rw [lawWith_via]
  induction D generalizing Q u₁ u₂ with
  | ret a => exact (Coupled.pure ⟨rfl, hu.2.1⟩).mono (fun _ _ r => r) le_rfl zero_le
  | draw l k ih => exact Cp.draw l fun c => ih c (hD c) _ _ hu
  | ask x k ih =>
    refine (Cp.seq (ε' := (Q - (atRun x).toNat : ℕ) * (6 * Rd.eps)) (Cp.call (random_step d g x u₁ u₂ hu)) ?_).mono (fun _ _ r => r)
      (le_of_eq (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hD.1]))
    rintro a u a' u' ⟨e, j⟩
    obtain rfl : a = a' := e
    exact ih a (hD.2 a) _ _ j
theorem loss (n : ℕ) : ((500 * n : ℕ) : ℝ≥0∞) * (6 * Rd.eps) ≤ .ofReal (n / 2 ^ 307) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, mul_comm ((500 : ℕ) : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  have h : (2 : ℝ≥0∞) ^ 13 * 2⁻¹ ^ 13 = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc ((500 : ℕ) : ℝ≥0∞) * (6 * Rd.eps) = ((500 : ℕ) * 6) * (2⁻¹ ^ 13 * 2⁻¹ ^ 307) := by rw [Rd.eps, ← pow_add, mul_assoc]
    _ ≤ 2 ^ 13 * (2⁻¹ ^ 13 * 2⁻¹ ^ 307) := by gcongr; norm_num
    _ = 2⁻¹ ^ 307 := by rw [← mul_assoc, h, one_mul]
/-- **A term on records is a term for `K`**, for a program that reads one entry at each name. -/
theorem term_le (K : PairKey → Bytes × ℕ → Fin 256)
    {D : Prog (Empty ⊕ H × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop} {n : ℕ}
    (hm : D.via masking = D) (hD : D.Calls atRun (500 * n)) :
    |prfMany Env.closed (joint L K (design d K)) D| ≤ term d K D + n / 2 ^ 307 := by
  have one : ∀ sign : Bool, prfMany Env.closed (joint L K (design d K)) ((· ↔ sign) <$> D) ≤
      prfMany Env.closed K (toKmac d sign D) + n / 2 ^ 307 := fun sign => by
    have k : Env.closed.Pr (Prod.fst <$> ((· ↔ sign) <$> D).serve (underKeys (joint L K (design d K))) fun _ => none) ≤
        Env.closed.Pr (Prod.fst <$> (toKmac d sign D).serve (underKeys K) fun _ => none) := by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      rw [Env.law_true, Env.law_true]
      refine mean_mono _ fun w _ => ?_
      simp only [toKmac, mean_lawWith_map, mean_lawWith_serve]
      simpa using keyed d Env.closed.answer K D w (fun r => ind (r.1 ↔ sign)) (fun r => ind ((r.1 ↔ sign) ∨ r.2.1))
        (fun _ => ind_le_one _) fun r r' h => h.elim (fun h => (ind_le_one _).trans (ind_pos (.inr h)).ge)
          fun h => ind_mono fun a => .inl (h ▸ a)
    have r : Env.closed.Pr (aside (fun _ => unif (Fin 256)) (toKmac d sign D)) ≤
        Env.closed.Pr (aside (fun _ => unif (Raw L × Keygen.KRec G)) ((· ↔ sign) <$> D)) + n / 2 ^ 307 := by
      refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_
      rw [Env.law_true, Env.law_true, ← mean_add_const]
      refine mean_mono _ fun w _ => ?_
      simp only [aside, toKmac, mean_lawWith_map, mean_lawWith_serve]
      have := random d Env.closed.answer hD (False, fun _ => none, w) (fun _ => none, w)
        ⟨rfl, id, fun _ _ => ⟨fun _ _ => rfl, fun _ h => absurd h (by simp)⟩⟩ (fun r => ind ((r.1 ↔ sign) ∨ r.2.1))
        (fun r => ind (r.1 ↔ sign)) (fun _ => ind_le_one _) fun r r' h => ind_mono fun a => h.1 ▸ a.resolve_right h.2
      rw [one_mul, hm] at this
      exact this.trans (add_le_add le_rfl (loss n))
    unfold prfMany
    linarith
  have t := one true
  have f := one false
  have e₁ : (fun P : Prop => P ↔ (true : Bool)) = id := by funext P; simp
  have e₂ : (fun P : Prop => P ↔ (false : Bool)) = Not := by funext P; simp
  rw [e₁, id_map] at t
  have e₃ : prfMany Env.closed (joint L K (design d K)) (Not <$> D) = - prfMany Env.closed (joint L K (design d K)) D := by
    unfold prfMany
    rw [serve_map, Functor.map_map, ← Functor.map_map Prod.fst Not, Env.pr_not, aside_map, Env.pr_not]
    ring
  rw [e₂, e₃] at f
  have m₁ : prfMany Env.closed K (toKmac d true D) ≤ term d K D := le_max_left ..
  have m₂ : prfMany Env.closed K (toKmac d false D) ≤ term d K D := le_max_right ..
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Nunatak.Whole.Kmac
