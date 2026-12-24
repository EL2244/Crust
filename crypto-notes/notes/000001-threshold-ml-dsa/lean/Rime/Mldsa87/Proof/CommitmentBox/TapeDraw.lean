import Rime.Mldsa87.Proof.CommitmentBox.TapeRun
open Common.Hop Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} (H : Mat → PMF (Head ρ)) (serves : Bound 13 → Prop)
def tapeOf (h : Head ρ) : PMF (Tape ρ) :=
  Tok.tape h.D h.d ((unif (Mldsa87.Mixes ρ × Dig)).bind fun v => (h.late v.1).map (v, ·))
def paired (A : Mat) : PMF (Head ρ × Tape ρ) := (H A).bind fun h => (tapeOf h).map (h, ·)
theorem Ex_const_zero_of {γ : Type} (p : PMF γ) {f : γ → ℝ≥0∞} (h : ∀ a, p a ≠ 0 → f a = 0) : Lemmas.Binding.Ex p f = 0 :=
  (Ex_congr_on p h).trans (Ex_const p 0)
theorem paired_snd (A : Mat) : (paired H A).map Prod.snd = (H A).bind tapeOf := by
  rw [paired, PMF.map_bind]; simp only [PMF.map_comp]
  exact congrArg _ (funext fun a => PMF.map_id _)
variable {H serves}
theorem hostAt_A {g : Fin n × Dig → Mldsa87.Mixes ρ × Dig} (x : Call ρ n) (s : Shown ρ n) {r} (hr : hostAt H g serves x s r ≠ 0) :
    r.2.A = s.A := by
  rw [hostAt_eq] at hr
  cases x with
  | «show» θ => obtain ⟨r', h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (head_mem h1).2.1
  | ct θ mu => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  | digits θ mu k => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; rfl
  | ask θ mu =>
    obtain ⟨r', h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    split_ifs at h2
    · obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2; exact (head_mem h1).2.1
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h2; exact (head_mem h1).2.1
theorem val_le_on {A : Mat} {g : Fin n × Dig → Mldsa87.Mixes ρ × Dig} {f f' : Bool → Shown ρ n → ℝ≥0∞}
    (h : ∀ b s, s.A = A → f b s ≤ f' b s) (p) (s : Shown ρ n) (hs : s.A = A) :
    Hop.val (hostAt H g serves) f p s ≤ Hop.val (hostAt H g serves) f' p s :=
  val_le_rel (fun s t => s = t ∧ s.A = A) (fun b s t e => e.1 ▸ h b s e.2)
    (fun x s t F F' e hF => by
      obtain ⟨rfl, e⟩ := e
      exact Ex_mono_support _ fun r hr => hF r.1 r.2 r.2 ⟨rfl, (hostAt_A x s hr).trans e⟩) p s s ⟨rfl, hs⟩
theorem drawn_val (B : Caller ρ n) : ENNReal.ofReal ((drawn (n := n) H serves).chance B) =
    Lemmas.Binding.Ex (unif Mat) fun A => Lemmas.Binding.Ex (piPMF fun _ : Fin n × Dig => unif (Mldsa87.Mixes ρ × Dig)) fun g =>
                     Hop.val (hostAt H g serves) (fun b s => if b = true ∧ Lat.Good ρ.V s.A ∧ ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k)
                       then 1 else 0) (B A) ⟨A, fun _ => none, ∅⟩ := by
  unfold drawn
  rw [chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (bind_true _ _).trans (congrArg _ (funext fun A => ?_))
  change lazy _ ((B A).serve _ (⟨A, fun _ => none, ∅⟩ : Shown ρ n) >>= fun r => _) (fun _ => none) true = _
  rw [← Ex_true, lazy_whole]
  refine congrArg _ (funext fun g => ?_)
  rw [Ex_true]
  refine (fixed_run g _ (fun b (s : Shown ρ n) => (pure (b && decide (Lat.Good ρ.V s.A ∧
    ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k))) : Prog (Fin n × Dig) (fun _ => Mldsa87.Mixes ρ × Dig) Bool)) _ _).trans ?_
  congr 1
  · funext x s; exact congrArg (fixed g) (raise_lower _).symm
  · funext b s
    change (PMF.pure (b && decide _)) true = _
    by_cases c : b = true ∧ Lat.Good ρ.V s.A ∧ ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k)
    · rw [if_pos c, PMF.pure_apply, if_pos]; simp only [c.1, Bool.true_and]; exact (decide_eq_true c.2).symm
    · rw [if_neg c, PMF.pure_apply, if_neg]; cases b <;> simp_all
theorem mean_tables (A : Mat) (F : (Fin n → Head ρ × Tape ρ) → ℝ≥0∞) :
    Lemmas.Binding.Ex (piPMF fun _ : Fin n × Dig => unif (Mldsa87.Mixes ρ × Dig)) (fun g => Lemmas.Binding.Ex (piPMF (joint H A g fun _ => none)) F) =
                     Lemmas.Binding.Ex (piPMF fun _ : Fin n => paired H A) F := by
  rw [Ex_curry]
  let q (θ : Fin n) (G : Dig → Mldsa87.Mixes ρ × Dig) : PMF (Head ρ × Tape ρ) := (H A).bind fun h =>
    ((piPMF fun mu => h.late (G mu).1).map fun o => (h.D, h.d, fun mu => (G mu, o mu))).map (h, ·)
  have e (G : Fin n → Dig → Mldsa87.Mixes ρ × Dig) : joint H A (uncurry G) (fun _ => none) = fun θ => q θ (G θ) := rfl
  simp only [e]
  rw [Tok.Ex_pi_bind]
  congr 2; funext θ
  refine Lemmas.Tokens.pmf_ext fun f => ?_
  simp only [q, paired, tapeOf, Tok.tape, Ex_bind, Ex_map]
  rw [Ex_comm]
  refine congrArg _ (funext fun h => ?_)
  rw [← Tok.Ex_pi_bind (fun _ : Dig => unif (Mldsa87.Mixes ρ × Dig)) fun _ v => (h.late v.1).map (v, ·)]
  refine congrArg _ (funext fun G => ?_)
  rw [← Tok.Ex_pi_map (fun mu => h.late (G mu).1) fun mu o => (G mu, o)]
theorem worth_const (ts : Fin n → Tape ρ) (c : ℝ≥0∞) (p s) : worth ts (fun _ => c) p s = c * worth ts (fun _ => 1) p s := by
  simpa using worth_mul ts c (fun _ => 1) p s
theorem ind_and (P Q : Prop) : Lemmas.Binding.ind (P ∧ Q) = Lemmas.Binding.ind P * Lemmas.Binding.ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [Lemmas.Binding.ind, hP, hQ]
theorem claim0 (A : Mat) (g : Fin n × Dig → Mldsa87.Mixes ρ × Dig) (χ : (Fin n → Head ρ) → ℝ≥0∞) (p) :
    Hop.val (hostAt H g serves) (fun b s => if b then rest H A g χ s.heads else 0) p ⟨A, fun _ => none, ∅⟩ =
      Lemmas.Binding.Ex (piPMF (joint H A g fun _ => none)) fun z => worth (fun θ => (z θ).2) (fun _ => χ fun θ => (z θ).1) p fun _ => none :=
  claim H A g serves χ p _ _ rfl fun θ => by simp
theorem drawn_le (B : Caller ρ n) : ENNReal.ofReal ((drawn (n := n) H serves).chance B) ≤
    Lemmas.Binding.Ex (unif Mat) fun A => Lemmas.Binding.ind (Lat.Good ρ.V A) * Lemmas.Binding.Ex (piPMF fun _ : Fin n => (H A).bind tapeOf) fun ts =>
                     worth ts (fun _ => 1) (B A) fun _ => none := by
  rw [drawn_val]
  refine Ex_mono _ fun A => ?_
  calc _ ≤ Lemmas.Binding.Ex (piPMF fun _ : Fin n × Dig => unif (Mldsa87.Mixes ρ × Dig)) fun g => Hop.val (hostAt H g serves)
          (fun b s => if b then rest H A g (fun _ => Lemmas.Binding.ind (Lat.Good ρ.V A)) s.heads else 0) (B A) ⟨A, fun _ => none, ∅⟩ :=
        Ex_mono _ fun g => val_le_on (fun b s e => by
          simp only [rest, Ex_const]
          by_cases c : b = true ∧ Lat.Good ρ.V s.A ∧ ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k)
          · have e' : s.A = A := e
            rw [if_pos c, if_pos c.1, ← e']; simp [Lemmas.Binding.ind, c.2.1]
          · rw [if_neg c]; exact bot_le) _ _ rfl
    _ = _ := by
      simp only [claim0, mean_tables]
      rw [show (fun z : Fin n → Head ρ × Tape ρ => worth (fun θ => (z θ).2) (fun _ => Lemmas.Binding.ind (Lat.Good ρ.V A)) (B A)
        fun _ => none) = fun z => Lemmas.Binding.ind (Lat.Good ρ.V A) * worth (fun θ => (z θ).2) (fun _ => 1) (B A) fun _ => none
        from funext fun z => worth_const _ _ _ _, Ex_mul_left]
      congr 1
      rw [← paired_snd, ← Tok.Ex_pi_map (fun _ => paired H A) fun _ => Prod.snd]
theorem drawn_ge (B : Caller ρ n) : (Lemmas.Binding.Ex (unif Mat) fun A => Lemmas.Binding.ind (Lat.Good ρ.V A) * Lemmas.Binding.Ex (piPMF fun _ : Fin n => paired H A)
    fun z => Lemmas.Binding.ind (∀ θ k, serves ((z θ).1.d k)) * worth (fun θ => (z θ).2) (fun _ => 1) (B A) fun _ => none) ≤
      ENNReal.ofReal ((drawn (n := n) H serves).chance B) := by
  rw [drawn_val]
  refine Ex_mono _ fun A => ?_
  let χ (hs : Fin n → Head ρ) : ℝ≥0∞ := Lemmas.Binding.ind (Lat.Good ρ.V A ∧ ∀ θ k, serves ((hs θ).d k))
  calc _ = Lemmas.Binding.Ex (piPMF fun _ : Fin n × Dig => unif (Mldsa87.Mixes ρ × Dig)) fun g => Hop.val (hostAt H g serves)
          (fun b s => if b then rest H A g χ s.heads else 0) (B A) ⟨A, fun _ => none, ∅⟩ := by
        simp only [claim0, mean_tables]
        rw [← Ex_mul_left]
        refine congrArg _ (funext fun z => ?_)
        conv_rhs => rw [worth_const]
        simp only [χ, ind_and, mul_assoc]
    _ ≤ _ := Ex_mono _ fun g => val_le_on (fun b s e => by
          cases b
          · simp
          simp only [if_true, rest]
          by_cases c : Lat.Good ρ.V s.A ∧ ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k)
          · rw [if_pos ⟨trivial, c⟩]; exact Ex_le_const _ fun _ => by simp only [χ, Lemmas.Binding.ind]; split_ifs <;> simp
          rw [if_neg fun k => c k.2]
          refine le_of_eq (Ex_const_zero_of _ fun z hz => ?_)
          simp only [χ, Lemmas.Binding.ind]
          rw [if_neg]
          rintro ⟨hA, hs⟩
          refine c ⟨e ▸ hA, fun θ h hh k => ?_⟩
          rw [← (joint_pi hz θ).2.2.2 h hh]; exact hs θ k) _ _ rfl
end Rime.Mldsa87.Tokens
