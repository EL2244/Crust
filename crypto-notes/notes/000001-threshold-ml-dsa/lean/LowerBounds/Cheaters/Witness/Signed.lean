import LowerBounds.Cheaters.Proof.Links
/-! # Judges that read signatures, and a coordinator that judges for itself -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

variable {K Pk Sig : Type} [Fintype K] [Nonempty K]

/-- The coordinator (false) keeps what the signer (true) sent it and hands it in. The signer sends nothing and hands in its
public key. A state holds a secret key (signer only), a public key and a received signature. -/
def sigCode (K Pk Sig : Type) : Bool → Code Bool (Option K × Pk × Option Sig) Sig (Pk × Option Sig)
  | false => ⟨fun _ _ => none, fun s m => (s.1, s.2.1, m true), fun s => s.2⟩
  | true => ⟨fun _ _ => none, fun s _ => s, fun s => (s.2.1, none)⟩

/-- A uniform secret key for the signer, and its public key for both. -/
def sigInit (Sig : Type) (pk : K → Pk) : PMF (Bool → Option K × Pk × Option Sig) :=
  (unif K).map fun k b => (if b then some k else none, pk k, none)

/-- The judge names the signer if the coordinator shows a signature on a false share under the signer's key. -/
def sigJudge (Valid : Pk → Sig → Prop) (o : Bool → Pk × Option Sig) : PMF (Option Bool) :=
  PMF.pure (if ∃ σ, (o false).2 = some σ ∧ Valid (o true).1 σ then some true else none)

/-- **Control: soundness against all code would be void.** Some code of the coordinator, which searches for a signature, makes
this judge frame the signer with chance 1. -/
theorem forger_frames (pk : K → Pk) (Valid : Pk → Sig → Prop) (hv : ∀ k, ∃ σ, Valid (pk k) σ) (n : ℕ) :
    ∃ w, IsWorld (sigCode K Pk Sig) w (· = false) ∧ frames (sigJudge Valid) (sigInit Sig pk) n w (· = false) = 1 := by
  let forge : Code Bool (Option K × Pk × Option Sig) Sig (Pk × Option Sig) :=
    ⟨fun _ _ => none, fun s _ => s, fun s => (s.2.1, if h : ∃ σ, Valid s.2.1 σ then some h.choose else none)⟩
  let w : Bool → Code Bool (Option K × Pk × Option Sig) Sig (Pk × Option Sig) :=
    fun b => if b then sigCode K Pk Sig true else forge
  have hst : ∀ s₀ t, states w s₀ t = s₀ := by
    intro s₀ t
    induction t with
    | zero => rfl
    | succ t ih => funext b; simp only [states, ih]; cases b <;> rfl
  refine ⟨w, fun i hi => by cases i <;> simp_all [w], ?_⟩
  unfold frames sigInit
  rw [mean_map]
  rw [← mean_const (unif K) 1]
  refine mean_congr _ fun k _ => ?_
  have hx : ∃ σ, Valid (pk k) σ := hv k
  have : (∃ σ, (handed w (fun b => ((if b then some k else none : Option K), pk k, (none : Option Sig))) n false).2 = some σ ∧
      Valid (handed w (fun b => ((if b then some k else none : Option K), pk k, (none : Option Sig))) n true).1 σ) :=
    ⟨hx.choose, by simp only [handed, hst]; simp [w, forge, hx], by simp only [handed, hst]; exact hx.choose_spec⟩
  simp only [sigJudge, mean_pure, if_pos this]
  exact ind_pos ⟨true, rfl, by simp⟩

/-- **Witness.** Where the coordinator only cuts the link, this judge frames nobody, so by `SilenceOnALink` it never names the
silent signer. In this toy the honest signer sends nothing either. -/
theorem sig_cut_frames (pk : K → Pk) (Valid : Pk → Sig → Prop) (n : ℕ) :
    frames (sigJudge Valid) (sigInit Sig pk) n
      (cut (sigCode K Pk Sig) (fun a b => a = false ∧ b = true) (· = false)) (· = false) = 0 := by
  have hst : ∀ (s₀ : Bool → Option K × Pk × Option Sig) t, (s₀ false).2.2 = none →
      (states (cut (sigCode K Pk Sig) (fun a b => a = false ∧ b = true) (· = false)) s₀ t false).2.2 = none := by
    intro s₀ t h0
    cases t with
    | zero => exact h0
    | succ t => simp [states, cut, Code.omit, sigCode]
  unfold frames sigInit
  rw [mean_map, ← mean_const (unif K) 0]
  refine mean_congr _ fun k _ => ?_
  have := hst (fun b => (if b then some k else none, pk k, none)) n rfl
  simp only [sigJudge, mean_pure]
  rw [if_neg]
  · simp [ind]
  · rintro ⟨σ, hσ, -⟩
    have e : (handed (cut (sigCode K Pk Sig) (fun a b => a = false ∧ b = true) (· = false))
        (fun b => ((if b then some k else none : Option K), pk k, (none : Option Sig))) n false).2 =
        (states (cut (sigCode K Pk Sig) (fun a b => a = false ∧ b = true) (· = false))
        (fun b => ((if b then some k else none : Option K), pk k, (none : Option Sig))) n false).2.2 := by
      simp [handed, cut, Code.omit, sigCode]
    rw [e, this] at hσ
    cases hσ

/-- The coordinator asks, and reports if no answer has come. -/
def ask2 : Bool → Code Bool (ℕ × Prop) Unit Prop
  | false => ⟨fun s j => if s.1 = 0 ∧ j = true then some () else none,
      fun s m => (s.1 + 1, s.2 ∨ m true = some ()), fun s => ¬ s.2⟩
  | true => ⟨fun s j => if s.2 ∧ j = false then some () else none,
      fun s m => (s.1 + 1, s.2 ∨ m false = some ()), fun _ => False⟩

/-- The verdict of the coordinator itself. -/
def ownJudge (o : Bool → Prop) : PMF (Option Bool) := PMF.pure (if o false then some true else none)

/-- **Control: a coordinator that judges for itself.** Its verdict never frames the other party while the coordinator is
honest, and it names that party once it falls silent. -/
theorem local_names :
    frames ownJudge (PMF.pure fun _ => (0, False)) 2 ask2 (fun _ => False) = 0 ∧
    names ownJudge (PMF.pure fun _ => (0, False)) 2 (cut ask2 (fun a b => a = false ∧ b = true) (· = true)) true = 1 :=
  ⟨by simp [frames, ownJudge, handed, states, ask2, ind], by simp [names, ownJudge, handed, states, cut, ask2, Code.omit]⟩

end LowerBounds.Cheaters
