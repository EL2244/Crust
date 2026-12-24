import NunatakCores.Proof.Tools
/-! # Cells that a host sets at one call and reads at others may be drawn at the first reading -/
noncomputable section
namespace NunatakCores.Entries
open Classical Function Common
open scoped ENNReal
variable {ι β α τ Q : Type} {R : Q → Type}

/-- What a call does with the cells. -/
inductive Touch (ι : Type) | idle | read (a : ι) | set (a : ι)
variable (μ : PMF β) (d : β) (kind : Q → τ → Touch ι) (F : (x : Q) → τ → β → PMF (R x × τ))
/-- The host that draws a cell when it is set. -/
def early [DecidableEq ι] (x : Q) (s : τ × (ι → β)) : PMF (R x × τ × (ι → β)) := match kind x s.1 with
  | .idle => (F x s.1 d).map fun r => (r.1, r.2, s.2)
  | .read a => (F x s.1 (s.2 a)).map fun r => (r.1, r.2, s.2)
  | .set a => μ.bind fun u => (F x s.1 d).map fun r => (r.1, r.2, update s.2 a u)
/-- The host that draws a cell when it is first read. -/
def lazily [DecidableEq ι] (x : Q) (s : τ × (ι → PMF β)) : PMF (R x × τ × (ι → PMF β)) := match kind x s.1 with
  | .idle => (F x s.1 d).map fun r => (r.1, r.2, s.2)
  | .read a => (s.2 a).bind fun u => (F x s.1 u).map fun r => (r.1, r.2, update s.2 a (.pure u))
  | .set a => (F x s.1 d).map fun r => (r.1, r.2, update s.2 a μ)
/-- The same as code that calls a store. -/
def touching (x : Q) (t : τ) : Prog (Op ι β) Op.Ans (R x × τ) := match kind x t with
  | .idle => sample (F x t d)
  | .read a => call (R := Op.Ans) (Op.get a) >>= fun u => sample (F x t u)
  | .set a => call (R := Op.Ans) (Op.put a μ) >>= fun _ => sample (F x t d)

theorem early_lazily [i : DecidableEq ι] (D : Prog Q R α) (φ : α × τ → ℝ≥0∞) (t : τ) (m : ι → β) :
    mean (lawWith (early μ d kind F) D (t, m)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (lazily μ d kind F) D (t, fun a => .pure (m a))) fun r => φ (r.1, r.2.1) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  have e1 : lazily μ d kind F = under (store fun _ => True) (touching μ d kind F) := by
    funext x s
    simp only [lazily, under, touching]
    split <;> simp only [lawWith_call_seq, lawWith_sample, store, if_true, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
  have e2 := lawWith_abs (h := early μ d kind F) (h' := under (store fun _ => False) (touching μ d kind F))
    (fun s => (s.1, fun a => .pure (s.2 a))) (fun x s => by
      simp only [early, under, touching]
      split <;> simp only [lawWith_call_seq, lawWith_sample, store, if_false, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        comp_def, PMF.pure_map]
      · rename_i a _
        have : update (fun a => PMF.pure (s.2 a)) a (PMF.pure (s.2 a)) = fun a => PMF.pure (s.2 a) := update_eq_self ..
        rw [this]
      · rename_i a _
        refine congrArg _ (funext fun u => congrArg (PMF.map · _) (funext fun r => ?_))
        congr 2; funext b; by_cases e : b = a <;> simp [e]) D (t, m)
  have := store_late (fun _ => False) (fun _ => True) (D.serve (touching μ d kind F) t) φ fun a => .pure (m a)
  rw [mean_lawWith_serve, mean_lawWith_serve, ← e1, ← e2, mean_map] at this
  exact this
end NunatakCores.Entries
