import MoulinCores.Proof.Wire.Invariant
import Common.Tools.Ring

/-! # Entries that are drawn ahead: their law, and one draw for each open attempt -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer
variable {ι κ T : Type} [DecidableEq ι] [DecidableEq κ]

/-! ## The entries of a list of signers -/
section Entries
variable {Z G : Type} [Zero Z] [AddCommGroup G] [Fintype G]
/-- The noises and terms of the listed signers, where the terms add up to `b` and the images of the noises. -/
def entries (A : Z → G) (ν : ι → PMF Z) : List ι → G → PMF (ι → Z × G)
  | [], _ => .pure 0
  | j :: l, b => (ν j).bind fun z => (if l = [] then .pure (b + A z) else unif G).bind fun d =>
      (entries A ν l (b + A z - d)).map fun t => update t j (z, d)
variable {A : Z → G} {ν ν' : ι → PMF Z}
theorem entries_congr {l : List ι} (h : ∀ j ∈ l, ν j = ν' j) (b) : entries A ν l b = entries A ν' l b := by
  induction l generalizing b with
  | nil => rfl
  | cons j l ih => simp only [entries, h j List.mem_cons_self, ih fun i m => h i (List.mem_cons_of_mem _ m)]
theorem entries_swap {j k : ι} (ne : j ≠ k) (l : List ι) (b) : entries A ν (j :: k :: l) b = entries A ν (k :: j :: l) b := by
  simp only [entries, if_neg (List.cons_ne_nil _ _), PMF.map_bind, PMF.map_comp, comp_def]
  rw [show ∀ f : Z → G → Z → PMF (ι → Z × G), ((ν k).bind fun z => (unif G).bind fun d => (ν j).bind (f z d)) =
    (ν j).bind fun z' => (ν k).bind fun z => (unif G).bind fun d => f z d z' from fun f => by
      rw [PMF.bind_comm (ν j)]; exact congrArg _ (funext fun z => PMF.bind_comm ..)]
  refine congrArg _ (funext fun z => (PMF.bind_comm ..).trans (congrArg _ (funext fun z' => ?_)))
  split_ifs with e
  · subst e
    simp only [entries, PMF.pure_bind, PMF.pure_map]
    conv_lhs => rw [← unif_map_equiv (Equiv.subLeft (b + A z + A z')), PMF.bind_map]
    refine congrArg _ (funext fun d => congrArg PMF.pure ?_)
    simp only [Equiv.subLeft_apply]
    rw [update_comm ne]
    congr 3 <;> abel
  · rw [PMF.bind_comm]
    refine congrArg _ (funext fun d => congrArg _ (funext fun d' => ?_))
    rw [show b + A z - d' + A z' - d = b + A z' - d + A z - d' by abel]
    exact congrArg (PMF.map · _) (funext fun t => update_comm ne.symm ..)
theorem entries_perm {l l' : List ι} (h : l.Perm l') (nd : l.Nodup) (b) : entries A ν l b = entries A ν l' b := by
  induction h generalizing b with
  | nil => rfl
  | @cons j l l' h ih =>
    have : l = [] ↔ l' = [] := ⟨by rintro rfl; exact h.nil_eq.symm, by rintro rfl; exact h.eq_nil⟩
    simp only [entries, this, ih (List.nodup_cons.1 nd).2]
  | swap j k l => exact entries_swap (by rintro rfl; exact (List.nodup_cons.1 nd).1 List.mem_cons_self) l b
  | trans h _ ih ih' => exact (ih nd b).trans (ih' (h.nodup_iff.1 nd) b)
theorem entries_erase {S : Finset ι} {j : ι} (h : j ∈ S) (b) : entries A ν S.toList b = entries A ν (j :: (S.erase j).toList) b := by
  refine entries_perm ?_ (nodup_toList S) b
  conv_lhs => rw [← insert_erase h]
  exact toList_insert (notMem_erase j S)
end Entries

/-! ## One draw for each listed name -/
def draws [Zero T] (μ : κ → PMF T) : List κ → PMF (κ → T)
  | [] => .pure 0
  | a :: L => (draws μ L).bind fun t => (μ a).map (update t a)
variable [Zero T] {μ μ' : κ → PMF T} {a : κ} {L : List κ}
theorem draws_off (h : ∀ b ∈ L, b ≠ a → μ b = μ' b) (x : T) : (draws μ L).map (update · a x) = (draws μ' L).map (update · a x) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have ih := ih fun c m => h c (List.mem_cons_of_mem _ m)
    simp only [draws, PMF.map_bind, PMF.map_comp, comp_def]
    by_cases e : b = a
    · subst e
      simp only [update_idem]
      have k (μ : κ → PMF T) : ((draws μ L).bind fun t => (μ b).map fun _ => update t b x) = (draws μ L).map (update · b x) :=
        congrArg _ (funext fun t => PMF.map_const ..)
      rw [k, k, ih]
    · have k (μ : κ → PMF T) (m : PMF T) : ((draws μ L).bind fun t => m.map fun y => update (update t b y) a x) =
          ((draws μ L).map (update · a x)).bind fun t => m.map (update t b) := by
        rw [PMF.bind_map]; exact congrArg _ (funext fun t => congrArg (PMF.map · _) (funext fun y => update_comm e ..))
      rw [k, k, ih, h b List.mem_cons_self e]
theorem draws_congr (h : ∀ b ∈ L, μ b = μ' b) : draws μ L = draws μ' L := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [draws, draws, ih fun c m => h c (List.mem_cons_of_mem _ m), h b List.mem_cons_self]
theorem draws_pull (h : a ∈ L) : draws μ L = (μ a).bind fun x => (draws μ L).map (update · a x) := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    simp only [draws, PMF.map_bind, PMF.map_comp, comp_def]
    by_cases e : b = a
    · subst e
      simp only [update_idem]
      rw [PMF.bind_comm (μ b)]
      exact congrArg _ (funext fun t => congrArg _ (funext fun x => (PMF.map_const ..).symm))
    · conv_lhs => rw [ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))]
      simp only [PMF.bind_bind, PMF.bind_map, comp_def]
      exact congrArg _ (funext fun x => congrArg _ (funext fun t => congrArg (PMF.map · _) (funext fun y => update_comm (Ne.symm e) ..)))

/-- A host that another host shows once its later draws are filled in, while an invariant holds. -/
theorem serve_filled {Q Z σ τ α : Type} {A : Q → Type} {Y : Z → Type} (fill : τ → PMF σ) (I : τ → Prop) {h : (x : Z) → σ → Prog Q A (Y x × σ)}
    {h' : (x : Z) → τ → Prog Q A (Y x × τ)}
    (step : ∀ x t, I t → (sample (fill t) >>= h x).Same (h' x t >>= fun r => (r.1, ·) <$> sample (fill r.2)) ∧ Ends (fun r => I r.2) (h' x t))
    (c : Prog Z Y α) (t : τ) (i : I t) : (sample (fill t) >>= c.serve h).Same (c.serve h' t >>= fun r => (r.1, ·) <$> sample (fill r.2)) := by
  induction c using Prog.induction_do generalizing t with
  | hp a => exact .refl _
  | hs γ l k ih =>
    have e : (sample l >>= k).serve h = fun s => sample l >>= fun b => (k b).serve h s := funext fun s => by simp only [serve_seq, serve_sample, bind_map_left]
    rw [e]
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc]
    exact Prog.Same.trans (Prog.Same.sample_swap _ _ _) (.right _ fun b => ih b t i)
  | hc x k ih =>
    have e : (call x >>= k).serve h = fun s => h x s >>= fun r => (k r.1).serve h r.2 := funext fun s => by simp only [serve_seq, serve_call]
    rw [e]
    simp only [serve_seq, serve_call, bind_assoc]
    refine .trans ?_ ((step x t i).2.same (f := fun r => sample (fill r.2) >>= (k r.1).serve h) fun r hr => ih r.1 r.2 hr)
    have := (step x t i).1.left fun r => (k r.1).serve h r.2
    simpa only [bind_assoc, bind_map_left] using this

end MoulinCores.Wire.Pledges
