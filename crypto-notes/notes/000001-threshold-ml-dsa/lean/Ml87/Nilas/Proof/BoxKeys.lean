import Ml87.Nilas.Proof.Steps.Guesses
import Ml87.Nilas.Proof.SplitForge
import Ml87.Nilas.Proof.Runs
import Ml87.Nilas.Proof.LowCalls
-- A copy of `Nilas.Proof.BoxKeys` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The box's run keeps the identity keys, and a union bound on the values that a run can give -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps

variable {P : Params} {I : SigScheme Bytes fun _ => Out}

/-! ## The box's run keeps the identity keys -/
theorem host_keys_eq (a : Rho × Mat) (x : Move P I) (g : State P I) :
    Leaves (fun y => y.2.keys = g.keys) (host P I a x g) := by
  obtain ⟨p, hx⟩ : ∃ p, x ≠ .corrupt p := by
    cases x with
    | corrupt q => exact ⟨q + 1, fun h => by cases h⟩
    | _ => exact ⟨0, fun h => by cases h⟩
  have e := Split.host_keys (K := g.keys) (g := g) (p := p) (a := a) (fun _ => rfl) (fun _ _ => rfl) x hx
  have w : Split.withKeys g.keys g = g := rfl
  rw [w] at e
  rw [e]
  exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
theorem step_keys (x : Move P I) (s : Held P I) : Leaves (fun y => y.2.2.keys = s.2.keys) (Plan.step P I x s) :=
  Leaves.map _ (leaves_via (host_keys_eq _ x s.2) _)
variable (U : ℕ)
theorem plain_keys (x : Move P I) (s : Held P I) : Leaves (fun y => y.2.2.keys = s.2.keys) (Steps.plain P I U x s) :=
  leaves_via (step_keys x s) _
theorem showShareBox_keys (ℓ : ℕ) (r : Run I.PK P.b) (s : Held P I) :
    Leaves (fun y => y.2.2.keys = s.2.keys) (Steps.showShareBox P I U ℓ r s) :=
  leaves_seq _ fun _ => rfl
theorem showNonceBox_keys (ℓ : ℕ) (r : Run I.PK P.b) (k : ℕ) (e : Nonce P.b) (s : Held P I) :
    Leaves (fun y => y.2.2.keys = s.2.keys) (Steps.showNonceBox P I U ℓ r k e s) :=
  leaves_seq _ fun _ => rfl
theorem foldlM_keys {Q : Type} {R : Q → Type} (l : List ℕ) {f : Held P I → ℕ → Prog Q R (Held P I)}
    (hf : ∀ s k, Leaves (fun y => y.2.keys = s.2.keys) (f s k)) (s : Held P I) :
    Leaves (fun y => y.2.keys = s.2.keys) (l.foldlM f s) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldlM_cons]
    exact Leaves.bind (hf s k) fun y hy => (ih y).mono fun z hz => hz.trans hy
theorem showRunBox_keys (s : Held P I) (ℓ : ℕ) : Leaves (fun y => y.2.keys = s.2.keys) (Steps.showRunBox P I U s ℓ) := by
  unfold Steps.showRunBox
  split
  · rfl
  · split
    · exact Leaves.map _ (showShareBox_keys U ℓ _ s)
    · refine foldlM_keys _ (fun s k => ?_) s
      split
      · split
        · rename_i e _
          split_ifs
          · rfl
          · exact Leaves.map _ (showNonceBox_keys U ℓ _ k e s)
        · rfl
      · rfl
theorem boxHost_keys (x : Move P I) (s : Held P I) : Leaves (fun y => y.2.2.keys = s.2.keys) (Steps.boxHost P I U x s) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)
  | offer p L i =>
    simp only [Steps.boxHost]
    split
    · split_ifs
      · refine leaves_seq _ fun _ => leaves_seq _ fun c => ?_
        split <;> rfl
      · rfl
    · rfl
  | «open» ℓ S ds salt sum terms =>
    simp only [Steps.boxHost]
    split
    · split_ifs
      · rfl
      · refine leaves_seq _ fun y => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (showShareBox_keys U ℓ _ s)
        · rfl
    · rfl
  | commit ℓ =>
    simp only [Steps.boxHost]
    split
    · split_ifs <;> first | rfl | (split <;> first | rfl | (refine leaves_seq _ fun c => ?_; split <;> rfl))
    · rfl
  | reveal ℓ n salt ds sum ctx M =>
    simp only [Steps.boxHost]
    split
    · split_ifs
      · rfl
      · refine leaves_seq _ fun y => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (Leaves.mono (showNonceBox_keys U ℓ _ n _ _) fun z hz => hz)
        · rfl
    · rfl
  | corrupt p =>
    simp only [Steps.boxHost]
    exact Leaves.bind (foldlM_keys _ (showRunBox_keys U) s) fun t ht => (plain_keys U _ t).mono fun z hz => hz.trans ht
  | finish ℓ ops => exact plain_keys U _ s
  | answer ℓ n ops => exact plain_keys U _ s
  | other p ctx M => exact plain_keys U _ s

/-! ## The run ends with the `n` identity keys -/
theorem first_keys (n : ℕ) : Leaves (fun y => y.2.2.keys.length = n) (first P I n) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => List.length_ofFn
theorem before_state (out : Output I) (s : Held P I) : Leaves (fun z => z.1.2 = s) (before out s) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
theorem run_keys (n : ℕ) (𝒜 : Adversary P I) : Leaves (fun z : (Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Prop =>
    z.1.2.2.keys.length = n) ((first P I n).via (routeOwn P I U) >>= fun y =>
      (𝒜 y.1).serve (Steps.boxHost P I U) y.2 >>= fun r => (before r.1 r.2).via (routeOwn P I U)) :=
  Leaves.bind (leaves_via (first_keys n) _) fun _ hy => Leaves.bind
    (Leaves.serve (B := fun s : Held P I => s.2.keys.length = n) _
      (fun x s hs => (boxHost_keys U x s).mono fun _ hz => hz ▸ hs) _ _ hy)
    fun r hr => (leaves_via (before_state r.1 r.2) _).mono fun _ hz => hz ▸ hr

/-! ## The union bound on values that the run can give -/
section General
variable {Q Z σ β : Type} {R : Q → Type} {V : Z → Type}
theorem served_leaves {E : β → Prop} {p : Prog Q R β} (hp : Leaves E p) (h : (x : Q) → σ → Prog Z V (R x × σ)) (s : σ) :
    Leaves (fun r => E r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih _ (hp _) _
theorem env_law_leaves {E : β → Prop} {p : Prog Z V β} (hp : Leaves E p) (ν : (z : Z) → PMF (V z)) :
    ∀ b ∈ ((Env.random ν).law p).support, E b := fun b hb => by
  obtain ⟨t, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  exact lawWith_leaves hp t r hr
theorem box_union_on (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop)
    (p : Prog Q R β) (E : β → Prop) (hp : Leaves E p) {ι : Type} (t : Finset ι) (F : β → Prop) (G : ι → β → Prop)
    (cover : ∀ b, E b → F b → ∃ u ∈ t, G u b) :
    (Hop.box ν s h ok).chance (fun _ => (fun b => decide (F b)) <$> p) ≤
      ∑ u ∈ t, (Hop.box ν s h ok).chance (fun _ => (fun b => decide (G u b)) <$> p) := by
  simp only [box_map]
  rw [← ENNReal.toReal_sum fun u _ => mean_ind_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun u _ => mean_ind_ne_top _ _)
    ((mean_ind_mono _ fun r hr e => ?_).trans (mean_ind_exists_le t _ fun u (r : β × σ) => G u r.1 ∧ ok r.2))
  obtain ⟨u, hu, g⟩ := cover _ (env_law_leaves (served_leaves hp h s) ν r hr) e.1
  exact ⟨u, hu, g, e.2⟩
end General

end Nilas.U
