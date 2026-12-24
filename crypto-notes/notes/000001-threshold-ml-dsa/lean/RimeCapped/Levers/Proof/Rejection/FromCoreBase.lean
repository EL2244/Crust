import RimeCapped.Levers.Proof.Rejection.Claims
import RimeCapped.Proof.Rejection.FromCore
import Common.Tools.Product
/-! # Matching states of the core and of the signer's engine -/
noncomputable section
namespace RimeCapped.Levers.Reject.OfCore
open Classical Finset Function Common Levers.Row RimeCapped.Reject RimeCapped.Reject.OfCore
open scoped ENNReal

variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}
theorem aimAt_lost {t : Shared ρ} (l : t.lost) (v aim e I k r o) : (aimAt g x t v aim e I k r o).1.lost := by
  unfold aimAt
  rcases aim.filter _ with _ | aim
  · exact l
  · simp only [Option.elim_some]
    split_ifs
    · exact .inl trivial
    generalize picked _ _ _ _ _ _ = z
    rcases z with _ | z
    · exact l
    simp only [Option.elim_some]
    split_ifs
    exacts [.inr trivial, l]
/-- A lost game stays lost. -/
theorem step_lost (E : Engine ρ) (c : Core.Call ρ) {t : Shared ρ} (l : t.lost) (u) : ∀ r ∈ (step κ A g x E c t u).support, r.2.1.lost := by
  have P {β : Type} {r v : β × Shared ρ × Option (Rec ρ × E.H)} (hv : v.2.1.lost) (hr : r ∈ (PMF.pure v).support) : r.2.1.lost :=
    (PMF.mem_support_pure_iff ..).1 hr ▸ hv
  have M {β γ : Type} {r : β × Shared ρ × Option (Rec ρ × E.H)} {p : PMF γ} {f} (hv : ∀ b, (f b).2.1.lost) (hr : r ∈ (p.map f).support) :
      r.2.1.lost := by obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hv b
  intro r hr
  cases c with
  | hash y => exact M (fun _ => l) hr
  | deal rest => exact P (by split_ifs <;> exact l) hr
  | books => exact P l hr
  | slot => exact P (by dsimp only; split_ifs <;> exact l) hr
  | close ℓ => exact P l hr
  | draw ℓ base =>
    rw [step] at hr
    split_ifs at hr
    · obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact M (fun _ => l) hb
    · exact P l hr
  | refine j e =>
    unfold step at hr
    dsimp only at hr
    split at hr
    · rename_i base keys lo h
      rcases hp : offer base.offsets (lo + base.low) keys e with _ | I <;> rw [hp] at hr
      exacts [P l hr, M (fun _ => l) hr]
    · exact P l hr
  | reveal j aim =>
    unfold step at hr
    dsimp only at hr
    split at hr
    exacts [M (fun _ => l) hr, M (fun _ => l) hr, M (fun _ => aimAt_lost l ..) hr, P l hr]
  | flag j =>
    unfold step at hr
    dsimp only at hr
    split at hr
    · split_ifs at hr
      exacts [M (fun _ => l) hr, P l hr]
    · exact P l hr
  | release j =>
    unfold step at hr
    dsimp only at hr
    split at hr
    · split_ifs at hr
      exacts [M (fun _ => l) hr, P l hr]
    · exact P l hr
theorem host_lost (E : Engine ρ) (c : Core.Call ρ) (s) (l : s.1.lost) : ∀ r ∈ (host κ A g x E c s).support, r.2.1.lost := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact step_lost E c l _ v hv

/-- An attempt of the core and its record. -/
inductive Same (A : Mat) : Option (Core.Attempt ρ) → Option (Rec ρ × Pair × Vec 6 ℤ) → Prop
  | none : Same A none none
  | done ℓ b ks y : Same A (some ⟨ℓ, b, ks, y, .done⟩) none
  | drawn ℓ b ks y r : Same A (some ⟨ℓ, b, ks, y, .drawn⟩) (some (⟨ℓ, b, ks, low (index (image A y)), .drawn⟩, y, r))
  | dropped ℓ b ks y l I r : Same A (some ⟨ℓ, b, ks, y, .dropped⟩) (some (⟨ℓ, b, ks, l, .dropped I⟩, y, r))
  | kept ℓ b ks y l e I r : Same A (some ⟨ℓ, b, ks, y, .kept e I r⟩) (some (⟨ℓ, b, ks, l, .kept e I⟩, y, r))
  | aimed ℓ b ks y l I z i c w r : Same A (some ⟨ℓ, b, ks, y, .aimed ⟨I, z, i, c⟩⟩) (some (⟨ℓ, b, ks, l, .aimed I w i c⟩, z, r))
  | flagged ℓ b ks y l I z i c w r : Same A (some ⟨ℓ, b, ks, y, .flagged ⟨I, z, i, c⟩⟩) (some (⟨ℓ, b, ks, l, .flagged I w c⟩, z, r))
/-! ## Many values at once -/
theorem puts_of_ne : ∀ {n} {y : Fin n → Bytes} (v : Fin n → Out) (T : Bytes → Option Out) {z}, (∀ i, y i ≠ z) → puts n y v T z = T z
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, h => (puts_of_ne _ _ fun i => h i.succ).trans (update_of_ne (h 0).symm ..)
theorem puts_self : ∀ {n} {y : Fin n → Bytes}, Injective y → ∀ (v : Fin n → Out) (T : Bytes → Option Out) i, puts n y v T (y i) = some (v i)
  | 0, _, _, _, _, i => i.elim0
  | _ + 1, y, h, v, T, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (puts_of_ne (y := fun j => y j.succ) _ _ fun j e => (Fin.succ_ne_zero j) (h e)).trans (update_self ..)
    · exact puts_self (y := fun j => y j.succ) (fun _ _ e => Fin.succ_injective _ (h e)) ..
theorem clean_puts {n} {y : Fin n → Bytes} (hy : ∀ i, (y i).length ≠ 48) (v : Fin n → Out) {T met} (h : Clean g T met) :
    Clean g (puts n y v T) (List.ofFn y ++ met) := by
  refine ⟨fun z hz => (puts_of_ne _ _ fun i e => hy i ((congrArg List.length e).trans hz)).trans (h.1 z hz), fun z hz => ?_⟩
  by_cases e : ∃ i, y i = z
  · exact .inr (List.mem_append_left _ (List.mem_ofFn.2 e))
  · exact (h.2 z (by rwa [puts_of_ne _ _ fun i c => e ⟨i, c⟩] at hz)).imp_right (List.mem_append_right _)
/-- At distinct inputs that were not met, the challenges come from fresh values of H. -/
theorem mean_each {mu : Bytes} (hmu : mu.length = 64) : ∀ {n} (w : Fin n → Top), Injective w → ∀ {T met}, Clean g T met →
    (∀ i, mu ++ w1Encode (w i) ∉ met) → ∀ φ : (Fin n → Challenge) × (Bytes → Option Out) → ℝ≥0∞,
    mean (lawWith (ro fun _ => unif Out) (each n fun i => Prod.snd <$> challengeOf call mu (w i)) T) φ =
      mean (unif (Fin n → Out)) fun os => φ (chal g ∘ os, puts n (fun i => mu ++ w1Encode (w i)) os T)
  | 0, _, _, _, _, _, _, φ => (mean_lawWith_pure ..).trans ((mean_const ..).symm.trans (congrArg _ (funext fun os =>
      congrArg (fun v => φ (v, _)) (Subsingleton.elim ..))))
  | n + 1, w, hw, T, met, h, new, φ => by
    rw [each, mean_lawWith_seq, mean_lawWith_map, mean_challengeOf h hmu _ (new 0), ← mean_unif_congr (Fin.consEquiv fun _ => Out), mean_unif_prod]
    refine congrArg _ (funext fun o => ?_)
    rw [mean_lawWith_seq, mean_each hmu (fun i => w i.succ) (fun _ _ e => Fin.succ_injective _ (hw e)) (h.write (by simp [hmu, length_w1Encode]) o)
      fun i c => (List.mem_cons.1 c).elim (fun e => Fin.succ_ne_zero i (hw (w1Encode_injective (List.append_cancel_left e)))) (new i.succ)]
    refine congrArg _ (funext fun os => (mean_lawWith_pure ..).trans (congrArg (fun v => φ (v, _)) (funext fun i => ?_)))
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.consEquiv]
theorem candidate_injective (F : Fit ρ κ) (I : ρ.Places) (a : Vec 6 ℤ) : Injective (candidate I a) := fun _ _ e => (F.moves I a).1 (add_left_cancel e)
theorem inputs_injective (F : Fit ρ κ) (mu : Bytes) (I : ρ.Places) (a : Vec 6 ℤ) : Injective (inputs mu I a) :=
  fun _ _ e => candidate_injective F I a (w1Encode_injective (List.append_cancel_left e))
theorem length_inputs {mu : Bytes} (hmu : mu.length = 64) (I : ρ.Places) (a : Vec 6 ℤ) (n) : (inputs mu I a n).length ≠ 48 := by
  simp [inputs, hmu, length_w1Encode]
theorem mean_challenges (F : Fit ρ κ) {mu : Bytes} (hmu : mu.length = 64) {I : ρ.Places} {a : Vec 6 ℤ} {T met} (h : Clean g T met)
    (new : ¬ ∃ n, inputs mu I a n ∈ met) (φ) : mean (lawWith (ro fun _ => unif Out) (challenges call mu I a) T) φ =
      mean (unif (Fin ρ.G → Out)) fun os => φ (chal g ∘ os, puts _ (inputs mu I a) os T) :=
  mean_each hmu _ (candidate_injective F I a) h (fun i c => new ⟨i, c⟩) φ

structure Match (A : Mat) (g : Seed → Out) (s : Core.State ρ × (Bytes → Option Out)) (t : Shared ρ × (ℕ → Option (Rec ρ × Pair × Vec 6 ℤ))) : Prop where
  key : s.1.key = t.1.key
  books : s.1.books = t.1.books
  aimed : s.1.aimed = t.1.aimed
  flagged : s.1.flagged = t.1.flagged
  table : s.2 = t.1.table
  clean : Clean g t.1.table t.1.met
  same : ∀ j, Same A (s.1.attempts j) (t.2 j)
theorem same_update {a : ℕ → Option (Core.Attempt ρ)} {a' : ℕ → Option (Rec ρ × Pair × Vec 6 ℤ)} (h : ∀ j, Same A (a j) (a' j)) (j : ℕ) {u u'}
    (hu : Same A u u') (i : ℕ) : Same A (update a j u i) (update a' j u' i) := by
  by_cases e : i = j
  · subst e; simpa using hu
  · simpa [e] using h i
theorem same_keep {a : ℕ → Option (Core.Attempt ρ)} {a' : ℕ → Option (Rec ρ × Pair × Vec 6 ℤ)} (h : ∀ j, Same A (a j) (a' j)) (j : ℕ) {u'}
    (hu : a' j = u') (i : ℕ) : Same A (a i) (update a' j u' i) := by
  rw [← hu, update_eq_self]; exact h i
end RimeCapped.Levers.Reject.OfCore
