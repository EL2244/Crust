import MoulinUnaided.Statement.InUse
import MoulinUnaided.Proof.Active.ChainTop
/-! # Ciphertexts that were not shown are rarely copied -/
noncomputable section
namespace MoulinUnaided.InUse
open Classical Function Common Common.Channels Finset
open Crossed (Spread)
open scoped ENNReal
variable {O K₀ α : Type} {RO : O → Type} {κ : Capsule K₀} {σ : Slots}

/-- Programs that read ciphertexts and ask for the secret that a host gets from a ciphertext. -/
abbrev MidAns (κ : Capsule K₀) (σ : Slots) (RO : O → Type) : O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT → Type := Two RO (Two (fun _ => κ.CT) fun _ => K₀)
abbrev Mid (κ : Capsule K₀) (σ : Slots) (O : Type) (RO : O → Type) := Prog (O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT) (MidAns κ σ RO)
def among (P : Fin σ.n → Prop) (sec : Fin σ.n → K₀) (k : K₀) : K₀ := if h : ∃ a, P a then sec h.choose else k
theorem among_congr {P P' : Fin σ.n → Prop} {sec sec' : Fin σ.n → K₀} {k} (e : ∀ a, P a ↔ P' a) (e' : ∀ a, P a → sec a = sec' a) :
    among P sec k = among P' sec' k := by
  obtain rfl : P = P' := funext fun a => propext (e a)
  unfold among; split_ifs with h
  exacts [e' _ h.choose_spec, rfl]
variable (dk : Fin σ.U → κ.DK) (ct : Fin σ.n → κ.CT) (sec : Fin σ.n → K₀)
/-- All honest ciphertexts are spared. -/
def eager : (y : O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT) → Prog O RO (MidAns κ σ RO y)
  | .inl y => .ask y .ret
  | .inr (.inl a) => pure (ct a)
  | .inr (.inr (j, c)) => pure (among (fun a => σ.host a = j ∧ ct a = c) sec (κ.decaps (dk j) c))
/-- Shown ciphertexts are spared. -/
def lazily : (y : O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT) → Set (Fin σ.n) → Prog O RO (MidAns κ σ RO y × Set (Fin σ.n))
  | .inl y, S => .ask y fun r => .ret (r, S)
  | .inr (.inl a), S => pure (ct a, insert a S)
  | .inr (.inr (j, c)), S => pure (among (fun a => σ.host a = j ∧ a ∈ S ∧ ct a = c) sec (κ.decaps (dk j) c), S)
def asksSecret : O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT → Bool | .inr (.inr _) => true | _ => false
def merge (T : Fin σ.n → Option (κ.CT × K₀)) (v : Fin σ.n → κ.CT × K₀) (a : Fin σ.n) : κ.CT × K₀ := (T a).getD (v a)
theorem merge_update {T : Fin σ.n → Option (κ.CT × K₀)} {a} (h : T a = none) (v x) : merge T (update v a x) = merge (update T a (some x)) v := by
  funext b; by_cases e : b = a
  · subst e; simp [merge, h]
  · simp [merge, e]
def Good (cap : Fin σ.n → κ.CT × K₀) : Prop := ∀ a, κ.decaps (dk (σ.host a)) (cap a).1 = (cap a).2
variable (ek : Fin σ.U → κ.EK) (φ : Fin σ.n → κ.CT × K₀ → K₀) (E : Env O RO)
abbrev caps : PMF (Fin σ.n → κ.CT × K₀) := each σ.n fun a => κ.encaps (ek (σ.host a))
def first (p : Mid κ σ O RO Prop) (e : E.σ) (cap : Fin σ.n → κ.CT × K₀) : ℝ≥0∞ :=
  wins E.answer (p.via (eager dk (fun a => (cap a).1) fun a => φ a (cap a))) e
def second (p : Mid κ σ O RO Prop) (S : Set (Fin σ.n)) (e : E.σ) (cap : Fin σ.n → κ.CT × K₀) : ℝ≥0∞ :=
  wins E.answer (Prod.fst <$> p.serve (lazily dk (fun a => (cap a).1) fun a => φ a (cap a)) S) e
theorem hits {γ c} (hγ : Spread κ γ) (hc : Laid σ c) (j : Fin σ.U) (k : K₀) :
    mean (caps ek) (fun v => ind (∃ a ∈ ({a | σ.host a = j} : Finset _), (v a).2 = k)) ≤ c * .ofReal γ := by
  refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (.ofReal γ) fun a _ => ?_).trans ?_)
  · rw [mean_each_update _ a]
    simp only [update_self, mean_const]
    rw [← mean_map (f := Prod.snd) (g := fun x => ind (x = k)), mean_ind_eq]
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hγ _ _))
  · rw [nsmul_eq_mul]; gcongr; exact hc j
theorem copies {γ c} (hγ : Spread κ γ) (hc : Laid σ c) (p : Mid κ σ O RO Prop) {q} (hp : p.Calls asksSecret q) (T) (S : Set (Fin σ.n))
    (hS : ∀ a, a ∈ S ↔ (T a).isSome) (e : E.σ) : let G (v) := ind (Good dk (merge T v))
    let A := mean (caps ek) fun v => G v * first dk φ E p e (merge T v); let B := mean (caps ek) fun v => G v * second dk φ E p S e (merge T v)
    A ≤ B + q * (c * .ofReal γ) ∧ B ≤ A + q * (c * .ofReal γ) := by
  have swap {β : Type} (d : PMF β) (G : (Fin σ.n → κ.CT × K₀) → ℝ≥0∞) (f : β → (Fin σ.n → κ.CT × K₀) → ℝ≥0∞) :
      mean (caps ek) (fun v => G v * mean d fun b => f b v) = mean d fun b => mean (caps ek) fun v => G v * f b v := by
    rw [mean_comm]; exact mean_congr _ fun v _ => (mean_mul ..).symm
  have both {β : Type} (d : PMF β) {f f' : β → ℝ≥0∞} {x} (h : ∀ b, f b ≤ f' b + x ∧ f' b ≤ f b + x) :
      mean d f ≤ mean d f' + x ∧ mean d f' ≤ mean d f + x :=
    ⟨(mean_mono _ fun b _ => (h b).1).trans_eq (mean_add_const ..), (mean_mono _ fun b _ => (h b).2).trans_eq (mean_add_const ..)⟩
  induction p generalizing q T S e with
  | ret a => exact ⟨le_self_add, le_self_add⟩
  | draw d k ih =>
    simp only [first, second, Prog.via, Prog.serve, Prog.map_eq, Prog.bind, wins_draw, swap]
    exact both d fun b => ih b (hp b) T S hS e
  | ask y k ih =>
    rcases y with y | a | ⟨j, x⟩
    · simp only [first, second, Prog.via, Prog.serve, Prog.map_eq, Prog.bind, eager, lazily, wins, mean_lawWith_ask, swap]
      exact both _ fun r => ih r.1 (hp.2 r.1) T S hS r.2
    · rcases h : T a with _ | x
      · have again (f : (Fin σ.n → κ.CT × K₀) → ℝ≥0∞) : mean (caps ek) (fun v => f (merge T v)) =
            mean (κ.encaps (ek (σ.host a))) fun x => mean (caps ek) fun v => f (merge (update T a (some x)) v) := by
          rw [mean_each_update _ a]; simp only [merge_update h]
        dsimp only
        rw [again fun cap => ind (Good dk cap) * first dk φ E _ e cap, again fun cap => ind (Good dk cap) * second dk φ E _ S e cap]
        refine both _ fun x => ?_
        have m (v) : (merge (update T a (some x)) v a).1 = x.1 := by simp [merge]
        have := ih x.1 (q := q) (hp.2 _) (update T a (some x)) (insert a S) (fun b => by by_cases e : b = a <;> simp [e, hS]) e
        simpa only [first, second, Prog.via, Prog.serve, eager, lazily, Prog.pure_eq, Prog.bind, m] using this
      · have m (v) : (merge T v a).1 = x.1 := by simp [merge, h]
        have := ih x.1 (q := q) (hp.2 _) T (insert a S) (fun b => by by_cases e : b = a <;> simp [e, hS, h]) e
        simpa only [first, second, Prog.via, Prog.serve, eager, lazily, Prog.pure_eq, Prog.bind, m] using this
    · let k₀ := among (fun a => σ.host a = j ∧ (T a).map (·.1) = some x) (fun a => φ a ((T a).getD (x, κ.decaps (dk j) x))) (κ.decaps (dk j) x)
      have late (v) : among (fun a => σ.host a = j ∧ a ∈ S ∧ (merge T v a).1 = x) (fun a => φ a (merge T v a)) (κ.decaps (dk j) x) = k₀ :=
        among_congr (fun a => and_congr_right fun _ => by rw [hS, merge]; cases T a <;> simp) fun a h => by
          obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((hS a).1 h.2.1); simp only [merge, e, Option.getD]
      have early (v) (g : Good dk (merge T v)) (no : ¬ ∃ a ∈ ({a | σ.host a = j} : Finset _), (v a).2 = κ.decaps (dk j) x) :
          among (fun a => σ.host a = j ∧ (merge T v a).1 = x) (fun a => φ a (merge T v a)) (κ.decaps (dk j) x) = k₀ := by
        refine (among_congr (fun a => and_congr_right fun hj => ⟨fun e => ⟨(hS a).2 ?_, e⟩, (·.2)⟩) fun _ _ => rfl).trans (late v)
        refine Option.isSome_iff_ne_none.2 fun n => no ⟨a, by simpa using hj, ?_⟩
        have := g a
        rw [hj, e] at this
        simpa only [merge, n, Option.getD] using this.symm
      have one : 1 ≤ q := hp.1
      obtain ⟨h₁, h₂⟩ := ih k₀ (hp.2 _) T S hS e
      have near (f f' : (Fin σ.n → κ.CT × K₀) → ℝ≥0∞) (le : ∀ v, f v ≤ 1) (h : ∀ v, Good dk (merge T v) →
          (¬ ∃ a ∈ ({a | σ.host a = j} : Finset _), (v a).2 = κ.decaps (dk j) x) → f v = f' v) :
          mean (caps ek) (fun v => ind (Good dk (merge T v)) * f v) ≤ mean (caps ek) (fun v => ind (Good dk (merge T v)) * f' v) + c * .ofReal γ :=
        (mean_le_add_bad _ (fun v => mul_le_one' (ind_le_one _) (le v)) fun v _ no => by
          by_cases g : Good dk (merge T v)
          exacts [by rw [h v g no], by simp [ind_neg g]]).trans (add_le_add_right (hits ek hγ hc j _) _)
      have step (v) (g : Good dk (merge T v)) (no : ¬ ∃ a ∈ ({a | σ.host a = j} : Finset _), (v a).2 = κ.decaps (dk j) x) :
          first dk φ E (.ask (.inr (.inr (j, x))) k) e (merge T v) = first dk φ E (k k₀) e (merge T v) := by
        simp only [first, Prog.via, eager, Prog.pure_eq, Prog.bind, early v g no]
      have same (v) : second dk φ E (.ask (.inr (.inr (j, x))) k) S e (merge T v) = second dk φ E (k k₀) S e (merge T v) := by
        simp only [second, Prog.serve, lazily, Prog.pure_eq, Prog.bind, late v]
      have sum : ((q - (asksSecret (O := O) (.inr (.inr (j, x)))).toNat : ℕ) : ℝ≥0∞) * (c * .ofReal γ) + c * .ofReal γ = q * (c * .ofReal γ) := by
        rw [← add_one_mul]; congr 1; norm_cast; exact Nat.sub_add_cancel one
      have le (p e cap) : first dk φ E p e cap ≤ 1 := mean_ind_le_one ..
      simp only [same]
      exact ⟨(near _ _ (fun _ => le ..) step).trans ((add_le_add_left h₁ _).trans_eq (by rw [add_assoc, sum])),
        h₂.trans ((add_le_add_left (near _ _ (fun _ => le ..) fun v g no => (step v g no).symm) _).trans_eq (by rw [add_assoc, ← sum, add_comm ((c : ℝ≥0∞) * .ofReal γ)]))⟩
end MoulinUnaided.InUse
