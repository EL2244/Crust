import SeedEngine.Specified.Proof.DealerBase
import SeedEngine.Setup.Proof.HedgedTop
/-! The name of a deal and the key of the dealer are uniform until a call holds the fresh bytes. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

/-- The numbers under a bound. -/
structure Ix (d : ℕ) where
  val : ℕ
  lt : val < d
/-- They are those of `Fin`. -/
def Ix.equiv (d : ℕ) : Fin d ≃ Ix d := ⟨fun i => ⟨i.1, i.2⟩, fun i => ⟨i.1, i.2⟩, fun _ => rfl, fun _ => rfl⟩
instance (d : ℕ) : Fintype (Ix d) := .ofEquiv _ (Ix.equiv d)
theorem Ix.card (d : ℕ) : Fintype.card (Ix d) = d := by rw [← Fintype.card_congr (Ix.equiv d), Fintype.card_fin]

section Ahead
variable {T M Z X α σ : Type} {V : Z → Type} [Fintype X] [Nonempty X] (k : ℕ × T → σ → X → PMF (M × σ))
  (g : (z : Z) → σ → PMF (V z × σ))

/-- Each deal draws a value. -/
def late : (c : (ℕ × T) ⊕ Z) → σ → PMF (Two (fun _ => M) V c × σ)
  | .inl y, s => (unif X).bind (k y s)
  | .inr z, s => g z s
/-- Each deal takes the value of its number. -/
def early (u : ℕ → X) : (c : (ℕ × T) ⊕ Z) → σ → PMF (Two (fun _ => M) V c × σ)
  | .inl y, s => k y s (u y.1)
  | .inr z, s => g z s
/-- The values of the first `d` deals. -/
def upTo {d : ℕ} (u : Ix d → X) (n : ℕ) : X := if h : n < d then u ⟨n, h⟩ else Classical.arbitrary X

omit [Fintype X] [Nonempty X] in
theorem early_congr {B} {p : Asker T M V α} {n} (h : Numbered B p n) {u u' : ℕ → X} (e : ∀ i, n ≤ i → u i = u' i) (s : σ) :
    lawWith (early k g u) p s = lawWith (early k g u') p s := by
  induction p generalizing n s with
  | ret a => rfl
  | draw μ f ih => exact congrArg _ (funext fun b => ih b (h b) e s)
  | ask x f ih =>
    rcases x with y | z
    · simp only [lawWith, early, e _ h.1.ge]
      exact congrArg _ (funext fun r => ih _ (h.2.2 _) (fun i l => e i (by omega)) _)
    · exact congrArg _ (funext fun r => ih _ (h _) e _)

theorem late_eq {d} {p : Asker T M V α} {n} (h : Numbered (· < d) p n) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (late k g) p s) φ = mean (unif (Ix d → X)) fun u => mean (lawWith (early k g (upTo u)) p s) φ := by
  induction p generalizing n s with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw μ f ih => simp only [lawWith, mean_bind, fun b => ih b (h b)]; exact mean_comm ..
  | ask x f ih =>
    rcases x with ⟨_, y⟩ | z
    · obtain ⟨rfl, l, h⟩ := h
      simp only [lawWith, mean_bind, late, early, fun r => ih r (h r)]
      rw [mean_update (V := fun _ : Ix d => X) ⟨_, l⟩]
      refine mean_congr _ fun v _ => (mean_comm ..).trans (mean_congr _ fun u _ => ?_)
      rw [upTo, dif_pos l, update_self]
      refine mean_congr _ fun r _ => congrArg (mean · φ) (early_congr k g (h _) (fun i hi => ?_) _)
      unfold upTo
      split
      · exact (update_of_ne (fun e => by have := congrArg Ix.val e; dsimp only at this hi; omega) ..).symm
      · rfl
    · simp only [lawWith, mean_bind, late, early, fun r => ih r (h r)]; exact mean_comm ..
end Ahead

variable {P : Setup.Setting} (D : Dealing P)

/-- A deal on given bytes. -/
def given (τ : P.Terms) (s : D.Fresh) : Prog D.Hash (Hash.Ans D) (Lot P) := do
  let n : P.Dg ← call (R := Hash.Ans D) (.inl (τ, s))
  let k : P.K ← call (R := Hash.Ans D) (.inr s)
  pure (n, fun y => D.derive k (n, y))
/-- A deal from a uniform name and a uniform key. -/
def derived : PMF (Lot P) := (unif P.Dg).bind fun n => (unif P.K).map fun k => (n, fun y => D.derive k (n, y))
/-- The fresh bytes in an input. -/
def bytes : D.Hash → D.Fresh := Sum.elim Prod.snd id
/-- Its law under the oracle. -/
abbrev onBytes (y : ℕ × P.Terms) (T : Tab (Hash.Ans D)) (s : D.Fresh) := lawWith (ro (Hash.law D)) (given D y.2 s) T

theorem fresh_eq (A : D.Network Prop) : dealtFresh D A =
    (mean (lawWith (late (onBytes D) (ro (Hash.law D))) (opened D A) fun _ => none) fun r => ind r.1).toReal := by
  rw [dealtFresh, dealing_via, Env.pr_eq_mean]
  refine congrArg _ ((mean_pure ..).trans (congrArg (mean · _) ((lawWith_via (g := ro (Hash.law D)) _ _ _).trans ?_)))
  congr 1
  funext c T
  rcases c with y | z
  · rfl
  · exact lawWith_call ..

theorem drawn_grows {T M Z : Type} {V : Z → Type} (μ : PMF M) (ν : (z : Z) → PMF (V z)) (c : (ℕ × T) ⊕ Z) (t : Tab V) :
    ∀ r ∈ (drawn μ ν c t).support, (∀ z, t z ≠ none → r.2 z ≠ none) ∧ Tab.size r.2 ≤ Tab.size t + (1 * c.isRight.toNat : ℕ) := by
  intro r hr
  rcases c with c | z
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨fun _ => id, le_self_add⟩
  · refine ⟨fun x hx => ?_, ro_size _ hr⟩
    rw [(mem_ro _ hr).1]
    by_cases e : x = z
    · subst e; simp
    · rwa [update_of_ne e]

theorem early_le {d} {u : Ix d → D.Fresh} (inj : Injective u) {p : Asker P.Terms (Lot P) (Hash.Ans D) Prop}
    (h : Numbered (· < d) p 0) :
    mean (lawWith (early (onBytes D) (ro (Hash.law D)) (upTo u)) p fun _ => none) (fun r => ind r.1) ≤
      mean (lawWith (drawn (derived D) (Hash.law D)) p fun _ => none) fun r => ind (r.1 ∨ ∃ m, u m ∈ bytes D '' Tab.dom r.2) := by
  refine numbered_until (Inv := fun n (T T' : Tab (Hash.Ans D)) => (∀ m : Ix d, n ≤ m.val → ∀ z, bytes D z = u m → T z = none) ∧
    ∀ z, (∀ m, bytes D z ≠ u m) → T z = T' z) (Bad := fun T => ∃ m, u m ∈ bytes D '' Tab.dom T) ?_ ?_ ?_ h
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  · rintro c T ⟨m, z, a, b⟩ r hr
    exact ⟨m, z, (drawn_grows _ _ c T r hr).1 z a, b⟩
  · rintro n τ T T' l ⟨a, b⟩
    have e₁ : T (.inl (τ, u ⟨n, l⟩)) = none := a ⟨n, l⟩ le_rfl _ rfl
    have e₂ (x) : update T (.inl (τ, u ⟨n, l⟩)) (some x) (.inr (u ⟨n, l⟩)) = none :=
      (update_of_ne Sum.inr_ne_inl ..).trans (a ⟨n, l⟩ le_rfl _ rfl)
    have e₀ : upTo u n = u ⟨n, l⟩ := dif_pos l
    show Coupled _ 1 0 (lawWith (ro (Hash.law D)) (given D τ (upTo u n)) T) ((derived D).map (·, T'))
    rw [e₀]
    simp only [given, lawWith_call_seq, ro_none _ e₁, PMF.bind_map, comp_def, ro_none _ (e₂ _),
      lawWith_pure, derived, PMF.map_bind, PMF.map_comp]
    refine ((Coupled.refl (unif P.Dg)).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ => id) (by simp) (by simp)
    rintro x _ rfl
    refine Coupled.map (p := unif P.K) (p' := unif P.K) ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro k _ rfl
    have off {z} (ne : bytes D z ≠ u ⟨n, l⟩) :
        update (update T (.inl (τ, u ⟨n, l⟩)) (some x)) (.inr (u ⟨n, l⟩)) (some k) z = T z := by
      rw [update_of_ne (by rintro rfl; exact ne rfl), update_of_ne (by rintro rfl; exact ne rfl)]
    refine .inr ⟨rfl, fun m hm z hz => (off fun e => ?_).trans (a m (by omega) z hz), fun z hz => (off (hz _)).trans (b z hz)⟩
    have := congrArg Ix.val (inj (hz.symm.trans e))
    dsimp only at this; omega
  · rintro n z T T' ⟨a, b⟩
    by_cases hit : ∃ m, bytes D z = u m
    · refine .of_forall _ fun r hr _ => .inl ?_
      obtain ⟨m, e⟩ := hit
      exact ⟨m, z, by rw [(mem_ro _ hr).1, Tab.dom_update]; exact Set.mem_insert .., e⟩
    · push Not at hit
      refine (Hedge.ro_pair id (Hash.law D) T T' z (b z hit)).mono ?_ le_rfl le_rfl
      rintro r r' ⟨e, e₁, e₂⟩
      refine .inr ⟨e, fun m hm y hy => ?_, fun y hy => ?_⟩
      · rw [e₁, update_of_ne (by rintro rfl; exact hit m hy)]; exact a m hm y hy
      · rw [e₁, e₂]
        by_cases c : y = z
        · subst c; exact (update_self y _ T).trans (by rw [update_self, e])
        · exact (update_of_ne c ..).trans ((b y hy).trans (update_of_ne c ..).symm)

/-- Fresh bytes cost one guess for each deal and call, and one for each two deals. -/
theorem fresh_le {d q} {p : Asker P.Terms (Lot P) (Hash.Ans D) Prop} (h : Numbered (· < d) p 0) (hq : p.Calls Sum.isRight q) :
    mean (lawWith (late (onBytes D) (ro (Hash.law D))) p fun _ => none) (fun r => ind r.1) ≤
      mean (lawWith (drawn (derived D) (Hash.law D)) p fun _ => none) (fun r => ind r.1) +
        ((q + d) * d : ℕ) * (Fintype.card D.Fresh : ℝ≥0∞)⁻¹ := by
  rw [late_eq _ _ h]
  refine (mean_mono _ (g' := fun u => mean (lawWith (drawn (derived D) (Hash.law D)) p fun _ => none)
    fun r => ind r.1 + ind ((∃ m, u m ∈ bytes D '' Tab.dom r.2) ∨ ¬ Injective u)) fun u _ => ?_).trans ?_
  · by_cases inj : Injective u
    · exact (early_le D inj h).trans (mean_mono _ fun r _ => (ind_or_le ..).trans (add_le_add le_rfl (ind_mono .inl)))
    · exact (mean_ind_le_one ..).trans (le_mean _ fun r _ => (ind_pos (.inr inj)).ge.trans le_add_self)
  · rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    rw [mean_add, mean_const]
    refine add_le_add le_rfl ((Hedge.values_rare (q := q) _ ((Set.encard_image_le ..).trans ?_)).trans_eq (by rw [Ix.card]))
    have := lawWith_grows (μ := Tab.size) (fun c v r hr => (drawn_grows _ _ c v r hr).2) hq.law _ r hr
    simpa [Tab.size, Tab.dom] using this

end SeedEngine.Specified.Proof.Deals
