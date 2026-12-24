import SeedEngine.Specified.Proof.DealerFresh
import SeedEngine.Specified.Proof.DealerCalls
import SeedEngine.Setup.Proof.StoredTools
/-! The keys of a deal under a uniform key of the dealer, and under a random function. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open GyreHelped.Links (eachOf)
open SeedEngine.Keyed (fetch)
open Setup Setup.Setting Setup.Proof Dealing
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd instDecidableEqNat

section Keys
variable {N K Λ ι : Type} {Y : Λ → Type} [Fintype K] [Nonempty K] (F : K → (l : Λ) → Y l)

/-- Each name has a uniform key in a table. -/
def byKey (y : N × Λ) (κ : N → Option K) : PMF (Y y.2 × (N → Option K)) := (ro (fun _ => unif K) y.1 κ).map fun r => (F r.1 y.2, r.2)

theorem underKeys_law (p : Prog (N × Λ) (fun y => Y y.2) Prop) :
    (underKeys F).law p True = mean (lawWith (byKey F) p fun _ => none) fun r => ind r.1 := by
  have a := lawWith_abs (h := (underKeys F).answer) Prod.fst (h' := byKey F)
    (fun y u => by simp only [underKeys, Env.served, under, lawWith_map, lawWith_fetch, PMF.map_comp]; rfl) p (fun _ => none, ())
  rw [← a, mean_map, Env.law_true]
  exact (mean_map ..).trans (mean_pure ..)

/-- Calls under one new name all read one uniform key. -/
theorem one_key {W : Type} (F : K → Λ → W) [Fintype ι] (n : N) (l : ι → Λ) {κ : N → Option K} (h : κ n = none) :
    Coupled (fun k r => r.1 = (fun i => F k (l i)) ∧ ∀ x, x ≠ n → r.2 x = κ x) 1 0 (unif K)
      (lawWith (byKey (Y := fun _ => W) F) (eachOf fun i => .ask (n, l i) .ret) κ) := by
  have a {m : ℕ} (l : Fin m → Λ) : Coupled (fun k r => r.1 = (fun i => F k (l i)) ∧ ∀ x, x ≠ n → r.2 x = κ x) 1 0 (unif K)
      (lawWith (byKey (Y := fun _ => W) F) (each m fun i => .ask (n, l i) .ret) κ) := by
    cases m with
    | zero =>
      refine .of_forall _ fun b hb k => ?_
      obtain rfl := mem_lawWith_pure.1 hb
      exact ⟨Subsingleton.elim _ _, fun _ _ => rfl⟩
    | succ m =>
      have still (k : K) : Stored.Still (byKey (Y := fun _ => W) F) (update κ n (some k))
          (each m fun i => .ask (n, l i.succ) .ret) fun i => F k (l i.succ) :=
        .each fun i => .ask (f := id) (by rw [byKey, ro_some _ (update_self ..), PMF.pure_map])
      rw [each_succ, Prog.ask_seq, lawWith, byKey, ro_none _ h, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure (unif K)]
      rw [PMF.bind_bind]
      refine ((Coupled.refl (unif K)).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ => id) (by simp) (by simp)
      rintro k _ rfl
      simp only [PMF.pure_bind, comp_def, Prog.ret_seq, (still k).seq]
      exact .pure ⟨(Fin.cons_self_tail fun i => F k (l i)), fun x hx => update_of_ne hx ..⟩
  rw [eachOf, lawWith_map, ← PMF.map_id (unif K)]
  refine .map ((a _).mono ?_ le_rfl le_rfl)
  rintro k r ⟨b, c⟩
  exact ⟨by simp only [b, Equiv.symm_apply_apply, id], c⟩

theorem coupled_left {A C : Type} {Rel : A → C → Prop} (p : PMF A) {g : A → C} (h : ∀ a, Rel a (g a)) : Coupled Rel 1 0 p (p.map g) :=
  fun F F' _ k => by rw [mean_map, one_mul, add_zero]; exact mean_mono _ fun a _ => k _ _ (h a)
theorem coupled_right {A C : Type} {Rel : C → A → Prop} (p : PMF A) {g : A → C} (h : ∀ a, Rel (g a) a) : Coupled Rel 1 0 (p.map g) p :=
  fun F F' _ k => by rw [mean_map, one_mul, add_zero]; exact mean_mono _ fun a _ => k _ _ (h a)
/-- One law, read in two ways. -/
theorem coupled_self {A B C : Type} {Rel : B → C → Prop} (p : PMF A) {f : A → B} {g : A → C} (h : ∀ a, Rel (f a) (g a)) :
    Coupled Rel 1 0 (p.map f) (p.map g) := .map ((Coupled.refl p).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)

theorem eachOf_unif [Fintype ι] : (eachOf fun _ : ι => unif K) = unif (ι → K) := by
  rw [eachOf, ← unif_pi]
  exact unif_map_equiv (Equiv.arrowCongr (Fintype.equivFin ι).symm (Equiv.refl K))
end Keys

variable {P : Setup.Setting} (D : Dealing P)

theorem under_keying {σ : Type} (g : (y : ℕ × P.Dg × Dealt P) → σ → PMF (P.K × σ)) (n τ T s) :
    under g (keying D) (.inl (n, τ)) (T, s) =
      (unif P.Dg).bind fun x => (lawWith g (block n x) s).map fun r => ((x, r.1), T, r.2) := by
  simp only [under, keying, lawWith_sample_seq, lawWith_map, PMF.map_bind, PMF.map_comp]; rfl
theorem under_hash {σ : Type} (g : (y : ℕ × P.Dg × Dealt P) → σ → PMF (P.K × σ)) (z T s) :
    under g (keying D) (.inr z) (T, s) = (ro (Hash.law D) z T).map fun r => (r.1, r.2, s) := by
  simp only [under, keying, lawWith_fetch, PMF.map_comp]; rfl

/-- Each deal has a key of its own. -/
theorem derived_le (A : D.Network Prop) :
    mean (lawWith (drawn (derived D) (Hash.law D)) (opened D A) fun _ => none) (fun r => ind r.1) ≤
      (underKeys (Y := fun _ => P.K) D.derive).law (masters D A) True := by
  rw [underKeys_law, masters_eq, mean_lawWith_map, mean_lawWith_serve]
  refine numbered_run (Inv := fun n T (u : Tab (Hash.Ans D) × (ℕ → Option P.K)) => T = u.1 ∧ ∀ i, n ≤ i → u.2 i = none)
    ?_ ?_ (numbered D A) ⟨rfl, fun _ _ => rfl⟩
  · rintro n τ T ⟨_, κ⟩ - ⟨rfl, h⟩
    rw [under_keying, drawn, derived, PMF.map_bind]
    refine ((Coupled.refl (unif P.Dg)).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ => id) (by simp) (by simp)
    rintro x _ rfl
    rw [PMF.map_comp]
    refine .map ((one_key D.derive n (fun y => (x, y)) (h n le_rfl)).mono ?_ le_rfl le_rfl)
    rintro k r ⟨a, b⟩
    exact ⟨Prod.ext rfl a.symm, rfl, fun i l => (b i (by omega)).trans (h i (by omega))⟩
  · rintro n z T ⟨_, κ⟩ ⟨rfl, h⟩
    rw [under_hash, drawn]
    exact coupled_left _ fun _ => ⟨rfl, rfl, h⟩

/-- Under a random function the keys of each deal are uniform. -/
theorem random_le (A : D.Network Prop) :
    mean (lawWith (ro fun _ => unif P.K) (masters D A) fun _ => none) (fun r => ind r.1) ≤
      mean (lawWith (drawn (unif (Lot P)) (Hash.law D)) (opened D A) fun _ => none) fun r => ind r.1 := by
  rw [masters_eq, mean_lawWith_map, mean_lawWith_serve]
  refine numbered_run (Inv := fun n (u : Tab (Hash.Ans D) × Tab fun _ : ℕ × P.Dg × Dealt P => P.K) T =>
    u.1 = T ∧ ∀ y, n ≤ y.1 → u.2 y = none) ?_ ?_ (numbered D A) ⟨rfl, fun _ _ => rfl⟩
  · rintro n τ ⟨T, U⟩ _ - ⟨rfl, h⟩
    rw [under_keying, drawn, unif_prod, PMF.map_bind]
    refine ((Coupled.refl (unif P.Dg)).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ => id) (by simp) (by simp)
    rintro x _ rfl
    have := Hedge.fresh_loop (fun _ : ℕ × P.Dg × Dealt P => unif P.K) (fun _ : Dealt P => True) (fun y => (n, x, y))
      (fun _ _ e => by simpa using e) (fun _ c => c) 0 (T := U) fun y => h _ le_rfl
    simp only [if_true, show ∀ p : PMF P.K, p.map (fun c => c) = p from PMF.map_id, eachOf_unif] at this
    rw [PMF.map_comp]
    refine .map (this.mono ?_ le_rfl le_rfl)
    rintro r _ ⟨rfl, b⟩
    exact ⟨rfl, rfl, fun y hy => (b y fun i e => by rw [e] at hy; exact Nat.not_succ_le_self _ hy).trans (h y (Nat.le_of_succ_le hy))⟩
  · rintro n z ⟨T, U⟩ _ ⟨rfl, h⟩
    rw [under_hash, drawn]
    exact coupled_right _ fun _ => ⟨rfl, rfl, h⟩

end SeedEngine.Specified.Proof.Deals
