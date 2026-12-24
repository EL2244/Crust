import MoulinTables.Proof.Two.Wire.Locks.Rare.Defs
import MoulinTables.Proof.Wire.Locks.Rare.Blinds
import Common.OracleGames.Proof.WholeTop
import Common.KeyOnly.Proof.Fixed

/-! # The kept tables, read cell by cell -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_binds coupled_seq coupled_maps)
open MoulinCores.Wire.Locks (Reads lazy_congr lazy_pure)
open MoulinTables.Wire.Locks (reads_off keeps_drawn reads_mono reads_each)
open scoped ENNReal

section General
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
/-- Programs that agree under each function cannot be told apart. -/
theorem blur_of_fixed [∀ z, Countable (V z)] {q q' : Prog Z V α} (h : ∀ g, fixed g q = fixed g q') : Blur ν q q' := fun β k T => by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  refine ext_mean fun φ => ?_
  refine (lazy_eq_integral ν _ φ T).trans (Eq.trans ?_ (lazy_eq_integral ν _ φ T).symm)
  refine congrArg _ (funext fun g => ?_)
  exact congrArg (avg · φ) ((fixed_bind' _ q k).trans ((congrArg (PMF.bind · _) (h _)).trans (fixed_bind' _ q' k).symm))
/-- The program reads cells in `D` alone, draws nothing else, and has the law `μ` on new cells. -/
structure New (ν : (z : Z) → PMF (V z)) (D : Z → Prop) (q : Prog Z V α) (μ : PMF α) : Prop where
  reads : Reads D q
  plain : NoDraw q
  law : lazy ν q (fun _ => none) = μ
theorem noDraw_bind {q : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw q) (hf : ∀ a, NoDraw (f a)) : NoDraw (q >>= f) := by
  induction q with
  | ret a => exact hf a
  | draw l k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
namespace New
variable {D D' : Z → Prop} {q : Prog Z V α} {μ : PMF α}
theorem call (z : Z) : New ν (· = z) (call z : Prog Z V (V z)) (ν z) := ⟨⟨rfl, fun _ => trivial⟩, fun _ => trivial, PMF.bind_pure _⟩
theorem mono (h : New ν D q μ) (m : ∀ z, D z → D' z) : New ν D' q μ := ⟨reads_mono m h.reads, h.plain, h.law⟩
theorem bind {f : α → Prog Z V β} {κ : α → PMF β} (h : New ν D q μ) (hf : ∀ a, New ν D' (f a) (κ a)) (d : ∀ z, D z → ¬ D' z) :
    New ν (fun z => D z ∨ D' z) (q >>= f) (μ.bind κ) := by
  refine ⟨(reads_mono (fun _ => .inl) h.reads).bind fun a => reads_mono (fun _ => .inr) (hf a).reads, noDraw_bind h.plain fun a => (hf a).plain, ?_⟩
  rw [Blur.lazy_seq, ← h.law, Blur.lazy_ro, PMF.bind_map]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  refine mean_congr _ fun r hr => ?_
  rw [comp_apply, ← (hf r.1).law, lazy_congr (hf r.1).reads fun z hz => reads_off h.reads hr fun c => d z c hz]
theorem inst {i i' : Fintype α} [j : Nonempty α] (h : New ν D q (@unif α i j)) : New ν D q (@unif α i' j) := by
  obtain rfl := Subsingleton.elim i i'; exact h
theorem pure (a : α) : New ν (fun _ => False) (Pure.pure a : Prog Z V α) (PMF.pure a) := ⟨trivial, trivial, rfl⟩
theorem map (f : α → β) (h : New ν D q μ) : New ν D (f <$> q) (μ.map f) :=
  (h.bind (fun a => pure (f a)) fun _ _ => id).mono fun _ c => c.elim id False.elim
theorem each {n : ℕ} {f : Fin n → Prog Z V α} {D : Fin n → Z → Prop} (h : ∀ i, New ν (D i) (f i) μ) (d : ∀ i j z, D i z → D j z → i = j) :
    New ν (fun z => ∃ i, D i z) (Common.each n f) (Common.each n fun _ => μ) := by
  induction n with
  | zero => exact (pure _).mono fun _ => False.elim
  | succ n ih =>
    have t := ih (D := fun i => D i.succ) (fun i => h i.succ) fun i j z a b => Fin.succ_injective _ (d _ _ z a b)
    have u := (h 0).bind (fun a => t.map fun v : Fin n → α => (Fin.cons a v : Fin (n + 1) → α)) fun z a ⟨i, b⟩ => Fin.succ_ne_zero i (d _ _ z b a)
    refine New.mono u ?_
    rintro z (a | ⟨i, a⟩); exacts [⟨_, a⟩, ⟨_, a⟩]
end New
/-- A second run of a program with no draws gives the same value. -/
theorem again {q : Prog Z V α} (h : NoDraw q) {K : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q K).support) {K' : Tab V}
    (m : ∀ z y, r.2 z = some y → K' z = some y) : lawWith (ro ν) q K' = .pure (r.1, K') := by
  induction q generalizing K with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw l k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have : K' z = some y.1 := m z _ (keeps_drawn hr (by rw [(mem_ro ν hy).1, update_self]))
    simp only [lawWith]
    rw [ro_some _ this, PMF.pure_bind]; exact ih y.1 (h _) hr
/-- **A table that is read through cells of its own.** -/
theorem lazy_split {s : (z : Z) → Prog Z' V' (V z)} {D : Z → Z' → Prop} (h : ∀ z, New ν' (D z) (s z) (ν z)) (d : ∀ z z' c, D z c → D z' c → z = z')
    (q : Prog Z V Prop) : lazy ν q (fun _ => none) True ≤ lazy ν' (q.via s) (fun _ => none) True := by
  let Rel (T : Tab V) (K : Tab V') : Prop := ∀ z, T z = none ∧ (∀ c, D z c → K c = none) ∨
    ∃ v, T z = some v ∧ ∀ K' : Tab V', (∀ c y, K c = some y → K' c = some y) → lawWith (ro ν') (s z) K' = .pure (v, K')
  have sim : MoulinCores.Sim Rel (ro ν) fun z K => lawWith (ro ν') (s z) K := fun z T K e => by
    dsimp only
    rcases e z with ⟨t, n⟩ | ⟨v, t, a⟩
    · have law : ν z = (lawWith (ro ν') (s z) K).map Prod.fst := by rw [← Blur.lazy_ro, lazy_congr (h z).reads n, (h z).law]
      rw [ro_none _ t, law, PMF.map_comp]
      conv => enter [5]; rw [← PMF.map_id (lawWith _ _ _)]
      refine coupled_maps _ fun r hr => ⟨rfl, fun y => ?_⟩
      by_cases c : y = z
      · subst c; exact .inr ⟨r.1, by simp, fun K' m => again (h y).plain hr m⟩
      · rcases e y with ⟨t, n⟩ | ⟨v, t, a⟩
        · exact .inl ⟨(update_of_ne c ..).trans t, fun x hx => (reads_off (h z).reads hr fun k => c (d _ _ x hx k)).trans (n x hx)⟩
        · exact .inr ⟨v, (update_of_ne c ..).trans t, fun K' m => a K' fun x w k => m x w (keeps_drawn hr k)⟩
    · rw [ro_some _ t, a K fun _ _ => id]; exact Coupled.pure ⟨rfl, e⟩
  have := sim.run q (s := fun _ => none) (t := fun _ => none) (fun z => .inl ⟨rfl, fun _ _ => rfl⟩) (fun r => ind r.1) (fun r => ind r.1)
    (fun _ => ind_le_one _) fun r r' e => by rw [e.1]
  rw [Blur.lazy_ro, Blur.lazy_ro, lawWith_via, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  simpa using this
end General

variable {p : Profile} {R : Rings p} {α β : Type}
theorem new_get (c : Fine R) : New Fine.law (· = c) (get c) c.law := New.call c
theorem new_every {ι : Type} [Fintype ι] {i : Fintype β} [Nonempty β] [Fintype (ι → β)] {f : ι → Deep R β} {D : ι → Fine R → Prop}
    (h : ∀ x, New Fine.law (D x) (f x) (@unif β i _)) (d : ∀ i j z, D i z → D j z → i = j) :
    New Fine.law (fun z => ∃ i, D i z) (every' f) (unif (ι → β)) := by
  have := (New.each (fun n => h ((Fintype.equivFin ι).symm n)) fun i j z a b => (Fintype.equivFin ι).symm.injective (d _ _ z a b)).map
    fun y x => y (Fintype.equivFin ι x)
  rw [← unif_pi, show (fun (y : Fin (Fintype.card ι) → β) x => y (Fintype.equivFin ι x)) = (Equiv.arrowCongr (Fintype.equivFin ι).symm (.refl β)) from rfl,
    unif_map_equiv] at this
  exact this.mono fun z ⟨i, a⟩ => ⟨_, a⟩
theorem new_pair {i : Fintype α} {i' : Fintype β} [Nonempty α] [Nonempty β] {q : Deep R α} {q' : Deep R β} {D D' : Fine R → Prop}
    (h : New Fine.law D q (@unif α i _)) (h' : New Fine.law D' q' (@unif β i' _)) (d : ∀ z, D z → ¬ D' z) :
    New Fine.law (fun z => D z ∨ D' z) (q >>= fun a => (a, ·) <$> q') (unif (α × β)) := by
  rw [Common.unif_prod]; exact h.bind (fun a => h'.map _) d
/-- The table to which a cell belongs. -/
def home : Fine R → Slot R ⊕ Table R
  | .slot c => .inl c | .table z => .inr z | .base (.gate n _) | .slope (.blind n _) => .inr (.coinKeys n) | .slope (.delta n _) => .inr (.deltas n)
  | .base (.lab a _) | .base (.beta a _) | .slope (.tilt a _) | .lone (.seed a ..) | .lone (.pair a ..) | .lone (.turn a ..) => .inr (.keys a)
/-- The owner of a cell. -/
def owns (g : p.Party) : Fine R → Prop
  | .base b => b.owner = g | .slope s => s.owner = g | .lone (.seed _ l _) | .lone (.pair _ l ..) | .lone (.turn _ l _) => l = g | _ => False
theorem owns_unique {g g' : p.Party} {c : Fine R} (a : owns g c) (b : owns g' c) : g = g' := by
  rcases c with _ | _ | _ | _ | _ | _ | _ <;> first | exact a.elim | exact a.symm.trans b
theorem new_coin (n : Name) : New Fine.law (home · = .inr (.coinKeys n)) (split (R := R) (.coinKeys n)) (unif (CoinKeys R)) := by
  have one (l : p.Party) : New Fine.law (fun c => home c = .inr (.coinKeys n) ∧ owns l c)
      (get (R := R) (.base (.gate n l)) >>= fun a => (a, ·) <$> get (.slope (.blind n l))) (unif (R.K × R.K × R.K)) := by
    refine (new_pair (α := R.K) (β := R.K × R.K) (new_get (.base (.gate n l))) (new_get (.slope (.blind n l))) (by rintro _ rfl; nofun)).mono ?_
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have all := new_every (ι := p.Party) (β := R.K × R.K × R.K) one fun _ _ _ a b => owns_unique a.2 b.2
  exact New.mono all.inst fun _ a => a.elim fun _ a => a.1
theorem new_deltas (n : ℕ) : New Fine.law (home · = .inr (.deltas n)) (split (R := R) (.deltas n)) (unif (p.Party → Labels R)) := by
  refine New.mono (new_every (ι := p.Party) (β := Labels R) (D := fun l c => c = .slope (.delta n l)) (fun l => new_get (.slope (.delta n l))) ?_).inst ?_
  · rintro _ _ _ rfl e; cases e; rfl
  · rintro _ ⟨_, rfl⟩; rfl
theorem new_owner (a : Name) (g : p.Party) : New Fine.law (fun c => home c = .inr (.keys a) ∧ owns g c) (do
    let s₀ : R.K ← get (.lone (.seed a g false)); let s₁ : R.K ← get (.lone (.seed a g true)); let k : Labels R ← get (.base (.lab a g))
    let ρ ← every' fun l => every' fun b => (get (.lone (.pair a g l b)) : Deep R R.K)
    let β : Fin 5 → Exit R ← get (.base (.beta a g)); let δ : Exit R ← get (.slope (.tilt a g))
    let t ← every' fun t => (get (.lone (.turn a g t)) : Deep R R.K)
    pure ((s₀, s₁ - s₀), k, ρ, β, δ, t) : Deep R _) (unif ((R.K × R.K) × Labels R × (p.Party → Bool → R.K) × Own R)) := by
  have lone (c : Lone p) : New Fine.law (· = .lone c) (get (.lone c) : Deep R R.K) (unif R.K) := New.inst (new_get (.lone c))
  have ρ₀ (l : p.Party) := new_every (ι := Bool) (fun b => lone (.pair a g l b)) (by rintro _ _ _ rfl e; cases e; rfl)
  have ρ := new_every (ι := p.Party) ρ₀ (by rintro _ _ _ ⟨_, rfl⟩ ⟨_, e⟩; cases e; rfl)
  have t := new_every (ι := Cell p) (fun t => lone (.turn a g t)) (by rintro _ _ _ rfl e; cases e; rfl)
  have h₆ := new_pair (α := Exit R) (new_get (.slope (.tilt a g))) t (by rintro _ rfl ⟨_, e⟩; cases e)
  have h₅ := new_pair (α := Fin 5 → Exit R) (new_get (.base (.beta a g))) h₆ (by rintro _ rfl (e | ⟨_, e⟩) <;> cases e)
  have h₄ := new_pair ρ h₅ (by rintro _ ⟨_, _, rfl⟩ (e | e | ⟨_, e⟩) <;> cases e)
  have h₃ := new_pair (α := Labels R) (new_get (.base (.lab a g))) h₄ (by rintro _ rfl (⟨_, _, e⟩ | e | e | ⟨_, e⟩) <;> cases e)
  have h₂ := new_pair (α := R.K) (lone (.seed a g true)) h₃ (by rintro _ rfl (e | ⟨_, _, e⟩ | e | e | ⟨_, e⟩) <;> cases e)
  have h₁ := new_pair (α := R.K) (lone (.seed a g false)) h₂ (by rintro _ rfl (e | e | ⟨_, _, e⟩ | e | e | ⟨_, e⟩) <;> cases e)
  let E : R.K × R.K × Labels R × (p.Party → Bool → R.K) × Own R ≃ (R.K × R.K) × Labels R × (p.Party → Bool → R.K) × Own R :=
    ⟨fun x => ((x.1, x.2.1 - x.1), x.2.2), fun x => (x.1.1, x.1.2 + x.1.1, x.2), fun x => by simp, fun x => by simp⟩
  have h₀ : New _ _ _ (unif (R.K × R.K × Labels R × (p.Party → Bool → R.K) × Own R)) := h₁.inst
  have := h₀.map E
  rw [unif_map_equiv] at this
  simp only [map_eq_pure_bind, bind_assoc, pure_bind] at this
  refine New.mono this.inst ?_
  rintro _ (rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl | rfl | ⟨_, rfl⟩) <;> exact ⟨rfl, rfl⟩
theorem new_split (z : Table R) : New Fine.law (home · = .inr z) (split z) z.law := by
  cases z with
  | coinKeys n => exact (new_coin n).inst
  | deltas n => exact (new_deltas n).inst
  | keys a =>
    have all := new_every (ι := p.Party) (new_owner (R := R) a) fun _ _ _ a b => owns_unique a.2 b.2
    exact New.mono all.inst fun _ a => a.elim fun _ a => a.1
  | _ => exact (new_get (.table _)).mono fun _ e => e ▸ rfl
theorem odds_split (x : Wide R Prop) : Odds x ≤ lazy Fine.law (deep split x) (fun _ => none) True := by
  refine lazy_split (D := fun z c => home c = z) (fun z => ?_) (fun _ _ _ a b => a.symm.trans b) x
  cases z with
  | inl c => exact (new_get (.slot c)).mono fun _ e => e ▸ rfl
  | inr z => exact new_split z

end MoulinTables.Two.Wire.Locks.Rare
