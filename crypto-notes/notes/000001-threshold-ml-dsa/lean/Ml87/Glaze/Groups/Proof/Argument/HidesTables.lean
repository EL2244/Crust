import Ml87.Glaze.Game.Proof.Argument.HidesTools
import Ml87.Glaze.Groups.Proof.Argument.Pens
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.HidesTables` for keys on small groups.
/-! # Hidden points: the tables of the argument and of the simulator -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open Glaze.Game.Argument (Tied Tied.bind Tied.mono Tied.run Tied.ret fold fixed_map fixed_sample fixed_pure)
open Glaze.Game.Argument.Salted (tied_ro)
variable {Γ : Setting} {α β α' β' : Type}

/-! ## Couplings with an error -/
abbrev Near (Rel : α → β → Prop) (e : ℝ≥0∞) (p : PMF α) (p' : PMF β) : Prop := Coupled Rel 1 e p p'
section Near
variable {Rel Rel' : α → β → Prop} {Rel₂ : α' → β' → Prop} {e e' : ℝ≥0∞} {p : PMF α} {p' : PMF β}
theorem Near.mono (c : Near Rel e p p') (h : ∀ a b, Rel a b → Rel' a b) (le : e ≤ e' := by exact le_rfl) : Near Rel' e' p p' := Coupled.mono c h le_rfl le
theorem Near.bind {f : α → PMF α'} {f' : β → PMF β'} (c : Near Rel e p p') (c₂ : ∀ a b, Rel a b → Near Rel₂ e' (f a) (f' b)) :
    Near Rel₂ (e + e') (p.bind f) (p'.bind f') := by simpa using Coupled.bind c c₂
theorem Near.avoid (c : Near Rel e p p') {Bad : β → Prop} (rare : mean p' (fun b => ind (Bad b)) ≤ e') : Near (fun a b => Rel a b ∧ ¬ Bad b) (e + e') p p' :=
  fun F F' one le => by
    refine (c F (fun b => F' b + ind (Bad b)) one fun a b r => ?_).trans ?_
    · by_cases h : Bad b
      · exact (one a).trans ((ind_pos h).ge.trans le_add_self)
      · exact (le a b ⟨r, h⟩).trans le_self_add
    · rw [one_mul, one_mul, mean_add, add_assoc, add_comm e]; gcongr
/-- One draw on both sides, off a rare event. -/
theorem Near.draw {γ : Type} (l : PMF γ) {Bad : γ → Prop} (rare : mean l (fun b => ind (Bad b)) ≤ e) {f : γ → PMF α'} {f' : γ → PMF β'}
    (c : ∀ a ∈ l.support, ¬ Bad a → Near Rel₂ e' (f a) (f' a)) : Near Rel₂ (e + e') (l.bind f) (l.bind f') := by
  have : Near (fun a b => a = b ∧ a ∈ l.support) 0 l l := Coupled.of_joint (l.map fun a => (a, a)) ((PMF.map_comp ..).trans (PMF.map_id l))
    ((PMF.map_comp ..).trans (PMF.map_id l)) fun c hc => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc; exact ⟨rfl, ha⟩
  simpa only [zero_add] using (this.avoid rare).bind fun a b h => by obtain ⟨⟨rfl, m⟩, h⟩ := h; exact c a m h
theorem Near.right {γ : Type} {Rel : α → γ → Prop} {f : β → γ} (c : Near (fun a b => Rel a (f b)) e p p') : Near Rel e p (p'.map f) := by
  simpa [PMF.map_id] using Coupled.map (f := id) (g := f) (Rel := Rel) c
theorem Near.left {γ : Type} {Rel : γ → β → Prop} {f : α → γ} (c : Near (fun a b => Rel (f a) b) e p p') : Near Rel e (p.map f) p' := by
  simpa [PMF.map_id] using Coupled.map (f := f) (g := id) (Rel := Rel) c
variable {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
/-- Two loops, pass by pass. A ghost value moves with the passes of the second loop, and the errors add. -/
theorem Near.each {G : Type} {Inv : G → σ → τ → Prop} {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' β} {Rel : Fin n → α → β → Prop}
    {Pre : Fin n → G → τ → Prop} {u : Fin n → β → G → G} {e : Fin n → ℝ≥0∞}
    (pass : ∀ j g s t, Pre j g t → Inv g s t → Near (fun r r' => Rel j r.1 r'.1 ∧ Inv (u j r'.1 g) r.2 r'.2 ∧ ∀ i, i ≠ j → Pre i g t → Pre i (u j r'.1 g) r'.2) (e j)
      (lawWith h (f j) s) (lawWith h' (f' j) t)) {g s t} (pre : ∀ j, Pre j g t) (hs : Inv g s t) :
    Near (fun r r' => (∀ j, Rel j (r.1 j) (r'.1 j)) ∧ Inv (fold n (fun j => u j (r'.1 j)) g) r.2 r'.2) (∑ j, e j)
      (lawWith h (Common.each n f) s) (lawWith h' (Common.each n f') t) := by
  induction n generalizing g s t with
  | zero => exact Near.mono (Tied.ret ⟨fun j => j.elim0, hs⟩) (fun _ _ => id) zero_le
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq, Fin.sum_univ_succ]
    refine (pass 0 g s t (pre 0) hs).bind fun a b c => ?_
    rw [lawWith_seq, lawWith_seq, ← add_zero (∑ _, _)]
    refine (ih (Rel := fun j => Rel j.succ) (Pre := fun j => Pre j.succ) (u := fun j => u j.succ)
      (fun j g s t p i => (pass j.succ g s t p i).mono fun _ _ c => ⟨c.1, c.2.1, fun i ne => c.2.2 _ fun e => ne (Fin.succ_injective _ e)⟩)
      (fun j => c.2.2 _ (Fin.succ_ne_zero j) (pre _)) c.2.1).bind fun v v' d => Tied.ret ⟨fun j => ?_, d.2⟩
    refine Fin.cases c.1 (fun j => d.1 j) j
end Near

/-! ## Reads and writes on one table -/
variable (g : (z : Ora₃ Γ) → z.Ans)
abbrev Cell (Γ : Setting) := Σ z : Ora₃ Γ, z.Ans
theorem run_bind {γ : Type} (l : PMF γ) (T : Table₃ Γ) : run g (sample l) T = l.map (·, T) := by rw [run_eq, lawWith_sample]
theorem run_writing (z : Ora₃ Γ) (v : z.Ans) (T : Table₃ Γ) : run g (writing z v) T = .pure ((), update T z (some v)) := by
  simpa only [bind_pure, run_pure] using run_write g T z v pure
theorem reading_map (f : α → β) (p : Code₃ Γ α) : reading (f <$> p) = f <$> reading p := via_map ..
theorem reading_each {n : ℕ} (f : Fin n → Code₃ Γ α) : reading (each n f) = each n fun j => reading (f j) := via_each ..
theorem read_challenge {z : Ora₃ Γ} (c : IsChallenge z) (T : Table₃ Γ) : run g (reading (ora₃ z)) T = .pure (g z, T) := by
  simpa only [bind_pure, run_pure] using run_challenge g T c pure
theorem read_table {z : Ora₃ Γ} (c : ¬ IsChallenge z) (T : Table₃ Γ) : run g (reading (ora₃ z)) T = oracle Γ z T := by
  rw [run, book_read, booking, if_neg c]
  rcases e : T z with _ | v
  · rw [oracle, ro_none _ e]; simp only [Option.elim_none, fixed_map, fixed_sample]
  · rw [oracle, ro_some _ e]; rfl
theorem run_reading (p : Code₃ Γ α) (T : Table₃ Γ) : run g (reading p) T = lawWith (fun z => run g (reading (ora₃ z))) p T := by
  rw [run_eq, lawWith_reading]; congr 1; funext z T; rw [run, book_read]
/-- A program that reads challenges alone leaves the table as it is. -/
theorem run_only {p : Code₃ Γ α} (hp : p.Calls (fun z => decide ¬ IsChallenge z) 0) (T : Table₃ Γ) : run g (reading p) T = (fixed g p).map (·, T) := by
  rw [run_reading]
  induction p with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw l f ih => simp only [lawWith, fixed, PMF.map_bind, fun b => ih b (hp b)]
  | ask z f ih =>
    have c : IsChallenge z := by have := hp.1; by_contra c; simp [c] at this
    simp only [lawWith, fixed, read_challenge g c, PMF.pure_bind]
    exact ih _ (by simpa using hp.2 _)
/-- The table after a row of writes. -/
def puts {n : ℕ} (c : Fin n → Option (Cell Γ)) : Table₃ Γ → Table₃ Γ := fold n fun j T => (c j).elim T fun e => update T e.1 (some e.2)
theorem puts_off {n : ℕ} {c : Fin n → Option (Cell Γ)} {y} (h : ∀ j, ∀ e ∈ c j, e.1 ≠ y) (T : Table₃ Γ) : puts c T y = T y := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    refine (ih (c := fun j => c j.succ) (fun j => h j.succ) _).trans ?_
    beta_reduce
    rcases e : c 0 with _ | x
    · rfl
    · exact update_of_ne (h 0 x e).symm ..
theorem puts_on {n : ℕ} {c : Fin n → Option (Cell Γ)} (apart : ∀ i j, ∀ e ∈ c i, ∀ e' ∈ c j, e.1 = e'.1 → i = j) (T : Table₃ Γ) (j) :
    ∀ e ∈ c j, puts c T e.1 = some e.2 := by
  induction n generalizing T with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases (fun e he => ?_) (fun j => ih (c := fun j => c j.succ) (fun i j e a e' a' h => Fin.succ_injective _ (apart _ _ e a e' a' h)) _ j) j
    refine (puts_off (c := fun j => c j.succ) (fun j e' a h => Fin.succ_ne_zero j (apart _ _ e' a e he h)) _).trans ?_
    beta_reduce; rw [show c 0 = some e from he, Option.elim_some, update_self]
/-- Reads at distinct points with no value give uniform digests. -/
theorem run_fresh {n : ℕ} {p : Fin n → Pen Γ α} {c : Fin n → Seed → Cell Γ} {a : Fin n → Seed → α} (one : ∀ j d, (c j d).1 = (c j 0).1)
    (apart : ∀ i j, (c i 0).1 = (c j 0).1 → i = j)
    (hp : ∀ j T, T (c j 0).1 = none → run g (p j) T = (Common.unif Seed).map fun d => (a j d, update T (c j d).1 (some (c j d).2)))
    {T : Table₃ Γ} (free : ∀ j, T (c j 0).1 = none) :
    run g (each n p) T = (each n fun _ => Common.unif Seed).map fun d => (fun j => a j (d j), puts (fun j => some (c j (d j))) T) := by
  induction n generalizing T with
  | zero => rw [each_zero, run_pure, each_zero, Ladder.pmf_pure, PMF.pure_map]; congr 2; exact Subsingleton.elim ..
  | succ n ih =>
    rw [each_succ, run_seq, hp 0 T (free 0), Ladder.each_succ, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    rw [Function.comp, run_seq, ih (fun j => one j.succ) (fun i j h => Fin.succ_injective _ (apart _ _ h)) (fun j => hp j.succ) fun j => by
      exact (update_of_ne (fun h => Fin.succ_ne_zero j (apart _ _ (h.trans (one 0 d)))) ..).trans (free _)]
    simp only [PMF.bind_map, PMF.map_comp, comp_def, run_pure]
    refine congrArg _ (funext fun v => congrArg PMF.pure (Prod.ext (funext fun j => ?_) rfl))
    refine Fin.cases rfl (fun _ => rfl) j

/-! ## Hidden values -/
/-- A block or a key block under its name. -/
abbrev Label (Γ : Setting) := Kind × Name Γ
scoped instance (priority := high) : DecidableEq (Label Γ) := fun a b => propDecidable (a = b)
def Label.pool (c : Label Γ) : Sid × Party Γ.ρ := (c.2.1, c.2.2.1)
def owner : Ora₃ Γ → Option (Label Γ)
  | .leaf κ b .. | .digest κ b .. => some (κ, b) | .entries b .. | .node b .. => some (.block, b) | .matrix t => some (.block, t.name) | _ => none
/-- What the argument holds of a block and the simulator does not: cells of its table, points with no value in both tables, other points at which the tables may differ, and secrets. -/
structure Hidden (Γ : Setting) where (cells : Set (Cell Γ)) (void loose : Set (Ora₃ Γ)) (page : Option Page) (key : Sealed .key)
def Hidden.shut (x : Hidden Γ) : Set (Ora₃ Γ) := {y | (∃ e ∈ x.cells, e.1 = y) ∨ y ∈ x.void ∨ y ∈ x.loose}
abbrev Vault (Γ : Setting) := Label Γ → Option (Hidden Γ)
structure Tabs (τ : Vault Γ) (T₀ T₂ : Table₃ Γ) : Prop where
  named : ∀ c x, τ c = some x → ∀ y ∈ x.shut, owner y = some c
  cells : ∀ c x, τ c = some x → ∀ e ∈ x.cells, T₀ e.1 = some e.2
  void : ∀ c x, τ c = some x → ∀ y ∈ x.void, T₀ y = none ∧ T₂ y = none
  rest : ∀ y, (∀ c x, τ c = some x → y ∉ x.shut) → T₀ y = T₂ y
/-- The second table keeps the points that have an owner, except those of `A`. -/
def Kept (A : Ora₃ Γ → Prop) (T T' : Table₃ Γ) : Prop := ∀ y, owner y ≠ none → ¬ A y → T' y = T y
theorem Kept.trans {A A' B : Ora₃ Γ → Prop} {T T' T'' : Table₃ Γ} (h : Kept A T T') (h' : Kept A' T' T'') (a : ∀ y, A y → B y) (a' : ∀ y, A' y → B y) :
    Kept B T T'' := fun y o n => (h' y o fun c => n (a' y c)).trans (h y o fun c => n (a y c))
variable {τ : Vault Γ} {T₀ T₂ T₀' T₂' : Table₃ Γ}
namespace Tabs
theorem same (t : Tabs τ T₀ T₂) {y c} (o : owner y = some c) (h : ∀ x, τ c = some x → y ∉ x.shut) : T₀ y = T₂ y :=
  t.rest y fun c' x hx m => by
    obtain rfl : c = c' := Option.some.inj (o.symm.trans (t.named c' x hx y m)); exact h x hx m
/-- One write into both tables at an open point. -/
theorem put (t : Tabs τ T₀ T₂) {z : Ora₃ Γ} (miss : ∀ c x, τ c = some x → z ∉ x.shut) (v) : Tabs τ (update T₀ z v) (update T₂ z v) := by
  refine ⟨t.named, fun c x h e m => ?_, fun c x h y m => ?_, fun y h => ?_⟩
  · rw [update_of_ne fun a => miss c x h (.inl ⟨e, m, a⟩), t.cells c x h e m]
  · have : y ≠ z := fun a => miss c x h (.inr (.inl (a ▸ m)))
    simpa only [update_of_ne this] using t.void c x h y m
  · by_cases a : y = z
    · subst a; simp
    · simpa only [update_of_ne a] using t.rest y h
theorem read (t : Tabs τ T₀ T₂) {z : Ora₃ Γ} (miss : ∀ c x, τ c = some x → z ∉ x.shut) :
    Tied (fun r r' => r.1 = r'.1 ∧ Tabs τ r.2 r'.2 ∧ ∀ y, y ≠ z → r'.2 y = T₂ y) (run g (reading (ora₃ z)) T₀) (run g (reading (ora₃ z)) T₂) := by
  by_cases c : IsChallenge z
  · rw [read_challenge g c, read_challenge g c]; exact Coupled.pure ⟨rfl, t, fun _ _ => rfl⟩
  · rw [read_table g c, read_table g c]
    refine (tied_ro _ (t.rest z miss)).mono ?_
    rintro _ _ ⟨v, rfl, rfl, -⟩
    exact ⟨rfl, t.put miss _, fun _ a => update_of_ne a ..⟩
/-- A program that reads no point with an owner. -/
theorem plain {p : Code₃ Γ α} (hp : p.Calls (fun z => (owner z).isSome) 0) (t : Tabs τ T₀ T₂) :
    Tied (fun r r' => r.1 = r'.1 ∧ Tabs τ r.2 r'.2 ∧ Kept (fun _ => False) T₂ r'.2) (run g (reading p) T₀) (run g (reading p) T₂) := by
  rw [run_reading, run_reading]
  refine Tied.run (Inv := fun T T' => Tabs τ T T' ∧ Kept (fun _ => False) T₂ T') (fun z T T' o t => ?_) hp ⟨t, fun _ _ _ => rfl⟩
  have no : owner z = none := by simpa using o
  refine (t.1.read g fun c x h m => ?_).mono fun r r' c => ⟨c.1, c.2.1, fun y hy n => (c.2.2 y fun e => hy (e ▸ no)).trans (t.2 y hy n)⟩
  have := t.1.named c x h z m; rw [no] at this; cases this
/-- A new hidden value under one label. -/
theorem set (t : Tabs τ T₀ T₂) (c : Label Γ) (x : Hidden Γ) (off : ∀ y, owner y ≠ some c → T₀' y = T₀ y ∧ T₂' y = T₂ y) (named : ∀ y ∈ x.shut, owner y = some c)
    (cells : ∀ e ∈ x.cells, T₀' e.1 = some e.2) (void : ∀ y ∈ x.void, T₀' y = none ∧ T₂' y = none)
    (rest : ∀ y, owner y = some c → y ∉ x.shut → T₀' y = T₂' y) : Tabs (update τ c (some x)) T₀' T₂' := by
  have split {c' x'} (h : update τ c (some x) c' = some x') : c' = c ∧ x' = x ∨ τ c' = some x' ∧ ∀ y ∈ x'.shut, owner y ≠ some c := by
    by_cases e : c' = c
    · subst e; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [update_of_ne e] at h; exact .inr ⟨h, fun y m a => e (Option.some.inj ((t.named c' x' h y m).symm.trans a))⟩
  refine ⟨fun c' x' h => ?_, fun c' x' h e m => ?_, fun c' x' h y m => ?_, fun y h => ?_⟩
  · obtain ⟨rfl, rfl⟩ | h := split h
    exacts [named, t.named c' x' h.1]
  · obtain ⟨rfl, rfl⟩ | h := split h
    · exact cells e m
    · rw [(off _ (h.2 _ (.inl ⟨e, m, rfl⟩))).1, t.cells c' x' h.1 e m]
  · obtain ⟨rfl, rfl⟩ | h := split h
    · exact void y m
    · rw [(off _ (h.2 _ (.inr (.inl m)))).1, (off _ (h.2 _ (.inr (.inl m)))).2]; exact t.void c' x' h.1 y m
  · by_cases o : owner y = some c
    · exact rest y o (h c x (update_self ..))
    · rw [(off y o).1, (off y o).2]
      refine t.rest y fun c' x' h' m => h c' x' ?_ m
      rwa [update_of_ne fun e : c' = c => o (e ▸ t.named c' x' h' y m)]
end Tabs

/-! ## Points that are counted -/
/-- The points of the table under the labels of `S`. -/
def count (T : Table₃ Γ) (S : Set (Label Γ)) : ℝ≥0∞ := ∑' y, ind (T y ≠ none ∧ ∃ c ∈ S, owner y = some c)
theorem count_le {T T' : Table₃ Γ} {S S'} (sub : S' ⊆ S) (e : ∀ y, ∀ c ∈ S', owner y = some c → T' y = T y) : count T' S' ≤ count T S :=
  ENNReal.tsum_le_tsum fun y => ind_mono fun ⟨a, c, m, h⟩ => ⟨e y c m h ▸ a, c, sub m, h⟩
theorem count_read {T T' : Table₃ Γ} (S) {z} (e : ∀ y, y ≠ z → T' y = T y) : count T' S ≤ count T S + (owner z).isSome.toNat := by
  rw [← tsum_ite_eq z fun _ => ((owner z).isSome.toNat : ℝ≥0∞), count, count, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases a : y = z
  · subst a; rw [if_pos rfl]; refine le_add_left ?_
    cases owner y <;> simp [ind_le_one]
  · rw [e y a]; exact le_self_add
theorem count_add (T : Table₃ Γ) {S S'} (h : Disjoint S S') : count T S + count T S' ≤ count T (S ∪ S') := by
  rw [count, count, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases a : T y ≠ none ∧ ∃ c ∈ S', owner y = some c
  · obtain ⟨a, c, m, e⟩ := a
    rw [ind_neg, zero_add]
    · exact ind_mono fun _ => ⟨a, c, .inr m, e⟩
    · rintro ⟨-, c', m', e'⟩
      rw [e] at e'; cases e'; exact Set.disjoint_left.1 h m' m
  · rw [ind_neg a, add_zero]; exact ind_mono fun ⟨a, c, m, e⟩ => ⟨a, c, .inl m, e⟩
theorem count_sum (T : Table₃ Γ) {n : ℕ} {c : Fin n → Label Γ} (inj : Injective c) : ∑ j, count T {c j} ≤ count T (Set.range c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.range_fin_succ, Set.insert_eq]
    refine (add_le_add_right (ih (inj.comp (Fin.succ_injective n))) _).trans (count_add T ?_)
    exact Set.disjoint_singleton_left.2 fun ⟨j, h⟩ => Fin.succ_ne_zero j (inj h)
/-- The chance of one point. -/
def eps : ℝ≥0∞ := 2⁻¹ ^ 250
/-- A random set under one label rarely meets the table. -/
theorem count_bound (T : Table₃ Γ) (c : Label Γ) (l : PMF α) (B : α → Ora₃ Γ → Prop) (own : ∀ a y, B a y → owner y = some c)
    (rare : ∀ y, mean l (fun a => ind (B a y)) ≤ eps) : mean l (fun a => ind (∃ y, B a y ∧ T y ≠ none)) ≤ count T {c} * eps := by
  calc _ ≤ mean l fun a => ∑' y, ind (B a y ∧ T y ≠ none) := mean_mono _ fun a _ => by
        by_cases h : ∃ y, B a y ∧ T y ≠ none
        · obtain ⟨y, h⟩ := h
          exact (ind_le_one _).trans (le_trans (by exact (ind_pos h).ge) (ENNReal.le_tsum y))
        · rw [ind_neg h]; exact zero_le
    _ = ∑' y, mean l fun a => ind (B a y ∧ T y ≠ none) := by simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
    _ ≤ _ := by
        rw [count, ← ENNReal.tsum_mul_right]
        refine ENNReal.tsum_le_tsum fun y => ?_
        by_cases h : T y ≠ none ∧ ∃ c' ∈ ({c} : Set _), owner y = some c'
        · rw [ind_pos h, one_mul]; exact (mean_ind_mono _ fun _ _ => And.left).trans (rare y)
        · exact (mean_le _ fun a _ => (ind_neg fun b => h ⟨b.2, c, rfl, own a y b.1⟩).le).trans zero_le

end Glaze.Game.Joined.Argument.Hiding
