import Consensus.Frazil.Statement.Chance
import Consensus.Frazil.Proof.Registration
import Common.Tools.OracleTable
/-! The chance in the game on registration: guessed keys, second preimages of the posted hashes, and earlier posts. -/
noncomputable section
namespace Consensus.Frazil.Registration
open Common Classical Function Finset
open scoped ENNReal

section general
variable {Z V α : Type} (ν : PMF V)

/-- A value in the table stays. -/
theorem keeps (p : Prog Z (fun _ => V) α) {T : Tab (fun _ : Z => V)} {z : Z} {v : V} (h : T z = some v) :
    ∀ r ∈ (lawWith (ro fun _ => ν) p T).support, r.2 z = some v := by
  refine lawWith_inv (Inv := fun T : Tab (fun _ : Z => V) => T z = some v) (fun x s hs r hr => ?_) p h
  obtain ⟨e1, e2⟩ := mem_ro _ hr
  rw [e1]
  by_cases e : z = x
  · subst e; rw [update_self, e2 v hs]
  · rw [update_of_ne e, hs]

theorem sets {x : Z} {T : Tab (fun _ : Z => V)} {r : V × Tab (fun _ : Z => V)} (hr : r ∈ (ro (fun _ => ν) x T).support) :
    r.2 x = some r.1 := by rw [(mem_ro _ hr).1, update_self]

/-- Two first calls at two points give two independent values. -/
theorem two_calls {x₀ x₁ : Z} (ne : x₀ ≠ x₁) (F : V → V → Tab (fun _ : Z => V) → ℝ≥0∞) (G : V → V → ℝ≥0∞)
    (hF : ∀ a b T, T x₀ = some a → T x₁ = some b → (∀ z, z ≠ x₀ → z ≠ x₁ → T z = none) → F a b T ≤ G a b) :
    mean (ro (fun _ => ν) x₀ fun _ => none) (fun r => mean (ro (fun _ => ν) x₁ r.2) fun r' => F r.1 r'.1 r'.2) ≤
      mean ν fun a => mean ν fun b => G a b := by
  rw [ro_none _ rfl, mean_map]
  refine mean_mono _ fun a _ => ?_
  rw [ro_none _ (by simp [update_of_ne ne.symm]), mean_map]
  refine mean_mono _ fun b _ => hF a b _ ?_ ?_ fun z h₀ h₁ => ?_
  · simp [update_of_ne ne]
  · simp
  · simp [update_of_ne h₀, update_of_ne h₁]

/-- Points planted in a set E change nothing until one of them is called. -/
theorem planted (E K : Z → Prop) (hK : ∀ z, E z → K z) (φ : α → Prop) (p : Prog Z (fun _ => V) α)
    (T T' : Tab (fun _ : Z => V)) (h : ∀ z, ¬ E z → T' z = T z) :
    mean (lawWith (ro fun _ => ν) p T') (fun r => ind (φ r.1 ∨ ∃ z, ¬ E z ∧ r.2 z ≠ none ∧ K z)) ≤
      mean (lawWith (ro fun _ => ν) p T) (fun r => ind (φ r.1 ∨ ∃ z, r.2 z ≠ none ∧ K z)) := by
  induction p generalizing T T' with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact ind_mono (Or.imp_right fun ⟨z, a, b, c⟩ => ⟨z, h z a ▸ b, c⟩)
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    exact mean_mono _ fun b _ => ih b T T' h
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hx : E x
    · refine (mean_le_one _ fun _ => mean_ind_le_one _ _).trans ?_
      rw [← mean_const (ro (fun _ => ν) x T) 1]
      refine mean_mono _ fun r hr => ?_
      rw [← mean_const (lawWith (ro fun _ => ν) (k r.1) r.2) 1]
      refine mean_mono _ fun u hu => (ind_pos (Or.inr ⟨x, ?_, hK x hx⟩)).ge
      have : r.2 x = some r.1 := by rw [(mem_ro _ hr).1, update_self]
      rw [keeps ν _ this u hu]; simp
    · rcases e : T x with _ | w
      · rw [ro_none _ e, ro_none _ ((h x hx).trans e), mean_map, mean_map]
        refine mean_mono _ fun v _ => ih v _ _ fun z hz => ?_
        by_cases e' : z = x
        · subst e'; simp
        · simp [update_of_ne e', h z hz]
      · rw [ro_some _ e, ro_some _ ((h x hx).trans e), mean_pure, mean_pure]
        exact ih w T T' h

/-- The worth of one point: c while it is open, and the verdict once it has a value. -/
def worth (z : Z) (W : V → Prop) (c : ℝ≥0∞) (T : Tab (fun _ : Z => V)) : ℝ≥0∞ := (T z).elim c fun v => ind (W v)

theorem worth_step (z : Z) (W : V → Prop) {c : ℝ≥0∞} (hc : mean ν (fun v => ind (W v)) ≤ c) (x : Z)
    (T : Tab (fun _ : Z => V)) : mean (ro (fun _ => ν) x T) (fun r => worth z W c r.2) ≤ worth z W c T := by
  rcases e : T x with _ | w
  · rw [ro_none _ e, mean_map]
    by_cases e' : z = x
    · subst e'; simpa [worth, e] using hc
    · simp [worth, update_of_ne e']
  · rw [ro_some _ e, mean_pure]

theorem two_values {γ : ℝ≥0∞} (hν : ∀ y, ν y ≤ γ) (a b : V) {W : V → Prop} (h : ∀ v, W v → v = a ∨ v = b) :
    mean ν (fun v => ind (W v)) ≤ 2 * γ :=
  calc _ ≤ mean ν (fun v => ind (v = a ∨ v = b)) := mean_mono _ fun v _ => ind_mono (h v)
    _ ≤ mean ν (fun v => ind (v = a)) + mean ν (fun v => ind (v = b)) := mean_ind_or_le ..
    _ ≤ γ + γ := by rw [mean_ind_eq, mean_ind_eq]; exact add_le_add (hν a) (hν b)
    _ = 2 * γ := (two_mul γ).symm
end general

abbrev Table := Tab (fun _ : Input => Str)

theorem readAll_calls (xs : List Input) : (readAll xs).Calls (fun _ => true) xs.length := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simp, fun y => ?_⟩
    have := Prog.Calls.bind ih fun r => Prog.Calls.pure ((x, y) :: r) 0
    simp only [List.length_cons, Bool.toNat_true, Nat.add_sub_cancel]
    exact this

theorem readAll_spec (ν : PMF Str) (xs : List Input) (T : Table) :
    ∀ r ∈ (lawWith (ro fun _ => ν) (readAll xs) T).support,
      (∀ x ∈ xs, ∃ y, (x, y) ∈ r.1) ∧ ∀ u ∈ r.1, r.2 u.1 = some u.2 := by
  induction xs generalizing T with
  | nil => intro r hr; rw [readAll, mem_lawWith_pure] at hr; subst hr; simp
  | cons x xs ih =>
    intro r hr
    rw [readAll, mem_lawWith_seq] at hr
    obtain ⟨a, ha, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨b, hb, hr⟩ := hr
    rw [mem_lawWith_pure] at hr
    subst hr
    rw [lawWith_call] at ha
    have hx : a.2 x = some a.1 := sets ν ha
    obtain ⟨i1, i2⟩ := ih a.2 b hb
    refine ⟨fun z hz => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨a.1, List.mem_cons_self⟩
      · exact (i1 z hz).imp fun y hy => List.mem_cons_of_mem _ hy
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact keeps ν _ hx b hb
      · exact i2 u hu

theorem mem_reads {st n : Str} {items : List Item} {p : Post} {w : Showing} (hp : .post p ∈ items)
    (hw : .showing w ∈ items) : (st, n, p.id, w.key) ∈ reads st n items :=
  List.mem_flatMap.2 ⟨_, hp, List.mem_filterMap.2 ⟨_, hw, rfl⟩⟩

theorem length_reads (st n : Str) (items : List Item) : (reads st n items).length ≤ items.length ^ 2 := by
  rw [reads, List.length_flatMap, sq]
  refine (List.sum_le_card_nsmul _ items.length fun m hm => ?_).trans (by simp)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
  cases x <;> simp [List.length_filterMap_le]

/-! ## The three events -/
variable (R : Rules) (id owner number : Str) (N I : ℕ) (k h : Kind → Str)

def point (b : Kind) : Input := (R.setting, number, id, k b)
/-- Another point than the own one has a posted hash as its value. -/
def Second (T : Table) : Prop := ∃ z v, T z = some v ∧ ∃ b, v = h b ∧ z ≠ point R id number k b
/-- A list of the newest turn shows one of the keys. -/
def Listed (s : State) : Prop := s.voters.length ≤ N ∧ s.next.length ≤ N ∧ ∃ l ∈ s.voters ++ s.next, ∃ b, l.Shows (k b)
/-- The early posts of other identities, each with a kind. -/
def rivals (early : List Block) : Finset (Post × Kind) :=
  ((early.flatten.filterMap fun | .post p => some p | _ => none).toFinset.filter (·.id ≠ id)) ×ˢ univ
def ahead (γ : ℝ≥0∞) (early : List Block) (T : Table) : ℝ≥0∞ := ∑ x ∈ rivals id early,
  worth (R.setting, number, x.1.id, k x.2) (fun v => v = x.1.hash₀ ∨ v = x.1.hash₁) (2 * γ) T

theorem card_rivals (early : List Block) : (rivals id early).card ≤ 2 * early.flatten.length := by
  rw [rivals, card_product, card_univ, Fintype.card_bool, mul_comm]
  gcongr
  exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

/-- The winning condition. -/
def Wins (s : State) (early late : List Block) (table : List (Input × Str)) : Prop :=
  s.opens = number ∧ s.voters.length ≤ N ∧ s.next.length ≤ N ∧ (early ++ late).flatten.length ≤ I ∧
    ∃ H : Input → Str, (∀ x ∈ table, H x.1 = x.2) ∧ Path { R with hash := H } s ⟨id, owner, k⟩ early late ∧
      ¬ Served { R with hash := H } s ⟨id, owner, k⟩ (early ++ late)
def inputs (path : List Block) : List Input :=
  point R id number k false :: point R id number k true :: reads R.setting number path.flatten

variable {R id owner number N I k h}
/-- A win needs one of three events. -/
theorem wins_le (γ : ℝ≥0∞) (good : (∀ b, R.form b (k b)) ∧ k false ≠ k true) {s : State} {early late : List Block}
    {table : List (Input × Str)} {T : Table} (own' : ∀ b, T (point R id number k b) = some (h b))
    (all : ∀ x ∈ inputs R id number k (early ++ late), ∃ y, (x, y) ∈ table) (val : ∀ u ∈ table, T u.1 = some u.2) :
    ind (Wins R id owner number N I k s early late table) ≤
      ind (Second R id number k h T) + ahead R id number k γ early T + ind (Listed N k s) := by
  by_cases w : Wins R id owner number N I k s early late table
  swap
  · rw [ind_neg w]; exact zero_le
  refine (ind_le_one _).trans ?_
  obtain ⟨hn, hv, hx, -, H, agree, path, bad⟩ := w
  have read : ∀ x ∈ inputs R id number k (early ++ late), T x = some (H x) := fun x m => by
    obtain ⟨y, hy⟩ := all x m
    rw [val _ hy, ← agree _ hy]
  have mine : ∀ b, H (point R id number k b) = h b := fun b => by
    have := read (point R id number k b) (by cases b <;> simp [inputs])
    rw [own' b] at this
    exact (Option.some.inj this).symm
  by_cases e1 : Second R id number k h T
  · rw [ind_pos e1]; exact le_add_right le_self_add
  by_cases e3 : Listed N k s
  · rw [ind_pos e3]; exact le_add_self
  refine le_add_right (le_add_left ?_)
  by_contra small
  refine bad (served_of { R with hash := H } s ⟨id, owner, k⟩ early late path good
    (fun l hl b hs => e3 ⟨hv, hx, l, hl, b, hs⟩) (fun p w hp hw pi wi e => ?_) fun p w b b' hp hw pi wk e => ?_)
  · by_contra ne
    have m := read _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_reads (st := R.setting) (n := number) hp hw)))
    refine e1 ⟨_, _, m, w.kind, ?_, fun e' => ne ?_⟩
    · rw [← mine, pi, ← hn]; exact e
    · exact congrArg (·.2.2.2) e'
  · have hp' : Item.post p ∈ (early ++ late).flatten := by
      rw [List.flatten_append]; exact List.mem_append_left _ hp
    have m := read _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_reads (st := R.setting) (n := number) hp' hw)))
    have mem : (p, b) ∈ rivals id early := by
      simp only [rivals, mem_product, mem_filter, List.mem_toFinset, List.mem_filterMap, mem_univ, and_true]
      exact ⟨⟨_, hp, rfl⟩, pi⟩
    refine small (le_trans ?_ (single_le_sum (f := fun x : Post × Kind => worth (R.setting, number, x.1.id, k x.2)
      (fun v => v = x.1.hash₀ ∨ v = x.1.hash₁) (2 * γ) T) (fun _ _ => zero_le) mem))
    have wk' : w.key = k b := wk
    rw [wk'] at m
    simp only [worth, m, Option.elim]
    refine (ind_pos ?_).ge
    have e' : p.hash b' = H (R.setting, number, p.id, k b) := hn ▸ e
    cases b'
    · exact .inl e'.symm
    · exact .inr e'.symm

variable {ν : PMF Str} {γ : ℝ≥0∞}
theorem second_le (hν : ∀ y, ν y ≤ γ) {α : Type} {p : Hashing α} {n : ℕ} (hp : p.Calls (fun _ => true) n) (T : Table) :
    mean (lawWith (ro fun _ => ν) p T) (fun r => ind (Second R id number k h r.2)) ≤
      ind (Second R id number k h T) + n * (2 * γ) :=
  ro_rare (fun _ => ν) (W := fun z v => ∃ b, v = h b ∧ z ≠ point R id number k b)
    (fun _ => two_values ν hν (h false) (h true) fun v ⟨b, e, _⟩ => by cases b; exacts [.inl e, .inr e]) p hp.law T

theorem ahead_le (hν : ∀ y, ν y ≤ γ) {α : Type} (p : Hashing α) (early : List Block) (T : Table) :
    mean (lawWith (ro fun _ => ν) p T) (fun r => ahead R id number k γ early r.2) ≤ ahead R id number k γ early T := by
  refine mean_lawWith_le_potential (Ψ := ahead R id number k γ early) (fun x s => ?_) p T
  unfold ahead
  rw [mean_sum]
  exact sum_le_sum fun y _ => worth_step ν _ _ (two_values ν hν _ _ fun _ e => e) x s

/-- After the keys show. -/
theorem late_le (hν : ∀ y, ν y ≤ γ) (good : (∀ b, R.form b (k b)) ∧ k false ≠ k true) (s : State) (early : List Block)
    {p : Hashing (List Block)} {q₂ : ℕ} (hp : p.Calls (fun _ => true) q₂) {T : Table}
    (own' : ∀ b, T (point R id number k b) = some (h b)) :
    mean (lawWith (ro fun _ => ν) p T) (fun r => mean (lawWith (ro fun _ => ν)
        (readAll (inputs R id number k (early ++ r.1))) r.2) fun u => ind (Wins R id owner number N I k s early r.1 u.1)) ≤
      ind (Second R id number k h T) + (q₂ + I ^ 2 + 2 : ℕ) * (2 * γ) +
        (if early.flatten.length ≤ I then ahead R id number k γ early T else 0) + ind (Listed N k s) := by
  split
  swap
  · rename_i long
    refine (mean_le _ fun r _ => mean_le _ fun u _ => (ind_neg fun w => long ?_).le).trans zero_le
    have := w.2.2.2.1
    rw [List.flatten_append, List.length_append] at this
    omega
  calc _ ≤ mean (lawWith (ro fun _ => ν) p T) fun r => ind (Second R id number k h r.2) + (I ^ 2 + 2 : ℕ) * (2 * γ) +
        ahead R id number k γ early r.2 + ind (Listed N k s) := mean_mono _ fun r hr => by
        by_cases short : (early ++ r.1).flatten.length ≤ I
        swap
        · exact (mean_le _ fun u _ => (ind_neg fun w => short w.2.2.2.1).le).trans zero_le
        have calls : (readAll (inputs R id number k (early ++ r.1))).Calls (fun _ => true) (I ^ 2 + 2) :=
          (readAll_calls _).mono (by
            have := length_reads R.setting number (early ++ r.1).flatten
            have := Nat.pow_le_pow_left short 2
            simp only [inputs, List.length_cons]; omega)
        refine (mean_mono _ fun u hu => wins_le γ good (fun b => keeps ν _ (keeps ν _ (own' b) r hr) u hu)
          (readAll_spec ν _ _ u hu).1 (readAll_spec ν _ _ u hu).2).trans ?_
        rw [mean_add_const, mean_add]
        gcongr
        · exact second_le hν calls _
        · exact ahead_le hν _ _ _
    _ ≤ _ := by
        rw [mean_add_const, mean_add, mean_add_const]
        refine add_le_add (add_le_add ?_ (ahead_le hν _ _ _)) le_rfl
        refine (add_le_add (second_le hν hp T) le_rfl).trans (le_of_eq ?_)
        push_cast; ring

/-- A point other than the two own ones holds one of the keys, or a list shows one. -/
def Guessed (R : Rules) (id number : Str) (N : ℕ) (k : Kind → Str) (s : State) (T : Table) : Prop :=
  Listed N k s ∨ ∃ z, ¬ (∃ b, z = point R id number k b) ∧ T z ≠ none ∧ ∃ b, z.2.2.2 = k b

theorem ahead_open {s : State} {early : List Block} {T : Table} (short : early.flatten.length ≤ I)
    (no : ¬ Guessed R id number N k s T) : ahead R id number k γ early T ≤ 4 * I * γ := by
  calc _ ≤ ∑ _x ∈ rivals id early, 2 * γ := sum_le_sum fun x hx => by
        have ne : x.1.id ≠ id := (mem_filter.1 (mem_product.1 hx).1).2
        have : T (R.setting, number, x.1.id, k x.2) = none := by
          by_contra e
          exact no (.inr ⟨_, fun ⟨b, e'⟩ => ne (congrArg (·.2.2.1) e'), e, x.2, rfl⟩)
        simp [worth, this]
    _ ≤ (2 * I : ℕ) * (2 * γ) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact (card_rivals id early).trans (by omega)
    _ = _ := by push_cast; ring

/-- From the table with the two own points on. -/
theorem early_le (hν : ∀ y, ν y ≤ γ) (good : (∀ b, R.form b (k b)) ∧ k false ≠ k true) (A : Player) {q₁ q₂ : ℕ}
    (h₁ : (A.first h).Calls (fun _ => true) q₁) (h₂ : ∀ σ, (A.second σ k).Calls (fun _ => true) q₂) {T : Table}
    (own' : ∀ b, T (point R id number k b) = some (h b)) (rest : ∀ z, ¬ (∃ b, z = point R id number k b) → T z = none) :
    mean (lawWith (ro fun _ => ν) (A.first h) T) (fun a => mean (lawWith (ro fun _ => ν) (A.second a.1.2.2 k) a.2)
      fun r => mean (lawWith (ro fun _ => ν) (readAll (inputs R id number k (a.1.2.1 ++ r.1))) r.2)
        fun u => ind (Wins R id owner number N I k a.1.1 a.1.2.1 r.1 u.1)) ≤
      ind (h true = h false) + ((q₁ + q₂ + I ^ 2 + 2 : ℕ) * (2 * γ) + 4 * I * γ) +
        mean (lawWith (ro fun _ => ν) (A.first h) fun _ => none)
          fun a => ind (Listed N k a.1.1 ∨ ∃ z, a.2 z ≠ none ∧ ∃ b, z.2.2.2 = k b) := by
  calc _ ≤ mean (lawWith (ro fun _ => ν) (A.first h) T) fun a => ind (Second R id number k h a.2) +
        ((q₂ + I ^ 2 + 2 : ℕ) * (2 * γ) + 4 * I * γ) + ind (Guessed R id number N k a.1.1 a.2) :=
        mean_mono _ fun a ha => by
          by_cases g : Guessed R id number N k a.1.1 a.2
          · rw [ind_pos g]
            exact (mean_le_one _ fun _ => mean_ind_le_one _ _).trans le_add_self
          refine (late_le hν good _ _ (h₂ _) fun b => keeps ν _ (own' b) a ha).trans ?_
          rw [ind_neg (p := Listed N k a.1.1) fun l => g (.inl l), ind_neg g, add_assoc (ind _)]
          gcongr
          split
          · exact ahead_open ‹_› g
          · exact zero_le
    _ ≤ _ := by
        rw [mean_add, mean_add_const]
        refine add_le_add ?_ (planted ν (fun z => ∃ b, z = point R id number k b) (fun z => ∃ b, z.2.2.2 = k b)
          (fun z ⟨b, e⟩ => ⟨b, e ▸ rfl⟩) (fun a : State × List Block × A.σ => Listed N k a.1) _ _ _ rest)
        refine (add_le_add (second_le hν h₁ T) le_rfl).trans ?_
        have start : ind (Second R id number k h T) ≤ ind (h true = h false) := ind_mono fun ⟨z, v, e, b, e', ne⟩ => by
          by_cases o : ∃ b, z = point R id number k b
          · obtain ⟨b', rfl⟩ := o
            rw [own' b', e'] at e
            have e := Option.some.inj e
            cases b <;> cases b'
            · exact absurd rfl ne
            · exact e
            · exact e.symm
            · exact absurd rfl ne
          · rw [rest z o] at e; cases e
        refine (add_le_add (add_le_add start le_rfl) le_rfl).trans (le_of_eq ?_)
        push_cast; ring

/-- Keys that a run does not read are seldom among the keys of its calls and lists. -/
theorem hidden_le {κ : PMF (Kind → Str)} {ε : ℝ≥0∞} (hκ : ∀ b y, κ.map (· b) y ≤ ε) {s : State} {T : Table} {q₁ : ℕ}
    (hT : Tab.size T ≤ q₁) :
    mean κ (fun k => ind (Listed N k s ∨ ∃ z, T z ≠ none ∧ ∃ b, z.2.2.2 = k b)) ≤ 2 * (q₁ + 4 * N) * ε := by
  let ks : List Str := if s.voters.length ≤ N ∧ s.next.length ≤ N then
    (s.voters ++ s.next).flatMap fun l => l.keys.elim [] fun c => [c.1, c.2] else []
  have hks : ks.length ≤ 4 * N := by
    simp only [ks]
    split
    · rename_i c
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 2 fun m hm => ?_).trans (by simp; omega)
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hm
      cases l.keys <;> simp
    · simp
  let S : Set Str := (fun z : Input => z.2.2.2) '' Tab.dom T ∪ {y | y ∈ ks}
  have hS : S.encard ≤ (q₁ + 4 * N : ℕ) := by
    refine (Set.encard_union_le _ _).trans ?_
    push_cast
    refine add_le_add ((Set.encard_image_le _ _).trans hT) ?_
    have : {y | y ∈ ks} = (ks.toFinset : Set Str) := by ext; simp
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans hks
  have one : ∀ b, mean κ (fun k => ind (k b ∈ S)) ≤ (q₁ + 4 * N : ℕ) * ε := fun b => by
    have := mean_ind_mem_le (κ.map (· b)) (hκ b) S _ hS
    rwa [mean_map] at this
  calc _ ≤ mean κ fun k => ind (k false ∈ S ∨ k true ∈ S) := mean_mono _ fun k _ => ind_mono fun e => by
        have : ∃ b, k b ∈ S := by
          rcases e with ⟨hv, hx, l, hl, b, c, hc, e⟩ | ⟨z, hz, b, e⟩
          · refine ⟨b, .inr ?_⟩
            simp only [ks, if_pos (And.intro hv hx), Set.mem_ofPred_eq, List.mem_flatMap]
            refine ⟨l, hl, ?_⟩
            rw [Option.mem_def.1 hc]
            simpa using e
          · exact ⟨b, .inl ⟨z, hz, e⟩⟩
        obtain ⟨b, hb⟩ := this
        cases b
        · exact .inl hb
        · exact .inr hb
    _ ≤ _ := (mean_ind_or_le ..).trans ((add_le_add (one false) (one true)).trans (le_of_eq (by push_cast; ring)))

theorem rare_holds : Rare := by
  intro R id owner number κ ν N I q₁ q₂ η ε γ A hν hκ hη h₁ h₂
  let pick (a b : Str) : Kind → Str := fun c => if c then b else a
  let G (k : Kind → Str) (a b : Str) : ℝ≥0∞ := mean (lawWith (ro fun _ => ν) (A.first (pick a b)) fun _ => none)
    fun r => ind (Listed N k r.1.1 ∨ ∃ z, r.2 z ≠ none ∧ ∃ b, z.2.2.2 = k b)
  let c : ℝ≥0∞ := (q₁ + q₂ + I ^ 2 + 2 : ℕ) * (2 * γ) + 4 * I * γ
  rw [Env.law_true]
  refine (mean_pure _ _).le.trans ?_
  show mean (lawWith (ro fun _ => ν) (game R id owner number κ N I A) fun _ => none) (fun r => ind r.1) ≤ _
  rw [game, mean_lawWith_sample_seq]
  calc _ ≤ mean κ fun k => ind (¬ ((∀ b, R.form b (k b)) ∧ k false ≠ k true)) +
        (γ + c + mean ν fun a => mean ν fun b => G k a b) := mean_mono _ fun k _ => by
        by_cases good : (∀ b, R.form b (k b)) ∧ k false ≠ k true
        swap
        · rw [ind_pos good]; exact (mean_ind_le_one _ _).trans le_self_add
        refine le_add_left ?_
        simp only [mean_lawWith_call_seq]
        simp only [mean_lawWith_seq, mean_lawWith_pure]
        refine (two_calls ν (x₀ := point R id number k false) (x₁ := point R id number k true)
          (fun e => good.2 (congrArg (·.2.2.2) e))
          (fun a b T => mean (lawWith (ro fun _ => ν) (A.first (pick a b)) T) fun a =>
            mean (lawWith (ro fun _ => ν) (A.second a.1.2.2 k) a.2) fun r =>
              mean (lawWith (ro fun _ => ν) (readAll (inputs R id number k (a.1.2.1 ++ r.1))) r.2)
                fun u => ind (Wins R id owner number N I k a.1.1 a.1.2.1 r.1 u.1))
          (fun a b => ind (b = a) + c + G k a b) fun a b T e₀ e₁ rest => ?_).trans ?_
        · exact early_le (h := pick a b) hν good A (h₁ _) (fun σ => h₂ σ k) (fun x => by cases x; exacts [e₀, e₁])
            fun z hz => rest z (fun e => hz ⟨false, e⟩) fun e => hz ⟨true, e⟩
        · simp only [mean_add, mean_const]
          gcongr
          exact mean_le _ fun a _ => (mean_ind_eq ν a).le.trans (hν a)
    _ ≤ η + (γ + c + 2 * (q₁ + 4 * N) * ε) := by
        rw [mean_add, mean_add, mean_const, mean_ind]
        refine add_le_add hη (add_le_add le_rfl ?_)
        rw [mean_comm]
        refine mean_le _ fun a _ => ?_
        rw [mean_comm]
        refine mean_le _ fun b _ => ?_
        simp only [G]
        rw [mean_comm]
        refine mean_le _ fun r hr => hidden_le hκ ?_
        simpa [Tab.size, Tab.dom] using ro_table_grows _ (h₁ _).law (fun _ => rfl) _ r hr
    _ = _ := by simp only [c, terms]; push_cast; ring

theorem figure_holds : Figure := by
  intro q₁ q₂ N I hq hN hI
  have e : (2 * (q₁ + 4 * N) * 2⁻¹ ^ 256 + (2 * (q₁ + q₂ + I ^ 2) + 4 * I + 5) * 2⁻¹ ^ 256 : ℝ≥0∞) =
      ((2 * (q₁ + 4 * N) + (2 * (q₁ + q₂ + I ^ 2) + 4 * I + 5) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 := by push_cast; ring
  have b : 2 * (q₁ + 4 * N) + (2 * (q₁ + q₂ + I ^ 2) + 4 * I + 5) ≤ 2 ^ 131 := by
    have : I ^ 2 ≤ (2 ^ 32) ^ 2 := Nat.pow_le_pow_left hI 2
    norm_num at *
    omega
  rw [terms, e]
  calc _ ≤ ((2 ^ 131 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 := by gcongr
    _ = 2⁻¹ ^ 125 := by
      rw [show 256 = 131 + 125 from rfl, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

end Consensus.Frazil.Registration
