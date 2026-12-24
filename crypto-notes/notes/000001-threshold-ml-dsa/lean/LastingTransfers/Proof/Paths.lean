import LastingTransfers.Proof.Basic
import Common.Tools.Law
/-! # The count of paths

Each proof is an induction on the program, for each set `P` of keys that have passed all tests so far. A test that splits `P`
opens one more path. If it is a check, it also fixes a digit on which two keys of `P` differ. -/
noncomputable section
namespace LastingTransfers.Proof
open Classical Common
open scoped ENNReal
variable {m : ℕ} {D : Fin m → Type}

/-- The log with one more verdict. -/
def push (s : Log D) (b : Bool) : Log D := { s with verdicts := s.verdicts ++ [b] }
/-- The log with one more named set. -/
def note (s : Log D) (E : Set (Key D)) : Log D :=
  { s with named := s.named ∪ E, early := if false ∈ s.verdicts then s.early else s.early ∪ E }
/-- The number of digits on which two keys of `P` differ. -/
def free (P : Set (Key D)) : ℕ := (Finset.univ.filter fun t => ∃ d ∈ P, ∃ d' ∈ P, d t ≠ d' t).card
/-- The move `x` is a test on the set `T`. -/
def Tests (x : Move D) (T : Set (Key D)) : Prop := ∀ d s, host d x s = PMF.pure (s.test (d ∈ T))

theorem free_le (P : Set (Key D)) : free P ≤ m := (Finset.card_le_univ _).trans (Fintype.card_fin m).le
theorem free_mono {P P' : Set (Key D)} (h : P ⊆ P') : free P ≤ free P' :=
  Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨d, hd, d', hd', e⟩ := ht
    exact ⟨d, h hd, d', h hd', e⟩
theorem free_lt {P : Set (Key D)} {I : (t : Fin m) → Set (D t)} (hI : ∀ t, Narrow (I t))
    (h1 : (P ∩ {d | ∀ t, d t ∈ I t}).Nonempty) (h2 : (P \ {d | ∀ t, d t ∈ I t}).Nonempty) :
    free (P ∩ {d | ∀ t, d t ∈ I t}) + 1 ≤ free P := by
  obtain ⟨d, hd, hdT⟩ := h1
  obtain ⟨d', hd', hdT'⟩ := h2
  obtain ⟨t, ht⟩ := not_forall.1 hdT'
  have hs : (I t).Subsingleton := (hI t).resolve_left fun e => ht (e ▸ trivial)
  refine Finset.card_lt_card ⟨fun t ht => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨a, ha, a', ha', e⟩ := ht
    exact ⟨a, ha.1, a', ha'.1, e⟩
  · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ t, d, hd, d', hd', fun e => ht (e ▸ hdT t)⟩)
    obtain ⟨a, ha, a', ha', e⟩ := (Finset.mem_filter.1 this).2
    exact e (hs (ha.2 t) (ha'.2 t))

/-- A move names a set, or it is a test that uses up one unit of the count whenever it splits the keys. -/
theorem move_cases (x : Move D) : (∃ E, x = .name E) ∨ ∃ T, Tests x T ∧ ∀ (P : Set (Key D)) (n : ℕ), x.isDigit.toNat ≤ n →
    (P ∩ T).Nonempty → (P \ T).Nonempty → (n - x.isDigit.toNat) + free (P ∩ T) + 1 ≤ n + free P := by
  cases x with
  | name E => exact .inl ⟨E, rfl⟩
  | digit t I =>
    refine .inr ⟨{d | d t ∈ I}, fun _ _ => rfl, fun P n hn _ _ => ?_⟩
    have := free_mono (Set.inter_subset_left (s := P) (t := {d | d t ∈ I}))
    simp only [Move.isDigit, Bool.toNat_true] at hn ⊢; omega
  | check I hI =>
    refine .inr ⟨{d | ∀ t, d t ∈ I t}, fun _ _ => rfl, fun P n _ h1 h2 => ?_⟩
    have := free_lt hI h1 h2
    simp only [Move.isDigit, Bool.toNat_false]; omega

section Steps
variable {α : Type} {x : Move D} {T : Set (Key D)} {s : Log D} {d : Key D} (k : Bool → Prog (Move D) (fun _ => Bool) α)
theorem law_name (E : Set (Key D)) : lawWith (host d) (.ask (.name E) k) s = lawWith (host d) (k false) (note s E) :=
  PMF.pure_bind _ _
theorem law_pass (hx : Tests x T) (hs : false ∉ s.verdicts) (hd : d ∈ T) :
    lawWith (host d) (.ask x k) s = lawWith (host d) (k true) (push s true) := by
  show (host d x s).bind _ = _
  rw [hx, PMF.pure_bind, Log.test, if_neg hs, decide_eq_true hd]; rfl
theorem law_fail (hx : Tests x T) (hs : false ∉ s.verdicts) (hd : d ∉ T) :
    lawWith (host d) (.ask x k) s = lawWith (host d) (k false) (push s false) := by
  show (host d x s).bind _ = _
  rw [hx, PMF.pure_bind, Log.test, if_neg hs, decide_eq_false hd]; rfl
theorem push_open (hs : false ∉ s.verdicts) : false ∉ (push s true).verdicts := by simpa [push] using hs
theorem push_shut : false ∈ (push s false).verdicts := by simp [push]
theorem host_shut (hs : false ∈ s.verdicts) (d' : Key D) (x : Move D) :
    host d x s = host d' x s ∧ ∀ r ∈ (host d x s).support, false ∈ r.2.verdicts ∧ r.2.early = s.early := by
  cases x <;> refine ⟨by simp only [host, Log.test, if_pos hs], fun r hr => ?_⟩ <;>
    simp only [host, Log.test, if_pos hs] at hr <;> rw [(PMF.mem_support_pure_iff _ _).1 hr] <;> exact ⟨hs, rfl⟩
/-- After a failure the run does not read the key. -/
theorem law_shut (A : Prog (Move D) (fun _ => Bool) α) (hs : false ∈ s.verdicts) (d d' : Key D) :
    lawWith (host d) A s = lawWith (host d') A s :=
  lawWith_congr (Inv := fun s => false ∈ s.verdicts) (fun x _ h => (host_shut h d' x).1)
    (fun x _ h r hr => ((host_shut h d' x).2 r hr).1) A hs
theorem early_shut (A : Prog (Move D) (fun _ => Bool) α) (hs : false ∈ s.verdicts) :
    ∀ r ∈ (lawWith (host d) A s).support, r.2.early = s.early := fun r hr =>
  (lawWith_inv (Inv := fun u => false ∈ u.verdicts ∧ u.early = s.early)
    (fun x _ h r hr => ⟨((host_shut h.1 d x).2 r hr).1, ((host_shut h.1 d x).2 r hr).2.trans h.2⟩) A ⟨hs, rfl⟩ r hr).2
theorem law_sure (A : Prog (Move D) (fun _ => Bool) α) (hA : NoDraw A) (s : Log D) :
    ∃ r, lawWith (host d) A s = PMF.pure r := by
  induction A generalizing s with
  | ret a => exact ⟨_, rfl⟩
  | draw p k ih => exact hA.elim
  | ask x k ih =>
    have : ∃ y, host d x s = PMF.pure y := by cases x <;> exact ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := this
    obtain ⟨r, hr⟩ := ih y.1 (hA _) y.2
    exact ⟨r, by show (host d x s).bind _ = _; rw [hy, PMF.pure_bind, hr]⟩
end Steps

/-! ## The count -/
/-- The ends of the runs under the keys of `P`. -/
def ends (A : Adversary D) (s : Log D) (P : Set (Key D)) : Set (Unit × Log D) :=
  {r | ∃ d ∈ P, r ∈ (lawWith (host d) A s).support}

theorem ends_shut (A : Adversary D) (hA : NoDraw A) {s : Log D} (hs : false ∈ s.verdicts) (P : Set (Key D)) :
    (ends A s P).encard ≤ 1 := by
  rw [Set.encard_le_one_iff_subsingleton]
  rintro r ⟨d, -, hr⟩ r' ⟨d', -, hr'⟩
  obtain ⟨y, hy⟩ := law_sure (d := d) A hA s
  rw [law_shut A hs d' d, hy, PMF.mem_support_pure_iff] at hr'
  rw [hy, PMF.mem_support_pure_iff] at hr
  exact hr.trans hr'.symm

theorem ends_le (A : Adversary D) (hA : NoDraw A) {s : Log D} (hs : false ∉ s.verdicts) (P : Set (Key D)) {n : ℕ}
    (hn : A.Calls Move.isDigit n) : (ends A s P).encard ≤ (n + free P + 1 : ℕ) := by
  induction A generalizing s P n with
  | ret a =>
    refine le_trans (Set.encard_le_one_iff_subsingleton.2 ?_) (by exact_mod_cast Nat.le_add_left 1 _)
    rintro r ⟨_, -, hr⟩ r' ⟨_, -, hr'⟩
    exact ((PMF.mem_support_pure_iff _ _).1 hr).trans ((PMF.mem_support_pure_iff _ _).1 hr').symm
  | draw p k ih => exact hA.elim
  | ask x k ih =>
    obtain ⟨E, rfl⟩ | ⟨T, hx, hc⟩ := move_cases x
    · have : ends (.ask (.name E) k) s P = ends (k false) (note s E) P := by simp only [ends, law_name]
      rw [this]; exact ih false (hA _) (s := note s E) hs P (hn.2 _)
    · have e : ends (.ask x k) s P ⊆ ends (k true) (push s true) (P ∩ T) ∪ ends (k false) (push s false) (P \ T) := by
        rintro r ⟨d, hd, hr⟩
        by_cases h : d ∈ T
        · exact .inl ⟨d, ⟨hd, h⟩, law_pass k hx hs h ▸ hr⟩
        · exact .inr ⟨d, ⟨hd, h⟩, law_fail k hx hs h ▸ hr⟩
      have h1 := ih true (hA _) (push_open hs) (P ∩ T) (hn.2 _)
      have h2 := ends_shut (k false) (hA _) (push_shut (s := s)) (P \ T)
      have hm := free_mono (Set.inter_subset_left (s := P) (t := T))
      refine (Set.encard_le_encard e).trans ?_
      obtain h | h := (P ∩ T).eq_empty_or_nonempty
      · rw [h, show ends (k true) (push s true) ∅ = ∅ by simp [ends], Set.empty_union]
        exact h2.trans (by exact_mod_cast Nat.le_add_left 1 _)
      obtain h' | h' := (P \ T).eq_empty_or_nonempty
      · rw [h', show ends (k false) (push s false) ∅ = ∅ by simp [ends], Set.union_empty]
        exact h1.trans (by exact_mod_cast (by omega))
      · refine (Set.encard_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
        exact_mod_cast Nat.add_le_add_right (hc P n hn.1 h h') 1

theorem prefix_run (d : Key D) (A : Adversary D) (s : Log D) :
    ∀ r ∈ (lawWith (host d) A s).support, s.verdicts <+: r.2.verdicts :=
  lawWith_inv (Inv := fun u : Log D => s.verdicts <+: u.verdicts) (fun x u h r hr => by
    cases x <;> simp only [host, Log.test] at hr <;> rw [(PMF.mem_support_pure_iff _ _).1 hr] <;> (try split_ifs) <;>
      first | exact h | exact h.trans (List.prefix_append _ _)) A List.prefix_rfl
theorem verdicts_shut (d : Key D) (A : Adversary D) {s : Log D} (hs : false ∈ s.verdicts) :
    ∀ r ∈ (lawWith (host d) A s).support, r.2.verdicts = s.verdicts :=
  lawWith_inv (Inv := fun u : Log D => u.verdicts = s.verdicts) (fun x u h r hr => by
    have hu : false ∈ u.verdicts := h ▸ hs
    cases x <;> simp only [host, Log.test, if_pos hu] at hr <;> rw [(PMF.mem_support_pure_iff _ _).1 hr] <;> exact h) A rfl

/-- Two runs with the same verdicts end alike. -/
theorem ends_eq (A : Adversary D) (hA : NoDraw A) {s : Log D} (hs : false ∉ s.verdicts) {d d' : Key D} {r r' : Unit × Log D}
    (hr : r ∈ (lawWith (host d) A s).support) (hr' : r' ∈ (lawWith (host d') A s).support)
    (e : r.2.verdicts = r'.2.verdicts) : r = r' := by
  induction A generalizing s with
  | ret a => exact ((PMF.mem_support_pure_iff _ _).1 hr).trans ((PMF.mem_support_pure_iff _ _).1 hr').symm
  | draw p k ih => exact hA.elim
  | ask x k ih =>
    obtain ⟨E, rfl⟩ | ⟨T, hx, -⟩ := move_cases x
    · rw [law_name] at hr hr'; exact ih false (hA _) (s := note s E) hs hr hr'
    have mixed : ∀ {d d' : Key D} {r r' : Unit × Log D}, r ∈ (lawWith (host d) (k true) (push s true)).support →
        r' ∈ (lawWith (host d') (k false) (push s false)).support → r.2.verdicts ≠ r'.2.verdicts := fun hr hr' e => by
      have h := prefix_run _ _ _ _ hr
      rw [e, verdicts_shut _ _ push_shut _ hr'] at h
      simp [push] at h
    by_cases h : d ∈ T <;> by_cases h' : d' ∈ T
    · rw [law_pass k hx hs h] at hr; rw [law_pass k hx hs h'] at hr'; exact ih true (hA _) (push_open hs) hr hr'
    · rw [law_pass k hx hs h] at hr; rw [law_fail k hx hs h'] at hr'; exact (mixed hr hr' e).elim
    · rw [law_fail k hx hs h] at hr; rw [law_pass k hx hs h'] at hr'; exact (mixed hr' hr e.symm).elim
    · rw [law_fail k hx hs h] at hr; rw [law_fail k hx hs h'] at hr'
      exact Set.encard_le_one_iff_subsingleton.1 (ends_shut (k false) (hA _) push_shut Set.univ) ⟨d, trivial, hr⟩
        ⟨d', trivial, hr'⟩

theorem paths : Paths := fun m n D A hn hA => by
  have : {s | ∃ d, s ∈ (run A d).support} = Prod.snd '' ends A {} Set.univ := by
    ext s; simp only [run, PMF.mem_support_map_iff, ends, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨d, r, hr, e⟩ => ⟨r, ⟨d, hr⟩, e⟩, fun ⟨r, ⟨d, hr⟩, e⟩ => ⟨d, r, hr, e⟩⟩
  rw [this]
  refine ⟨(Set.encard_image_le _ _).trans ((ends_le A hA (by simp) _ hn).trans ?_), ?_⟩
  · exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (free_le _) n) 1
  · rintro _ ⟨r, ⟨d, -, hr⟩, rfl⟩ _ ⟨r', ⟨d', -, hr'⟩, rfl⟩ e
    rw [ends_eq A hA (by simp) hr hr' e]

/-! ## Events -/
section Events
variable [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] (f : Log D → Set (Key D))
/-- The chance that the key lies in `P` and in the set `f` of the last log. -/
def hit (A : Adversary D) (s : Log D) (P : Set (Key D)) : ℝ≥0∞ :=
  mean (unif (Key D)) fun d => ind (d ∈ P) * mean (lawWith (host d) A s) fun r => ind (d ∈ f r.2)
/-- Each run under a key of `P` ends on a set of share at most `ε`. -/
def Cap (ε : ℝ≥0∞) (A : Adversary D) (s : Log D) (P : Set (Key D)) : Prop :=
  ∀ d ∈ P, ∀ r ∈ (lawWith (host d) A s).support, share (f r.2) ≤ ε

theorem share_eq (E : Set (Key D)) : share E = mean (unif (Key D)) fun d => ind (d ∈ E) := chance_eq _ _
theorem share_mono {E E' : Set (Key D)} (h : E ⊆ E') : share E ≤ share E' := chance_mono _ h
theorem share_split (E P : Set (Key D)) : share (P ∩ E) + share (E \ P) = share E := by
  simp only [share_eq, ← mean_add]
  refine congrArg _ (funext fun d => ?_)
  by_cases h : d ∈ P <;> by_cases h' : d ∈ E <;> simp [h, h']
theorem hit_empty (A : Adversary D) (s : Log D) : hit f A s ∅ = 0 := by simp [hit]
theorem hit_ret (s : Log D) (P : Set (Key D)) : hit f (.ret ()) s P = share (P ∩ f s) := by
  simp only [hit, share_eq, lawWith, mean_pure, ← ind_and]; rfl
theorem hit_draw {β : Type} (p : PMF β) (k : β → Adversary D) (s : Log D) (P : Set (Key D)) :
    hit f (.draw p k) s P = mean p fun b => hit f (k b) s P := by
  simp only [hit, lawWith, mean_bind, ← mean_mul]; exact mean_comm _ _ _
theorem hit_name (E : Set (Key D)) (k : Bool → Adversary D) (s : Log D) (P : Set (Key D)) :
    hit f (.ask (.name E) k) s P = hit f (k false) (note s E) P := by simp only [hit, law_name]
theorem hit_test {x : Move D} {T : Set (Key D)} (hx : Tests x T) (k : Bool → Adversary D) {s : Log D}
    (hs : false ∉ s.verdicts) (P : Set (Key D)) :
    hit f (.ask x k) s P = hit f (k true) (push s true) (P ∩ T) + hit f (k false) (push s false) (P \ T) := by
  simp only [hit, ← mean_add]
  refine congrArg _ (funext fun d => ?_)
  by_cases h : d ∈ T
  · rw [law_pass k hx hs h]; simp [h]
  · rw [law_fail k hx hs h]; simp [h]
variable {f} {ε : ℝ≥0∞}
theorem Cap.draw {β : Type} {p : PMF β} {k : β → Adversary D} {s : Log D} {P : Set (Key D)} (h : Cap f ε (.draw p k) s P)
    {b : β} (hb : b ∈ p.support) : Cap f ε (k b) s P :=
  fun d hd r hr => h d hd r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)
theorem Cap.name {E : Set (Key D)} {k : Bool → Adversary D} {s : Log D} {P : Set (Key D)}
    (h : Cap f ε (.ask (.name E) k) s P) : Cap f ε (k false) (note s E) P := fun d hd r hr => h d hd r (law_name k E ▸ hr)
theorem Cap.pass {x : Move D} {T : Set (Key D)} (hx : Tests x T) {k : Bool → Adversary D} {s : Log D}
    (hs : false ∉ s.verdicts) {P : Set (Key D)} (h : Cap f ε (.ask x k) s P) : Cap f ε (k true) (push s true) (P ∩ T) :=
  fun d hd r hr => h d hd.1 r (law_pass k hx hs hd.2 ▸ hr)
theorem Cap.fail {x : Move D} {T : Set (Key D)} (hx : Tests x T) {k : Bool → Adversary D} {s : Log D}
    (hs : false ∉ s.verdicts) {P : Set (Key D)} (h : Cap f ε (.ask x k) s P) : Cap f ε (k false) (push s false) (P \ T) :=
  fun d hd r hr => h d hd.1 r (law_fail k hx hs hd.2 ▸ hr)

/-- One path after a failure costs `ε`. -/
theorem hit_shut {A : Adversary D} {s : Log D} (hs : false ∈ s.verdicts) {P : Set (Key D)} (h : Cap f ε A s P) :
    hit f A s P ≤ ε := by
  obtain rfl | ⟨d₀, hd₀⟩ := P.eq_empty_or_nonempty
  · rw [hit_empty]; exact zero_le
  calc hit f A s P ≤ mean (unif (Key D)) fun d => mean (lawWith (host d₀) A s) fun r => ind (d ∈ f r.2) :=
        mean_mono _ fun d _ => by rw [law_shut A hs d d₀]; exact mul_le_of_le_one_left' (ind_le_one _)
    _ ≤ ε := by rw [mean_comm]; exact mean_le _ fun r hr => (share_eq _).ge.trans (h d₀ hd₀ r hr)

theorem hit_le (A : Adversary D) {s : Log D} (hs : false ∉ s.verdicts) {P : Set (Key D)} {n : ℕ}
    (hn : A.Calls Move.isDigit n) (h : Cap f ε A s P) : hit f A s P ≤ (n + free P + 1 : ℕ) * ε := by
  have one : ∀ j : ℕ, ε ≤ (j + 1 : ℕ) * ε := fun j => le_mul_of_one_le_left' (by exact_mod_cast Nat.le_add_left 1 j)
  induction A generalizing s P n with
  | ret a =>
    obtain rfl | ⟨d₀, hd₀⟩ := P.eq_empty_or_nonempty
    · rw [hit_empty]; exact zero_le
    rw [hit_ret]
    exact (share_mono Set.inter_subset_right).trans ((h d₀ hd₀ ((), s) (by simp [lawWith])).trans (one _))
  | draw p k ih => rw [hit_draw]; exact mean_le _ fun b hb => ih b hs (hn b) (h.draw hb)
  | ask x k ih =>
    obtain ⟨E, rfl⟩ | ⟨T, hx, hc⟩ := move_cases x
    · rw [hit_name]; exact ih false (s := note s E) hs (hn.2 _) h.name
    · have h1 := ih true (push_open hs) (hn.2 _) (h.pass hx hs)
      have h2 := hit_shut push_shut (h.fail hx hs)
      have hm := free_mono (Set.inter_subset_left (s := P) (t := T))
      rw [hit_test f hx k hs]
      obtain e | e := (P ∩ T).eq_empty_or_nonempty
      · rw [e, hit_empty, zero_add]; exact h2.trans (one _)
      obtain e' | e' := (P \ T).eq_empty_or_nonempty
      · rw [e', hit_empty, add_zero]
        exact h1.trans (mul_le_mul_left (by exact_mod_cast (by omega)) _)
      · refine (add_le_add h1 h2).trans ?_
        rw [← add_one_mul]
        exact mul_le_mul_left (by exact_mod_cast Nat.add_le_add_right (hc P n hn.1 e e') 1) _

theorem early_le (A : Adversary D) {s : Log D} (hs : false ∉ s.verdicts) {P : Set (Key D)} (hP : P.Nonempty)
    (h : Cap Log.early ε A s P) : hit Log.early A s P + share (s.early \ P) ≤ ε := by
  induction A generalizing s P with
  | ret a =>
    obtain ⟨d₀, hd₀⟩ := hP
    rw [hit_ret, share_split]; exact h d₀ hd₀ ((), s) (by simp [lawWith])
  | draw p k ih => rw [hit_draw, ← mean_add_const]; exact mean_le _ fun b hb => ih b hs hP (h.draw hb)
  | ask x k ih =>
    obtain ⟨E, rfl⟩ | ⟨T, hx, -⟩ := move_cases x
    · rw [hit_name]
      refine le_trans (add_le_add_right (share_mono (Set.sdiff_subset_sdiff_left ?_)) _) (ih false (s := note s E) hs hP h.name)
      simp only [note, if_neg hs]; exact Set.subset_union_left
    · have h2 : hit Log.early (k false) (push s false) (P \ T) = share ((P \ T) ∩ s.early) := by
        simp only [hit, share_eq]
        refine congrArg _ (funext fun d => ?_)
        rw [mean_congr _ (g' := fun _ => ind (d ∈ s.early)) fun r hr => by rw [early_shut _ push_shut r hr]; rfl,
          mean_const, ← ind_and]; rfl
      have h3 : share ((P \ T) ∩ s.early) + share (s.early \ P) = share (s.early \ (P ∩ T)) := by
        rw [← share_split (s.early \ (P ∩ T)) P]
        congr 2 <;> ext d <;> simp only [Set.mem_inter_iff, Set.mem_sdiff] <;> tauto
      rw [hit_test _ hx k hs, h2, add_assoc, h3]
      obtain e | e := (P ∩ T).eq_empty_or_nonempty
      · obtain ⟨d₀, hd₀⟩ := hP
        have hT : d₀ ∉ T := fun hT => (e ▸ (⟨hd₀, hT⟩ : d₀ ∈ P ∩ T) : d₀ ∈ (∅ : Set (Key D)))
        obtain ⟨r, hr⟩ := (lawWith (host d₀) (k false) (push s false)).support_nonempty
        have := h.fail hx hs d₀ ⟨hd₀, hT⟩ r hr
        rw [early_shut _ push_shut r hr] at this
        rw [e, hit_empty, zero_add, Set.sdiff_empty]; exact this
      · exact ih true (push_open hs) e (h.pass hx hs)

theorem chance_game (f : Log D → Set (Key D)) (A : Adversary D) :
    chance (game A) (fun r => r.1 ∈ f r.2) = hit f A {} Set.univ := by
  simp only [chance_eq, game, run, hit, mean_bind, mean_map, Set.mem_univ, ind_true, one_mul]
theorem cap_of_run {A : Adversary D} (h : ∀ d, ∀ s ∈ (run A d).support, share (f s) ≤ ε) : Cap f ε A {} Set.univ :=
  fun d _ r hr => h d r.2 ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
end Events

theorem isMove : IsMove := fun F K V B _ _ _ _ _ _ m s T ω y τ S => by
  refine ⟨fun t => ?_, fun _ _ => rfl⟩
  by_cases h : (T t).Fits ω y
  · by_cases h0 : ∀ r, 0 = τ t r - comb ω (T t).M r
    · refine .inl (Set.eq_univ_of_forall fun d => ((T t).passes_iff ω y _ _).2 fun r => ?_)
      rw [((T t).fits_iff ω y).1 h r, zero_smul]; exact h0 r
    · refine .inr fun d hd _ _ => (h0 fun r => ?_).elim
      rw [← ((T t).passes_iff ω y _ _).1 hd r, ((T t).fits_iff ω y).1 h r, zero_smul]
  · exact .inr fun d hd d' hd' => Subtype.ext (((T t).eq_digit ω y _ h hd).trans ((T t).eq_digit ω y _ h hd').symm)

theorem named : Named := fun m n D _ _ A ε hn h => by
  rw [chance_game]
  refine (hit_le A (by simp) hn (cap_of_run h)).trans (mul_le_mul_left ?_ _)
  exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (free_le _) n) 1

theorem early : Early := fun m D _ _ A ε h => by
  rw [chance_game]
  exact le_self_add.trans (early_le A (by simp) Set.univ_nonempty (cap_of_run h))

theorem card_bytes : (Fintype.card (Key fun _ : Fin 32 => Fin 256) : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card (Key fun _ : Fin 32 => Fin 256) = 256 ^ 32 := by simp
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

theorem linkKey : LinkKey := fun A Q hn h => by
  refine (named 32 32 _ A (Q / 2 ^ 256) hn fun d s hs => ?_).trans (le_of_eq ?_)
  · rw [← card_bytes]; exact share_le (h d s hs)
  · rw [mul_div_assoc]; norm_num

end LastingTransfers.Proof
