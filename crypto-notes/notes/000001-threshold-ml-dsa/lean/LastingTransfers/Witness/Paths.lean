import LastingTransfers.Proof.Paths
/-! # The count of paths is met, and it needs the end at the first failure

Both plays are against the key of a link: 32 bytes. -/
noncomputable section
namespace LastingTransfers.Witness
open Classical Common Function LastingTransfers.Proof
open scoped ENNReal

/-- The digits of the key of a link. -/
abbrev Byte : Fin 32 → Type := fun _ => Fin 256
/-- The check that fixes byte `t` to `v` and leaves the others free. -/
def fix (t : Fin 32) (v : Fin 256) : Move Byte := .check (fun t' => {a | t' = t → a = v}) fun t' => by
  by_cases h : t' = t
  · exact .inr fun a ha b hb => (ha h).trans (hb h).symm
  · exact .inl (Set.eq_univ_of_forall fun a e => (h e).elim)
theorem fix_tests (t : Fin 32) (v : Fin 256) : Tests (fix t v) {d | d t = v} := fun d s => by
  show PMF.pure (s.test (∀ t', t' = t → d t' = v)) = PMF.pure (s.test (d t = v))
  rw [propext (forall_eq (p := fun t' => d t' = v))]

/-! ## One guess on each path -/
/-- A test, the keys that pass it, and the key to name if it fails. -/
structure Probe where
  (move : Move Byte) (pass : Set (Key Byte)) (guess : Key Byte) (tests : Tests move pass)
/-- Asks the tests in turn. It names the guess beside the first test that fails, or `last` if all pass. -/
def probe (last : Key Byte) : List Probe → Adversary Byte
  | [] => .ask (.name {last}) fun _ => .ret ()
  | p :: l => .ask p.move fun b => cond b (probe last l) (.ask (.name {p.guess}) fun _ => .ret ())
/-- The key that `probe` names under the key `d`. -/
def pick (last d : Key Byte) : List Probe → Key Byte
  | [] => last
  | p :: l => if d ∈ p.pass then pick last d l else p.guess

theorem probe_run (last d : Key Byte) (l : List Probe) {s : Log Byte} (hs : false ∉ s.verdicts) :
    ∀ r ∈ (lawWith (host d) (probe last l) s).support, r.2.named = s.named ∪ {pick last d l} ∧
      r.2.early = if ∀ p ∈ l, d ∈ p.pass then s.early ∪ {last} else s.early := by
  induction l generalizing s with
  | nil =>
    intro r hr
    rw [probe, law_name] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    simp [note, pick, hs]
  | cons p l ih =>
    intro r hr
    by_cases h : d ∈ p.pass
    · rw [probe, law_pass _ p.tests hs h] at hr
      simpa [pick, h, push] using ih (push_open hs) r hr
    · rw [probe, law_fail _ p.tests hs h, cond_false, law_name] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      simp [note, pick, h, push]
theorem probe_plain (last : Key Byte) (l : List Probe) : NoDraw (probe last l) := by
  induction l with
  | nil => exact fun _ => trivial
  | cons p l ih => exact fun b => by cases b; exacts [fun _ => trivial, ih]
theorem probe_calls (last : Key Byte) (l : List Probe) :
    (probe last l).Calls Move.isDigit (l.map fun p => p.move.isDigit.toNat).sum := by
  induction l with
  | nil => exact ⟨le_rfl, fun _ => trivial⟩
  | cons p l ih =>
    refine ⟨by simp, fun b => ?_⟩
    cases b
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · simpa using ih
theorem pick_left {last d : Key Byte} {l : List Probe} (l' : List Probe) (h : ∀ p ∈ l, d ∉ p.pass → p.guess = d)
    (h' : ∃ p ∈ l, d ∉ p.pass) : pick last d (l ++ l') = d := by
  induction l with
  | nil => simp at h'
  | cons p l ih =>
    by_cases e : d ∈ p.pass
    · rw [List.cons_append, pick, if_pos e]
      obtain ⟨p', hp', e'⟩ := h'
      exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
        ⟨p', (List.mem_cons.1 hp').resolve_left (fun x => e' (x ▸ e)), e'⟩
    · rw [List.cons_append, pick, if_neg e]; exact h p List.mem_cons_self e
theorem pick_right {last d : Key Byte} {l : List Probe} (l' : List Probe) (h : ∀ p ∈ l, d ∈ p.pass) :
    pick last d (l ++ l') = pick last d l' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.cons_append, pick, if_pos (h p List.mem_cons_self)]; exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- The key whose bytes are all 1. -/
def ones : Key Byte := fun _ => 1
/-- The tests on trees: byte `t` is not 0. -/
def onTrees : List Probe := (List.finRange 32).map fun t => ⟨.digit t {0}ᶜ, {d | d t ≠ 0}, update ones t 0, fun _ _ => rfl⟩
/-- The checks: byte `t` is 1. -/
def onCalls : List Probe := (List.finRange 32).map fun t => ⟨fix t 1, {d | d t = 1}, update ones t 2, fix_tests t 1⟩
/-- The 65 keys that the play names rightly. -/
def won : Option (Fin 32 × Bool) → Key Byte
  | none => ones
  | some (t, b) => update ones t (cond b 0 2)

theorem off_ones {t t' : Fin 32} {a : Fin 256} (h : update ones t a t' ≠ 1) : t' = t := by
  by_contra e; exact h (update_of_ne e _ _)
theorem won_injective : Injective won := by
  have hb : ∀ b : Bool, (cond b 0 2 : Fin 256) ≠ 1 := by decide
  have hc : ∀ b b' : Bool, (cond b 0 2 : Fin 256) = cond b' 0 2 → b = b' := by decide
  rintro (_ | ⟨t, b⟩) (_ | ⟨t', b'⟩) h
  · rfl
  · exact (hb b' ((update_self t' _ ones).symm.trans (congrFun h t').symm)).elim
  · exact (hb b ((update_self t _ ones).symm.trans (congrFun h t))).elim
  · have e := (update_self t _ ones).symm.trans (congrFun h t)
    obtain rfl : t = t' := off_ones (e ▸ hb b)
    rw [hc b b' (e.trans (update_self ..))]
theorem pick_calls (i : Option (Fin 32)) : pick ones (won (i.map (·, false))) onCalls = won (i.map (·, false)) := by
  rw [← List.append_nil onCalls]
  obtain _ | t := i
  · rw [pick_right]
    · rfl
    · simp only [onCalls, List.mem_map]
      rintro _ ⟨t, -, rfl⟩; rfl
  · refine pick_left _ ?_ ⟨_, List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩,
      fun h => absurd ((update_self ..).symm.trans h) (by decide : (2 : Fin 256) ≠ 1)⟩
    simp only [onCalls, List.mem_map]
    rintro _ ⟨t', -, rfl⟩ h
    obtain rfl : t' = t := off_ones h
    rfl
theorem pick_won (i : Option (Fin 32 × Bool)) : pick ones (won i) (onTrees ++ onCalls) = won i := by
  have h10 : (1 : Fin 256) ≠ 0 := by decide
  obtain _ | ⟨t, _ | _⟩ := i
  · rw [pick_right]
    · exact pick_calls none
    · simp only [onTrees, List.mem_map]
      rintro _ ⟨t, -, rfl⟩; exact h10
  · rw [pick_right]
    · exact pick_calls (some t)
    · simp only [onTrees, List.mem_map]
      rintro _ ⟨t', -, rfl⟩ h
      obtain rfl : t' = t := off_ones (h ▸ h10.symm)
      exact absurd ((update_self ..).symm.trans h) (by decide : (2 : Fin 256) ≠ 0)
  · refine pick_left _ ?_ ⟨_, List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩, fun h => h (update_self ..)⟩
    simp only [onTrees, List.mem_map]
    rintro _ ⟨t', -, rfl⟩ h
    obtain rfl : t' = t := off_ones ((not_not.1 h : update ones t 0 t' = 0) ▸ h10.symm)
    rfl
theorem probe_log (last : Key Byte) (l : List Probe) : ∀ d, ∀ s ∈ (run (probe last l) d).support,
    s.named = {pick last d l} ∧ s.early = if ∀ p ∈ l, d ∈ p.pass then {last} else ∅ := fun d s hs => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  simpa only [Set.empty_union] using probe_run last d _ (s := {}) (by simp) r hr
theorem share_le_game (A : Adversary Byte) (f : Log Byte → Set (Key Byte)) (W : Set (Key Byte))
    (h : ∀ d ∈ W, ∀ s ∈ (run A d).support, d ∈ f s) : share W ≤ chance (game A) fun r => r.1 ∈ f r.2 := by
  simp only [chance_eq, game, share_eq, mean_bind, mean_map]
  refine mean_mono _ fun d _ => ?_
  by_cases e : d ∈ W
  · rw [ind_pos e]; exact le_mean _ fun s hs => (ind_pos (h d e s hs)).ge
  · rw [ind_neg e]; exact zero_le
theorem chance_range {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] {g : ι → α} (h : Injective g) :
    chance (unif α) (· ∈ Set.range g) = Fintype.card ι / (Fintype.card α : ℝ≥0∞) := by
  rw [chance_unif, ← Finset.card_univ (α := ι), ← Finset.card_image_of_injective _ h]
  congr 3; ext d; simp
theorem share_range {ι : Type} [Fintype ι] {g : ι → Key Byte} (h : Injective g) :
    share (Set.range g) = Fintype.card ι / 2 ^ 256 := by
  rw [share, chance_range h, card_bytes]

/-- **The count is met.** With 32 tests on trees, 32 checks and one named key in each run, a play with no draw has exactly 65
paths and hits with chance exactly `65 · 2^-256`. So the factor cannot be lowered in this game, where names after a failed
test on a tree count. For a link such a path has no output, and proofs/lasting-transfers.md notes that 33 would serve. Before any failure the
play hits with chance exactly `2^-256`. -/
theorem met : ∃ A : Adversary fun _ : Fin 32 => Fin 256, A.Calls Move.isDigit 32 ∧ NoDraw A ∧
    (∀ d, ∀ s ∈ (run A d).support, s.named.encard ≤ 1 ∧ s.early.encard ≤ 1) ∧
    {s | ∃ d, s ∈ (run A d).support}.encard = 65 ∧
    chance (game A) (fun r => r.1 ∈ r.2.named) = 65 / 2 ^ 256 ∧ chance (game A) (fun r => r.1 ∈ r.2.early) = 1 / 2 ^ 256 := by
  have hc : (probe ones (onTrees ++ onCalls)).Calls Move.isDigit 32 := by
    have := probe_calls ones (onTrees ++ onCalls)
    simpa [onTrees, onCalls, Function.comp_def, fix, Move.isDigit] using this
  have hr := probe_log ones (onTrees ++ onCalls)
  have h1 : ∀ d, ∀ s ∈ (run (probe ones (onTrees ++ onCalls)) d).support, s.named.encard ≤ 1 ∧ s.early.encard ≤ 1 :=
    fun d s hs => by rw [(hr d s hs).1, (hr d s hs).2]; split_ifs <;> simp
  have low := share_le_game (probe ones (onTrees ++ onCalls))
  refine ⟨_, hc, probe_plain _ _, h1, le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (paths 32 32 _ _ hc (probe_plain _ _)).1.trans (by norm_num)
  · refine le_trans ?_ (Set.encard_image_le Log.named _)
    have : (Set.range fun i => ({won i} : Set (Key Byte))).encard = 65 := by
      rw [← Set.image_univ, Injective.encard_image (fun _ _ h => won_injective (Set.singleton_injective h)), Set.encard_univ]
      simp
    rw [← this]
    refine Set.encard_le_encard ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨s, hs⟩ := (run (probe ones (onTrees ++ onCalls)) (won i)).support_nonempty
    exact ⟨s, ⟨_, hs⟩, by rw [(hr _ s hs).1, pick_won]⟩
  · simpa using linkKey _ 1 hc fun d s hs => by exact_mod_cast (h1 d s hs).1
  · refine le_trans (le_of_eq ?_) (low Log.named (Set.range won) ?_)
    · rw [share_range won_injective]; simp
    · rintro _ ⟨i, rfl⟩ s hs; rw [(hr _ s hs).1, pick_won]; rfl
  · refine early 32 _ _ _ fun d s hs => ?_
    rw [← card_bytes]; exact_mod_cast share_le (k := 1) (by exact_mod_cast (h1 d s hs).2)
  · refine le_trans (le_of_eq ?_) (low Log.early (Set.range fun _ : Unit => ones) ?_)
    · rw [share_range fun _ _ _ => rfl]; simp
    · rintro _ ⟨_, rfl⟩ s hs
      rw [(hr _ s hs).2, if_pos]
      · rfl
      · simp only [onTrees, onCalls, List.mem_append, List.mem_map]
        rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩); exacts [(by decide : (1 : Fin 256) ≠ 0), rfl]

/-- **Checks alone gain `m + 1`.** After 32 checks that fix one byte each, one named key hits with chance exactly `33 · 2^-256`. -/
theorem checksAlone : ∃ A : Adversary fun _ : Fin 32 => Fin 256, A.Calls Move.isDigit 0 ∧
    (∀ d, ∀ s ∈ (run A d).support, s.named.encard ≤ 1) ∧ chance (game A) (fun r => r.1 ∈ r.2.named) = 33 / 2 ^ 256 := by
  have hc : (probe ones onCalls).Calls Move.isDigit 0 := by
    simpa [onCalls, Function.comp_def, fix, Move.isDigit] using probe_calls ones onCalls
  have hr := probe_log ones onCalls
  have h1 : ∀ d, ∀ s ∈ (run (probe ones onCalls) d).support, s.named.encard ≤ 1 := fun d s hs => by rw [(hr d s hs).1]; simp
  refine ⟨_, hc, h1, le_antisymm ?_ ?_⟩
  · refine (named 32 0 _ _ (1 / 2 ^ 256) hc fun d s hs => ?_).trans (le_of_eq ?_)
    · rw [← card_bytes]; exact_mod_cast share_le (k := 1) (by exact_mod_cast h1 d s hs)
    · rw [mul_one_div]; norm_num
  · refine le_trans (le_of_eq ?_) (share_le_game _ Log.named (Set.range fun i : Option (Fin 32) => won (i.map (·, false))) ?_)
    · rw [share_range fun _ _ h => Option.map_injective (Prod.mk_left_injective false) (won_injective h)]; simp
    · rintro _ ⟨i, rfl⟩ s hs; rw [(hr _ s hs).1, pick_calls]; rfl

/-! ## With no end at the first failure -/
/-- The host of the statement, but it forgets each verdict, so that a failure ends nothing. -/
def forgets (d : Key Byte) (x : Move Byte) (s : Log Byte) : PMF (Bool × Log Byte) :=
  (host d x s).map fun r => (r.1, { r.2 with verdicts := [] })
/-- Tries each listed value of a byte, and names the keys that agree with all passes. -/
def search : List (Fin 32 × Fin 256) → Set (Key Byte) → Adversary Byte
  | [], E => .ask (.name E) fun _ => .ret ()
  | (t, v) :: l, E => .ask (fix t v) fun b => search l (cond b (E ∩ {d | d t = v}) E)

theorem search_run (d : Key Byte) (l : List (Fin 32 × Fin 256)) (E : Set (Key Byte)) :
    lawWith (forgets d) (search l E) {} = PMF.pure ((), note {} (E ∩ {d' | ∀ p ∈ l, d p.1 = p.2 → d' p.1 = p.2})) := by
  induction l generalizing E with
  | nil => simp [search, lawWith, forgets, host, note, PMF.pure_map, pure]
  | cons p l ih =>
    obtain ⟨t, v⟩ := p
    have : forgets d (fix t v) {} = PMF.pure (decide (d t = v), {}) := by
      rw [forgets, fix_tests, PMF.pure_map]; simp only [Log.test, List.not_mem_nil, if_false, Set.mem_ofPred_eq]; congr
    rw [search, lawWith, this, PMF.pure_bind, ih]
    congr 3; ext d'
    by_cases h : d t = v <;> simp [h, and_assoc]
theorem search_calls (l : List (Fin 32 × Fin 256)) (E : Set (Key Byte)) :
    (search l E).Calls Move.isDigit 0 ∧ (search l E).Calls (fun _ => true) (l.length + 1) := by
  induction l generalizing E with
  | nil => exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | cons p l ih => exact ⟨⟨le_rfl, fun _ => (ih _).1⟩, by simp, fun _ => (ih _).2⟩

/-- **Control: the first failure ends all tests.** If a failure ends nothing, 8,192 checks and no test on one digit find the
key: each run names one key, and it is the true one. -/
theorem noEnd : ∃ A : Adversary fun _ : Fin 32 => Fin 256, A.Calls Move.isDigit 0 ∧ A.Calls (fun _ => true) 8193 ∧
    ∀ d, ∀ r ∈ (lawWith (forgets d) A {}).support, r.2.named = {d} ∧ r.2.early = {d} := by
  refine ⟨search Finset.univ.toList Set.univ, (search_calls _ _).1, by simpa using (search_calls Finset.univ.toList _).2,
    fun d r hr => ?_⟩
  have : Set.univ ∩ {d' : Key Byte | ∀ p ∈ (Finset.univ : Finset (Fin 32 × Fin 256)).toList, d p.1 = p.2 → d' p.1 = p.2} =
      {d} := by
    ext d'
    simp only [Set.univ_inter, Finset.mem_toList, Finset.mem_univ, forall_const, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => funext fun t => h (t, d t) rfl, fun h p e => h ▸ e⟩
  rw [search_run, this, PMF.mem_support_pure_iff] at hr
  rw [hr]; simp [note]

end LastingTransfers.Witness
