import ExactSeeds.SlotBatch.Proof.Joined.ClashValue
/-! # New names, digests and salts seldom meet old values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
namespace Clash
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine SeedEngine.Setting
open LowerBounds.Exact (law Plain law_bind law_map law_pure law_ret law_draw law_sample)
open Prep (preparing)
open scoped ENNReal

theorem law_serve {Q α σ : Type} {R : Q → Type} (k : (x : Q) → σ → Plain (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve k s) = lawWith (fun x s => law (k x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw l k ih => exact (law_draw _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact (law_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {N m : ℕ} {d : J.Desk h} {φ : Flags J}
  {want : Option J.E.Dg} (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop)

theorem note_known {s : J.E.Func} {rid : J.E.Dg} {B : J.E.Record} (k : s.records rid ≠ none) (x : J.E.Dg)
    (e : (s.note rid B).records x ≠ none) : s.records x ≠ none := by
  by_cases q : x = rid
  · exact q ▸ k
  · simpa [Func.note, update_of_ne q] using e
/-- The calls of the adversary with no call of the oracle and no draw add no record. -/
theorem prep_pure (c : Prep.Ask J.E (J.ρ h)) (hc : ∀ z, c ≠ .hash z) (hd : ∀ r z n g, c ≠ .draw r z n g)
    (s : Prep.State J.E (J.ρ h)) : ∃ a s', preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) c s = pure (a, s', s.2) ∧
      ∀ x, s'.records x ≠ none → s.1.records x ≠ none := by
  obtain ⟨s, v⟩ := s
  cases c with
  | hash z => exact absurd rfl (hc z)
  | draw => exact absurd rfl (hd _ _ _ _)
  | fix k => exact ⟨_, _, rfl, fun _ => id⟩
  | points => exact ⟨_, _, rfl, fun _ => id⟩
  | look => exact ⟨_, _, rfl, fun _ => id⟩
  | go i n =>
    refine ⟨_, _, rfl, fun x => ?_⟩
    dsimp only
    repeat' first | exact id | split
  | take i n =>
    refine ⟨_, _, rfl, fun x => ?_⟩
    dsimp only
    repeat' first | exact id | split
  | spoil rid =>
    simp only [preparing]
    split
    · rename_i e _
      split
      exacts [⟨_, _, rfl, note_known (by simp [e])⟩, ⟨_, _, rfl, fun _ => id⟩]
    · exact ⟨_, _, rfl, fun _ => id⟩
  | judge i n o =>
    refine ⟨_, _, rfl, fun x => ?_⟩
    dsimp only
    split
    · split
      · rename_i e _
        split
        exacts [note_known (by simp [e]) x, id]
      · exact id
    all_goals exact id

attribute [local irreducible] value
/-- A result with no call of the oracle. -/
theorem low_pure {c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)} {a : Two (User.Ans J.E) Prep.Ask.Ans c} {s : Prep.State J.E (J.ρ h)} {n : ℕ}
    {p : Prog J.E.Hash (Hash.Ans J.E) _} (e : p = pure (a, s)) (u : drawn c a = none) (l : pend s ≤ pend d.state) :
    mean (law (run ends d p)) (fun y => value N (y.2, φ.low want c d y.1 y.2) (m - n)) ≤ value N (d, φ) m := by
  subst e
  have e : run ends d (pure (a, s)) = pure (a, { d with state := s }) := rfl
  rw [e, law_pure, mean_pure]
  exact low_still rfl rfl u (by dsimp only; omega)

theorem low_user (c : J.E.User) (l : lowCost (h := h) (.inl c) ≤ m) :
    mean (law (base (truth J h) ends want (.inl c) d))
      (fun y => value N (y.2, φ.low want (.inl c) d y.1 y.2) (m - lowCost (h := h) (.inl c))) ≤ value N (d, φ) m := by
  have e : base (truth J h) ends want (.inl c) d = run ends d ((fun a => (a.1, a.2, d.state.2)) <$> user J.X c d.state.1) := rfl
  rw [e]
  cases c with
  | draw i =>
    rw [user]
    split
    swap
    · exact low_pure (c := .inl (.draw i)) (a := none) (s := d.state) ends rfl rfl le_rfl
    let f (a : J.E.Dg) : J.Desk h := { d with state := ({ d.state.1 with
      count := update d.state.1.count i (d.state.1.count i + 1), salt := update d.state.1.salt i (some a)
      stood := update d.state.1.stood i d.state.1.store }, d.state.2) }
    refine le_of_eq_of_le (b := mean (law (sample (unif J.E.Dg) >>= fun a => pure (some a, f a))) _) rfl ?_
    simp only [law_bind, law_sample, mean_bind, law_pure, mean_pure]
    have l : 1 ≤ m := l
    refine value_risky _ (fun a => (f a, φ.low want (.inl (.draw i)) d (some a) (f a))) (· ∈ φ.salts) (fun a _ => ?_)
      (fun a _ => ?_) (fun a _ k => ?_) fun k => rare_set _ ?_
    · have := card_union_le φ.salts {a}
      show #(used (f a)) + #(φ.salts ∪ {a}) + 2 * pend d.state + 2 * (m - 1) ≤ #(used d) + #φ.salts + 2 * pend d.state + 2 * m
      rw [used_same (d := d) (d' := f a) rfl rfl]
      simp only [card_singleton] at this
      omega
    · show pend d.state + (m - 1) + 1 ≤ pend d.state + m
      omega
    · rcases k with k | ⟨_, _, _, e, e', _⟩ | ⟨_, _, e, e', _⟩ | ⟨_, e, k⟩
      · exact .inl k
      · cases e.symm.trans e'
      · cases e.symm.trans e'
      · cases e; exact .inr k
    · simp only [weight] at k; omega
  | start i x priv =>
    rw [user]
    split
    · exact low_pure (c := .inl (.start i x priv)) (a := none) (s := d.state) ends rfl rfl le_rfl
    split
    swap
    · exact low_pure (c := .inl (.start i x priv)) (a := none) (s := d.state) ends rfl rfl le_rfl
    refine low_hash (c := .inl (.start i x priv)) ends (.name x) _ 1 (fun _ => rfl) (fun rid => pend_new rid (fun y q => ?_) rfl) l
    dsimp only
    split
    · simp [Func.note, update_of_ne q]
    · rfl
  | store k j v y => exact low_pure (c := .inl (.store k j v y)) ends rfl rfl le_rfl
  | give i n y => exact low_pure (c := .inl (.give i n y)) ends rfl rfl le_rfl
  | result i n => exact low_pure (c := .inl (.result i n)) ends rfl rfl le_rfl
  | peek i n late => exact low_pure (c := .inl (.peek i n late)) ends rfl rfl le_rfl

theorem low_draw (rid : J.E.Dg) (z : (J.ρ h).Z) (named : ℕ → Vec 6 ℤ) (gives : Part → ℕ → Prop) :
    mean (law (base (truth J h) ends want (.inr (.draw rid z named gives)) d))
      (fun y => value N (y.2, φ.low want (.inr (.draw rid z named gives)) d y.1 y.2) m) ≤ value N (d, φ) m := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  have still := low_still (N := N) (m := m) (m' := m) (d := ⟨(s, v), T, o, w⟩) (φ := φ) (want := want)
    (c := .inr (.draw rid z named gives)) (a := ()) rfl rfl rfl le_rfl
  simp only [Setup.base]
  split
  swap
  · exact (congrArg (mean · _) (law_ret _)).le.trans ((mean_pure _ _).le.trans still)
  rename_i B hB
  split
  swap
  · exact (congrArg (mean · _) (law_ret _)).le.trans ((mean_pure _ _).le.trans still)
  rename_i ok
  let y : J.Offer h := ⟨rid, z, named⟩
  let p : Plain J.E.Dg := (want.filter (o · = some y)).elim ((truth J h).offer y) pure
  let q : PMF (J.E.Dg × Held (J.ρ h)) := (law p).bind fun g => (law ((truth J h).go g y B)).map (g, ·)
  let f (b : J.E.Dg × Held (J.ρ h)) : J.Desk h :=
    ⟨(s, update v rid (some (b.2, gives))), T, update o b.1 (some y), update w rid (some b.1)⟩
  have fewer (b) : pend (f b).state + 1 ≤ pend (s, v) := card_lt_card ⟨fun x => by
      by_cases e : x = rid
      · simp [f, e]
      · simp [f, update_of_ne e], fun k => by simpa [f] using k (show rid ∈ _ by simp [hB, ok.2.1])⟩
  have more (b) : #(used (f b)) ≤ #(used (⟨(s, v), T, o, w⟩ : J.Desk h)) + 1 :=
    (card_le_card (t := insert b.1 _) fun g => by
      rw [mem_insert, mem_used, mem_used]
      simp only [Used, f]
      rintro (k | ⟨x, k⟩)
      · exact .inr (.inl k)
      · by_cases e : x = rid
        · subst e; rw [update_self] at k; cases k; exact .inl rfl
        · rw [update_of_ne e] at k; exact .inr (.inr ⟨x, k⟩)).trans (card_insert_le _ _)
  refine le_of_eq_of_le (b := mean q fun b => value N (f b, φ.low want (.inr (.draw rid z named gives)) ⟨(s, v), T, o, w⟩ () (f b)) m) ?_
    (value_risky q (fun b => (f b, φ.low want (.inr (.draw rid z named gives)) ⟨(s, v), T, o, w⟩ () (f b))) (fun b => ¬ (want = some b.1 ∧ o b.1 = some y) ∧ b.1 ∈ used ⟨(s, v), T, o, w⟩) (fun b _ => ?_)
      (fun b _ => by have := fewer b; dsimp only; omega) (fun b _ k => ?_) fun k => ?_)
  · simp only [q, law_bind, mean_bind, mean_map, law_pure, mean_pure]; rfl
  · have := fewer b; have := more b
    simp only [weight, Flags.low, drawn, Option.toFinset_none, union_empty]
    omega
  · rcases k with k | ⟨_, _, _, e, e', _⟩ | ⟨x, g, e, e', k, u⟩ | ⟨_, e, _⟩
    · exact .inl k
    · cases e.symm.trans e'
    · by_cases t : x = rid
      · subst t
        simp only [f, update_self, Option.some.injEq] at e' k
        subst e'
        exact .inr ⟨by simpa only [update_self] using k, mem_used.2 u⟩
      · simp only [f, update_of_ne t] at e' e
        cases e.symm.trans e'
    · cases e
  · simp only [q, mean_bind, mean_map, mean_const]
    cases e : want.filter (o · = some y) with
    | some g =>
      obtain ⟨e₁, e₂⟩ := Option.filter_eq_some_iff.1 e
      simp only [p, e, Option.elim, law_pure, mean_pure]
      rw [ind_neg fun k => k.1 ⟨e₁, by simpa using e₂⟩]
      exact zero_le
    | none =>
      simp only [p, e, Option.elim, truth, law_sample]
      refine (mean_mono _ fun g _ => ind_mono And.right).trans (rare_set _ ?_)
      simp only [weight] at k; omega

theorem low_step (c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (σ : J.Desk h × Flags J) (m : ℕ) (l : lowCost c ≤ m) :
    mean (law (marked ends want c σ)) (fun r => value N r.2 (m - lowCost c)) ≤ value N σ m := by
  obtain ⟨d, φ⟩ := σ
  rw [marked, law_map, mean_map]
  have plain (c : Prep.Ask J.E (J.ρ h)) (hc : ∀ z, c ≠ .hash z) (hd : ∀ r z n g, c ≠ .draw r z n g) (s) (l : pend s ≤ pend d.state) :=
    let ⟨a, s', e, k⟩ := prep_pure c hc hd s
    low_pure (N := N) (m := m) (d := d) (φ := φ) (want := want) (c := .inr c) (n := lowCost (.inr c)) ends e rfl
      ((pend_mono (s := s) (s' := (s', s.2)) k fun _ => id).trans l)
  rcases c with c | c
  · exact low_user ends c l
  have other (c : Prep.Ask J.E (J.ρ h)) (hc : ∀ z, c ≠ .hash z) (hd : ∀ r z n g, c ≠ .draw r z n g)
      (e : base (truth J h) ends want (.inr c) d = run ends d (preparing J.matching J.π.reading J.D.batch J.D.A (J.ρ h) c d.state)) :
      mean (law (base (truth J h) ends want (.inr c) d))
        (fun y => value N (y.2, φ.low want (.inr c) d y.1 y.2) (m - lowCost (h := h) (.inr c))) ≤ value N (d, φ) m := by
    rw [e]; exact plain c hc hd _ le_rfl
  cases c with
  | hash z =>
    have e : base (truth J h) ends want (.inr (.hash z)) d = run ends d (.ask z fun v => .ret (v, d.state)) := rfl
    have e' : lowCost (h := h) (.inr (.hash z)) = (nc z).toNat + 0 := by simp [lowCost, lowStart, lowDraw, lowHash, ncAsk]
    rw [e, e']
    exact low_hash (c := .inr (.hash z)) ends z (·, d.state) 0 (fun _ => rfl) (fun _ => le_rfl) (e' ▸ l)
  | draw rid z named gives => exact low_draw ends rid z named gives
  | spoil rid =>
    by_cases k : ∃ B y, d.state.1.records rid = some B ∧ d.state.2 rid = some y ∧ B.first = none ∧ ¬ B.spoiled
    · obtain ⟨B, y, e, e', k⟩ := k
      have t : base (truth J h) ends want (.inr (.spoil rid)) d = run ends d (preparing J.matching J.π.reading J.D.batch J.D.A
          (J.ρ h) (.spoil rid) (d.state.1.note rid { B with car := B.car }, update d.state.2 rid (some y))) := by
        simp only [Setup.base, e, e', if_pos k]; rfl
      rw [t]
      refine plain (.spoil rid) nofun nofun _ (pend_mono (note_known (by simp [e])) fun x k => ?_)
      by_cases t : x = rid
      · simp [t] at k
      · simpa [update_of_ne t] using k
    · refine other _ nofun nofun ?_
      simp only [Setup.base]
      split
      · rename_i e e'
        rw [if_neg fun q => k ⟨_, _, e, e', q⟩]; rfl
      · rfl
  | _ => exact other _ (by intro z k; cases k) (by intro _ _ _ _ k; cases k) rfl

theorem value_mono (σ : J.Desk h × Flags J) (m m' : ℕ) (l : m' ≤ m) : value N σ m' ≤ value N σ m :=
  value_quiet (by omega) (by omega) id
theorem top_clash (φ : Flags J) (c : J.E.Call) (w w' : J.Inner h) :
    (φ.top c w w').clash = φ.clash ∧ (φ.top c w w').salts = φ.salts := by
  unfold Flags.top
  repeat' first | exact ⟨rfl, rfl⟩ | split | dsimp only
end Clash
open Clash Common Setup

theorem clashRare : ClashRare := fun Γ G J h α E n hn => by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n.batch.steps + n.batch.salts + n.batch.hashes := ⟨_, rfl⟩
  have run := mean_budget (h := (watched J h).answer) (V := fun σ m => value N (σ.1.desk, σ.2) m)
    (fun σ => value_mono _) (fun c (σ : J.Inner h × Flags J) m l => by
      show mean (LowerBounds.Exact.law (watch c σ)) _ ≤ _
      unfold watch
      rw [LowerBounds.Exact.law_map, law_serve]
      refine (mean_map _ _ _).le.trans ?_
      refine le_trans (mean_mono _ fun r _ => ?_)
        (mean_budget value_mono (low_step (N := N) _) (layers_spent c σ.1) (by cases c <;> exact l) (σ.1.desk, σ.2))
      simp only [value, Clash.weight, (top_clash ..).1, (top_clash ..).2]
      cases c <;> exact le_rfl) (spent_three hn.2.1 hn.2.2.1 hn.1 hN.ge) le_rfl (first J h)
  refine le_trans (mean_mono _ fun r _ => ?_) (run.trans ?_)
  · unfold value
    split
    exacts [le_self_add, le_top]
  · have z : Clash.weight (first J h).1.desk (first J h).2 = 0 ∧ pend (first J h).1.desk.state = 0 := by
      have u : used (first J h).1.desk = ∅ := by
        ext g; rw [mem_used]; simp [Used, first, Inner.start]
      have p : pend (first J h).1.desk.state = 0 := by simp [pend, first, Inner.start]
      exact ⟨by rw [Clash.weight, u, p]; rfl, p⟩
    have q : N ≤ n.offers + n.batch.steps + n.batch.salts := by rw [hN, Counts.offers]; omega
    rw [value, if_pos (by rw [z.1]; omega), z.2, ind_neg (by exact id), zero_add, zero_add, chance, ← mul_div_assoc,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
    gcongr
    rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    exact_mod_cast (by nlinarith : N * (2 * N) ≤ 3 * (n.offers + n.batch.steps + n.batch.salts) ^ 2)
end ExactSeeds.SlotBatch.Joined.Proof
