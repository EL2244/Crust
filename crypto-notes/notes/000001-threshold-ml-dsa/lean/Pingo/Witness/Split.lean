import Pingo.Witness.Pinned
import Pingo.Calls.Statement

/-! # Pingo: the cap on attempts reads the lists of step 2

The count `a` takes the attempts of a pool once for each list of step 2 that a move hands to a signer. It does not read whether the
signer takes the list or whether another signer gets it. So lists alone can pass the cap of `2⁷²` while all other caps hold, and the
figures then say nothing about the adversary. The lists here are fixed before the run, so they are almost surely refused. -/
noncomputable section
namespace Pingo.Witness.Split
open Classical Finset Function Common Common.Threshold Pingo.Coin Pinned
variable {Γ : Family} {κ : Arith Γ} {α : Type}

/-- A party and the number of one of its runs. -/
abbrev Run (Γ : Family) := Party Γ × ℕ
/-- The command that starts a pool with the layout `L`. -/
def start (κ : Arith Γ) (L : Layout Γ) (r : Run Γ) : Move (whole κ) := .step r.1 r.2 (.inl (.other (some L)))
/-- The message that hands a run a list of step 2. -/
def give (κ : Arith Γ) (x : Run Γ × (Place Γ → Salt)) : Move (whole κ) := .step x.1.1 x.1.2 (.inr (.old (.coins x.2)))
/-- Starts the runs, hands out the lists, and ends with `out`. -/
def handing (κ : Arith Γ) (out : α) (L : Layout Γ) (runs : List (Run Γ)) (lists : List (Run Γ × (Place Γ → Salt))) :
    Adversary (whole κ) α := fun _ => plays out (runs.map (start κ L) ++ lists.map (give κ))

theorem gives (out : α) (L : Layout Γ) : ∀ (l : List (Run Γ × (Place Γ → Salt))) (s : Named Γ) (n : ℕ),
    (∀ x ∈ l, s.1 x.1.1 x.1.2 = some (.other (some L)) ∧ (L, x.2) ∉ s.2) → (l.map (·.2)).Nodup →
    Tallies (fun x s => (plainStep x).elim (0, s) (naming · s)) (plays (R := Move.Reply) out (l.map (give κ))) s n →
    l.length * (L.blocks.val * L.size) ≤ n
  | [], _, _, _, _, _ => by simp
  | x :: l, s, n, h, d, ⟨t, u⟩ => by
    obtain ⟨e, new⟩ := h x List.mem_cons_self
    have w : (plainStep (give κ x)).elim (0, s) (naming · s) = (L.blocks.val * L.size.val, s.1, insert (L, x.2) s.2) := by
      simp [plainStep, give, naming, Inbound.plain, e, new]
    rw [List.map_cons, List.nodup_cons] at d
    simp only [w] at t u
    have := gives out L l (s.1, insert (L, x.2) s.2) _ (fun y m => ⟨(h y (List.mem_cons_of_mem _ m)).1, ?_⟩) d.2 (u none)
    · rw [List.length_cons, add_mul, one_mul]; omega
    · rintro (c | c)
      · exact d.1 (List.mem_map.2 ⟨y, m, (Prod.mk.inj c).2⟩)
      · exact (h y (List.mem_cons_of_mem _ m)).2 c

theorem begins (out : α) (L : Layout Γ) (rest : List (Move (whole κ))) : ∀ (l : List (Run Γ)) (s : Named Γ) (n : ℕ),
    (∀ i k, s.1 i k = none ∨ s.1 i k = some (.other (some L))) →
    Tallies (fun x s => (plainStep x).elim (0, s) (naming · s)) (plays (R := Move.Reply) out (l.map (start κ L) ++ rest)) s n →
    ∃ c, (∀ r : Run Γ, r ∈ l ∨ s.1 r.1 r.2 = some (.other (some L)) → c r.1 r.2 = some (.other (some L))) ∧
      Tallies (fun x s => (plainStep x).elim (0, s) (naming · s)) (plays (R := Move.Reply) out rest) (c, s.2) n
  | [], s, _, _, t => ⟨s.1, fun _ h => h.resolve_left (by simp), t⟩
  | x :: l, s, n, h, ⟨_, u⟩ => by
    have w : (plainStep (start κ L x)).elim (0, s) (naming · s) =
        (0, fun i k => if i = x.1 ∧ k = x.2 then some (.other (some L)) else s.1 i k, s.2) := by
      simp only [plainStep, start, Sum.map_inl, id, Option.elim, naming, Prod.mk.injEq, true_and, and_true]
      funext i k
      by_cases a : i = x.1
      · subst a
        by_cases b : k = x.2
        · subst b; rcases h x.1 x.2 with e | e <;> simp [e]
        · split_ifs <;> simp_all
      · split_ifs <;> simp_all
    simp only [w] at u
    obtain ⟨c, hc, t⟩ := begins out L rest l _ _ (fun i k => by dsimp only; split_ifs; exacts [.inr rfl, h i k]) (u none)
    refine ⟨c, fun r m => hc r ?_, t⟩
    dsimp only
    rcases m with m | m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [.inr (by simp), .inl m]
    · exact .inr (by split_ifs; exacts [rfl, m])

/-- **Each list counts.** For lists that differ, each handed to a run that was started, the least count `a` is the number of lists times the
attempts of the layout. Here `v` shows that the set-up has a public output. -/
theorem each_list (κ : Arith Γ) (out : α) (v : (types Γ).Pub) (L : Layout Γ) (runs : List (Run Γ))
    (lists : List (Run Γ × (Place Γ → Salt))) (begun : ∀ x ∈ lists, x.1 ∈ runs) (differ : (lists.map (·.2)).Nodup) :
    (⟨0, runs.length + lists.length, runs.length, runs.length * (L.blocks.val * L.size), lists.length * (L.blocks.val * L.size), 0, 0⟩ : Budget).Covers
      (handing κ out L runs lists) ∧
    ∀ N : Budget, N.Covers (handing κ out L runs lists) → lists.length * (L.blocks.val * L.size) ≤ N.a := by
  have count (o : Move (whole κ) → Bool) (a b : Bool) (ha : ∀ r, o (start κ L r) = a) (hb : ∀ x, o (give κ x) = b) :
      (runs.map (start κ L) ++ lists.map (give κ)).countP o = a.toNat * runs.length + b.toNat * lists.length := by
    simp only [List.countP_append, List.countP_map, Function.comp_def, ha, hb]
    cases a <;> cases b <;> simp
  refine ⟨listed_covers out L (lists.map (·.2)).toFinset _ _ (fun _ _ M h => ?_) (fun _ _ y h => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun N h => ?_⟩
  · simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases (show Move.step _ _ _ = _ from e); rfl
  · simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, e⟩ | ⟨x, m, e⟩ <;> cases (show Move.step _ _ _ = _ from e)
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, m, rfl⟩)
  · rw [count _ false false (fun _ => rfl) fun _ => rfl]; simp
  · rw [count _ true true (fun _ => rfl) fun _ => rfl]; simp
  · rw [count _ true false (fun _ => rfl) fun _ => rfl]; simp
  · rw [count _ true false (fun _ => rfl) fun _ => rfl]; simp
  · rw [List.toFinset_card_of_nodup differ, List.length_map]
  · rw [count _ false false (fun _ => rfl) fun _ => rfl]; simp
  · rw [count _ false false (fun _ => rfl) fun _ => rfl]; simp
  · obtain ⟨c, hc, t⟩ := begins out L _ runs _ _ (fun _ _ => .inl rfl) (h (v, fun _ => none)).2.2.2.2.1
    exact gives out L lists _ _ (fun x m => ⟨hc _ (.inl (begun x m)), Set.notMem_empty _⟩) differ t

/-- Up to `2²⁵⁶` runs can each be paired with a list of their own. -/
theorem paired (j : Place Γ) (runs : List (Run Γ)) (few : runs.length ≤ 256 ^ 32) :
    ∃ lists : List (Run Γ × (Place Γ → Salt)), lists.map (·.1) = runs ∧ (lists.map (·.2)).Nodup := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Place Γ → Salt))) (n := runs.length) (by
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact few.trans (Nat.le_self_pow (Fintype.card_pos_iff.2 ⟨j⟩).ne' _))
  have e : X.toList.length = runs.length := by rw [length_toList, hX]
  exact ⟨runs.zip X.toList, List.map_fst_zip e.ge, by rw [List.map_snd_zip e.le]; exact X.nodup_toList⟩

/-- The adversary stays within all caps but the one on `a`, and no counts that it meets are within the caps. -/
def Outside (A : Adversary (whole κ) α) (a : ℕ) : Prop :=
  (∃ N : Budget, N.Covers A ∧ N.a = a ∧ ({ N with a := 0 } : Budget).relayed.Capped Γ.row.T Γ.row.active) ∧
  ∀ N : Budget, N.Covers A → a ≤ N.a ∧ ∀ h p, ¬ N.quiet.Capped h p ∧ ¬ N.relayed.Capped h p

/-- **A list for each signer.** On each row, for pools of 1,024 attempts, each of the `T` signers starts `2⁶²` runs, and each run gets one
list, its own. Then `a` is `T 2⁷²`. -/
theorem own_lists (row : Γ.row ∈ rows) (κ : Arith Γ) (out : α) (v : (types Γ).Pub) (L : Layout Γ) (size : L.blocks.val * L.size = 1024) :
    ∃ lists : List (Run Γ × (Place Γ → Salt)), (lists.map (·.1)).Nodup ∧
      (∀ r, r ∈ lists.map (·.1) ↔ (∃ j, L.S j = r.1) ∧ r.2 < 2 ^ 62) ∧
      Outside (handing κ out L (lists.map (·.1)) lists) (Γ.row.T * 2 ^ 72) := by
  have z := Coin.Proof.rowSizes.2 _ row
  have hT := z.corrupt; have hA := z.active
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ 62 := ⟨_, rfl⟩
  let R : Finset (Run Γ) := univ.map L.S.toEmbedding ×ˢ range a
  have hR : R.toList.length = Γ.row.T * 2 ^ 62 := by
    rw [length_toList, card_product, card_map, card_univ, Fintype.card_fin, card_range, ha]
  obtain ⟨lists, e, d⟩ := paired ⟨0, by omega⟩ R.toList (by omega)
  have len : lists.length = Γ.row.T * 2 ^ 62 := by rw [← hR, ← e, List.length_map]
  obtain ⟨up, low⟩ := each_list κ out v L R.toList lists (fun x m => e ▸ List.mem_map_of_mem m) d
  rw [hR, len, size] at up
  rw [len, size] at low
  refine ⟨lists, e ▸ R.nodup_toList, fun r => by rw [e, ← ha]; simp [R], ?_⟩
  rw [e]
  refine ⟨⟨_, up, by dsimp only; omega, ?_⟩, fun N h => ?_⟩
  · simp only [Budget.Capped, Budget.relayed]; omega
  · have big : Γ.row.T * 2 ^ 72 ≤ N.a := (le_of_eq (by ring)).trans (low N h)
    have : 2 ^ 72 < N.a := lt_of_lt_of_le (by omega) big
    exact ⟨big, fun _ _ => ⟨fun c => this.not_ge c.2.2.2.1, fun c => this.not_ge c.2.2.2.1⟩⟩

/-- **Many lists for one run.** On each row, one start of a pool of 1,024 attempts and `2⁶² + 1` lists for this run pass the cap. -/
theorem one_run (row : Γ.row ∈ rows) (κ : Arith Γ) (out : α) (v : (types Γ).Pub) (L : Layout Γ) (size : L.blocks.val * L.size = 1024)
    (r : Run Γ) : ∃ lists : List (Run Γ × (Place Γ → Salt)), lists.length = 2 ^ 62 + 1 ∧ (∀ x ∈ lists, x.1 = r) ∧
      Outside (handing κ out L [r] lists) (2 ^ 72 + 1024) := by
  have z := Coin.Proof.rowSizes.2 _ row
  have hT := z.corrupt; have hA := z.active
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ 62 + 1 := ⟨_, rfl⟩
  obtain ⟨lists, e, d⟩ := paired (Γ := Γ) ⟨0, by omega⟩ (List.replicate a r) (by rw [List.length_replicate]; omega)
  have len : lists.length = 2 ^ 62 + 1 := by rw [← ha, ← List.length_map (·.1), e, List.length_replicate]
  have one (x) (m : x ∈ lists) : x.1 = r := List.eq_of_mem_replicate (e ▸ List.mem_map_of_mem m)
  obtain ⟨up, low⟩ := each_list κ out v L [r] lists (fun x m => by simp [one x m]) d
  rw [len, size] at up low
  refine ⟨lists, len, one, ⟨_, up, by norm_num, ?_⟩, fun N h => ?_⟩
  · simp only [Budget.Capped, Budget.relayed, List.length_singleton]; omega
  · have big : 2 ^ 72 + 1024 ≤ N.a := (le_of_eq (by norm_num)).trans (low N h)
    have : 2 ^ 72 < N.a := lt_of_lt_of_le (by norm_num) big
    exact ⟨big, fun _ _ => ⟨fun c => this.not_ge c.2.2.2.1, fun c => this.not_ge c.2.2.2.1⟩⟩
end Pingo.Witness.Split
