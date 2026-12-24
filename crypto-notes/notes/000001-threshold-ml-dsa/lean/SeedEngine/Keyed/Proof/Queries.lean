import SeedEngine.Keyed.Proof.KeepsCount
import SeedEngine.Keyed.Proof.EachKey
/-! The calls of the solvers. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

theorem opened_asks (F : K.Fn) {c : G.Call} (hc : ¬ IsFix c) (s : G.Real × Option K.Named) :
    opened X S F (.run c) s = (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (route S F (s.2.getD (Classical.arbitrary _))) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem inv_opened (F : K.Fn) (c : KCall K) (s : G.Real × Option K.Named) (hs : Inv X s.1) :
    Common.Leaves (fun r => Inv X r.2.1) (opened X S F c s) := by
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; exact hs
    · rw [opened_asks F hc]
      exact Ends.map' (Ends.via (inv_asks hs c) _) fun _ h => h
  | fix k => exact hs.dressed s.1.hid fun _ => rfl
  | read a x =>
    simp only [opened]
    split_ifs
    exacts [Ends.map _ fun _ => hs, hs]

/-- A read becomes at most one call, for its own label. -/
theorem route_calls (F : K.Fn) (k : K.Named) {o : G.Ask → Bool} {o' : G.Hash ⊕ K.Label → Bool}
    (h₁ : ∀ z, o' (.inl z) → o (.inl z)) (h₂ : ∀ j P u, o' (.inr (.inl u)) → o (.inr (j, P, u))) (x : G.Ask) :
    (route S F k x).Calls o' (o x).toNat := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  rcases x with z | ⟨j, P, u⟩
  · exact (Prog.Calls.call _).mono (le (h₁ z))
  · simp only [route]
    split_ifs
    · exact ((Prog.Calls.call _).mono (le (h₂ j P u))).map
    · trivial

theorem exposed_reads (F : K.Fn) (a : G.KeyName) {A : K.Holder α} {m : ℕ} (hm : A.Calls KCall.reads m) :
    (exposed X S F A).Calls (Sum.elim (fun _ => false) fun l => K.keyOf l = a)
      (perKey a * m) := by
  refine (Prog.Calls.serve (fun c s => ?_) hm _).map
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [opened_asks F hc]
    refine (calls_via_one (route_calls F _ (fun _ h => h) fun _ _ _ h => h) (stepReads G X c s.1 a)).map.mono ?_
    simp only [KCall.reads]
    cases c.reads <;> simp
  | fix k => trivial
  | read b x =>
    simp only [opened]
    split_ifs
    all_goals first | trivial | exact (Prog.Calls.call_one _).map.mono (by rcases a with _ | _ | _ <;> simp [KCall.reads, perKey])

theorem exposed_hashes (hX : X.Shaped) (F : K.Fn) {A : K.Holder α} {N : Counts} (hN : N.Keeps A) :
    (exposed X S F A).Calls Sum.isLeft (N.calls G) := by
  refine (calls_serve_two (I := fun s => Inv X s.1) (fun c s hs => ?_) (inv_opened F) hN.1 hN.2.1 (Inv.first _)).map
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [opened_asks F hc]
    exact (calls_via_one (route_calls F _ (fun _ h => h) fun _ _ _ h => by cases h) (asks_hashes' hX hs c)).map
  | fix k => trivial
  | read b x =>
    simp only [opened]
    split_ifs
    · exact (Prog.Calls.call_zero rfl _).map
    · trivial

/-- The labels of the seed with the name a under the names in B. -/
def seedLabels (K : G.Keying) (a : G.KeyName) (B : Finset G.Dg) : Finset K.Label :=
  univ.filter fun l => ∃ n ∈ B, ∃ U, l = .inl (.seed n U) ∧ Sum.inl U = a

theorem card_seedLabels (a : G.KeyName) (B : Finset G.Dg) : #(seedLabels K a B) ≤ #B := by
  refine card_le_card_of_injOn (fun | .inl (.seed n _) => n | _ => Classical.arbitrary _) (fun l hl => ?_) fun l hl l' hl' e => ?_
  · obtain ⟨n, hn, U, rfl, -⟩ := (mem_filter.1 hl).2
    exact hn
  · obtain ⟨n, -, U, rfl, k⟩ := (mem_filter.1 hl).2
    obtain ⟨n', -, U', rfl, k'⟩ := (mem_filter.1 hl').2
    cases k; cases k'; cases e; rfl

theorem seedLabels_mono (a : G.KeyName) {B B' : Finset G.Dg} (h : B ⊆ B') : seedLabels K a B ⊆ seedLabels K a B' :=
  fun l hl => by
    obtain ⟨n, hn, k⟩ := (mem_filter.1 hl).2
    exact mem_filter.2 ⟨mem_univ _, n, h hn, k⟩

theorem named_opened (F : K.Fn) (c : KCall K) (s : G.Real × Option K.Named) {B : Finset G.Dg} (hs : Named B s.1) :
    Common.Leaves (fun r => ∃ B', B ⊆ B' ∧ #B' ≤ #B + (KCall.mark Call.starts c).toNat ∧ Named B' r.2.1) (opened X S F c s) := by
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; exact ⟨B, Subset.rfl, le_rfl, hs⟩
    · rw [opened_asks F hc]
      exact Ends.map' (Ends.via (stepped_asks c s.1) _) fun _ h => hs.step h
  | fix k => exact ⟨B, Subset.rfl, le_rfl, hs⟩
  | read a x =>
    simp only [opened]
    split_ifs
    exacts [Ends.map _ fun _ => ⟨B, Subset.rfl, le_rfl, hs⟩, ⟨B, Subset.rfl, le_rfl, hs⟩]

theorem opened_seeded (F : K.Fn) (a : G.KeyName) (c : KCall K) (s : G.Real × Option K.Named) {B : Finset G.Dg} (hs : Named B s.1) :
    (opened X S F c s).Calls (Sum.elim (fun _ => false) fun l => (K.Seeded l ∧ K.keyOf l = a) ∧ l ∉ seedLabels K a B) 0 := by
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [opened_asks F hc]
    refine (calls_via_one (route_calls F _ (fun _ h => h) fun j P u h => ?_) (asks_named hs c)).map
    simp only [Sum.elim_inr, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨n, U, e⟩, k⟩, k'⟩ := h
    cases e
    exact ⟨n, U, rfl, fun hn => k' (mem_filter.2 ⟨mem_univ _, n, hn, U, rfl, k⟩)⟩
  | fix k => trivial
  | read b x =>
    simp only [opened]
    split_ifs
    · exact (Prog.Calls.call_zero (by simp [Keying.Seeded]) _).map
    · trivial

theorem served_distinct (F : K.Fn) (a : G.KeyName) {n : ℕ} (A : K.Holder α) {m : ℕ} (hm : A.Calls (KCall.mark Call.starts) m)
    (s : G.Real × Option K.Named) {B : Finset G.Dg} (hs : Named B s.1) (hB : #B + m ≤ n) {t : Finset K.Label}
    (ht : t ⊆ seedLabels K a B) : Distinct (fun l => K.Seeded l ∧ K.keyOf l = a) n (A.serve (opened X S F) s) t := by
  induction A generalizing m s B t with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hm b) s hs hB ht
  | ask c k ih =>
    refine distinct_bind ((card_seedLabels a B).trans (by omega)) ((opened_seeded F a c s hs).of_le fun x => by cases x <;> simp) (named_opened F c s hs)
      (fun r ⟨B', sub, card, hs'⟩ t' ht' => ih r.1 (hm.2 r.1) r.2 hs' ?_ (ht'.trans (seedLabels_mono a sub))) ht
    have := hm.1
    omega

theorem queries : Queries := fun G _ X K F S T a A => by
  have kc := keyCalls _ _ _ _ _ _ F K.keyOf T (hiddenKeys S) a (exposed X S F A)
  refine ⟨(kc 0).1.of_le fun x => by cases x <;> simp,
    fun m hm => (kc _).2.1 ((exposed_reads F a hm).of_le fun x => by cases x <;> simp), fun hX N hN => (kc _).2.2 (exposed_hashes hX F hN),
    fun n hn => ?_⟩
  refine distinct_toKey F K.keyOf T (hiddenKeys S) a K.Seeded (distinct_map _ ?_)
  refine served_distinct F a A hn _ (B := ∅) ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
    (by simp) (empty_subset _)
  · rcases h with h | h <;> cases h
  · cases h

end SeedEngine.Keyed.Proof
