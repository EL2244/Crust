import Nunatak.Proof.Protocol.Facts
/-! # The real parties and the ideal ones agree until a false value passes

The parties with the bookkeeping, read without it, are the real parties. With it, they agree with the ideal parties on
every step that ends in a state where no recorded false value passes its check, and a state where one passes stays so. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped ENNReal

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece : Party → ModPair)

section
variable {α β : Type}
theorem law_map_back (f : α → β) (g : β → α) (h : ∀ a, g (f a) = a) (p : LowerBounds.Exact.Plain α) :
    (law (f <$> p)).map g = law p := by
  rw [LowerBounds.Exact.law_map, PMF.map_comp]
  convert PMF.map_id (law p)
  funext a; exact h a
theorem mem_law_map {f : α → β} {p : LowerBounds.Exact.Plain α} {b : β} (h : b ∈ (law (f <$> p)).support) :
    ∃ a ∈ (law p).support, f a = b := by
  rw [LowerBounds.Exact.law_map, PMF.mem_support_map_iff] at h; exact h
theorem mem_law_map_pure {f : α → β} {a : α} {b : β} (h : b ∈ (law (f <$> (pure a : LowerBounds.Exact.Plain α))).support) :
    b = f a := by
  rw [LowerBounds.Exact.law_map, LowerBounds.Exact.law_pure, PMF.pure_map, PMF.support_pure] at h; exact h
end

theorem book_records (x : Ask M) (st : State M) (e : Extra M) :
    (book c a.2 piece x st e).records = (falseRec c a.2 piece x st).toList ++ e.records := rfl

/-- The real parties are those with the bookkeeping, read without it. -/
theorem hostX_map (x : Empty ⊕ Ask M) (u : State M × Extra M) :
    (hostX H E c a s piece x u).map (fun r => (r.1, r.2.1)) = hostR H E c a s piece x u.1 := by
  rcases x with y | x
  · exact y.elim
  exact law_map_back _ _ (fun _ => rfl) _

theorem hostIX_stays (x : Empty ⊕ Ask M) (u : State M × Extra M) (hu : Bad u) :
    ∀ r ∈ (hostIX H E c a s piece x u).support, Bad r.2 := by
  rcases x with y | x
  · exact y.elim
  intro r hr
  obtain ⟨r', hr', rfl⟩ := mem_law_map hr
  obtain ⟨rec, hm, hp⟩ := hu
  have hk := leaves_law (partiesI_kept (PW H E) c a s piece (.inr x) u.1) r' hr'
  exact ⟨rec, by rw [book_records]; exact List.mem_append_right _ hm, hp.kept hk⟩

theorem hostX_agree (x : Empty ⊕ Ask M) (u : State M × Extra M) (r : PReply M x × State M × Extra M)
    (hr : ¬ Bad r.2) : hostX H E c a s piece x u r = hostIX H E c a s piece x u r := by
  rcases x with y | x
  · exact y.elim
  simp only [hostX, hostIX, partiesX, partiesIX, partiesI]
  cases h1 : falseRec c a.2 piece x u.1 with
  | none => rfl
  | some rec =>
    cases h3 : refuse x u.1 with
    | none => rfl
    | some r0 =>
      simp only
      by_cases h2 : rec.Passes u.1
      · have hmem : rec ∈ (book c a.2 piece x u.1 u.2).records := by rw [book_records, h1]; simp
        rw [(PMF.apply_eq_zero_iff _ _).2, (PMF.apply_eq_zero_iff _ _).2]
        · intro hs
          have e := mem_law_map_pure hs
          subst e
          exact hr ⟨rec, hmem, h2.kept (refuse_kept h3)⟩
        · intro hs
          obtain ⟨r', hr', rfl⟩ := mem_law_map hs
          exact hr ⟨rec, hmem, h2.kept (leaves_law (parties_kept (PW H E) c a s piece (.inr x) u.1) r' hr')⟩
      · rw [parties_refuse (PW H E) c a s piece h1 h2 h3]

/-- **Identical until a false value passes.** -/
theorem mean_hostX_le {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (u : State M × Extra M)
    {F : α × State M × Extra M → ℝ≥0∞} (hF : ∀ r, F r ≤ 1) :
    mean (lawWith (hostX H E c a s piece) p u) F ≤ mean (lawWith (hostIX H E c a s piece) p u) F +
      mean (lawWith (hostIX H E c a s piece) p u) fun r => ind (Bad r.2) :=
  mean_lawWith_until_bad (fun x u _ r hr => hostX_agree H E c a s piece x u r hr)
    (fun x u hu => hostIX_stays H E c a s piece x u hu) p u hF

/-- The real parties, read through the bookkeeping. -/
theorem mean_hostR_eq {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (u : State M × Extra M)
    (F : α × State M → ℝ≥0∞) :
    mean (lawWith (hostR H E c a s piece) p u.1) F = mean (lawWith (hostX H E c a s piece) p u) fun r => F (r.1, r.2.1) := by
  rw [← lawWith_abs (fun u : State M × Extra M => u.1) (fun x u => hostX_map H E c a s piece x u) p u, mean_map]
end Nunatak.Protocol
