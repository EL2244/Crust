import ExactSeeds.SlotBatch.Proof.Joined.Points
/-! # The ideal game has room for the batches that all honest preparers have joined -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {C : Finset G.H} {a : Rho × Mat}
  {t : Vec 6 Fq} {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {st : (J a.2).State}

/-- A holder with a private value in a record has the batch in its books. -/
theorem book_of_priv (party : ∀ i, Beside C t w.desk k x i (st.party i)) {rid : (J a.2).E.Dg} {R : (J a.2).E.Record}
    (hR : w.desk.state.1.records rid = some R) {j : G.H} (hj : R.priv ((J a.2).holder j) ≠ none) :
    ∃ (n : ℕ) (B : (J a.2).Book), (st.party j).books[n]? = some B ∧ B.rid = rid ∧ B.x = R.x := by
  obtain ⟨B, hB, e⟩ := (party j).joined rid R hR hj
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
  obtain ⟨R', hR', hx, -⟩ := ((party j).record n B hn).2.1
  obtain rfl : R' = R := Option.some.inj ((e ▸ hR' : w.desk.state.1.records rid = some R').symm.trans hR)
  exact ⟨n, B, hn, e, hx.symm⟩

/-- The order of a record, with a party that has joined, and all honest preparers if all honest targets have joined. -/
theorem order_of_record {k' : ℕ} (F : (J a.2).Fits a.2 C k') (tidy : Tidy w φ) (party : ∀ i, Beside C t w.desk k x i (st.party i))
    {rid : (J a.2).E.Dg} {R : (J a.2).E.Record} (hR : w.desk.state.1.records rid = some R) :
    ∃ T y, x.2.batches[k.names.idxOf R.x]? = some T ∧ (J a.2).order R.x = some y ∧ #T.req.prep = Γ.M ∧
      T.req.prep = (J a.2).preparers y ∧ T.req.attempts.length = y.r.attempts.length ∧
      (∃ j, ∃ B ∈ (st.party j).books, B.x = R.x) ∧
      (R.Joined → ∀ j ∈ (J a.2).preparers y, j ∉ C → R.priv ((J a.2).holder j) ≠ none) := by
  obtain ⟨-, parse, -, j, hj⟩ := tidy.named _ _ hR
  obtain ⟨j, rfl⟩ := (J a.2).holder.surjective j
  obtain ⟨n, B, hB, rfl, hx⟩ := book_of_priv party hR hj
  obtain ⟨R', T, y, z⟩ := behind tidy (party j) hB
  obtain rfl : R' = R := Option.some.inj (z.record.1.symm.trans hR)
  refine ⟨T, y, z.batch.1, hx ▸ z.order.2.1, z.batch.2 ▸ ((party j).usable.carried n B hB).1, z.batch.2 ▸ z.shape.1,
    by rw [z.batch.2, onBatch, List.length_map, z.shape.2.2], ⟨j, B, List.mem_of_getElem? hB, hx⟩, fun all l hl hc => ?_⟩
  have targets : R'.req.prog.targets = R'.req.prog.preparers := by
    have := F.programs _ _ parse
    tauto
  refine Option.isSome_iff_ne_none.1 (all _ ?_ fun hm => hc ?_)
  · rw [targets, ← z.order.2.2.2]
    exact (mem_filter.1 hl).2
  · rw [F.sets.2.1] at hm
    simpa using hm

theorem room {k' cap : ℕ} (F : (J a.2).Fits a.2 C k') (tidy : Tidy w φ) (party : ∀ i, Beside C t w.desk k x i (st.party i))
    (hc : st.attempts C ≤ cap) : Room C cap w k x where
  joined rid R T hR all hT := by
    obtain ⟨T', y, hT', -, size, prep, -, -, priv⟩ := order_of_record F tidy party hR
    obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
    refine ⟨size, fun j hj hC => ?_⟩
    obtain ⟨n, B, hB, -, hx⟩ := book_of_priv party hR (priv all j (prep ▸ hj) hC)
    obtain ⟨-, -, e, hn⟩ := (party j).minds.within n (List.getElem?_eq_some_iff.1 hB).1
    rwa [← hx, ← (party j).number hB, e]
  cap S hS := by
    refine le_trans ?_ hc
    let all := univ.biUnion fun j => ((st.party j).books.map (·.x)).toFinset
    let good := all.filter fun z => ∃ rid R, w.desk.state.1.records rid = some R ∧ R.Joined ∧ R.x = z
    have sub : S ⊆ good.image k.names.idxOf := fun b hb => by
      obtain ⟨rid, R, hR, hJ, rfl⟩ := hS b hb
      obtain ⟨-, -, -, -, -, -, -, ⟨j, B, hB, hx⟩, -⟩ := order_of_record F tidy party hR
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_biUnion.2 ⟨j, mem_univ _, List.mem_toFinset.2 (List.mem_map.2 ⟨B, hB, hx⟩)⟩,
        rid, R, hR, hJ, rfl⟩)
    refine (sum_le_sum_of_subset sub).trans ((sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_)
    refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset (filter_subset _ all))
    obtain ⟨rid, R, hR, hJ, rfl⟩ := (mem_filter.1 hz).2
    obtain ⟨T, y, hT, hy, -, -, len, -, priv⟩ := order_of_record F tidy party hR
    simp only [hT, hy, Option.elim]
    rw [if_pos, len]
    intro j hj
    obtain ⟨n, B, hB, -, hx⟩ := book_of_priv party hR (priv hJ j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2)
    exact ⟨B, List.mem_of_getElem? hB, hx⟩
end ExactSeeds.SlotBatch.Joined.Proof
