import HelpedWhiteout.Proof.BookCountReport
/-! # Under the premise on disks, one ledger bounds the loads of all complete requests -/
noncomputable section
namespace HelpedWhiteout.Book
namespace Count
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s : State n D ι X Y} {L : List (Event n D ι X Y)} {j : ι} {τ : Batch n D ι → ℕ}

/-- What the count uses of the load of each batch at one root. -/
structure Loads (B : Board n) (L : List (Event n D ι X Y)) (j : ι) (τ : Batch n D ι → ℕ) : Prop where
  peak : ∀ b, τ b ≤ B.E * b.K
  told : ∀ b i rep, i ∈ b.S \ B.C → .closed i b.rid rep ∈ L → τ b ≤ B.u * rep j
  apart : ∀ b b', τ b ≠ 0 → τ b' ≠ 0 → b'.rid = b.rid → b' = b
  room : ∀ b, τ b ≠ 0 → B.Room b.toOrder
/-- The sum of the ledger covers the batches of the set whose triples it does not hold. -/
def Accounts (j : ι) (τ : Batch n D ι → ℕ) (A : Finset (Batch n D ι)) (l : Ledger n D ι) : Prop :=
  ∑ b ∈ A with b.triple ∉ l.O, τ b ≤ l.U j

theorem Accounts.above {A : Finset (Batch n D ι)} {l l' : Ledger n D ι} (a : Accounts j τ A l) (ab : l'.Above l) : Accounts j τ A l' := by
  refine le_trans (sum_le_sum_of_subset fun x hx => ?_) (le_trans a (ab.1 j))
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, fun z => hx.2 (ab.2 z)⟩
theorem Loads.fibre (h : Loads B L j τ) (A : Finset (Batch n D ι)) (t : Triple n D) (c : ℕ) (hA : ∀ b ∈ A, b.triple = t)
    (hc : ∀ b, b.triple = t → τ b ≤ c) : ∑ b ∈ A, τ b ≤ c := by
  by_cases e : ∃ b ∈ A, τ b ≠ 0
  · obtain ⟨b, hb, h0⟩ := e
    rw [sum_eq_single_of_mem b hb fun b' hb' ne => by_contra fun z =>
      ne (h.apart b b' h0 z (congrArg Triple.rid ((hA b' hb').trans (hA b hb).symm)))]
    exact hc b (hA b hb)
  · rw [sum_eq_zero fun b hb => by_contra fun z => e ⟨b, hb, z⟩]
    exact Nat.zero_le _
theorem Loads.passing (h : Loads B L j τ) (hC : #B.C ≤ B.f) :
    Passing B L fun l l' => ∀ A, Accounts j τ A l → Accounts j τ A l' where
  trans f g A a := g A (f A a)
  above ab _ a := a.above ab
  settle l t R hR A a := by
    unfold Accounts at *
    rw [← sum_filter_add_sum_filter_not _ fun b : Batch n D ι => ¬ b.triple = t]
    refine Nat.add_le_add (le_trans (sum_le_sum_of_subset fun x hx => ?_) a)
      (h.fibre _ t _ (fun b hb => not_not.1 (mem_filter.1 hb).2) ?_)
    · obtain ⟨hx, ne⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨(mem_filter.1 hx).1, fun z => (mem_filter.1 hx).2 (mem_erase.2 ⟨ne, z⟩)⟩
    · rintro b rfl
      rcases R with _ | x
      · exact h.peak b
      · obtain ⟨hf, hS, hr⟩ := hR x rfl
        obtain ⟨i, hi, hc⟩ := exists_mem_notMem_of_card_lt_card (hC.trans_lt hf)
        exact le_min ((h.told b i _ (mem_sdiff.2 ⟨hS hi, hc⟩) (hr i (mem_sdiff.2 ⟨hi, hc⟩))).trans
          (Nat.mul_le_mul_left _ (le_sup (f := fun i => x.2 i j) hi))) (h.peak b)
/-- The test of room in a Deal bounds the loads of the new batch and of all that its ledger accounts for. -/
theorem Loads.bound (h : Loads B L j τ) {A : Finset (Batch n D ι)} {b : Batch n D ι} (a : Accounts j τ A b.led)
    (r : B.Room b.toOrder) : ∑ x ∈ insert b A, τ x ≤ B.cap := by
  have h1 : ∑ x ∈ insert b A, τ x ≤ τ b + ∑ x ∈ A, τ x := by
    by_cases e : b ∈ A
    · rw [insert_eq_of_mem e]; omega
    · rw [sum_insert e]
  have h2 : ∑ x ∈ A with x.triple ∈ b.led.O, τ x ≤ B.E * ∑ t ∈ b.led.O, t.K := by
    rw [← sum_fiberwise_of_maps_to (g := Batch.triple) (t := b.led.O) fun x hx => (mem_filter.1 hx).2, mul_sum]
    exact sum_le_sum fun t _ => h.fibre _ t _ (fun x hx => (mem_filter.1 hx).2) (by rintro x rfl; exact h.peak x)
  have h3 := sum_filter_add_sum_filter_not A (fun x => x.triple ∈ b.led.O) τ
  have h4 := r j
  have h5 := h.peak b
  unfold Accounts at a
  rw [mul_add] at h4
  omega
theorem Accounts.deal {A : Finset (Batch n D ι)} {b : Batch n D ι} (a : Accounts j τ A b.led) :
    Accounts j τ (insert b A) ⟨b.led.U, insert b.triple b.led.O⟩ :=
  le_trans (sum_le_sum_of_subset fun x hx => by
    obtain ⟨hx, ne⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨(mem_insert.1 hx).resolve_left fun e => ne ?_, fun z => ne (mem_insert_of_mem z)⟩
    rw [e]
    exact mem_insert_self _ _) a
/-- Along a chain of batches that were dealt in turn, each request accounts for all batches before it. -/
theorem chain (h : Loads B s.log j τ) (v : Inv B s) (c : Safe (fun l l' => ∀ A, Accounts j τ A l → Accounts j τ A l') s)
    (bs : List (Batch n D ι)) : ∀ (b : Batch n D ι) (A : Finset (Batch n D ι)), (b :: bs).IsChain (InTurn s.log) →
      Accounts j τ A b.led → ∑ x ∈ insert b A, τ x ≤ B.cap → ∑ x ∈ bs.toFinset ∪ insert b A, τ x ≤ B.cap := by
  induction bs with
  | nil => exact fun b A _ _ e => by simpa using e
  | cons b' bs ih =>
    intro b A hc a _
    obtain ⟨⟨i, sv, o, sv', o', d, d', hs⟩, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨-, -, -, -, -, hd, -⟩ := v.dealt i b sv o d
    obtain ⟨-, -, -, r, -, -, ab⟩ := v.dealt i b' sv' o' d'
    have a1 : Accounts j τ (insert b A) (sv.headD .empty) := by
      rw [List.headD_eq_head?_getD, hd]
      exact a.deal
    have a2 := c.log _ d' sv' rfl sv sv'.tail hs (List.tail_suffix _) _ a1
    have a3 := a2.above ab
    have := ih b' _ hc a3 (h.bound a3 r)
    rwa [List.toFinset_cons, insert_union, ← union_insert]

/-- All honest signers of the batch have bound the request. -/
def In (B : Board n) (l : List (Event n D ι X Y)) (b : Batch n D ι) (rq : Request n D X) : Prop :=
  b.rid = rq.rid ∧ (b.S \ B.C).Nonempty ∧ ∀ i ∈ b.S \ B.C, ∃ msg, .bound i b msg rq ∈ l
theorem In.dealt (v : Inv B s) {b : Batch n D ι} {rq : Request n D X} (h : In B s.log b rq) : Dealt B s.log b := by
  obtain ⟨-, ⟨i, hi⟩, h⟩ := h
  obtain ⟨msg, hb⟩ := h i hi
  obtain ⟨⟨sv, o, d⟩, -, -, -, hh, -⟩ := v.bound i b msg rq hb
  obtain ⟨hc, hm, -⟩ := v.dealt i b sv o d
  refine ⟨⟨i, mem_sdiff.2 ⟨hm, hc⟩⟩, fun k hk => ?_⟩
  by_cases e : k ∈ b.S
  · obtain ⟨m, hb⟩ := h k (mem_sdiff.2 ⟨e, (mem_sdiff.1 hk).2⟩)
    exact (v.bound k b m rq hb).1
  · exact hh k (mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hk).1, e⟩, (mem_sdiff.1 hk).2⟩)
theorem loads {F : Finset (Request n D X)} {w : Request n D X → ℕ} (v : Inv B s) (hE : ∀ rq, w rq ≤ B.E) (c : Covers B j F w s) :
    Loads B s.log j fun b => ∑ rq ∈ F with In B s.log b rq, w rq := by
  have did : ∀ b, ∑ rq ∈ F with In B s.log b rq, w rq ≠ 0 → ∃ i, s.Did i b := fun b h => by
    obtain ⟨rq, hq, -⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨⟨i, hi⟩, hd⟩ := (mem_filter.1 hq).2.dealt v
    exact ⟨i, hd i hi⟩
  refine ⟨fun b => ?_, fun b i rep hi hc => ?_, fun b b' h h' e => ?_, fun b h => ?_⟩
  · by_cases e : (b.S \ B.C).Nonempty
    · obtain ⟨i, hi⟩ := e
      have := sum_le_places v hE i b.rid (F.filter (In B s.log b)) (range b.K) fun rq hq => by
        obtain ⟨hr, -, h⟩ := (mem_filter.1 hq).2
        obtain ⟨msg, hb⟩ := h i hi
        exact ⟨hr.symm, ⟨b, msg, hb⟩, mem_range.2 (v.bound i b msg rq hb).2.2.2.1⟩
      rwa [card_range] at this
    · exact le_trans (le_of_eq (sum_eq_zero fun rq hq => absurd (mem_filter.1 hq).2.2.1 e)) (Nat.zero_le _)
  · refine le_trans (sum_le_sum_of_subset fun rq hq => ?_) (c.closed i b.rid rep hc)
    obtain ⟨hF, hr, -, h⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨hF, hr.symm, b, h i hi⟩
  · obtain ⟨i, d⟩ := did b h
    obtain ⟨i', d'⟩ := did b' h'
    exact v.apart i b i' b' d d' e
  · obtain ⟨i, sv, o, d⟩ := did b h
    exact (v.dealt i b sv o d).2.2.2.1
end Count
open Classical Finset _root_.HelpedWhiteout.Book.Count in
theorem counts_of (h : Facts) : Counts all := by
  intro n D ι X Y B ⟨hC, _, hu⟩ s r ⟨bs, hd, hc⟩ j F w hF hE hA
  have v := h n D ι X Y B s r
  have lo := loads (F := F) v hE (covers (j := j) h hu hE r hA)
  have sa := safe (lo.passing hC) r (List.Subset.refl _)
  have split : ∑ rq ∈ F, w rq ≤ ∑ b ∈ bs.toFinset, ∑ rq ∈ F with In B s.log b rq, w rq := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun rq hq => ?_
    obtain ⟨b, hb⟩ := hF rq hq
    have hb : In B s.log b rq := hb
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 (hd b (hb.dealt v))))
    rw [if_pos hb]
  refine split.trans ?_
  rcases bs with _ | ⟨b, bs⟩
  · simp
  · have a : Accounts j (fun b => ∑ rq ∈ F with In B s.log b rq, w rq) ∅ b.led := by simp [Accounts]
    have := chain lo v sa bs b ∅ hc a (by
      by_cases e : ∑ rq ∈ F with In B s.log b rq, w rq = 0
      · simp only [insert_empty_eq, sum_singleton, e, Nat.zero_le]
      · exact lo.bound a (lo.room b e))
    rwa [union_insert, union_empty, ← List.toFinset_cons] at this
end HelpedWhiteout.Book
