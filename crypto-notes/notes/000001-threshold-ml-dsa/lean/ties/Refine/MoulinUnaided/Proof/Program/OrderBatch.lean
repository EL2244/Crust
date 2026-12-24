import Refine.MoulinUnaided.Proof.Program.OrderMem
/-! # The labels of each round of a batch -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Ord
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Box _root_.MoulinUnaided.Proof.Placing
variable {x : Lab} {V : View}

/-- What a tie in round 11 asks of its try. -/
def Needs (V : View) : Mask → Prop
  | .mask (.gate t) i => i.val = 3200 → (V.taken t).isSome
  | .mask (.cell t) _ => (V.taken t).isSome
  | _ => True
theorem shows_tie {m : Mask} : V.Shows (.tie m) ↔ m.Uses V.k ∧ m.round V.k ≠ 0 ∧ Needs V m := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · unfold Needs; split
    · exact fun e => h _ _ (.inl ⟨rfl, e⟩)
    · exact h _ 0 (.inr ⟨_, rfl⟩)
    · trivial
  · rintro h t i (⟨rfl, e⟩ | ⟨j, rfl⟩)
    · exact h e
    · exact h

theorem key_flight {k : Kind} {b : Fin 982} {i : Fin 9} :
    (Mask.mask (.key b) i).round k = if i.val < 3 then 0 else if i.val < 6 then 4 else 5 := by
  simp only [Mask.round, RowId.at]; split_ifs <;> rfl

section Lists
variable {nb : ℕ} (hnb : nb ≤ 8)
include hnb
theorem b_gate {n c : ℕ} (hc : c + n ≤ 3201) {m : ℕ → ℕ} (hm : ∀ i, m i = c + i) :
    x ∈ each (4 * nb) (fun a => ties n fun i => maskAt (.gate (tn a)) (m i)) ↔
      ∃ t, (Kind.batch nb).Block t.1 ∧ ∃ i : Fin 3201, c ≤ i.val ∧ i.val < c + n ∧ x = .tie (.mask (.gate t) i) :=
  (mem_tries hnb (f := fun t => ties n fun i => maskAt (.gate t) (m i)) fun _ => rfl).trans
    (exists_congr fun t => and_congr_right fun _ => mem_run (r := .gate t) hc hm)
theorem b_lc : x ∈ each nb (fun b => twinTies 11264 fun g => .lc (.ofNat _ b) (.ofNat _ g)) ↔
    ∃ b, (Kind.batch nb).Block b ∧ ∃ g, x = .tie (.left (.lc b g)) ∨ x = .tie (.right (.lc b g)) :=
  (mem_blocks hnb (f := fun b => twinTies 11264 fun g => .lc b (.ofNat _ g))).trans (by simp only [mem_lc])
theorem b_sg : x ∈ each nb (fun b => ties 11264 fun g => .sg (.ofNat _ b) (.ofNat _ g)) ↔
    ∃ b, (Kind.batch nb).Block b ∧ ∃ g, x = .tie (.sg b g) :=
  (mem_blocks hnb (f := fun b => ties 11264 fun g => .sg b (.ofNat _ g))).trans
    (exists_congr fun b => and_congr_right fun _ => mem_fin (m := .sg b))
theorem b_cover : x ∈ each (4 * nb) (fun a => ties 426 fun i => maskAt (.cover (tn a) (.ofNat _ (3 + i))) 0) ↔
    ∃ t, (Kind.batch nb).Block t.1 ∧ ∃ g i, 3 ≤ g.val ∧ x = .tie (.mask (.cover t g) i) :=
  (mem_tries hnb (f := fun t => ties 426 fun i => maskAt (.cover t (.ofNat _ (3 + i))) 0) fun _ => rfl).trans
    (by simp only [mem_cover])
theorem b_nums : x ∈ each (4 * nb) (fun a => each 14 fun u => pairTies (numOf a u)) ↔ ∃ t, (Kind.batch nb).Block t.1 ∧
    ((∃ j i, x = .tie (.blind (.pair (.U t j) i))) ∨ ∃ c i, x = .tie (.blind (.pair (.cand (.try t c)) i))) :=
  (mem_tries hnb (f := fun t => each 14 fun u => pairTies (numAt t u)) fun _ => rfl).trans (by simp only [mem_nums])
theorem b_rounds {r : ℕ} (hr : r < 5) : x ∈ each (4 * nb) (fun a => roundTies (cmpsOf a) r) ↔ ∃ t, (Kind.batch nb).Block t.1 ∧
    ∃ c, ((∃ j, c = .th t j) ∨ ∃ j, c = .good (.try t j)) ∧
      ∃ j s, 2 * j.val + 1 + s.val < c.len r ∧ x = .tie (.blind (.round c ⟨r, hr⟩ j s)) :=
  (mem_tries hnb (f := fun t => roundTies (cmpsAt t) r) fun _ => rfl).trans (by simp only [mem_rounds hr, mem_cmps])
theorem b_join5 : x ∈ each (4 * nb) (fun a => joinTies a [(96, 24), (6, 1)]) ↔ ∃ t, (Kind.batch nb).Block t.1 ∧
    ∃ c T, (joinOf T).isSome ∧ ¬ Joins {3, 4, 5, 6} {0, 1, 2} T ∧ x = .tie (.blind (.join t c T)) :=
  (mem_tries hnb (f := fun t => joinsOf t [(96, 24), (6, 1)]) fun _ => rfl).trans (by simp only [mem_join5])
theorem b_join6 : x ∈ each (4 * nb) (fun a => joinTies a [(120, 7)]) ↔ ∃ t, (Kind.batch nb).Block t.1 ∧
    ∃ c T, (joinOf T).isSome ∧ Joins {3, 4, 5, 6} {0, 1, 2} T ∧ x = .tie (.blind (.join t c T)) :=
  (mem_tries hnb (f := fun t => joinsOf t [(120, 7)]) fun _ => rfl).trans (by simp only [mem_join6])
theorem b_good : x ∈ each (4 * nb) (fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]) ↔
    ∃ t, (Kind.batch nb).Block t.1 ∧ ∃ c, x = .good (.try t c) :=
  (mem_tries hnb (f := fun t => [.good (.try t 0), .good (.try t 1)]) fun _ => rfl).trans (by simp [Fin.exists_fin_two])
theorem b_last : x ∈ each (4 * nb) (fun a => if (V.taken (tn a)).isSome then ties 1 fun _ => maskAt (.gate (tn a)) 3200 else []) ↔
    ∃ t, (Kind.batch nb).Block t.1 ∧ (V.taken t).isSome ∧ x = .tie (.mask (.gate t) ⟨3200, (by decide : 3200 < 3201)⟩) :=
  (mem_tries hnb (f := fun t => if (V.taken t).isSome then ties 1 fun _ => maskAt (.gate t) 3200 else []) fun _ => rfl).trans
    (exists_congr fun t => and_congr_right fun _ => by
      split_ifs with h
      · simp only [mem_ties, h, true_and]; exact ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨0, by decide, e⟩⟩
      · simp [h])
theorem b_cell : x ∈ each (4 * nb) (fun a => if (V.taken (tn a)).isSome then ties 120 (maskAt (.cell (tn a))) else []) ↔
    ∃ t, (Kind.batch nb).Block t.1 ∧ (V.taken t).isSome ∧ ∃ i, x = .tie (.mask (.cell t) i) :=
  (mem_tries hnb (f := fun t => if (V.taken t).isSome then ties 120 (maskAt (.cell t)) else []) fun _ => rfl).trans
    (exists_congr fun t => and_congr_right fun _ => by
      split_ifs with h
      · simp only [h, true_and]; exact mem_fin (m := .mask (.cell t))
      · simp [h])
end Lists

theorem batch_shows {nb n : ℕ} (e : V.k = .batch nb) (hk : (Kind.batch nb).Valid) (h : x ∈ batchRound nb V n) :
    V.Shows x ∧ x.round V.k = n := by
  have hnb : nb ≤ 8 := hk.2
  have rounds {r : ℕ} (hr : r < 5) (h : x ∈ each (4 * nb) fun a => roundTies (cmpsOf a) r) : V.Shows x ∧ x.round V.k = 5 + r := by
    obtain ⟨t, ht, c, ⟨j, rfl⟩ | ⟨j, rfl⟩, u, s, h', rfl⟩ := (b_rounds hnb hr).1 h <;>
      exact ⟨shows_tie.2 ⟨⟨e ▸ ht, h'⟩, by simp [Mask.round, Cmp.at], trivial⟩, rfl⟩
  have gate {t : Tn} {i : Fin 3201} {f : ℕ} (ht : (Kind.batch nb).Block t.1) (hf : ((RowId.gate t).at V.k i).1 = f) (h0 : f ≠ 0)
      (hi : i.val = 3200 → (V.taken t).isSome) : V.Shows (.tie (.mask (.gate t) i)) ∧ (Lab.tie (.mask (.gate t) i)).round V.k = f :=
    ⟨shows_tie.2 ⟨e ▸ ht, fun z => h0 (hf.symm.trans z), hi⟩, hf⟩
  unfold batchRound at h
  split at h
  · simp only [List.mem_append, mem_links hk, mem_key (c := 3) (by decide), mem_tag, mem_copies, b_lc hnb,
      b_gate hnb (c := 3072) (n := 128) (by decide) fun _ => rfl, b_cover hnb, b_nums hnb] at h
    rcases h with ((((((⟨r, u, l, h1, h2, h3, rfl⟩ | ⟨b, i, h1, h2, rfl⟩) | ⟨i, rfl⟩) | ⟨σ, y, h1, rfl⟩) | ⟨b, hb, g, rfl | rfl⟩) |
      ⟨t, ht, i, h1, h2, rfl⟩) | ⟨t, ht, g, i, h1, rfl⟩) | ⟨t, ht, ⟨j, i, rfl⟩ | ⟨j, i, rfl⟩⟩
    · have f : (Mask.key r u l).round V.k = 4 := if_neg (by omega)
      exact ⟨shows_tie.2 ⟨e ▸ ⟨h1, h3⟩, by rw [f]; decide, trivial⟩, f⟩
    · have f : (Mask.mask (.key b) i).round V.k = 4 := by simp only [Mask.round, RowId.at]; rw [if_neg (by omega), if_pos (by omega)]
      exact ⟨shows_tie.2 ⟨by simp [Mask.Uses, RowId.Uses, e], by rw [f]; decide, trivial⟩, f⟩
    · have f : (Mask.mask .tag i).round V.k = 4 := by simp [Mask.round, RowId.at, e]
      exact ⟨shows_tie.2 ⟨trivial, by rw [f]; decide, trivial⟩, f⟩
    · exact ⟨shows_tie.2 ⟨e ▸ h1, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ⟨shows_tie.2 ⟨e ▸ hb, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ⟨shows_tie.2 ⟨e ▸ hb, by simp [Mask.round], trivial⟩, rfl⟩
    · exact gate ht (by simp only [RowId.at]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) (by decide) (by omega)
    · have f : (Mask.mask (.cover t g) i).round V.k = 4 := by simp only [Mask.round, RowId.at]; rw [if_neg (by omega)]
      exact ⟨shows_tie.2 ⟨e ▸ ht, by rw [f]; decide, trivial⟩, f⟩
    · exact ⟨shows_tie.2 ⟨e ▸ ht, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ⟨shows_tie.2 ⟨e ▸ ht, by simp [Mask.round], trivial⟩, rfl⟩
  · simp only [List.mem_append, mem_key (c := 6) (by decide), b_sg hnb, b_join5 hnb] at h
    rcases h with ((⟨b, i, h1, h2, rfl⟩ | ⟨b, hb, g, rfl⟩) | h) | ⟨t, ht, c, T, h1, h2, rfl⟩
    · have f : (Mask.mask (.key b) i).round V.k = 5 := by simp only [Mask.round, RowId.at]; rw [if_neg (by omega), if_neg (by omega)]
      exact ⟨shows_tie.2 ⟨by simp [Mask.Uses, RowId.Uses, e], by rw [f]; decide, trivial⟩, f⟩
    · exact ⟨shows_tie.2 ⟨e ▸ hb, by simp [Mask.round], trivial⟩, rfl⟩
    · exact rounds (by decide) h
    · have f : (Mask.blind (.join t c T)).round V.k = 5 := if_neg h2
      exact ⟨shows_tie.2 ⟨⟨e ▸ ht, h1⟩, by rw [f]; decide, trivial⟩, f⟩
  · simp only [List.mem_append, b_join6 hnb] at h
    rcases h with (h | h) | ⟨t, ht, c, T, h1, h2, rfl⟩
    · obtain ⟨t, ht, i, h1, h2, rfl⟩ := (b_gate hnb (c := 0) (m := fun i => i) (by decide) fun _ => (Nat.zero_add _).symm).1 h
      exact gate ht (by simp only [RowId.at]; rw [if_pos (by omega)]) (by decide) (by omega)
    · exact rounds (by decide) h
    · have f : (Mask.blind (.join t c T)).round V.k = 6 := if_pos h2
      exact ⟨shows_tie.2 ⟨⟨e ▸ ht, h1⟩, by rw [f]; decide, trivial⟩, f⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, i, h1, h2, rfl⟩ := (b_gate hnb (c := 2816) (by decide) fun _ => rfl).1 h
      exact gate ht (by simp only [RowId.at]; rw [if_neg (by omega), if_pos (by omega)]) (by decide) (by omega)
    · exact rounds (by decide) h
  · exact rounds (by decide) h
  · exact rounds (by decide) h
  · obtain ⟨t, ht, c, rfl⟩ := (b_good hnb).1 h
    exact ⟨show V.k.Block t.1 from e ▸ ht, rfl⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨t, ht, h', rfl⟩ := (b_last hnb).1 h
      exact gate ht rfl (by decide) fun _ => h'
    · obtain ⟨t, ht, h', i, rfl⟩ := (b_cell hnb).1 h
      exact ⟨shows_tie.2 ⟨e ▸ ht, by simp [Mask.round, RowId.at], h'⟩, rfl⟩
  · exact absurd h List.not_mem_nil

theorem batch_lists {nb : ℕ} (e : V.k = .batch nb) (hk : (Kind.batch nb).Valid) (h : V.Shows x) :
    x ∈ batchRound nb V (x.round (.batch nb)) := by
  have hnb : nb ≤ 8 := hk.2
  have rounds {t : Tn} (ht : (Kind.batch nb).Block t.1) {c : Cmp} (hc : (∃ j, c = .th t j) ∨ ∃ j, c = .good (.try t j))
      (r : Fin 5) j s (h : 2 * j.val + 1 + s.val < c.len r) :
      Lab.tie (.blind (.round c r j s)) ∈ batchRound nb V (5 + r) := by
    have := (b_rounds hnb r.2).2 ⟨t, ht, c, hc, j, s, h, rfl⟩
    fin_cases r <;> simp only [batchRound, List.mem_append] <;> simp only [this, true_or, or_true]
  rcases x with m | (⟨t, c⟩ | c) | _ | _ | _ | _
  rotate_left
  · exact (b_good hnb).2 ⟨t, e ▸ h, c, rfl⟩
  iterate 5 simp [View.Shows, Cand.Uses, Kind.Deals, e] at h
  obtain ⟨hu, hf, hn⟩ := shows_tie.1 h
  rw [e] at hu hf
  show _ ∈ batchRound nb V (m.round _)
  rcases m with ⟨r, u, l⟩ | ⟨_ | b | g | g | _ | y | t | t | ⟨t, g⟩ | ⟨t, g⟩, i⟩ |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, i⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨a, b⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) |
    (⟨b, i⟩ | ⟨b, g⟩) | (⟨b, i⟩ | ⟨b, g⟩) | ⟨b, g⟩ | ⟨σ, y⟩ | i
  all_goals first
    | (simp [Mask.Uses, RowId.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, Factors.Uses, Kind.Deals] at hu; done)
    | (simp [Mask.round, RowId.at] at hf; done)
    | skip
  · have u0 : u.val ≠ 0 := fun z => hf (if_pos z)
    rw [show (Mask.key r u l).round (.batch nb) = 4 from if_neg u0]
    have := (mem_links hk).2 ⟨r, u, l, hu.1, by omega, hu.2, rfl⟩
    simp only [batchRound, List.mem_append, this, true_or]
  · rw [show (Mask.mask .tag i).round (.batch nb) = 4 by simp [Mask.round, RowId.at]]
    have := mem_tag.2 ⟨i, rfl⟩
    simp only [batchRound, List.mem_append, this, true_or, or_true]
  · rw [key_flight] at hf ⊢
    have : i.val < 9 := i.2
    split_ifs at hf ⊢
    · exact absurd rfl hf
    · have := (mem_key (c := 3) (by decide)).2 ⟨b, i, by omega, by omega, rfl⟩
      simp only [batchRound, List.mem_append, this, true_or, or_true]
    · have := (mem_key (c := 6) (by decide)).2 ⟨b, i, by omega, by omega, rfl⟩
      simp only [batchRound, List.mem_append, this, true_or, or_true]
  · simp only [Mask.round, RowId.at]
    have := i.2
    split_ifs
    · exact List.mem_append_left _ (List.mem_append_left _ ((b_gate hnb (c := 0) (m := fun i => i) (by decide)
        fun _ => (Nat.zero_add _).symm).2 ⟨t, hu, i, by omega, by omega, rfl⟩))
    · exact List.mem_append_left _ ((b_gate hnb (c := 2816) (by decide) fun _ => rfl).2 ⟨t, hu, i, by omega, by omega, rfl⟩)
    · have := (b_gate hnb (c := 3072) (n := 128) (by decide) fun _ => rfl).2 ⟨t, hu, i, by omega, by omega, rfl⟩
      simp only [batchRound, List.mem_append, this, true_or, or_true]
    · have e : i.val = 3200 := by simp only [RowId.size] at this; omega
      exact List.mem_append_left _ ((b_last hnb).2 ⟨t, hu, hn e, by rw [Fin.ext (b := ⟨3200, (by decide : 3200 < 3201)⟩) e]⟩)
  · exact List.mem_append_right _ ((b_cell hnb).2 ⟨t, hu, hn, i, rfl⟩)
  · simp only [Mask.round, RowId.at] at hf ⊢
    split_ifs at hf ⊢
    · exact absurd rfl hf
    · have := (b_cover hnb).2 ⟨t, hu, g, i, by omega, rfl⟩
      simp only [batchRound, List.mem_append, this, true_or, or_true]
  · exact List.mem_append_right _ ((b_nums hnb).2 ⟨t, hu, .inl ⟨j, i, rfl⟩⟩)
  · exact List.mem_append_right _ ((b_nums hnb).2 ⟨t, hu, .inr ⟨c, i, rfl⟩⟩)
  · exact rounds hu.1 (.inl ⟨j, rfl⟩) r u s hu.2
  · exact rounds hu.1 (.inr ⟨c, rfl⟩) r u s hu.2
  · simp only [Mask.round]
    split_ifs with hT
    · exact List.mem_append_right _ ((b_join6 hnb).2 ⟨t, hu.1, c, T, hu.2, hT, rfl⟩)
    · exact List.mem_append_right _ ((b_join5 hnb).2 ⟨t, hu.1, c, T, hu.2, hT, rfl⟩)
  · have := (b_lc hnb).2 ⟨b, hu, g, .inl rfl⟩
    simp only [Mask.round, batchRound, List.mem_append, this, true_or, or_true]
  · have := (b_lc hnb).2 ⟨b, hu, g, .inr rfl⟩
    simp only [Mask.round, batchRound, List.mem_append, this, true_or, or_true]
  · have := (b_sg hnb).2 ⟨b, hu, g, rfl⟩
    simp only [Mask.round, batchRound, List.mem_append, this, true_or, or_true]
  · have := mem_copies.2 ⟨σ, y, hu, rfl⟩
    simp only [Mask.round, batchRound, List.mem_append, this, true_or, or_true]
end Refine.MoulinUnaided.Prog.Ord
