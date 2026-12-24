import Refine.MoulinUnaided.Proof.Program.OrderBatch
/-! # The labels of each round of key generation and of resharing -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Ord
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Box _root_.MoulinUnaided.Proof.Placing
variable {x : Lab} {V : View}

theorem conv_flight {k : Kind} {g : Fin 7} {i : Fin 1283} :
    (Mask.mask (.tie g) i).round k = if i.val < 1280 then (if k = .keygen then 6 else 4) else 0 := by
  simp only [Mask.round, RowId.at]; split_ifs <;> rfl
theorem mem_ranges {c : Cmp} : c ∈ keyRanges ↔ ∃ j, c = .good (.key j) := by simp [keyRanges, eq_comm]
theorem mem_caps {c : Cmp} : c ∈ keyCaps ↔ ∃ a b, c = .cap a b := by simp [keyCaps, Fin.exists_fin_two, or_assoc]
theorem mem_cands : x ∈ each 6 (fun c => pairTies (.cand (.key (.ofNat _ c)))) ↔ ∃ c i, x = .tie (.blind (.pair (.cand (.key c)) i)) := by
  simp only [mem_each, mem_pair]
  exact exists_fin (p := fun c => ∃ i, x = .tie (.blind (.pair (.cand (.key c)) i)))
theorem mem_gram : x ∈ ties 127 (fun i => .blind (.gram (.ofNat _ i))) ↔ ∃ i, x = .tie (.blind (.gram i)) :=
  mem_fin (m := fun i => .blind (.gram i))
theorem mem_bits : x ∈ ties 2 (maskAt .bits) ↔ ∃ i, x = .tie (.mask .bits i) := mem_fin (m := .mask .bits)
theorem link_shows {r : RowId} {u : Fin r.size} {l} (h1 : r.Uses V.k) (h2 : 0 < u.val) (h3 : V.k.c * u.val < r.size) :
    V.Shows (.tie (.key r u l)) ∧ (Lab.tie (.key r u l)).round V.k = 4 :=
  have f : (Mask.key r u l).round V.k = 4 := if_neg (by omega)
  ⟨shows_tie.2 ⟨⟨h1, h3⟩, by rw [f]; decide, trivial⟩, f⟩

theorem keygen_shows {n : ℕ} (e : V.k = .keygen) (h : x ∈ keygenRound n) : V.Shows x ∧ x.round V.k = n := by
  have ranges {r : ℕ} (hr : r < 5) (h : x ∈ roundTies keyRanges r) : V.Shows x ∧ x.round V.k = 5 + r := by
    obtain ⟨c, hc, u, s, h', rfl⟩ := (mem_rounds hr).1 h
    obtain ⟨j, rfl⟩ := mem_ranges.1 hc
    exact ⟨shows_tie.2 ⟨⟨e, h'⟩, by simp [Mask.round, Cmp.at], trivial⟩, rfl⟩
  have caps {r : ℕ} (hr : r < 5) (h : x ∈ roundTies keyCaps r) : V.Shows x ∧ x.round V.k = 12 + r := by
    obtain ⟨c, hc, u, s, h', rfl⟩ := (mem_rounds hr).1 h
    obtain ⟨a, b, rfl⟩ := mem_caps.1 hc
    exact ⟨shows_tie.2 ⟨⟨e, h'⟩, by simp [Mask.round, Cmp.at], trivial⟩, rfl⟩
  unfold keygenRound at h
  split at h
  · simp only [List.mem_append, mem_sums, mem_links (k := .keygen) trivial, mem_tw, mem_cands] at h
    rcases h with ((⟨l, rfl⟩ | ⟨r, u, l, h1, h2, h3, rfl⟩) | ⟨i, rfl⟩) | ⟨c, i, rfl⟩
    · exact ⟨.inl e, rfl⟩
    · exact link_shows (e ▸ h1) h2 (e ▸ h3)
    · exact ⟨shows_tie.2 ⟨e, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ⟨shows_tie.2 ⟨e, by simp [Mask.round], trivial⟩, rfl⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨i, rfl⟩ := mem_cube.1 h; exact ⟨e, rfl⟩
    · exact ranges (by decide) h
  · simp only [List.mem_append, mem_conv, mem_tz, mem_gm] at h
    rcases h with ((⟨g, i, hi, rfl⟩ | ⟨y, i, rfl⟩) | ⟨b, i, rfl | rfl⟩) | h
    · have f : (Mask.mask (.tie g) i).round V.k = 6 := by rw [conv_flight, if_pos hi, if_pos e]
      exact ⟨shows_tie.2 ⟨.inl e, by rw [f]; decide, trivial⟩, f⟩
    · exact ⟨shows_tie.2 ⟨e, by simp [Mask.round, RowId.at], trivial⟩, rfl⟩
    · exact ⟨shows_tie.2 ⟨e, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ⟨shows_tie.2 ⟨e, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ranges (by decide) h
  · simp only [List.mem_append, mem_tag, mem_gram] at h
    rcases h with (⟨i, rfl⟩ | ⟨i, rfl⟩) | h
    · have f : (Mask.mask .tag i).round V.k = 7 := by simp [Mask.round, RowId.at, e]
      exact ⟨shows_tie.2 ⟨trivial, by rw [f]; decide, trivial⟩, f⟩
    · exact ⟨shows_tie.2 ⟨e, by simp [Mask.round], trivial⟩, rfl⟩
    · exact ranges (by decide) h
  · exact ranges (by decide) h
  · exact ranges (by decide) h
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; exact ⟨e, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨e, rfl⟩
  · exact caps (by decide) h
  · exact caps (by decide) h
  · exact caps (by decide) h
  · exact caps (by decide) h
  · exact caps (by decide) h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨p, rfl⟩ := mem_spots.1 h; exact ⟨e, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_bits.1 h
      exact ⟨shows_tie.2 ⟨e, by simp [Mask.round, RowId.at], trivial⟩, rfl⟩
  · exact absurd h List.not_mem_nil

theorem keygen_lists (e : V.k = .keygen) (h : V.Shows x) : x ∈ keygenRound (x.round .keygen) := by
  rcases x with m | (⟨t, c⟩ | c) | a | l | p | i
  rotate_left
  · simp [View.Shows, Cand.Uses, Kind.Block, e] at h
  · exact List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩
  · fin_cases a <;> simp [Lab.round, keygenRound]
  · have := mem_sums.2 ⟨l, rfl⟩
    simp only [Lab.round, keygenRound, List.mem_append, this, true_or]
  · exact List.mem_append_left _ (mem_spots.2 ⟨p, rfl⟩)
  · exact List.mem_append_left _ (mem_cube.2 ⟨i, rfl⟩)
  obtain ⟨hu, hf, -⟩ := shows_tie.1 h
  rw [e] at hu hf
  show _ ∈ keygenRound (m.round _)
  rcases m with ⟨r, u, l⟩ | ⟨_ | b | g | g | _ | y | t | t | ⟨t, g⟩ | ⟨t, g⟩, i⟩ |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, i⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨a, b⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) |
    (⟨b, i⟩ | ⟨b, g⟩) | (⟨b, i⟩ | ⟨b, g⟩) | ⟨b, g⟩ | ⟨σ, y⟩ | i
  all_goals first
    | (simp [Mask.Uses, RowId.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, Factors.Uses, Kind.Block] at hu; done)
    | (simp [Mask.round, RowId.at] at hf; done)
    | skip
  · have u0 : u.val ≠ 0 := fun z => hf (if_pos z)
    rw [show (Mask.key r u l).round .keygen = 4 from if_neg u0]
    have := (mem_links (k := .keygen) trivial).2 ⟨r, u, l, hu.1, by omega, hu.2, rfl⟩
    simp only [keygenRound, List.mem_append, this, true_or, or_true]
  · rw [show (Mask.mask .tag i).round .keygen = 7 by simp [Mask.round, RowId.at]]
    exact List.mem_append_left _ (List.mem_append_left _ (mem_tag.2 ⟨i, rfl⟩))
  · have hi : i.val < 1280 := by by_contra z; exact hf (by rw [conv_flight, if_neg z])
    rw [conv_flight, if_pos hi, if_pos rfl]
    have := mem_conv.2 ⟨g, i, hi, rfl⟩
    simp only [keygenRound, List.mem_append, this, true_or]
  · exact List.mem_append_right _ (mem_bits.2 ⟨i, rfl⟩)
  · have := mem_tz.2 ⟨y, i, rfl⟩
    simp only [Mask.round, RowId.at, keygenRound, List.mem_append, this, true_or, or_true]
  · exact List.mem_append_right _ (mem_cands.2 ⟨c, i, rfl⟩)
  · have := (mem_rounds r.2).2 ⟨_, mem_ranges.2 ⟨c, rfl⟩, u, s, hu.2, rfl⟩
    show _ ∈ keygenRound (5 + r)
    fin_cases r <;> simp only [keygenRound, List.mem_append] <;> simp only [this, or_true]
  · have := (mem_rounds r.2).2 ⟨_, mem_caps.2 ⟨a, b, rfl⟩, u, s, hu.2, rfl⟩
    show _ ∈ keygenRound (12 + r)
    fin_cases r <;> exact this
  · have := mem_gram.2 ⟨i, rfl⟩
    simp only [Mask.round, keygenRound, List.mem_append, this, true_or, or_true]
  · have := mem_gm.2 ⟨b, i, .inl rfl⟩
    simp only [Mask.round, keygenRound, List.mem_append, this, true_or, or_true]
  · have := mem_gm.2 ⟨b, i, .inr rfl⟩
    simp only [Mask.round, keygenRound, List.mem_append, this, true_or, or_true]
  · have := mem_tw.2 ⟨i, rfl⟩
    simp only [Mask.round, keygenRound, List.mem_append, this, true_or, or_true]

theorem reshare_shows {n : ℕ} (e : V.k = .reshare) (h : x ∈ reshareRound n) : V.Shows x ∧ x.round V.k = n := by
  unfold reshareRound at h
  split at h
  · simp only [List.mem_append, mem_sums, mem_links (k := .reshare) trivial, mem_conv, mem_key (c := 3) (by decide), mem_tag] at h
    rcases h with (((⟨l, rfl⟩ | ⟨r, u, l, h1, h2, h3, rfl⟩) | ⟨g, i, hi, rfl⟩) | ⟨b, i, h1, h2, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨.inr e, rfl⟩
    · exact link_shows (e ▸ h1) h2 (e ▸ h3)
    · have f : (Mask.mask (.tie g) i).round V.k = 4 := by rw [conv_flight, if_pos hi, if_neg (by simp [e])]
      exact ⟨shows_tie.2 ⟨.inr e, by rw [f]; decide, trivial⟩, f⟩
    · have f : (Mask.mask (.key b) i).round V.k = 4 := by rw [key_flight, if_neg (by omega), if_pos (by omega)]
      exact ⟨shows_tie.2 ⟨by simp [Mask.Uses, RowId.Uses, e], by rw [f]; decide, trivial⟩, f⟩
    · have f : (Mask.mask .tag i).round V.k = 4 := by simp [Mask.round, RowId.at, e]
      exact ⟨shows_tie.2 ⟨trivial, by rw [f]; decide, trivial⟩, f⟩
  · obtain ⟨b, i, h1, h2, rfl⟩ := (mem_key (c := 6) (by decide)).1 h
    have f : (Mask.mask (.key b) i).round V.k = 5 := by rw [key_flight, if_neg (by omega), if_neg (by omega)]
    exact ⟨shows_tie.2 ⟨by simp [Mask.Uses, RowId.Uses, e], by rw [f]; decide, trivial⟩, f⟩
  · exact absurd h List.not_mem_nil

theorem reshare_lists (e : V.k = .reshare) (h : V.Shows x) : x ∈ reshareRound (x.round .reshare) := by
  rcases x with m | (⟨t, c⟩ | c) | a | l | p | i
  rotate_left
  iterate 3 simp [View.Shows, Cand.Uses, Kind.Block, e] at h
  · have := mem_sums.2 ⟨l, rfl⟩
    simp only [Lab.round, reshareRound, List.mem_append, this, true_or]
  iterate 2 simp [View.Shows, e] at h
  obtain ⟨hu, hf, -⟩ := shows_tie.1 h
  rw [e] at hu hf
  show _ ∈ reshareRound (m.round _)
  rcases m with ⟨r, u, l⟩ | ⟨_ | b | g | g | _ | y | t | t | ⟨t, g⟩ | ⟨t, g⟩, i⟩ |
    (⟨⟨t, j⟩ | ⟨t, c⟩ | c, i⟩ | ⟨⟨t, j⟩ | (⟨t, c⟩ | c) | ⟨a, b⟩, r, u, s⟩ | ⟨t, c, T⟩ | i) |
    (⟨b, i⟩ | ⟨b, g⟩) | (⟨b, i⟩ | ⟨b, g⟩) | ⟨b, g⟩ | ⟨σ, y⟩ | i
  all_goals first
    | (simp [Mask.Uses, RowId.Uses, Blind.Uses, NumId.Uses, Cand.Uses, Cmp.Uses, Factors.Uses, Kind.Block] at hu; done)
    | (simp [Mask.round, RowId.at] at hf; done)
    | skip
  · have u0 : u.val ≠ 0 := fun z => hf (if_pos z)
    rw [show (Mask.key r u l).round .reshare = 4 from if_neg u0]
    have := (mem_links (k := .reshare) trivial).2 ⟨r, u, l, hu.1, by omega, hu.2, rfl⟩
    simp only [reshareRound, List.mem_append, this, true_or, or_true]
  · rw [show (Mask.mask .tag i).round .reshare = 4 by simp [Mask.round, RowId.at]]
    exact List.mem_append_right _ (mem_tag.2 ⟨i, rfl⟩)
  · rw [key_flight] at hf ⊢
    have : i.val < 9 := i.2
    split_ifs at hf ⊢
    · exact absurd rfl hf
    · have := (mem_key (c := 3) (by decide)).2 ⟨b, i, by omega, by omega, rfl⟩
      simp only [reshareRound, List.mem_append, this, true_or, or_true]
    · exact (mem_key (c := 6) (by decide)).2 ⟨b, i, by omega, by omega, rfl⟩
  · have hi : i.val < 1280 := by by_contra z; exact hf (by rw [conv_flight, if_neg z])
    rw [conv_flight, if_pos hi, if_neg (by simp)]
    have := mem_conv.2 ⟨g, i, hi, rfl⟩
    simp only [reshareRound, List.mem_append, this, true_or, or_true]
end Refine.MoulinUnaided.Prog.Ord
