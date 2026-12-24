import MoulinUnaided.Layout.Placing
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Proof.Placing
open Classical Finset MoulinUnaided.Box
variable {k : Kind}

theorem ten (hk : k.Valid) : k = .keygen ∨ k = .reshare ∨ k = .batch 1 ∨ k = .batch 2 ∨ k = .batch 3 ∨ k = .batch 4 ∨
    k = .batch 5 ∨ k = .batch 6 ∨ k = .batch 7 ∨ k = .batch 8 := by
  rcases k with _ | nb | _
  · simp
  · obtain ⟨h1, h2⟩ := hk
    interval_cases nb <;> simp
  · simp
def Main (k : Kind) (v : ℕ) : Prop := match k with
  | .keygen => v < 6551
  | .reshare => v < 9412
  | .batch nb => v < 2946 ∨ v % 16384 < 16356 ∧ 3 ≤ 12 * (v / 16384) + v % 16384 / 1363 ∧
      12 * (v / 16384) + v % 16384 / 1363 < 4 * nb + 3
theorem gap_batch (nb w : ℕ) : let L := (4 * nb + 2) / 12; let g := (Kind.batch nb).gap w
    w < 1143 ∧ g = 2946 + w ∨ 1143 ≤ w ∧ w - 1143 < 28 * L ∧ g = 16384 * ((w - 1143) / 28) + 16356 + (w - 1143) % 28 ∨
      1143 ≤ w ∧ 28 * L ≤ w - 1143 ∧ g = 16384 * L + 1363 * (4 * nb + 3 - 12 * L) + (w - 1143 - 28 * L) := by
  have h : (Kind.batch nb).full = (4 * nb + 2) / 12 := rfl
  simp only [Kind.gap, ← h]
  split_ifs <;> omega
theorem gap_facts (hk : k.Valid) (w : ℕ) : ¬ Main k (k.gap w) ∧ (w < k.gaps + 16384 * k.covers → k.gap w / 16384 < k.stacks) ∧
    (k.gap w / 16384 ≤ k.full ↔ w < k.gaps) ∧ ∀ w', k.gap w = k.gap w' → w = w' := by
  rcases k with _ | nb | _
  · simp only [Main, Kind.gap, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks, Kind.c]
    refine ⟨?_, ?_, ?_, fun w' => ?_⟩ <;> omega
  · have a := gap_batch nb w
    obtain ⟨h1, h2⟩ := hk
    refine ⟨?_, ?_, ?_, fun w' => ?_⟩
    on_goal 4 => have a' := gap_batch nb w'; revert a'; generalize (Kind.batch nb).gap w' = g'
    all_goals
      revert a
      generalize (Kind.batch nb).gap w = g
      simp only [Main, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks, Kind.c]
      interval_cases nb <;> omega
  · simp only [Main, Kind.gap, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks, Kind.c]
    refine ⟨?_, ?_, ?_, fun w' => ?_⟩ <;> omega
theorem width_cases (s : ℕ) : s ≤ k.full ∧ k.width s = k.c ∨ k.full < s ∧ k.width s = 1 := by
  unfold Kind.width; split_ifs <;> omega
def Lane (k : Kind) (v j : ℕ) : Prop := v / 16384 < k.stacks ∧ j < 3 + k.width (v / 16384)
theorem first_facts (hk : k.Valid) {s j : ℕ} (hs : s < k.stacks) (hj : j < 3 + k.width s) : k.first s + j < k.copies ∧
    ∀ s' j', s' < k.stacks → j' < 3 + k.width s' → k.first s + j = k.first s' + j' → s = s' ∧ j = j' := by
  have a := width_cases (k := k) s
  refine ⟨?_, fun s' j' => ?_⟩
  on_goal 2 => have a' := width_cases (k := k) s'; revert a'; generalize k.width s' = n'
  all_goals
    revert a hj
    generalize k.width s = n
    rcases ten hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Kind.copies, Kind.first, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks,
        Kind.c] at hs ⊢ <;> omega
theorem at_div (v j : ℕ) : k.atPlace v j / 16384 = k.first (v / 16384) + j := by unfold Kind.atPlace; omega
theorem at_mod (v j : ℕ) : k.atPlace v j % 16384 = v % 16384 := by unfold Kind.atPlace; omega
theorem at_inj (hk : k.Valid) {v j v' j' : ℕ} (h : Lane k v j) (h' : Lane k v' j') (e : k.atPlace v j = k.atPlace v' j') :
    v = v' ∧ j = j' := by
  have a := congrArg (· / 16384) e
  have b := congrArg (· % 16384) e
  simp only [at_div, at_mod] at a b
  have := (first_facts hk h.1 h.2).2 _ _ h'.1 h'.2 a
  omega
theorem at_lt (hk : k.Valid) {v j : ℕ} (h : Lane k v j) : k.atPlace v j / 16384 < k.copies := by
  rw [at_div]; exact (first_facts hk h.1 h.2).1

def gapNo (k : Kind) : RowId → ℕ → Option ℕ
  | .tag, u => u | .cover i g, u => some (2946 / k.c + 429 * Tn.no i + g + u) | _, _ => none
theorem slot_eq : ∀ i i' : Tn, 4089 ≤ Tn.start i ∧ (Tn.start i = Tn.start i' ∧ i.1.val = i'.1.val ∧ i.2.val = i'.2.val ∨
    Tn.start i + 1363 ≤ Tn.start i' ∨ Tn.start i' + 1363 ≤ Tn.start i) := by decide +kernel
theorem main_try {nb o : ℕ} (i : Tn) (ho : o < 1363) (hi : i.1.val < nb) :
    Main (.batch nb) (Tn.start i + o) ∧ (Tn.start i + o) / 16384 ≤ (4 * nb + 2) / 12 := by
  have h : Tn.no i < 4 * nb := by have := i.2.2; unfold Tn.no; omega
  have hσ := Nat.mod_lt (Tn.no i + 3) (show 0 < 12 by norm_num)
  have e := Nat.div_add_mod (Tn.no i + 3) 12
  unfold Main Tn.start
  generalize (Tn.no i + 3) / 12 = s at *
  generalize (Tn.no i + 3) % 12 = σ at *
  have a : (16384 * s + 1363 * σ + o) / 16384 = s := by omega
  have b : (16384 * s + 1363 * σ + o) % 16384 = 1363 * σ + o := by omega
  have c : (1363 * σ + o) / 1363 = σ := by omega
  rw [a, b, c]; omega
theorem row_facts (hk : k.Valid) {r : RowId} {u : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size) :
    (gapNo k r u).elim (Main k (k.rowAt r u) ∧ k.rowAt r u / 16384 ≤ k.full)
      fun w => w < k.rowed ∧ k.rowAt r u = k.gap w ∧ (r.size = 1 ∨ w < k.gaps) := by
  rcases k with _ | nb | _ <;> rcases r with _ | b | g | g | _ | ⟨x, y⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟨i, j⟩, g⟩ | ⟨⟨i, j⟩, g⟩ <;>
    simp [RowId.Uses, Kind.Deals, Kind.Block, Kind.Valid] at hr hk <;>
    simp only [gapNo, Option.elim, Kind.rowAt, Kind.rowed, Kind.gaps, Kind.full, Kind.blocks, Kind.c, RowId.size,
      Tn.no, reduceCtorEq, if_false, if_true, true_and, true_or, or_true, and_true, add_assoc] at hu ⊢ <;>
    first | exact main_try (i, j) (by omega) hr | (simp only [Main]; omega) | omega
theorem row_inj (hk : k.Valid) {r r' : RowId} {u u' : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size) (hr' : r'.Uses k)
    (hu' : k.c * u' < r'.size) (e : k.rowAt r u = k.rowAt r' u') : r = r' ∧ u = u' := by
  have a := row_facts hk hr hu
  have a' := row_facts hk hr' hu'
  have g := fun w => (gap_facts hk w).1
  have g' := fun w => (gap_facts hk w).2.2.2
  rcases h : gapNo k r u with _ | w <;> rcases h' : gapNo k r' u' with _ | w' <;> simp only [h, h', Option.elim] at a a'
  · clear a a' g g'
    rcases k with _ | nb | _ <;>
      rcases r with _ | b | g | g | _ | ⟨x, y⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟨i, j⟩, g⟩ | ⟨⟨i, j⟩, g⟩ <;>
      simp [RowId.Uses, Kind.Deals, Kind.Block, gapNo] at hr h <;>
      rcases r' with _ | b' | g' | g' | _ | ⟨x', y'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨⟨i', j'⟩, g'⟩ | ⟨⟨i', j'⟩, g'⟩ <;>
      simp [RowId.Uses, Kind.Deals, Kind.Block, gapNo] at hr' h' <;>
      (first | have := slot_eq (i, j) (i', j') | have := (slot_eq (i, j) (i, j)).1 | have := (slot_eq (i', j') (i', j')).1 | skip) <;>
      simp only [Kind.rowAt, Kind.c, RowId.size, reduceCtorEq, if_false, if_true, false_and, true_and,
        RowId.key.injEq, RowId.tie.injEq, RowId.omega.injEq, RowId.tz.injEq, RowId.gate.injEq, RowId.cell.injEq,
        RowId.digit.injEq, Prod.mk.injEq, Fin.ext_iff] at * <;> omega
  · exact absurd (a'.2.1 ▸ e ▸ a.1) (g w')
  · exact absurd (a.2.1 ▸ e.symm ▸ a'.1) (g w)
  · have hw := g' w w' (a.2.1.symm.trans (e.trans a'.2.1))
    have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨i, j⟩, g⟩ <;> simp only [gapNo, reduceCtorEq] at h <;>
      rcases r' with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨i', j'⟩, g'⟩ <;> simp only [gapNo, reduceCtorEq] at h' <;>
      simp only [Option.some.injEq, RowId.size, Tn.no, reduceCtorEq, false_and, true_and, RowId.cover.injEq, Prod.mk.injEq,
        Fin.ext_iff] at h h' hu hu' ⊢ <;> rcases hc with hc | hc <;> simp only [hc] at h h' hu hu' <;> omega
theorem row_lane (hk : k.Valid) {r : RowId} {u j : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size)
    (hj : j < 3 + k.c ∧ (r.size = 1 → j < 4)) : Lane k (k.rowAt r u) j := by
  have a := row_facts hk hr hu
  have hs : k.full < k.stacks ∧ k.rowed ≤ k.gaps + 16384 * k.covers ∧ 1 ≤ k.c := by
    refine ⟨by unfold Kind.stacks; omega, by unfold Kind.covers; omega, by cases k <;> simp [Kind.c]⟩
  have c := width_cases (k := k) (k.rowAt r u / 16384)
  unfold Lane
  rcases h : gapNo k r u with _ | w <;> simp only [h, Option.elim] at a
  · omega
  · have g := gap_facts hk w
    rw [a.2.1] at c ⊢
    omega

theorem twin_facts (hk : k.Valid) {t side : ℕ} (ht : t < k.spare) (hs : side < 2) :
    Lane k (k.gap (k.rowed + t / k.each)) (t % k.each + 3 * side) ∧ 0 < k.each ∧ k.each ≤ 3 := by
  have g := gap_facts hk (k.rowed + t / k.each)
  have c := width_cases (k := k) (k.gap (k.rowed + t / k.each) / 16384)
  have g1 := g.2.1; have g2 := g.2.2.1
  unfold Lane
  revert c g1 g2 ht
  generalize k.gap (k.rowed + t / k.each) / 16384 = v
  generalize k.width v = n
  have e : ∀ {k : Kind} {a b c d f g h i : ℕ}, [k.spare, k.each, k.gaps, k.covers, k.rowed, k.stacks, k.full, k.c] = [a, b, c, d, f, g, h, i] →
      k.spare = a ∧ k.each = b ∧ k.gaps = c ∧ k.covers = d ∧ k.rowed = f ∧ k.stacks = g ∧ k.full = h ∧ k.c = i := by simp
  rcases ten hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .keygen) (by decide : _ = [7040, 2, 9833, 0, 1473, 1, 0, 2])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .reshare) (by decide : _ = [0, 2, 6972, 0, 1473, 1, 0, 2])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 1) (by decide : _ = [11264, 3, 7986, 0, 2698, 1, 0, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 2) (by decide : _ = [14504, 1, 2534, 1, 4414, 2, 0, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 3) (by decide : _ = [22008, 3, 13466, 0, 6130, 2, 1, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 4) (by decide : _ = [504, 3, 8014, 0, 7846, 2, 1, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 5) (by decide : _ = [9384, 1, 2562, 1, 9562, 3, 1, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 6) (by decide : _ = [6648, 3, 13494, 0, 11278, 3, 2, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 7) (by decide : _ = [11432, 1, 8042, 1, 12994, 4, 2, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .batch 8) (by decide : _ = [4264, 1, 2590, 1, 14710, 4, 2, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
theorem spare_le : k.spare ≤ k.blind := min_le_left _ _
inductive Site | row (r : RowId) (u j : ℕ) | copy (σ x : ℕ) | twin (t side : ℕ)
def Site.at (k : Kind) : Site → ℕ
  | row r u j => k.atPlace (k.rowAt r u) j
  | copy σ x => 16384 * (k.copies + x % 3) + (1363 * σ + x / 3)
  | twin t side => k.twinAt t side
def Site.Ok (k : Kind) : Site → Prop
  | row r u j => r.Uses k ∧ k.c * u < r.size ∧ j < 3 + k.c ∧ (r.size = 1 → j < 4)
  | copy σ x => k.blocks ≠ 0 ∧ σ < 12 ∧ x < 2816 ∧ ∃ n < 4 * k.blocks, (n + 3) % 12 = σ
  | twin t side => t < k.blind + 11264 * k.blocks ∧ side < 2
def site (k : Kind) : Name → Option Site
  | .mask (.key r u l) => some (.row r u l)
  | .mask (.mask r i) => some (.row r (i / k.c) (3 + i % k.c))
  | .mask (.left τ) => some (.twin τ.no 0)
  | .mask (.right τ) => some (.twin τ.no 1)
  | .sign (.sg b g) => some (.twin (k.blind + 11264 * b + g) 0)
  | .mask (.sg b g) => some (.twin (k.blind + 11264 * b + g) 1)
  | .mask (.copy σ x) => some (.copy σ x)
  | .mask (.tw i) => some (.twin (1408 + tritNo i) 0)
  | .source i => some (.twin (1408 + tritNo i) 1)
  | _ => none
theorem fixed_eq (x : Name) : k.fixed x = (site k x).map (Site.at k) := by
  rcases x with (_ | _ | _ | _ | _ | _) | _ | (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
theorem twin_lt {τ : Factors} (h : τ.Uses k) : τ.no < k.blind := by
  rcases τ with ⟨b, i⟩ | ⟨b, g⟩
  · obtain rfl : k = .keygen := h
    simp only [Factors.no, Kind.blind]; omega
  · obtain ⟨nb, rfl, hb⟩ := h
    simp only [Factors.no, Kind.blind, Kind.blocks]; omega
theorem tritNo_lt (i : Trit) : tritNo i < 5632 := by
  obtain ⟨x | x, j⟩ := i <;> simp only [tritNo, Sum.elim_inl, Sum.elim_inr] <;> omega
theorem tritNo_inj {i i' : Trit} (e : tritNo i = tritNo i') : i = i' := by
  obtain ⟨x | x, j⟩ := i <;> obtain ⟨x' | x', j'⟩ := i' <;>
    simp only [tritNo, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] at e ⊢ <;> omega
theorem twin_low {τ : Factors} (h : τ.Uses k) (hk : k = .keygen) : τ.no < 1408 := by
  rcases τ with ⟨b, i⟩ | ⟨b, g⟩
  · simp only [Factors.no]; omega
  · obtain ⟨nb, rfl, hb⟩ := h; cases hk
theorem trit_ok (hk : k = .keygen) (i : Trit) : 1408 + tritNo i < k.blind := by
  have := tritNo_lt i; subst hk; simp only [Kind.blind]; omega
theorem block_lt {b : Fin 8} (h : k.Block b) : b.val < k.blocks := by obtain ⟨nb, rfl, hb⟩ := h; exact hb
theorem site_ok {x : Name} (hx : x.Uses k) {s : Site} (h : site k x = some s) : s.Ok k := by
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  rcases x with (_ | _ | _ | _ | _ | ⟨b, g⟩) | _ | (⟨r, u, l⟩ | ⟨r, i⟩ | _ | τ | τ | ⟨b, g⟩ | ⟨σ, x⟩ | t) | t <;>
    simp only [site, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · have := block_lt hx; exact ⟨by omega, by omega⟩
  · exact ⟨hx.1, hx.2, by omega, fun _ => by omega⟩
  · have := i.2
    refine ⟨hx, ?_, ?_, fun h1 => ?_⟩ <;> rcases hc with hc | hc <;> rw [hc] <;> omega
  · have := twin_lt hx; exact ⟨by omega, by omega⟩
  · have := twin_lt hx; exact ⟨by omega, by omega⟩
  · have := block_lt hx; exact ⟨by omega, by omega⟩
  · obtain ⟨⟨i, j⟩, hi, rfl⟩ := hx
    have : i.val < k.blocks := block_lt hi
    exact ⟨by omega, (Tn.slot _).2, x.2, 4 * i + j, by omega, rfl⟩
  · have := trit_ok hx t; exact ⟨by omega, by omega⟩
  · have := trit_ok hx t; exact ⟨by omega, by omega⟩
theorem site_inj {x y : Name} (hx : x.Uses k) (hy : y.Uses k) {s : Site} (h : site k x = some s) (h' : site k y = some s) :
    x = y := by
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  have tw {τ τ' : Factors} (a : τ.Uses k) (b : τ'.Uses k) (e : τ.no = τ'.no) : τ = τ' := by
    rcases τ with ⟨b, i⟩ | ⟨b, i⟩ <;> rcases τ' with ⟨b', i'⟩ | ⟨b', i'⟩ <;>
      simp only [Factors.no, Factors.Uses, Factors.gm.injEq, Factors.lc.injEq, Fin.ext_iff] at a b e ⊢
    · omega
    · obtain ⟨_, rfl, _⟩ := b; cases a
    · obtain ⟨_, rfl, _⟩ := a; cases b
    · omega
  rw [← h'] at h
  rcases x with (_ | _ | _ | _ | _ | ⟨b, g⟩) | _ | (⟨r, u, l⟩ | ⟨r, i⟩ | _ | τ | τ | ⟨b, g⟩ | ⟨σ, x⟩ | t) | t <;>
    rcases y with (_ | _ | _ | _ | _ | ⟨b', g'⟩) | _ | (⟨r', u', l'⟩ | ⟨r', i'⟩ | _ | τ' | τ' | ⟨b', g'⟩ | ⟨σ', x'⟩ | t') | t' <;>
    simp only [site, reduceCtorEq, Option.some.injEq, Site.row.injEq, Site.twin.injEq, Site.copy.injEq] at h h'
  all_goals first
    | exact h.2.elim
    | (obtain ⟨rfl, h1, h2⟩ := h; congr 2 <;> ext <;> rcases hc with hc | hc <;> (try simp only [hc] at h1 h2) <;> omega)
    | (obtain ⟨rfl, h1, h2⟩ := h; exfalso; omega)
    | (rw [tw hx hy h.1])
    | (rw [tritNo_inj (Nat.add_left_cancel h.1)])
    | (have := twin_low hx hy; exfalso; omega)
    | (have := twin_low hy hx; exfalso; omega)
    | (have := trit_ok hx t; exfalso; omega)
    | (have := trit_ok hy t'; exfalso; omega)
    | (have := twin_lt hx; exfalso; omega)
    | (have := twin_lt hy; exfalso; omega)
    | (congr 2 <;> ext <;> omega)
    | (exfalso; omega)
    | (obtain ⟨h1, h2⟩ := two' (b := b) (b' := b') g.2 g'.2 (by omega); rw [Fin.ext h1, Fin.ext h2])
theorem twin_region (hk : k.Valid) {t side : ℕ} (h : Site.Ok k (.twin t side)) (ht : ¬ t < k.spare) :
    k.twinsAt ≤ k.twinAt t side / 16384 ∧ k.twinAt t side / 16384 < k.plainAt := by
  have := spare_le (k := k)
  obtain ⟨h1, h2⟩ := h
  unfold Kind.twinAt Kind.plainAt Kind.twins
  rw [if_neg ht]; omega
theorem copy_region {σ x : ℕ} (h : Site.Ok k (.copy σ x)) :
    k.copies ≤ Site.at k (.copy σ x) / 16384 ∧ Site.at k (.copy σ x) / 16384 < k.twinsAt := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [Site.at, Kind.twinsAt, if_neg h1]; omega
theorem copies_le : k.copies ≤ k.twinsAt ∧ k.twinsAt ≤ k.plainAt := ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
theorem at_below (hk : k.Valid) {s : Site} (h : s.Ok k) : s.at k / 16384 < k.plainAt := by
  have c := copies_le (k := k)
  rcases s with ⟨r, u, j⟩ | ⟨σ, x⟩ | ⟨t, side⟩
  · have := at_lt hk (row_lane hk h.1 h.2.1 h.2.2); simp only [Site.at]; omega
  · have := copy_region h; omega
  · by_cases ht : t < k.spare
    · have := at_lt hk (twin_facts hk ht h.2).1; simp only [Site.at, Kind.twinAt, if_pos ht]; omega
    · exact (twin_region hk h ht).2
theorem row_ne_twin (hk : k.Valid) {r u j t side} (h : Site.Ok k (.row r u j)) (h' : Site.Ok k (.twin t side)) :
    Site.at k (.row r u j) ≠ Site.at k (.twin t side) := fun e => by
  have l := row_lane hk h.1 h.2.1 h.2.2
  by_cases ht : t < k.spare
  · simp only [Site.at, Kind.twinAt, if_pos ht] at e
    have v := (at_inj hk l (twin_facts hk ht h'.2).1 e).1
    have a := row_facts hk h.1 h.2.1
    rcases hg : gapNo k r u with _ | w <;> simp only [hg, Option.elim] at a
    · exact (gap_facts hk _).1 (v ▸ a.1)
    · have := (gap_facts hk w).2.2.2 _ (a.2.1.symm.trans v)
      generalize t / k.each = d at this; omega
  · have := at_lt hk l; have := twin_region hk h' ht; have := copies_le (k := k)
    simp only [Site.at] at e; rw [e] at *; omega
theorem at_injective (hk : k.Valid) {s s' : Site} (h : s.Ok k) (h' : s'.Ok k) (e : s.at k = s'.at k) : s = s' := by
  have c := copies_le (k := k)
  have cp {σ x r u j} (a : Site.Ok k (.copy σ x)) (b : Site.Ok k (.row r u j)) : Site.at k (.copy σ x) ≠ Site.at k (.row r u j) :=
    fun e => by have := copy_region a; have := at_lt hk (row_lane hk b.1 b.2.1 b.2.2); rw [e] at *; simp only [Site.at] at *; omega
  have ct {σ x t side} (a : Site.Ok k (.copy σ x)) (b : Site.Ok k (.twin t side)) :
      Site.at k (.copy σ x) ≠ Site.at k (.twin t side) := fun e => by
    have := copy_region a
    rw [e] at this
    by_cases ht : t < k.spare
    · have := at_lt hk (twin_facts hk ht b.2).1; simp only [Site.at, Kind.twinAt, if_pos ht] at *; omega
    · have := twin_region hk b ht; simp only [Site.at] at *; omega
  rcases s with ⟨r, u, j⟩ | ⟨σ, x⟩ | ⟨t, side⟩ <;> rcases s' with ⟨r', u', j'⟩ | ⟨σ', x'⟩ | ⟨t', side'⟩
  · obtain ⟨v, rfl⟩ := at_inj hk (row_lane hk h.1 h.2.1 h.2.2) (row_lane hk h'.1 h'.2.1 h'.2.2) e
    obtain ⟨rfl, rfl⟩ := row_inj hk h.1 h.2.1 h'.1 h'.2.1 v
    rfl
  · exact absurd e.symm (cp h' h)
  · exact absurd e (row_ne_twin hk h h')
  · exact absurd e (cp h h')
  · obtain ⟨-, a, b, -⟩ := h; obtain ⟨-, a', b', -⟩ := h'
    simp only [Site.at] at e
    have d := Nat.div_add_mod x 3; have d' := Nat.div_add_mod x' 3
    have m := Nat.mod_lt x (show 0 < 3 by norm_num); have m' := Nat.mod_lt x' (show 0 < 3 by norm_num)
    generalize x / 3 = q at *; generalize x % 3 = j at *; generalize x' / 3 = q' at *; generalize x' % 3 = j' at *
    have : q < 939 ∧ q' < 939 := by omega
    have l : 1363 * σ + q < 16384 ∧ 1363 * σ' + q' < 16384 := by omega
    have : j = j' := by revert l e; generalize 1363 * σ + q = y; generalize 1363 * σ' + q' = y'; omega
    have : σ = σ' := by omega
    congr 1 <;> omega
  · exact absurd e (ct h h')
  · exact absurd e.symm (row_ne_twin hk h' h)
  · exact absurd e.symm (ct h' h)
  · by_cases ht : t < k.spare <;> by_cases ht' : t' < k.spare
    · simp only [Site.at, Kind.twinAt, if_pos ht, if_pos ht'] at e
      obtain ⟨f, e0, e3⟩ := twin_facts hk ht h.2
      obtain ⟨v, l⟩ := at_inj hk f (twin_facts hk ht' h'.2).1 e
      have := (gap_facts hk _).2.2.2 _ v
      have m := Nat.div_add_mod t k.each; have m' := Nat.div_add_mod t' k.each
      have := Nat.mod_lt t e0; have := Nat.mod_lt t' e0
      have := h.2; have := h'.2
      have d : t / k.each = t' / k.each := by omega
      rw [d] at m
      have : side = side' := by omega
      congr 1 <;> omega
    · have := at_lt hk (twin_facts hk ht h.2).1; have := twin_region hk h' ht'
      simp only [Site.at] at e; rw [← e, Kind.twinAt, if_pos ht] at this; omega
    · have := at_lt hk (twin_facts hk ht' h'.2).1; have := twin_region hk h ht
      simp only [Site.at] at e; rw [e, Kind.twinAt, if_pos ht'] at this; omega
    · have := h.2; have := h'.2
      simp only [Site.at, Kind.twinAt, if_neg ht, if_neg ht'] at e; congr 1 <;> omega
end MoulinUnaided.Proof.Placing
