import Block.Joined.Layout.Placing
import MoulinUnaided.Proof.Placing.A5Site
/-! # The addresses that formulas give are apart -/
noncomputable section
namespace Block.Joined.Placing
open Classical Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinUnaided.Proof.Placing (tritNo_lt tritNo_inj)
variable {k : Kind}

def Main (k : Kind) (v : ℕ) : Prop := match k with
  | .keygen => v < 6551
  | .reshare => v < 9412
  | .block => v < 2946 ∨ v % 16384 < 16356 ∧ 3 ≤ 12 * (v / 16384) + v % 16384 / 1363 ∧ 12 * (v / 16384) + v % 16384 / 1363 < 241
theorem gap_block (w : ℕ) : let g := Kind.block.gap w
    w < 1143 ∧ g = 2946 + w ∨ 1143 ≤ w ∧ w < 1703 ∧ g = 16384 * ((w - 1143) / 28) + 16356 + (w - 1143) % 28 ∨
      1703 ≤ w ∧ g = 329043 + (w - 1703) := by
  intro g
  have e : g = if w < 1143 then 2946 + w else if w - 1143 < 28 * 20 then 16384 * ((w - 1143) / 28) + 16356 + (w - 1143) % 28
    else 16384 * 20 + 1363 * (238 + 3 - 12 * 20) + (w - 1143 - 28 * 20) := rfl
  clear_value g
  by_cases a : w < 1143
  · rw [if_pos a] at e; omega
  · by_cases b : w - 1143 < 28 * 20
    · rw [if_neg a, if_pos b] at e; omega
    · rw [if_neg a, if_neg b] at e; omega
theorem gap_facts (w : ℕ) : ¬ Main k (k.gap w) ∧ (w < k.gaps + 16384 * k.covers → k.gap w / 16384 < k.stacks) ∧
    (k.gap w / 16384 ≤ k.full ↔ w < k.gaps) ∧ ∀ w', k.gap w = k.gap w' → w = w' := by
  rcases k with _ | _ | _
  · simp only [Main, Kind.gap, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.tries, Kind.c]
    refine ⟨?_, ?_, ?_, fun w' => ?_⟩ <;> omega
  · have a := gap_block w
    refine ⟨?_, ?_, ?_, fun w' => ?_⟩
    on_goal 4 => have a' := gap_block w'; revert a'; generalize Kind.block.gap w' = g'
    all_goals
      revert a
      generalize Kind.block.gap w = g
      simp only [Main, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.tries, Kind.c]
      omega
  · simp only [Main, Kind.gap, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.tries, Kind.c]
    refine ⟨?_, ?_, ?_, fun w' => ?_⟩ <;> omega
theorem width_cases (s : ℕ) : s ≤ k.full ∧ k.width s = k.c ∨ k.full < s ∧ k.width s = 1 := by
  unfold Kind.width; split_ifs <;> omega
def Lane (k : Kind) (v j : ℕ) : Prop := v / 16384 < k.stacks ∧ j < 3 + k.width (v / 16384)
theorem first_facts {s j : ℕ} (hs : s < k.stacks) (hj : j < 3 + k.width s) : k.first s + j < k.copies ∧
    ∀ s' j', s' < k.stacks → j' < 3 + k.width s' → k.first s + j = k.first s' + j' → s = s' ∧ j = j' := by
  have a := width_cases (k := k) s
  refine ⟨?_, fun s' j' => ?_⟩
  on_goal 2 => have a' := width_cases (k := k) s'; revert a'; generalize k.width s' = n'
  all_goals
    revert a hj
    generalize k.width s = n
    cases k <;>
      simp only [Kind.copies, Kind.first, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.tries,
        Kind.c] at hs ⊢ <;> omega
theorem at_div (v j : ℕ) : k.atPlace v j / 16384 = k.first (v / 16384) + j := by unfold Kind.atPlace; omega
theorem at_mod (v j : ℕ) : k.atPlace v j % 16384 = v % 16384 := by unfold Kind.atPlace; omega
theorem at_inj {v j v' j' : ℕ} (h : Lane k v j) (h' : Lane k v' j') (e : k.atPlace v j = k.atPlace v' j') :
    v = v' ∧ j = j' := by
  have a := congrArg (· / 16384) e
  have b := congrArg (· % 16384) e
  simp only [at_div, at_mod] at a b
  have := (first_facts h.1 h.2).2 _ _ h'.1 h'.2 a
  omega
theorem at_lt {v j : ℕ} (h : Lane k v j) : k.atPlace v j / 16384 < k.copies := by
  rw [at_div]; exact (first_facts h.1 h.2).1

def gapNo (k : Kind) : RowId → ℕ → Option ℕ
  | .tag, u => u | .cover i g, u => some (2946 / k.c + 429 * i + g + u) | _, _ => none
theorem slot_eq (i i' : Tn) : 4089 ≤ Tn.start i ∧ (Tn.start i = Tn.start i' ∧ i.val = i'.val ∨
    Tn.start i + 1363 ≤ Tn.start i' ∨ Tn.start i' + 1363 ≤ Tn.start i) := by
  have e (j : Tn) : Tn.start j = 1363 * (j + 3) + 28 * ((j + 3) / 12) := by unfold Tn.start; omega
  have m {a b : ℕ} (h : a ≤ b) : (a + 3) / 12 ≤ (b + 3) / 12 := Nat.div_le_div_right (by omega)
  rw [e, e]
  rcases lt_trichotomy i.val i'.val with h | h | h
  · have := m h.le; omega
  · rw [h]; omega
  · have := m h.le; omega
theorem main_try {o : ℕ} (i : Tn) (ho : o < 1363) : Main .block (Tn.start i + o) ∧ (Tn.start i + o) / 16384 ≤ (238 + 2) / 12 := by
  have h := i.2
  have hσ := Nat.mod_lt (i + 3) (show 0 < 12 by norm_num)
  have e := Nat.div_add_mod (i + 3) 12
  unfold Main Tn.start
  generalize (i.val + 3) / 12 = s at *
  generalize (i.val + 3) % 12 = σ at *
  have a : (16384 * s + 1363 * σ + o) / 16384 = s := by omega
  have b : (16384 * s + 1363 * σ + o) % 16384 = 1363 * σ + o := by omega
  have c : (1363 * σ + o) / 1363 = σ := by omega
  rw [a, b, c]; omega
theorem row_facts {r : RowId} {u : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size) :
    (gapNo k r u).elim (Main k (k.rowAt r u) ∧ k.rowAt r u / 16384 ≤ k.full)
      fun w => w < k.rowed ∧ k.rowAt r u = k.gap w ∧ (r.size = 1 ∨ w < k.gaps) := by
  rcases k with _ | _ | _ <;> rcases r with _ | b | g | g | _ | ⟨x, y⟩ | i | i | ⟨i, g⟩ | ⟨i, g⟩ <;>
    simp [RowId.Uses, Kind.Deals] at hr <;>
    simp only [gapNo, Option.elim, Kind.rowAt, Kind.rowed, Kind.gaps, Kind.full, Kind.tries, Kind.c, RowId.size,
      reduceCtorEq, if_false, if_true, true_and, true_or, or_true, and_true, add_assoc] at hu ⊢ <;>
    first | exact main_try i (by omega) | (simp only [Main]; omega) | omega
theorem row_inj {r r' : RowId} {u u' : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size) (hr' : r'.Uses k)
    (hu' : k.c * u' < r'.size) (e : k.rowAt r u = k.rowAt r' u') : r = r' ∧ u = u' := by
  have a := row_facts hr hu
  have a' := row_facts hr' hu'
  have g := fun w => (gap_facts (k := k) w).1
  have g' := fun w => (gap_facts (k := k) w).2.2.2
  rcases h : gapNo k r u with _ | w <;> rcases h' : gapNo k r' u' with _ | w' <;> simp only [h, h', Option.elim] at a a'
  · clear a a' g g'
    rcases k with _ | _ | _ <;>
      rcases r with _ | b | g | g | _ | ⟨x, y⟩ | i | i | ⟨i, g⟩ | ⟨i, g⟩ <;>
      simp [RowId.Uses, Kind.Deals, gapNo] at hr h <;>
      rcases r' with _ | b' | g' | g' | _ | ⟨x', y'⟩ | i' | i' | ⟨i', g'⟩ | ⟨i', g'⟩ <;>
      simp [RowId.Uses, Kind.Deals, gapNo] at hr' h' <;>
      (first | have := slot_eq i i' | have := (slot_eq i i).1 | have := (slot_eq i' i').1 | skip) <;>
      simp only [Kind.rowAt, Kind.c, RowId.size, reduceCtorEq, if_false, if_true, false_and, true_and,
        RowId.key.injEq, RowId.tie.injEq, RowId.omega.injEq, RowId.tz.injEq, RowId.gate.injEq, RowId.cell.injEq,
        RowId.digit.injEq, Prod.mk.injEq, Fin.ext_iff] at * <;> omega
  · exact absurd (a'.2.1 ▸ e ▸ a.1) (g w')
  · exact absurd (a.2.1 ▸ e.symm ▸ a'.1) (g w)
  · have hw := g' w w' (a.2.1.symm.trans (e.trans a'.2.1))
    have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨i, g⟩ <;> simp only [gapNo, reduceCtorEq] at h <;>
      rcases r' with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨i', g'⟩ <;> simp only [gapNo, reduceCtorEq] at h' <;>
      simp only [Option.some.injEq, RowId.size, reduceCtorEq, false_and, true_and, RowId.cover.injEq, Prod.mk.injEq,
        Fin.ext_iff] at h h' hu hu' ⊢ <;> rcases hc with hc | hc <;> simp only [hc] at h h' hu hu' <;> omega
theorem row_lane {r : RowId} {u j : ℕ} (hr : r.Uses k) (hu : k.c * u < r.size)
    (hj : j < 3 + k.c ∧ (r.size = 1 → j < 4)) : Lane k (k.rowAt r u) j := by
  have a := row_facts hr hu
  have hs : k.full < k.stacks ∧ k.rowed ≤ k.gaps + 16384 * k.covers ∧ 1 ≤ k.c := by
    refine ⟨by unfold Kind.stacks; omega, by unfold Kind.covers; omega, by cases k <;> simp [Kind.c]⟩
  have c := width_cases (k := k) (k.rowAt r u / 16384)
  unfold Lane
  rcases h : gapNo k r u with _ | w <;> simp only [h, Option.elim] at a
  · omega
  · have g := gap_facts (k := k) w
    rw [a.2.1] at c ⊢
    omega

theorem twin_facts {t side : ℕ} (ht : t < k.spare) (hs : side < 2) :
    Lane k (k.gap (k.rowed + t / k.each)) (t % k.each + 3 * side) ∧ 0 < k.each ∧ k.each ≤ 3 := by
  have g := gap_facts (k := k) (k.rowed + t / k.each)
  have c := width_cases (k := k) (k.gap (k.rowed + t / k.each) / 16384)
  have g1 := g.2.1; have g2 := g.2.2.1
  unfold Lane
  revert c g1 g2 ht
  generalize k.gap (k.rowed + t / k.each) / 16384 = v
  generalize k.width v = n
  have e : ∀ {k : Kind} {a b c d f g h i : ℕ}, [k.spare, k.each, k.gaps, k.covers, k.rowed, k.stacks, k.full, k.c] = [a, b, c, d, f, g, h, i] →
      k.spare = a ∧ k.each = b ∧ k.gaps = c ∧ k.covers = d ∧ k.rowed = f ∧ k.stacks = g ∧ k.full = h ∧ k.c = i := by simp
  cases k
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .keygen) (by decide : _ = [7040, 2, 9833, 0, 1473, 1, 0, 2])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .block) (by decide : _ = [11944, 1, 16724, 6, 103084, 27, 20, 3])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e (k := .reshare) (by decide : _ = [0, 2, 6972, 0, 1473, 1, 0, 2])
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; omega
theorem spare_le : k.spare ≤ k.blind := min_le_left _ _
inductive Site | row (r : RowId) (u j : ℕ) | copy (γ σ x : ℕ) | twin (t side : ℕ)
def Site.at (k : Kind) : Site → ℕ
  | row r u j => k.atPlace (k.rowAt r u) j
  | copy γ σ x => 16384 * (k.copies + 3 * γ + x % 3) + (1363 * σ + x / 3)
  | twin t side => k.twinAt t side
def Site.Ok (k : Kind) : Site → Prop
  | row r u j => r.Uses k ∧ k.c * u < r.size ∧ j < 3 + k.c ∧ (r.size = 1 → j < 4)
  | copy γ σ x => k = .block ∧ σ < 12 ∧ x < 2816 ∧ γ < 4
  | twin t side => t < k.blind + 2816 * k.tries ∧ side < 2
def site (k : Kind) : Name → Option Site
  | .mask (.key r u l) => some (.row r u l)
  | .mask (.mask r i) => some (.row r (i / k.c) (3 + i % k.c))
  | .mask (.left τ) => some (.twin τ.no 0)
  | .mask (.right τ) => some (.twin τ.no 1)
  | .sign (.sg v) => some (.twin (k.blind + v) 0)
  | .mask (.sg v) => some (.twin (k.blind + v) 1)
  | .mask (.copy γ σ x) => some (.copy γ σ x)
  | .mask (.tw i) => some (.twin (1408 + tritNo i) 0)
  | .source i => some (.twin (1408 + tritNo i) 1)
  | _ => none
theorem fixed_eq (x : Name) : k.fixed x = (site k x).map (Site.at k) := by
  rcases x with (_ | _ | _ | _ | _ | _) | _ | (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
theorem twin_lt {τ : Factors} (h : τ.Uses k) : τ.no < k.blind := by
  rcases τ with ⟨b, i⟩ | l
  · obtain rfl : k = .keygen := h
    simp only [Factors.no, Kind.blind]; omega
  · obtain rfl : k = .block := h
    exact l.2
theorem twin_low {τ : Factors} (h : τ.Uses k) (hk : k = .keygen) : τ.no < 1408 := by
  rcases τ with ⟨b, i⟩ | l
  · simp only [Factors.no]; omega
  · obtain rfl : k = .block := h; cases hk
theorem trit_ok (hk : k = .keygen) (i : Trit) : 1408 + tritNo i < k.blind := by
  have := tritNo_lt i; subst hk; simp only [Kind.blind]; omega
theorem block_lt (v : Coord) (h : k = .block) : v.val < 2816 * k.tries := by subst h; exact v.2
theorem site_ok {x : Name} (hx : x.Uses k) {s : Site} (h : site k x = some s) : s.Ok k := by
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  rcases x with (_ | _ | _ | _ | _ | v) | _ | (⟨r, u, l⟩ | ⟨r, i⟩ | _ | τ | τ | v | ⟨γ, σ, x⟩ | t) | t <;>
    simp only [site, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · have := block_lt v hx; exact ⟨by omega, by omega⟩
  · exact ⟨hx.1, hx.2, by omega, fun _ => by omega⟩
  · have := i.2
    refine ⟨hx, ?_, ?_, fun h1 => ?_⟩ <;> rcases hc with hc | hc <;> rw [hc] <;> omega
  · have := twin_lt hx; exact ⟨by omega, by omega⟩
  · have := twin_lt hx; exact ⟨by omega, by omega⟩
  · have := block_lt v hx; exact ⟨by omega, by omega⟩
  · exact ⟨hx, σ.2, x.2, γ.2⟩
  · have := trit_ok hx t; exact ⟨by omega, by omega⟩
  · have := trit_ok hx t; exact ⟨by omega, by omega⟩
theorem site_inj {x y : Name} (hx : x.Uses k) (hy : y.Uses k) {s : Site} (h : site k x = some s) (h' : site k y = some s) :
    x = y := by
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  have tw {τ τ' : Factors} (a : τ.Uses k) (b : τ'.Uses k) (e : τ.no = τ'.no) : τ = τ' := by
    rcases τ with ⟨b, i⟩ | i <;> rcases τ' with ⟨b', i'⟩ | i' <;>
      simp only [Factors.no, Factors.Uses, Factors.gm.injEq, Factors.line.injEq, Fin.ext_iff] at a b e ⊢
    · omega
    · subst b; cases a
    · subst a; cases b
    · exact e
  rw [← h'] at h
  rcases x with (_ | _ | _ | _ | _ | v) | _ | (⟨r, u, l⟩ | ⟨r, i⟩ | _ | τ | τ | v | ⟨γ, σ, x⟩ | t) | t <;>
    rcases y with (_ | _ | _ | _ | _ | v') | _ | (⟨r', u', l'⟩ | ⟨r', i'⟩ | _ | τ' | τ' | v' | ⟨γ', σ', x'⟩ | t') | t' <;>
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
theorem twin_region {t side : ℕ} (h : Site.Ok k (.twin t side)) (ht : ¬ t < k.spare) :
    k.twinsAt ≤ k.twinAt t side / 16384 ∧ k.twinAt t side / 16384 < k.plainAt := by
  have := spare_le (k := k)
  obtain ⟨h1, h2⟩ := h
  unfold Kind.twinAt Kind.plainAt Kind.twins
  rw [if_neg ht]; omega
theorem copy_region {γ σ x : ℕ} (h : Site.Ok k (.copy γ σ x)) :
    k.copies ≤ Site.at k (.copy γ σ x) / 16384 ∧ Site.at k (.copy γ σ x) / 16384 < k.twinsAt := by
  obtain ⟨rfl, h2, h3, h4⟩ := h
  rw [show Kind.block.twinsAt = Kind.block.copies + 12 from rfl, Site.at]; omega
theorem copies_le : k.copies ≤ k.twinsAt ∧ k.twinsAt ≤ k.plainAt := ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
theorem at_below {s : Site} (h : s.Ok k) : s.at k / 16384 < k.plainAt := by
  have c := copies_le (k := k)
  rcases s with ⟨r, u, j⟩ | ⟨γ, σ, x⟩ | ⟨t, side⟩
  · have := at_lt (row_lane h.1 h.2.1 h.2.2); simp only [Site.at]; omega
  · have := copy_region h; omega
  · by_cases ht : t < k.spare
    · have := at_lt (twin_facts ht h.2).1; simp only [Site.at, Kind.twinAt, if_pos ht]; omega
    · exact (twin_region h ht).2
theorem row_ne_twin {r u j t side} (h : Site.Ok k (.row r u j)) (h' : Site.Ok k (.twin t side)) :
    Site.at k (.row r u j) ≠ Site.at k (.twin t side) := fun e => by
  have l := row_lane h.1 h.2.1 h.2.2
  by_cases ht : t < k.spare
  · simp only [Site.at, Kind.twinAt, if_pos ht] at e
    have v := (at_inj l (twin_facts ht h'.2).1 e).1
    have a := row_facts h.1 h.2.1
    rcases hg : gapNo k r u with _ | w <;> simp only [hg, Option.elim] at a
    · exact (gap_facts (k := k) _).1 (v ▸ a.1)
    · have := (gap_facts (k := k) w).2.2.2 _ (a.2.1.symm.trans v)
      generalize t / k.each = d at this; omega
  · have := at_lt l; have := twin_region h' ht; have := copies_le (k := k)
    simp only [Site.at] at e; rw [e] at *; omega
theorem at_injective {s s' : Site} (h : s.Ok k) (h' : s'.Ok k) (e : s.at k = s'.at k) : s = s' := by
  have c := copies_le (k := k)
  have cp {γ σ x r u j} (a : Site.Ok k (.copy γ σ x)) (b : Site.Ok k (.row r u j)) : Site.at k (.copy γ σ x) ≠ Site.at k (.row r u j) :=
    fun e => by have := copy_region a; have := at_lt (row_lane b.1 b.2.1 b.2.2); rw [e] at *; simp only [Site.at] at *; omega
  have ct {γ σ x t side} (a : Site.Ok k (.copy γ σ x)) (b : Site.Ok k (.twin t side)) :
      Site.at k (.copy γ σ x) ≠ Site.at k (.twin t side) := fun e => by
    have := copy_region a
    rw [e] at this
    by_cases ht : t < k.spare
    · have := at_lt (twin_facts ht b.2).1; simp only [Site.at, Kind.twinAt, if_pos ht] at *; omega
    · have := twin_region b ht; simp only [Site.at] at *; omega
  rcases s with ⟨r, u, j⟩ | ⟨γ, σ, x⟩ | ⟨t, side⟩ <;> rcases s' with ⟨r', u', j'⟩ | ⟨γ', σ', x'⟩ | ⟨t', side'⟩
  · obtain ⟨v, rfl⟩ := at_inj (row_lane h.1 h.2.1 h.2.2) (row_lane h'.1 h'.2.1 h'.2.2) e
    obtain ⟨rfl, rfl⟩ := row_inj h.1 h.2.1 h'.1 h'.2.1 v
    rfl
  · exact absurd e.symm (cp h' h)
  · exact absurd e (row_ne_twin h h')
  · exact absurd e (cp h h')
  · obtain ⟨-, a, b, -⟩ := h; obtain ⟨-, a', b', -⟩ := h'
    simp only [Site.at] at e
    have d := Nat.div_add_mod x 3; have d' := Nat.div_add_mod x' 3
    have m := Nat.mod_lt x (show 0 < 3 by norm_num); have m' := Nat.mod_lt x' (show 0 < 3 by norm_num)
    generalize x / 3 = q at *; generalize x % 3 = j at *; generalize x' / 3 = q' at *; generalize x' % 3 = j' at *
    have : q < 939 ∧ q' < 939 := by omega
    have l : 1363 * σ + q < 16384 ∧ 1363 * σ' + q' < 16384 := by omega
    have : 3 * γ + j = 3 * γ' + j' := by revert l e; generalize 1363 * σ + q = y; generalize 1363 * σ' + q' = y'; omega
    have : σ = σ' := by omega
    congr 1 <;> omega
  · exact absurd e (ct h h')
  · exact absurd e.symm (row_ne_twin h' h)
  · exact absurd e.symm (ct h' h)
  · by_cases ht : t < k.spare <;> by_cases ht' : t' < k.spare
    · simp only [Site.at, Kind.twinAt, if_pos ht, if_pos ht'] at e
      obtain ⟨f, e0, e3⟩ := twin_facts ht h.2
      obtain ⟨v, l⟩ := at_inj f (twin_facts ht' h'.2).1 e
      have := (gap_facts (k := k) _).2.2.2 _ v
      have m := Nat.div_add_mod t k.each; have m' := Nat.div_add_mod t' k.each
      have := Nat.mod_lt t e0; have := Nat.mod_lt t' e0
      have := h.2; have := h'.2
      have d : t / k.each = t' / k.each := by omega
      rw [d] at m
      have : side = side' := by omega
      congr 1 <;> omega
    · have := at_lt (twin_facts ht h.2).1; have := twin_region h' ht'
      simp only [Site.at] at e; rw [← e, Kind.twinAt, if_pos ht] at this; omega
    · have := at_lt (twin_facts ht' h'.2).1; have := twin_region h ht
      simp only [Site.at] at e; rw [e, Kind.twinAt, if_pos ht'] at this; omega
    · have := h.2; have := h'.2
      simp only [Site.at, Kind.twinAt, if_neg ht, if_neg ht'] at e; congr 1 <;> omega
end Block.Joined.Placing
