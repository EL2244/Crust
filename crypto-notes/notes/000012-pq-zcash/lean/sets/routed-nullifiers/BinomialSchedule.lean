import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Dedup
/-! The binomial schedule and its periodic extension. A node is its interval (lo, hi). -/
namespace RoutedTileTables

def len (W K : Nat) : Nat := (W + K).choose K

theorem len_succ (W K : Nat) : len (W+1) (K+1) = len W (K+1) + len (W+1) K := by
  unfold len
  have : W + 1 + (K + 1) = (W + 1 + K) + 1 := by omega
  rw [this, Nat.choose_succ_succ']
  have : W + (K + 1) = W + 1 + K := by omega
  rw [this]; omega
theorem len_pos (W K : Nat) : 0 < len W K := Nat.choose_pos (by omega)
theorem len_zl (K : Nat) : len 0 K = 1 := by simp [len]
theorem len_zr (W : Nat) : len W 0 = 1 := by simp [len]

def wr : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | W+1, K+1, a, e =>
      if e < a + len W (K+1) then (a, a + len W (K+1)) :: wr W (K+1) a e
      else wr (W+1) K (a + len W (K+1)) e
  | _, _, _, _ => []

def rd : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | W+1, K+1, a, e =>
      if e < a + len W (K+1) then rd W (K+1) a e
      else (a, a + len W (K+1)) :: rd (W+1) K (a + len W (K+1)) e
  | _, _, _, _ => []

/-- The intervals tile [p, e) exactly, in order. -/
def tiles (e : Nat) : Nat → List (Nat × Nat) → Prop
  | p, [] => p = e
  | p, x :: r => x.1 = p ∧ p < x.2 ∧ tiles e x.2 r

theorem wr_len : ∀ W K a e, (wr W K a e).length ≤ W
  | 0, _, _, _ => by simp [wr]
  | _+1, 0, _, _ => by simp [wr]
  | W+1, K+1, a, e => by
      rw [wr]; split_ifs
      · have := wr_len W (K+1) a e; simp; omega
      · exact wr_len (W+1) K _ e

theorem rd_len : ∀ W K a e, (rd W K a e).length ≤ K
  | 0, _, _, _ => by simp [rd]
  | _+1, 0, _, _ => by simp [rd]
  | W+1, K+1, a, e => by
      rw [rd]; split_ifs
      · exact rd_len W (K+1) a e
      · have := rd_len (W+1) K (a + len W (K+1)) e; simp; omega

/-- A written node contains the epoch, and is written by every epoch of its interval. -/
theorem wr_spec : ∀ W K a e, a ≤ e → ∀ x ∈ wr W K a e, a ≤ x.1 ∧ x.1 ≤ e ∧ e < x.2 ∧
    x.2 < a + len W K ∧ ∀ e', x.1 ≤ e' → e' < x.2 → x ∈ wr W K a e'
  | 0, _, _, _, _ => by simp [wr]
  | _+1, 0, _, _, _ => by simp [wr]
  | W+1, K+1, a, e, h => by
      intro x hx
      have hs := len_succ W K
      have hp := len_pos (W+1) K
      rw [wr] at hx; split_ifs at hx with hlt
      · rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨le_rfl, h, hlt, by simp only; omega, fun e' _ h2 => ?_⟩
          rw [wr, if_pos h2]; exact List.mem_cons_self
        · obtain ⟨a1, a2, a3, a4, a5⟩ := wr_spec W (K+1) a e h x hx
          refine ⟨a1, a2, a3, by omega, fun e' h1 h2 => ?_⟩
          rw [wr, if_pos (by omega)]; exact List.mem_cons_of_mem _ (a5 e' h1 h2)
      · obtain ⟨a1, a2, a3, a4, a5⟩ := wr_spec (W+1) K _ e (by omega) x hx
        refine ⟨by omega, a2, a3, by omega, fun e' h1 h2 => ?_⟩
        rw [wr, if_neg (by omega)]; exact a5 e' h1 h2

/-- A read node is closed, and is written by every epoch of its interval. -/
theorem rd_spec : ∀ W K a e, ∀ x ∈ rd W K a e, a ≤ x.1 ∧ x.2 ≤ e ∧
    ∀ e', x.1 ≤ e' → e' < x.2 → x ∈ wr W K a e'
  | 0, _, _, _ => by simp [rd]
  | _+1, 0, _, _ => by simp [rd]
  | W+1, K+1, a, e => by
      intro x hx
      rw [rd] at hx; split_ifs at hx with hlt
      · obtain ⟨a1, a2, a5⟩ := rd_spec W (K+1) a e x hx
        refine ⟨a1, a2, fun e' h1 h2 => ?_⟩
        rw [wr, if_pos (by omega)]; exact List.mem_cons_of_mem _ (a5 e' h1 h2)
      · rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨le_rfl, by simp only; omega, fun e' _ h2 => ?_⟩
          rw [wr, if_pos h2]; exact List.mem_cons_self
        · obtain ⟨a1, a2, a5⟩ := rd_spec (W+1) K _ e x hx
          refine ⟨by omega, a2, fun e' h1 h2 => ?_⟩
          rw [wr, if_neg (by omega)]; exact a5 e' h1 h2

theorem rd_tiles : ∀ W K a e, a ≤ e → e < a + len W K → tiles e a (rd W K a e)
  | 0, K, a, e, h1, h2 => by rw [len_zl] at h2; simp only [rd, tiles]; omega
  | W+1, 0, a, e, h1, h2 => by rw [len_zr] at h2; simp only [rd, tiles]; omega
  | W+1, K+1, a, e, h1, h2 => by
      have hs := len_succ W K
      have hp := len_pos W (K+1)
      rw [rd]; split_ifs with hlt
      · exact rd_tiles W (K+1) a e h1 hlt
      · exact ⟨rfl, by simp only; omega, rd_tiles (W+1) K _ e (by simp only; omega) (by simp only; omega)⟩

theorem tiles_mem (e : Nat) : ∀ r p, tiles e p r → ∀ y, p ≤ y → y < e → ∃ x ∈ r, x.1 ≤ y ∧ y < x.2
  | [], p, h, y, h1, h2 => by simp only [tiles] at h; omega
  | x :: r, p, h, y, h1, h2 => by
      obtain ⟨a1, _, a3⟩ := h
      by_cases hy : y < x.2
      · exact ⟨x, List.mem_cons_self, by omega, hy⟩
      · obtain ⟨z, hz, b⟩ := tiles_mem e r _ a3 y (by omega) h2
        exact ⟨z, List.mem_cons_of_mem _ hz, b⟩

/-- The binomial schedule attains the horizon choose (W+K) K. -/
theorem binomial_attains (W K a : Nat) :
    (∀ e, (wr W K a e).length ≤ W ∧ (rd W K a e).length ≤ K) ∧
    (∀ e' e, a ≤ e' → e' < e → e < a + (W + K).choose K →
      ∃ x ∈ rd W K a e, x ∈ wr W K a e') ∧
    (∀ e e', a ≤ e → e ≤ e' → ∀ x ∈ rd W K a e, x ∉ wr W K a e') := by
  refine ⟨fun e => ⟨wr_len _ _ _ _, rd_len _ _ _ _⟩, fun e' e h1 h2 h3 => ?_, fun e e' h1 h2 x hx hw => ?_⟩
  · obtain ⟨x, hx, b1, b2⟩ := tiles_mem e _ a (rd_tiles W K a e (by omega) h3) e' h1 h2
    exact ⟨x, hx, (rd_spec W K a e x hx).2.2 e' b1 b2⟩
  · have := (rd_spec W K a e x hx).2.1
    have := (wr_spec W K a e' (by omega) x hw).2.2.1
    omega

theorem closing (W K a e : Nat) (h1 : a ≤ e) (h2 : e + 1 < a + len W K) :
    ∃ x ∈ wr W K a e, x.2 = e + 1 := by
  obtain ⟨x, hx, hw⟩ := (binomial_attains W K a).2.1 e (e+1) h1 (by omega) h2
  have := (rd_spec W K a _ x hx).2.1
  have := (wr_spec W K a e h1 x hw).2.2.1
  exact ⟨x, hw, by omega⟩

/-! Periodic schedule: eras of L = len W K epochs, one extra label per entry, m era tiles read. -/
def era (L j : Nat) : Nat × Nat := (j * L, j * L + L)
def pwr (W K e : Nat) : List (Nat × Nat) :=
  era (len W K) (e / len W K) :: wr W K (e / len W K * len W K) e
def prd (W K m e : Nat) : List (Nat × Nat) :=
  (List.range' (e / len W K - m) (min m (e / len W K))).map (era (len W K)) ++
    rd W K (e / len W K * len W K) e

theorem era_bounds (L e : Nat) (h : 0 < L) : e / L * L ≤ e ∧ e < e / L * L + L :=
  ⟨Nat.div_mul_le_self e L, Nat.lt_div_mul_add h⟩

theorem pwr_open (W K e : Nat) : ∀ x ∈ pwr W K e, x.1 ≤ e ∧ e < x.2 := by
  intro x hx
  obtain ⟨b1, b2⟩ := era_bounds (len W K) e (len_pos W K)
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨b1, b2⟩
  · have := wr_spec W K _ e b1 x hx
    exact ⟨this.2.1, this.2.2.1⟩

theorem prd_closed (W K m e : Nat) : ∀ x ∈ prd W K m e, x.2 ≤ e := by
  intro x hx
  obtain ⟨b1, -⟩ := era_bounds (len W K) e (len_pos W K)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hj
    have : (j + 1) * len W K ≤ e / len W K * len W K := Nat.mul_le_mul_right _ (by omega)
    simp only [era]; rw [Nat.add_mul] at this; omega
  · exact (rd_spec W K _ e x hx).2.1

/-- Periodic schedule: W+1 labels, K+m lookups, every age up to m eras covered, for all time;
read labels are never written later; every epoch has a node closing right after it. -/
theorem periodic (W K m : Nat) :
    (∀ e, (pwr W K e).length ≤ W + 1 ∧ (prd W K m e).length ≤ K + m) ∧
    (∀ e' e, e' < e → e ≤ e' + m * (W + K).choose K → ∃ x ∈ prd W K m e, x ∈ pwr W K e') ∧
    (∀ e e', e ≤ e' → ∀ x ∈ prd W K m e, x ∉ pwr W K e') ∧
    (∀ e, ∃ x ∈ pwr W K e, x.2 = e + 1) := by
  have hp := len_pos W K
  refine ⟨fun e => ⟨?_, ?_⟩, fun e' e h1 h2 => ?_, fun e e' h x hx hw => ?_, fun e => ?_⟩
  · have := wr_len W K (e / len W K * len W K) e
    simp only [pwr, List.length_cons]; omega
  · have := rd_len W K (e / len W K * len W K) e
    simp only [prd, List.length_append, List.length_map, List.length_range']; omega
  · have hle : e' / len W K ≤ e / len W K := Nat.div_le_div_right (by omega)
    have hm : e / len W K ≤ e' / len W K + m := by
      have := Nat.div_le_div_right (c := len W K) h2
      rwa [show (W + K).choose K = len W K from rfl, Nat.add_mul_div_right _ _ hp] at this
    by_cases heq : e' / len W K = e / len W K
    · obtain ⟨b1, -⟩ := era_bounds (len W K) e' hp
      obtain ⟨-, b2⟩ := era_bounds (len W K) e hp
      rw [heq] at b1
      obtain ⟨x, hx, hw⟩ := (binomial_attains W K _).2.1 e' e b1 h1 b2
      exact ⟨x, List.mem_append_right _ hx, List.mem_cons_of_mem _ (heq ▸ hw)⟩
    · refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨e' / len W K, ?_, rfl⟩), List.mem_cons_self⟩
      rw [List.mem_range'_1]
      generalize e' / len W K = u at *
      generalize e / len W K = w at *
      omega
  · have := prd_closed W K m e x hx
    have := (pwr_open W K e' x hw).2
    omega
  · obtain ⟨b1, b2⟩ := era_bounds (len W K) e hp
    by_cases h : e + 1 < e / len W K * len W K + len W K
    · obtain ⟨x, hx, he⟩ := closing W K _ e b1 h
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
    · exact ⟨_, List.mem_cons_self, by simp only [era]; omega⟩

/-- Two nodes of a block with the same end are equal. -/
theorem end_unique : ∀ W K a e e', a ≤ e → a ≤ e' → ∀ x ∈ wr W K a e, ∀ y ∈ wr W K a e',
    x.2 = y.2 → x = y
  | 0, _, _, _, _, _, _ => by simp [wr]
  | _+1, 0, _, _, _, _, _ => by simp [wr]
  | W+1, K+1, a, e, e', h, h' => by
      intro x hx y hy hxy
      rw [wr] at hx hy
      split_ifs at hx hy with c1 c2 c2
      · rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
        · rfl
        · have := wr_spec W (K+1) a e' h' y hy; simp only at hxy; omega
        · have := wr_spec W (K+1) a e h x hx; simp only at hxy; omega
        · exact end_unique W (K+1) a e e' h h' x hx y hy hxy
      · have := wr_spec (W+1) K _ e' (by omega) y hy
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only at hxy; omega
        · have := wr_spec W (K+1) a e h x hx; omega
      · have := wr_spec (W+1) K _ e (by omega) x hx
        rcases List.mem_cons.1 hy with rfl | hy
        · simp only at hxy; omega
        · have := wr_spec W (K+1) a e' h' y hy; omega
      · exact end_unique (W+1) K _ e e' (by omega) (by omega) x hx y hy hxy

theorem wr_last (W K a e : Nat) (h : a ≤ e) (hl : e + 1 = a + len W K) : wr W K a e = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun x hx => by have := wr_spec W K a e h x hx; omega)

/-! Label slots, and the unit nodes. -/

/-- The nodes that contain e, each with its label slot. The recursion is nested, on W outside and K inside, so that the
kernel can evaluate it. -/
def wsK (left : Nat → Nat → Nat → List ((Nat × Nat) × Nat)) (W : Nat) : Nat → Nat → Nat → List ((Nat × Nat) × Nat)
  | 0, _, _ => []
  | K+1, a, e =>
      if e < a + len W (K+1) then ((a, a + len W (K+1)), W+1) :: left (K+1) a e
      else wsK left W K (a + len W (K+1)) e
def ws : Nat → Nat → Nat → Nat → List ((Nat × Nat) × Nat)
  | 0 => fun _ _ _ => []
  | W+1 => wsK (ws W) W
theorem ws_succ (W K a e) : ws (W+1) (K+1) a e =
    if e < a + len W (K+1) then ((a, a + len W (K+1)), W+1) :: ws W (K+1) a e
    else ws (W+1) K (a + len W (K+1)) e := rfl

theorem ws_fst : ∀ W K a e, (ws W K a e).map (·.1) = wr W K a e
  | 0, _, _, _ => by simp [ws, wsK, wr]
  | _+1, 0, _, _ => by simp [ws, wsK, wr]
  | W+1, K+1, a, e => by
      rw [ws_succ, wr]; split_ifs
      · rw [List.map_cons, ws_fst W (K+1) a e]
      · exact ws_fst (W+1) K _ e

/-- Lemma 1(a): the nodes that contain an epoch have distinct label slots in 1 .. W. -/
theorem slots_distinct : ∀ W K a e, (ws W K a e).Pairwise (fun x y => y.2 < x.2) ∧ ∀ x ∈ ws W K a e, 1 ≤ x.2 ∧ x.2 ≤ W
  | 0, _, _, _ => by simp [ws, wsK]
  | _+1, 0, _, _ => by simp [ws, wsK]
  | W+1, K+1, a, e => by
      rw [ws_succ]; split_ifs
      · obtain ⟨p, q⟩ := slots_distinct W (K+1) a e
        refine ⟨List.pairwise_cons.2 ⟨fun y hy => by have := q y hy; simp only; omega, p⟩, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · have := q x hx; omega
      · exact slots_distinct (W+1) K _ e

/-- A node has the same label slot at every epoch. -/
theorem slot_fixed : ∀ W K a e e', a ≤ e → a ≤ e' → ∀ x ∈ ws W K a e, ∀ y ∈ ws W K a e', x.1 = y.1 → x.2 = y.2
  | 0, _, _, _, _, _, _ => by simp [ws, wsK]
  | _+1, 0, _, _, _, _, _ => by simp [ws, wsK]
  | W+1, K+1, a, e, e', h, h' => by
      intro x hx y hy hxy
      have sp := fun W K a e h (z : (Nat × Nat) × Nat) (hz : z ∈ ws W K a e) =>
        wr_spec W K a e h z.1 (ws_fst W K a e ▸ List.mem_map_of_mem hz)
      have e2 := congrArg Prod.snd hxy
      rw [ws_succ] at hx hy
      split_ifs at hx hy with c1 c2 c2
      · rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
        · rfl
        · have := sp _ _ _ _ h' y hy; simp only at e2; omega
        · have := sp _ _ _ _ h x hx; simp only at e2; omega
        · exact slot_fixed W (K+1) a e e' h h' x hx y hy hxy
      · have := sp _ _ _ _ (by omega) y hy
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only at e2; omega
        · have := sp _ _ _ _ h x hx; omega
      · have := sp _ _ _ _ (by omega) x hx
        rcases List.mem_cons.1 hy with rfl | hy
        · simp only at e2; omega
        · have := sp _ _ _ _ h' y hy; omega
      · exact slot_fixed (W+1) K _ e e' (by omega) (by omega) x hx y hy hxy

/-- Lemma 1(d): a node that has ended by e lies inside a node that a spender at e reads. -/
theorem ended_inside : ∀ W K a e e', a ≤ e' → e < a + len W K → ∀ x ∈ wr W K a e', x.2 ≤ e →
    ∃ y ∈ rd W K a e, y.1 ≤ x.1 ∧ x.2 ≤ y.2
  | 0, _, _, _, _, _, _ => by simp [wr]
  | _+1, 0, _, _, _, _, _ => by simp [wr]
  | W+1, K+1, a, e, e', h, hl => by
      intro x hx he
      have hs := len_succ W K
      rw [wr] at hx; rw [rd]
      by_cases c1 : e' < a + len W (K+1) <;> by_cases c2 : e < a + len W (K+1) <;> simp only [c1, c2, if_true, if_false] at hx ⊢
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp only at he; omega
        · exact ended_inside W (K+1) a e e' h c2 x hx he
      · refine ⟨_, List.mem_cons_self, ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨le_rfl, le_rfl⟩
        · have := wr_spec W (K+1) a e' h x hx; simp only; omega
      · have := wr_spec (W+1) K _ e' (by omega) x hx; omega
      · obtain ⟨y, hy, q⟩ := ended_inside (W+1) K _ e e' (by omega) (by omega) x hx he
        exact ⟨y, List.mem_cons_of_mem _ hy, q⟩

/-- The slot of the node that ends at e + 1, or W + 1 if there is none in the segment. -/
def endSlot (W K a e : Nat) : Nat := (((ws W K a e).find? (·.1.2 = e + 1)).map (·.2)).getD (W + 1)

/-- The slot of the node that ends after e is at most every slot in use at e and at most W + 1, and if W > 0 and it is at most 1 then the unit node (e, e + 1) is written at e. -/
theorem endSlot_spec : ∀ W K a e, a ≤ e → e < a + len W K → (∀ x ∈ ws W K a e, endSlot W K a e ≤ x.2) ∧
    (endSlot W K a e ≤ W + 1) ∧ (0 < W → endSlot W K a e ≤ 1 → (e, e + 1) ∈ wr W K a e)
  | 0, _, _, _, _, _ => by simp [ws, wsK, endSlot]
  | _+1, 0, _, _, _, _ => by simp [ws, wsK, endSlot]
  | W+1, K+1, a, e, h, hl => by
      have hs := len_succ W K
      unfold endSlot
      rw [ws_succ, wr]; split_ifs with c
      · by_cases z : a + len W (K+1) = e + 1
        · have nil : ws W (K+1) a e = [] := List.map_eq_nil_iff.1 ((ws_fst ..).trans (wr_last W (K+1) a e h z.symm))
          rw [nil, List.find?_cons_of_pos (by simpa using z)]
          refine ⟨by simp, by simp, fun _ w => ?_⟩
          obtain rfl : W = 0 := by simpa using w
          rw [len_zl] at z ⊢
          obtain rfl : a = e := by omega
          exact List.mem_cons_self
        · obtain ⟨p, q, r⟩ := endSlot_spec W (K+1) a e h c
          obtain ⟨x, hx, he⟩ := closing W (K+1) a e h (by omega)
          have wl := wr_len W (K+1) a e
          have W0 : 0 < W := by have := List.length_pos_of_mem hx; omega
          rw [← ws_fst] at hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hy, by simpa using he⟩ :
            ((ws W (K+1) a e).find? (·.1.2 = e + 1)).isSome)
          rw [List.find?_cons_of_neg (by simpa using z)]
          unfold endSlot at p q r
          rw [hu] at p q r ⊢
          simp only [Option.map_some, Option.getD_some] at p q r ⊢
          refine ⟨fun x hx => ?_, by omega, fun _ w => List.mem_cons_of_mem _ (r W0 w)⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact q
          · exact p x hx
      · exact endSlot_spec (W+1) K _ e (by omega) (by omega)

/-- The inner nodes of A(e) with their slots: the nodes of the era's segment, and the extra node [e, e + 1) in the slot below
that of the node that ends at e + 1, unless that slot is 1. -/
def innerS (W K e : Nat) : List ((Nat × Nat) × Nat) :=
  let a := e / len W K * len W K
  ws W K a e ++ if endSlot W K a e ≤ 1 then [] else [((e, e + 1), endSlot W K a e - 1)]
def inner (W K e : Nat) : List (Nat × Nat) := (innerS W K e).map (·.1)

/-- Lemma 1(f): every epoch has a unit node, the inner nodes of an epoch have distinct slots in 1 .. W, and each contains
the epoch and starts in its era. -/
theorem inner_spec (W K e : Nat) (hW : 0 < W) : (e, e + 1) ∈ inner W K e ∧
    (innerS W K e).Pairwise (fun x y => y.2 < x.2) ∧ (∀ x ∈ innerS W K e, 1 ≤ x.2 ∧ x.2 ≤ W) ∧
    ∀ v ∈ inner W K e, v.1 ≤ e ∧ e < v.2 ∧ v.1 / len W K = e / len W K := by
  obtain ⟨b1, b2⟩ := era_bounds (len W K) e (len_pos W K)
  obtain ⟨p, q, r⟩ := endSlot_spec W K _ e b1 b2
  obtain ⟨s1, s2⟩ := slots_distinct W K (e / len W K * len W K) e
  have sp : ∀ v ∈ wr W K (e / len W K * len W K) e, v.1 ≤ e ∧ e < v.2 ∧ v.1 / len W K = e / len W K := fun v hv => by
    obtain ⟨a1, a2, a3, -⟩ := wr_spec W K _ e b1 v hv
    exact ⟨a2, a3, Nat.div_eq_of_lt_le a1 (by rw [Nat.add_mul]; omega)⟩
  simp only [inner, innerS, List.map_append, ws_fst]
  split_ifs with c
  · simpa using ⟨r hW c, s1, fun a b c h => s2 ((a, b), c) h, fun a b h => sp (a, b) h⟩
  · refine ⟨by simp, List.pairwise_append.2 ⟨s1, by simp, fun x hx y hy => ?_⟩, fun x hx => ?_, fun v hv => ?_⟩
    · rw [List.mem_singleton.1 hy]; have := p x hx; simp only; omega
    · rcases List.mem_append.1 hx with hx | hx
      · exact s2 x hx
      · rw [List.mem_singleton.1 hx]; simp only; omega
    · rcases List.mem_append.1 hv with hv | hv
      · exact sp v hv
      · obtain rfl : v = (e, e + 1) := by simpa using hv
        simp

/-- At the default, an era has 126 epochs and 181 inner nodes, so N = 182 with the era node. -/
theorem default_count : len 4 5 = 126 ∧ ((List.range 126).flatMap (inner 4 5)).dedup.length = 181 := by decide +kernel

#print axioms end_unique
#print axioms slots_distinct
#print axioms slot_fixed
#print axioms ended_inside
#print axioms inner_spec
#print axioms default_count
#print axioms binomial_attains
#print axioms rd_tiles
#print axioms periodic
end RoutedTileTables
