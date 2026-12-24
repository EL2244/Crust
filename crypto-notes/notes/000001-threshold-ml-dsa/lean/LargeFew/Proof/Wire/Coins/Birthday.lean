import LargeFew.Proof.Wire.Coins.Guess

/-! # A fresh commitment meets an earlier one or a named entry with chance 2^-512 each -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical Toss
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Signer}

/-- The cells that hold 64 bytes. -/
inductive Spot (p : Profile) | hash (j : p.Signer) (n i : ℕ) (e : Word) | seal (j : p.Signer) (n i : ℕ)
def Spot.cell : Spot p → Table R | hash j n i e => hc j n i e | «seal» j n i => .seal j n i
def Spot.get (T : Cells R) : Spot p → Option Digest | hash j n i e => T (hc j n i e) | «seal» j n i => T (.seal j n i)
abbrev Aims (p : Profile) := List (p.Signer × ℕ × ℕ × Digest)
/-- Two cells hold one value, or a call has given an entry that was named before. -/
def Bad (T : Cells R) (G : Aims p) : Prop := (∃ s s' c, s ≠ s' ∧ Spot.get T s = some c ∧ Spot.get T s' = some c) ∨
  ∃ y ∈ G, ∃ e, T (hc y.1 y.2.1 y.2.2.1 e) = some y.2.2.2
def size (T : Cells R) : ℕ∞ := {s | Spot.get T s ≠ none}.encard
variable {T T' : Cells R} {G : Aims p}
theorem get_grows (h : Grows T T') {s c} (e : Spot.get T s = some c) : Spot.get T' s = some c := by cases s <;> exact h _ _ e
theorem Bad.grows (b : Bad T G) (h : Grows T T') {G'} (s : G ⊆ G') : Bad T' G' :=
  b.imp (fun ⟨s, s', c, a, b, d⟩ => ⟨s, s', c, a, get_grows h b, get_grows h d⟩) fun ⟨y, m, e, u⟩ => ⟨y, s m, e, h _ _ u⟩
theorem get_off {z : Table R} {s : Spot p} (h : s.cell ≠ z) (v) : Spot.get (update T z v) s = Spot.get T s := by cases s <;> exact update_of_ne h ..
theorem cell_inj {s s' : Spot p} (h : s.cell (R := R) = s'.cell) : s = s' := by cases s <;> cases s' <;> cases h <;> rfl
/-- A fresh value at a spot. -/
theorem ro_spot (s : Spot p) (h : Spot.get T s = none) (φ : Cells R → ℝ≥0∞) : ∃ put : Digest → Cells R, mean (ro Table.law s.cell T) (fun r => φ r.2) =
    mean (unif Digest) (fun v => φ (put v)) ∧ ∀ v, Spot.get (put v) s = some v ∧ ∀ s' ≠ s, Spot.get (put v) s' = Spot.get T s' := by
  cases s with
  | hash j n i e => exact ⟨fun v => update T (hc j n i e) (some v), by rw [Spot.cell, ro_none _ (T := T) (z := hc j n i e) h, mean_map]; rfl,
      fun v => ⟨by simp [Spot.get], fun s' ne => get_off (fun w => ne (cell_inj (s' := .hash j n i e) w)) _⟩⟩
  | «seal» j n i => exact ⟨fun v => update T (.seal j n i) (some v), by rw [Spot.cell, ro_none _ (T := T) (z := Table.seal j n i) h, mean_map]; rfl,
      fun v => ⟨by simp [Spot.get], fun s' ne => get_off (fun w => ne (cell_inj (s' := .seal j n i) w)) _⟩⟩
def unread (Z : Finset (Spot p)) (T : Cells R) : ℕ := #{s ∈ Z | Spot.get T s = none}
theorem bad_ro {Z : Finset (Spot p)} {m : ℕ} {z : Table R} (hz : ∀ s : Spot p, s.cell = z → s ∈ Z) (hm : size T + unread Z T + G.length ≤ m) :
    (∀ r ∈ (ro Table.law z T).support, size r.2 + unread Z r.2 ≤ size T + unread Z T) ∧
    mean (ro Table.law z T) (fun r => ind (Bad r.2 G) + unread Z r.2 * ((m : ℝ≥0∞) / 2 ^ 512)) ≤ ind (Bad T G) + unread Z T * (m / 2 ^ 512) := by
  by_cases new : ∃ s : Spot p, s.cell = z ∧ Spot.get T s = none
  swap
  · have same (r) (hr : r ∈ (ro Table.law z T).support) : Spot.get r.2 = Spot.get T := funext fun s => by
      obtain ⟨a, -, b⟩ := grows_ro z T r hr
      by_cases e : s.cell = z
      · obtain ⟨c, u⟩ := Option.ne_none_iff_exists'.1 fun w => new ⟨s, e, w⟩
        rw [u, get_grows a u]
      · cases s <;> exact b _ e
    refine ⟨fun r hr => by simp only [size, unread, same r hr, le_refl], mean_le _ fun r hr => ?_⟩
    have e (j n i e) : r.2 (hc j n i e) = T (hc j n i e) := congrFun (same r hr) (.hash j n i e)
    simp only [Bad, unread, same r hr, e, le_refl]
  obtain ⟨s, rfl, h⟩ := new
  have less {T' : Cells R} {v} (a : Spot.get T' s = some v) (b : ∀ s' ≠ s, Spot.get T' s' = Spot.get T s') : unread Z T' + 1 = unread Z T ∧ size T' ≤ size T + 1 := by
    refine ⟨?_, le_trans (Set.encard_le_encard fun y hy => ?_) (Set.encard_insert_le _ s)⟩
    · rw [unread, unread, ← card_erase_add_one (s := {y ∈ Z | Spot.get T y = none}) (a := s) (mem_filter.2 ⟨hz s rfl, h⟩)]
      congr 2; ext y
      by_cases e : y = s
      · simp [e, a]
      · simp [e, b y e]
    · by_cases e : y = s
      · exact .inl e
      · exact .inr (by rwa [Set.mem_setOf_eq, b y e] at hy)
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨-, a, b⟩ := grows_ro _ T r hr
    have : ∃ v, Spot.get r.2 s = some v := by cases s <;> exact ⟨_, a⟩
    obtain ⟨c, d⟩ := less this.choose_spec fun s' ne => by cases s' <;> exact b _ fun w => ne (cell_inj w)
    rw [← c, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc]; gcongr
  obtain ⟨put, e, w⟩ := ro_spot s h fun T' => ind (Bad T' G) + unread Z T' * ((m : ℝ≥0∞) / 2 ^ 512)
  rw [e]
  let S : Set Digest := {c | ∃ y, Spot.get T y = some c} ∪ {c | c ∈ G.map (·.2.2.2)}
  have card : S.encard ≤ m := by
    refine (Set.encard_union_le _ _).trans (le_trans (add_le_add ?_ ?_) (le_trans (add_le_add_left le_self_add _) hm))
    · refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (fun y => (Spot.get T y).getD 0) _)
      rintro c ⟨y, u⟩; exact ⟨y, by simp [u], by simp [u]⟩
    · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le
  have hit := mean_unif_set S m card
  rw [show (Fintype.card Digest : ℝ≥0∞) = 2 ^ 512 by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]] at hit
  have step (v) : ind (Bad (put v) G) ≤ ind (Bad T G) + ind (v ∈ S) := by
    refine le_trans (ind_mono ?_) (ind_or_le _ _)
    rintro (⟨y, y', c, ne, a, b⟩ | ⟨y, m, e, u⟩)
    · by_cases d : y = s
      · subst d; cases (w v).1.symm.trans a; exact .inr (.inl ⟨y', (w v).2 y' ne.symm ▸ b⟩)
      by_cases d' : y' = s
      · subst d'; cases (w v).1.symm.trans b; exact .inr (.inl ⟨y, (w v).2 y ne ▸ a⟩)
      exact .inl (.inl ⟨y, y', c, ne, (w v).2 y d ▸ a, (w v).2 y' d' ▸ b⟩)
    · by_cases d : Spot.hash y.1 y.2.1 y.2.2.1 e = s
      · subst d; cases (w v).1.symm.trans u; exact .inr (.inr (List.mem_map.2 ⟨y, m, rfl⟩))
      · exact .inl (.inr ⟨y, m, e, ((w v).2 _ d).symm.trans u⟩)
  refine (mean_mono _ (g' := fun v => ind (v ∈ S) + (ind (Bad T G) + (unread Z T - 1 : ℕ) * ((m : ℝ≥0∞) / 2 ^ 512))) fun v _ => ?_).trans ?_
  · rw [← (less (w v).1 (w v).2).1, Nat.add_sub_cancel, ← add_assoc, add_comm (ind (v ∈ S))]; exact add_le_add_left (step v) _
  · rw [mean_add_const, ← (less (w 0).1 (w 0).2).1, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc (ind _), add_comm]
    exact add_le_add_right hit _
theorem bad_run {α : Type} {c : OnCells R α} {P : Table R → Prop} (o : Only P c) {Z : Finset (Spot p)} {m : ℕ} (hz : ∀ s : Spot p, P s.cell → s ∈ Z)
    (hm : size T + unread Z T + G.length ≤ m) : Wp Table.law c T (fun _ T' => size T' ≤ size T + #Z) ∧
    mean (lawWith (ro Table.law) c T) (fun r => ind (Bad r.2 G)) ≤ ind (Bad T G) + #Z * ((m : ℝ≥0∞) / 2 ^ 512) := by
  suffices Wp Table.law c T (fun _ T' => size T' ≤ size T + unread Z T) ∧
      mean (lawWith (ro Table.law) c T) (fun r => ind (Bad r.2 G)) ≤ ind (Bad T G) + unread Z T * ((m : ℝ≥0∞) / 2 ^ 512) by
    have u : unread Z T ≤ #Z := card_filter_le _ _
    exact ⟨this.1.mono fun _ _ e => e.trans (by gcongr), this.2.trans (by gcongr)⟩
  induction c generalizing T with
  | ret a => exact ⟨Wp.pure le_self_add, (mean_pure ..).le.trans le_self_add⟩
  | draw l k ih =>
    refine ⟨fun r hr => ?_, (mean_bind ..).le.trans (mean_le _ fun b _ => (ih b (o b) hm).2)⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (ih b (o b) hm).1 r hr
  | ask x k ih =>
    obtain ⟨a, b⟩ := bad_ro (G := G) (z := x) (fun s e => hz s (e ▸ o.1)) hm
    have next (r) (hr : r ∈ (ro Table.law x T).support) := ih r.1 (o.2 _) ((add_le_add_left (a r hr) _).trans hm)
    refine ⟨fun r hr => ?_, (mean_bind ..).le.trans ((mean_mono _ fun r hr => (next r hr).2).trans b)⟩
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ((next u hu).1 r hr).trans (a u hu)

/-- The spots that a post may read. -/
def spots : Post R → Finset (Spot p)
  | .hash j n i e => {.hash j n i e}
  | .draw j n _ => univ.image fun i : Fin p.most => .seal j n i
  | .list j l _ => (insert j l.signers).image fun i => .seal i (l.coin.1.salt i) l.coin.2
  | .test _ l _ e _ => l.signers.image fun i => .hash i (l.coin.1.salt i) l.coin.2 (e i)
  | _ => ∅
theorem mem_spots {B : Rec p} {M : Coins p} {x : Post R} (a : B.Allows C Cs x) (s : Spot p) (h : Reads M x s.cell) : s ∈ spots x := by
  cases x with
  | other z => cases h; cases s <;> exact (a trivial).elim
  | hash => exact mem_singleton.2 (cell_inj (s' := .hash ..) h.2)
  | draw => obtain ⟨i, e⟩ := h; exact mem_image.2 ⟨i, mem_univ _, (cell_inj (s' := .seal ..) e).symm⟩
  | macs | take => obtain ⟨i, e⟩ := h; cases s <;> cases e
  | list =>
    rcases h with ⟨i, m, e⟩ | e
    · exact mem_image.2 ⟨i, m, (cell_inj (s' := .seal ..) e).symm⟩
    · cases s <;> cases e
  | test => obtain ⟨i, m, -, e⟩ := h; exact mem_image.2 ⟨i, m, (cell_inj (s' := .hash ..) e).symm⟩

end LargeFew.Wire.Coins'
