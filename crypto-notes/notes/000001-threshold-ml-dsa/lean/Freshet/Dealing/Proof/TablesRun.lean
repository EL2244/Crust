import Freshet.Dealing.Proof.Tables
/-! # The own commitment table over a run of the lazy game (for `TablesRare`)

`ΦT` (Proof/Tables.lean) rises at a fresh commitment read by at most `(B + N + 1)/2^512`, where `B` bounds the openings at
a label, and at a deal by the dealer's entries over `2^512`. To keep `B` bounded along a run, the steps here carry a count:
`SumD`, the number of own commitment entries that are not a drawn lot's write. A step with count `r` raises `SumD` by at
most `r` (its commitment reads), and from a state with `SumD + r ≤ S` it raises `ΦT` by at most its charge. -/
noncomputable section
namespace Freshet.Dealing.Tables
open Common ShortLived Classical Finset Function Freshet.Dealing.Clash
open scoped ENNReal

variable {G : Setting}
/-- Whether the lazy game has drawn the lot of a label. -/
def drawnL (st : LState G) (L : Label G) : ℕ := if (st.lots L.1 L.2.1 L.2.2).isSome then 1 else 0
/-- **The count**: own commitment entries, over all labels, beside the one write of each drawn lot. -/
def SumD (st : LState G) : ℕ := ∑ L : Label G, (cnt (dig st.own) L - drawnL st L)

theorem cnt_le_sumD (st : LState G) (L : Label G) : cnt (dig st.own) L ≤ SumD st + 1 := by
  have h1 : cnt (dig st.own) L - drawnL st L ≤ SumD st :=
    Finset.single_le_sum (f := fun L => cnt (dig st.own) L - drawnL st L) (fun _ _ => Nat.zero_le _) (mem_univ L)
  have h2 : drawnL st L ≤ 1 := by unfold drawnL; split <;> omega
  omega

/-- A program of the lazy game that raises the count by at most `r` and, from a state with count plus `r` at most `S`,
raises `ΦT` by at most `k` in the mean. -/
structure GB {α : Type} (S r : ℕ) (k : ℝ≥0∞) (p : LM G α) : Prop where
  bound : ∀ st T, SumD st + r ≤ S → mean (lawWith (RO G) (p.run st) T) (fun x => ΦT x.1.2) ≤ ΦT st + k
  sum : ∀ st T, ∀ x ∈ (lawWith (RO G) (p.run st) T).support, SumD x.1.2 ≤ SumD st + r

theorem GB.mono {α : Type} {S r r' : ℕ} {k k' : ℝ≥0∞} {p : LM G α} (h : GB S r k p) (hr : r ≤ r') (hk : k ≤ k') :
    GB S r' k' p :=
  ⟨fun st T hs => (h.bound st T (by omega)).trans (by gcongr), fun st T x hx => (h.sum st T x hx).trans (by omega)⟩

theorem gb_pure {α : Type} {S : ℕ} (a : α) : GB S 0 0 (pure a : LM G α) := by
  refine ⟨fun st T _ => ?_, fun st T x hx => ?_⟩
  · show mean (lawWith (RO G) (pure (a, st)) T) (fun x => ΦT x.1.2) ≤ ΦT st + 0
    rw [mean_lawWith_pure]; simp
  · have : x ∈ (lawWith (RO G) (pure (a, st)) T).support := hx
    rw [mem_lawWith_pure] at this; subst this; simp

theorem gb_bind {α β : Type} {S r₁ r₂ : ℕ} {k₁ k₂ : ℝ≥0∞} {p : LM G α} {f : α → LM G β}
    (hp : GB S r₁ k₁ p) (hf : ∀ a, GB S r₂ k₂ (f a)) : GB S (r₁ + r₂) (k₁ + k₂) (p >>= f) := by
  refine ⟨fun st T hs => ?_, fun st T x hx => ?_⟩
  · rw [StateT.run_bind, mean_lawWith_seq]
    calc mean (lawWith (RO G) (p.run st) T) (fun x => mean (lawWith (RO G) ((f x.1.1).run x.1.2) x.2) fun y => ΦT y.1.2)
        ≤ mean (lawWith (RO G) (p.run st) T) (fun x => ΦT x.1.2 + k₂) :=
          mean_mono _ fun x hx => (hf x.1.1).bound x.1.2 x.2 (by have := hp.sum st T x hx; omega)
      _ = mean (lawWith (RO G) (p.run st) T) (fun x => ΦT x.1.2) + k₂ := mean_add_const _ _ _
      _ ≤ ΦT st + k₁ + k₂ := by gcongr; exact hp.bound st T (by omega)
      _ = ΦT st + (k₁ + k₂) := add_assoc _ _ _
  · rw [StateT.run_bind, mem_lawWith_seq] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have := (hf y.1.1).sum y.1.2 y.2 x hx
    have := hp.sum st T y hy
    omega

theorem gb_bind0 {α β : Type} {S : ℕ} {p : LM G α} {f : α → LM G β} (hp : GB S 0 0 p) (hf : ∀ a, GB S 0 0 (f a)) :
    GB S 0 0 (p >>= f) := by simpa using gb_bind hp hf

theorem gb_get {S : ℕ} : GB S 0 0 (get : LM G (LState G)) := by
  refine ⟨fun st T _ => ?_, fun st T x hx => ?_⟩
  · show mean (lawWith (RO G) (pure (st, st)) T) (fun x => ΦT x.1.2) ≤ ΦT st + 0
    rw [mean_lawWith_pure]; simp
  · have : x ∈ (lawWith (RO G) (pure (st, st)) T).support := hx
    rw [mem_lawWith_pure] at this; subst this; simp

theorem gb_modify {S : ℕ} {f : LState G → LState G} (hΦ : ∀ st, ΦT (f st) ≤ ΦT st) (hs : ∀ st, SumD (f st) ≤ SumD st) :
    GB S 0 0 (modify f : LM G Unit) := by
  refine ⟨fun st T _ => ?_, fun st T x hx => ?_⟩
  · show mean (lawWith (RO G) (pure (PUnit.unit, f st)) T) (fun x => ΦT x.1.2) ≤ ΦT st + 0
    rw [mean_lawWith_pure]; simpa using hΦ st
  · have : x ∈ (lawWith (RO G) (pure (PUnit.unit, f st)) T).support := hx
    rw [mem_lawWith_pure] at this; subst this; simpa using hs st

/-- A program of the base oracles leaves the state. -/
theorem gb_lift {α : Type} {S : ℕ} (m : O G α) : GB S 0 0 (StateT.lift m : LM G α) := by
  refine ⟨fun st T _ => ?_, fun st T x hx => ?_⟩
  · show mean (lawWith (RO G) ((fun a => (a, st)) <$> m) T) (fun x => ΦT x.1.2) ≤ ΦT st + 0
    rw [mean_lawWith_map]; simp
  · have : x ∈ (lawWith (RO G) ((fun a => (a, st)) <$> m) T).support := hx
    rw [mem_lawWith_map] at this
    obtain ⟨y, _, rfl⟩ := this; exact Nat.le_add_right _ _

theorem gb_ite {α : Type} {S r : ℕ} {k : ℝ≥0∞} {c : Prop} [Decidable c] {p q : LM G α} (hp : GB S r k p) (hq : GB S r k q) :
    GB S r k (if c then p else q) := by split_ifs; exacts [hp, hq]

theorem gb_forM {β : Type} {S : ℕ} (l : List β) {f : β → LM G PUnit} (h : ∀ b, GB S 0 0 (f b)) : GB S 0 0 (l.forM f) := by
  induction l with
  | nil => exact gb_pure _
  | cons b l ih => exact gb_bind0 (h b) fun _ => ih

theorem gb_foldlM {β γ : Type} {S : ℕ} (l : List β) {f : γ → β → LM G γ} (h : ∀ acc b, GB S 0 0 (f acc b)) (init : γ) :
    GB S 0 0 (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact gb_pure _
  | cons b l ih => exact gb_bind0 (h init b) fun acc => ih acc
/-! ## Counting openings -/
theorem cnt_eq (D : Label G × Op → Option Dig) (L : Label G) : cnt D L = ({p : Op | D (L, p) ≠ none} : Set Op).ncard := by
  unfold cnt; exact Nat.card_coe_set_eq _

theorem cnt_update_le (D : Label G × Op → Option Dig) (x : Label G × Op) (d : Dig) (L : Label G) :
    cnt (update D x (some d)) L ≤ cnt D L + (if L = x.1 then 1 else 0) := by
  rw [cnt_eq, cnt_eq]
  by_cases hL : L = x.1
  · rw [if_pos hL]
    have hsub : {p : Op | update D x (some d) (L, p) ≠ none} ⊆ {p : Op | D (L, p) ≠ none} ∪ {x.2} := by
      intro p hp
      by_cases hp' : p = x.2
      · exact .inr hp'
      · left
        have hne : (L, p) ≠ x := fun e => hp' (by rw [← e])
        simpa [update_of_ne hne] using hp
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    simp
  · rw [if_neg hL, add_zero]
    have hsub : {p : Op | update D x (some d) (L, p) ≠ none} ⊆ {p : Op | D (L, p) ≠ none} := by
      intro p hp
      have hne : (L, p) ≠ x := fun e => hL (by rw [← e])
      simpa [update_of_ne hne] using hp
    exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ## A read -/
theorem sumD_read (st : LState G) (z : Point G) (v : z.Ans) :
    SumD (readSt st z v) ≤ SumD st + (if ∃ a op, z = .commit a op then 1 else 0) := by
  unfold SumD
  by_cases hc : ∃ a op, z = .commit a op
  · rw [if_pos hc]
    obtain ⟨a, op, rfl⟩ := hc
    have hd : dig (readSt st (.commit a op) v).own = update (dig st.own) (a, op) (some v.1) := dig_put st.own (a, op) v
    have hdr : ∀ L, drawnL (readSt st (.commit a op) v) L = drawnL st L := fun L => rfl
    calc ∑ L, (cnt (dig (readSt st (.commit a op) v).own) L - drawnL (readSt st (.commit a op) v) L)
        ≤ ∑ L, ((cnt (dig st.own) L - drawnL st L) + (if L = a then 1 else 0)) := by
          refine Finset.sum_le_sum fun L _ => ?_
          rw [hd, hdr]
          have := cnt_update_le (dig st.own) (a, op) v.1 L
          simp only at this
          split_ifs at this ⊢ <;> omega
      _ = ∑ L, (cnt (dig st.own) L - drawnL st L) + 1 := by
          rw [Finset.sum_add_distrib]; simp
  · rw [if_neg hc]
    have hd : dig (readSt st z v).own = dig st.own := by
      funext x; simp only [readSt, dig]
      rw [update_of_ne (fun e => hc ⟨x.1, x.2, e.symm⟩)]
    have hdr : ∀ L, drawnL (readSt st z v) L = drawnL st L := fun L => rfl
    simp only [hd, hdr]; omega

theorem bound_lRead (st : LState G) (z : Point G) (B : ℕ) (hB : ∀ a, cnt (dig st.own) a ≤ B) (T : BTab G) :
    mean (lawWith (RO G) ((lRead z).run st) T) (fun r => ΦT r.1.2) ≤
      ΦT st + (if ∃ a op, z = .commit a op then ((B + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig else 0) := by
  show mean (lawWith (RO G) (lRead z st) T) (fun r => ΦT r.1.2) ≤ ΦT st + _
  unfold lRead
  by_cases hz : z.Own
  · rw [if_pos hz]
    rcases h : st.own z with _ | v
    · simp only [h]
      rw [mean_lawWith_sample_seq]
      by_cases hc : ∃ a op, z = .commit a op
      · obtain ⟨a, op, rfl⟩ := hc
        rw [if_pos ⟨a, op, rfl⟩]
        have hpt : ∀ v : Dig × RangeKeys.Cover G.toSetting,
            ΦT (readSt st (.commit a op) v) ≤ ind (v.1 ∈ Near st a) + ΦT st := by
          intro v
          unfold ΦT
          refine (ind_mono fun hb => (bad_read st a op v h hb).symm).trans ?_
          exact ind_or_le _ _
        calc mean (Point.law (Point.commit a op)) (fun v => mean (lawWith (RO G)
              (pure (v, readSt st (.commit a op) v)) T) fun r => ΦT r.1.2)
            = mean (unif (Dig × RangeKeys.Cover G.toSetting)) (fun v => ΦT (readSt st (.commit a op) v)) := by
              simp only [mean_lawWith_pure]; rfl
          _ ≤ mean (unif (Dig × RangeKeys.Cover G.toSetting)) (fun v => ind (v.1 ∈ Near st a) + ΦT st) :=
              mean_mono _ fun v _ => hpt v
          _ = mean (unif (Dig × RangeKeys.Cover G.toSetting)) (fun v => ind (v.1 ∈ Near st a)) + ΦT st :=
              mean_add_const _ _ _
          _ ≤ ((cnt (dig st.own) a + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig + ΦT st := by gcongr; exact near_mean st a
          _ ≤ ΦT st + ((B + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
              rw [add_comm]; gcongr; exact hB a
      · push Not at hc
        calc _ = mean (Point.law z) (fun v => ΦT (readSt st z v)) := by simp only [mean_lawWith_pure]; rfl
          _ = mean (Point.law z) (fun _ => ΦT st) := by
              congr 1; funext v; unfold ΦT; rw [propext (bad_readSt_other st z v hc)]
          _ ≤ ΦT st + _ := by rw [mean_const]; exact le_self_add
    · simp only [h]
      rw [mean_lawWith_pure]; exact le_self_add
  · rw [if_neg hz, mean_lawWith_map]
    simp only [mean_const]; exact le_self_add

/-- **A read** counts one opening if it reads a commitment point, and then raises `ΦT` by at most `(S + N + 1)/2^512`. -/
theorem gb_lRead {S : ℕ} (z : Point G) :
    GB S (if ∃ a op, z = .commit a op then 1 else 0)
      (if ∃ a op, z = .commit a op then ((S + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig else 0) (lRead z) := by
  refine ⟨fun st T hs => ?_, fun st T x hx => ?_⟩
  · by_cases hc : ∃ a op, z = .commit a op
    · have hB : ∀ a, cnt (dig st.own) a ≤ S := fun a => by
        have := cnt_le_sumD st a; rw [if_pos hc] at hs; omega
      exact bound_lRead st z S hB T
    · have := bound_lRead st z (SumD st + 1) (cnt_le_sumD st) T
      rw [if_neg hc] at this ⊢; exact this
  · have hx' : x ∈ (lawWith (RO G) (lRead z st) T).support := hx
    unfold lRead at hx'
    split_ifs at hx' with hz
    · rcases h : st.own z with _ | v
      · simp only [h, lawWith_sample_seq, PMF.mem_support_bind_iff, lawWith_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hx'
        obtain ⟨v, _, rfl⟩ := hx'
        exact sumD_read st z v
      · simp only [h, lawWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hx'
        subst hx'; exact Nat.le_add_right _ _
    · rw [mem_lawWith_map] at hx'
      obtain ⟨r', _, rfl⟩ := hx'; exact Nat.le_add_right _ _

/-! ## Steps that raise nothing -/
/-- A program whose every outcome has no larger `ΦT` and count. -/
theorem gb_pointwise {α : Type} {S : ℕ} {p : LM G α}
    (h : ∀ st T, ∀ x ∈ (lawWith (RO G) (p.run st) T).support, ΦT x.1.2 ≤ ΦT st ∧ SumD x.1.2 ≤ SumD st) :
    GB S 0 0 p :=
  ⟨fun st T _ => by rw [add_zero]; exact mean_le _ fun x hx => (h st T x hx).1,
   fun st T x hx => by rw [add_zero]; exact (h st T x hx).2⟩

theorem sumD_afterLot (st : LState G) (e : Label G) (y : G.Bits × Op) (w : Dig × RangeKeys.Cover G.toSetting)
    (hl : st.lots e.1 e.2.1 e.2.2 = none) : SumD (afterLot st e y w) ≤ SumD st := by
  unfold SumD
  refine Finset.sum_le_sum fun L _ => ?_
  have hd : dig (afterLot st e y w).own = update (dig st.own) (e, y.2) (some w.1) := dig_put st.own (e, y.2) w
  rw [hd]
  have hc := cnt_update_le (dig st.own) (e, y.2) w.1 L
  simp only at hc
  by_cases hL : L = e
  · subst hL
    have h1 : drawnL (afterLot st L y w) L = 1 := by simp [drawnL, afterLot, update]
    have h0 : drawnL st L = 0 := by simp [drawnL, hl]
    rw [h1, h0, if_pos rfl] at *
    omega
  · have hdr : drawnL (afterLot st e y w) L = drawnL st L := by
      obtain ⟨κ, i, a⟩ := e; obtain ⟨κ', i', a'⟩ := L
      simp only [drawnL, afterLot]
      by_cases hκ : κ' = κ
      · subst hκ; by_cases hi : i' = i
        · subst hi; have ha : a' ≠ a := fun ha => hL (by rw [ha]); simp [update, ha]
        · simp [update, hi]
      · simp [update, hκ]
    rw [hdr, if_neg hL] at *
    omega

/-- A program kept to one start state. -/
def GBFrom {α : Type} (S r : ℕ) (k : ℝ≥0∞) (st : LState G) (p : LM G α) : Prop :=
  ∀ T, (SumD st + r ≤ S → mean (lawWith (RO G) (p.run st) T) (fun x => ΦT x.1.2) ≤ ΦT st + k) ∧
    ∀ x ∈ (lawWith (RO G) (p.run st) T).support, SumD x.1.2 ≤ SumD st + r

theorem gb_of_from {α : Type} {S r : ℕ} {k : ℝ≥0∞} {p : LM G α} (h : ∀ st, GBFrom S r k st p) : GB S r k p :=
  ⟨fun st T hs => (h st T).1 hs, fun st T => (h st T).2⟩

theorem gbfrom_get_bind {α : Type} {S r : ℕ} {k : ℝ≥0∞} {st : LState G} {f : LState G → LM G α}
    (h : GBFrom S r k st (f st)) : GBFrom S r k st (get >>= f) := by
  intro T
  have e : (get >>= f).run st = (f st).run st := by simp [StateT.run_bind, StateT.run_get]
  rw [e]; exact h T

theorem gbfrom_of_gb {α : Type} {S r : ℕ} {k : ℝ≥0∞} {st : LState G} {p : LM G α} (h : GB S r k p) :
    GBFrom S r k st p := fun T => ⟨h.bound st T, h.sum st T⟩

/-- The run of a hidden draw leaves the state and gives some value. -/
theorem hid_run (st : LState G) (i : HidIdx G) :
    ∃ m : O G i.Val, (hid i).run st = (fun y => (y, st)) <$> m := by
  dsimp only [hid, StateT.run]
  split
  · rename_i v _; exact ⟨pure v, by simp⟩
  · exact ⟨hidRead i, rfl⟩

theorem gbfrom_hid_bind {α : Type} {S : ℕ} {st : LState G} (i : HidIdx G) {g : i.Val → LM G α}
    (h : ∀ y, GBFrom S 0 0 st (g y)) : GBFrom S 0 0 st (hid i >>= g) := by
  intro T
  obtain ⟨m, eh⟩ := hid_run st i
  have e : (hid i >>= g).run st = m >>= fun y => (g y).run st := by
    rw [StateT.run_bind, eh]; simp [map_eq_bind_pure_comp]
  rw [e]
  refine ⟨fun hs => ?_, fun x hx => ?_⟩
  · rw [mean_lawWith_seq]
    exact mean_le _ fun y _ => ((h y.1 y.2).1 hs)
  · rw [mem_lawWith_seq] at hx
    obtain ⟨y, _, hx⟩ := hx
    exact (h y.1 y.2).2 x hx

theorem gbfrom_pure_state {α : Type} {S : ℕ} {st st' : LState G} {p : LM G α} (a : α) (e : p.run st = pure (a, st'))
    (hΦ : ΦT st' ≤ ΦT st) (hs : SumD st' ≤ SumD st) : GBFrom S 0 0 st p := by
  intro T
  rw [e]
  refine ⟨fun _ => ?_, fun x hx => ?_⟩
  · rw [mean_lawWith_pure, add_zero]; exact hΦ
  · rw [mem_lawWith_pure] at hx; subst hx; simpa using hs

/-- **A lot's draw and its write** raise neither `ΦT` nor the count. -/
theorem gb_ensureLot {S : ℕ} (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : GB S 0 0 (ensureLot κ A i a) := by
  refine gb_of_from fun st => gbfrom_get_bind ?_
  split
  · rename_i snt hs hl
    refine gbfrom_hid_bind _ fun y => ?_
    exact gbfrom_pure_state (st' := afterLot st (κ, i, a) y
      (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a y.1))) PUnit.unit (by rfl)
      (phiT_afterLot st κ i a snt hs hl y _ rfl) (sumD_afterLot st (κ, i, a) y _ hl)
  · exact gbfrom_of_gb (gb_pure _)

/-! ## Steps that touch nothing that `ΦT` or the count reads -/
theorem same_phi {st st' : LState G} (hd : dig st'.own = dig st.own) (hs : st'.sent = st.sent) (hl : st'.lots = st.lots)
    (hh : st'.lateHit = st.lateHit) : ΦT st' = ΦT st ∧ SumD st' = SumD st := by
  unfold ΦT Bad Pend SumD drawnL; rw [hd, hs, hl, hh]; exact ⟨rfl, rfl⟩

theorem gb_modify_same {S : ℕ} {f : LState G → LState G} (hd : ∀ st, dig (f st).own = dig st.own)
    (hs : ∀ st, (f st).sent = st.sent) (hl : ∀ st, (f st).lots = st.lots) (hh : ∀ st, (f st).lateHit = st.lateHit) :
    GB S 0 0 (modify f : LM G Unit) :=
  gb_modify (fun st => (same_phi (hd st) (hs st) (hl st) (hh st)).1.le)
    (fun st => (same_phi (hd st) (hs st) (hl st) (hh st)).2.le)

theorem dig_update_other (o : Own G) (z : Point G) (v : z.Ans) (hz : ∀ a op, z ≠ .commit a op) :
    dig (update o z (some v)) = dig o := by
  funext x; simp only [dig]; rw [update_of_ne (fun e => hz x.1 x.2 e.symm)]

theorem gb_lWrite_other {S : ℕ} (z : Point G) (v : z.Ans) (hz : ∀ a op, z ≠ .commit a op) : GB S 0 0 (lWrite z v) :=
  gb_modify_same (fun st => dig_update_other st.own z v hz) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem gb_hid {S : ℕ} (i : HidIdx G) : GB S 0 0 (hid i) := by
  refine gb_pointwise fun st T x hx => ?_
  obtain ⟨m, eh⟩ := hid_run st i
  rw [eh, mem_lawWith_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact ⟨le_rfl, le_rfl⟩

theorem gb_sync {S : ℕ} (κ : Fin G.U) : GB S 0 0 (sync κ) :=
  gb_modify_same (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem gb_ensureRows {S : ℕ} (κ : Fin G.U) (i : Party G) : GB S 0 0 (ensureRows κ i) := by
  refine gb_of_from fun st => gbfrom_get_bind ?_
  split
  · exact gbfrom_of_gb (gb_bind0 (gb_hid _) fun _ =>
      gb_modify_same (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  · exact gbfrom_of_gb (gb_pure _)

theorem gb_ensureAllRows {S : ℕ} (κ : Fin G.U) : GB S 0 0 (ensureAllRows κ) :=
  gb_forM _ fun i => gb_ite (gb_pure _) (gb_ensureRows κ i)

theorem gb_ensureSession {S : ℕ} (κ : Fin G.U) : GB S 0 0 (ensureSession κ) :=
  gb_bind0 gb_get fun _ => gb_ite (gb_ensureAllRows κ) (gb_pure _)

theorem gb_ensurePlaces {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    GB S 0 0 (ensurePlaces κ a π w) :=
  gb_forM _ fun i => gb_ite (gb_pure _) (gb_ensureLot _ _ _ _)

theorem gb_ensureWhole {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    GB S 0 0 (ensureWhole κ a π w) := by
  unfold ensureWhole
  split
  · exact gb_bind0 (gb_ensureLot _ _ _ _) fun _ => gb_ensurePlaces κ a π w
  · first
    | exact gb_ensurePlaces κ a π w
    | exact gb_bind0 (gb_pure PUnit.unit) fun _ => gb_ensurePlaces κ a π w
    | simpa using gb_ensurePlaces (S := S) κ a π w

theorem gb_ensureKeysAll {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) : GB S 0 0 (ensureKeysAll κ a) := by
  unfold ensureKeysAll
  refine gb_bind0 gb_get fun st => ?_
  split
  · exact gb_forM _ fun k => gb_ensureWhole κ a _ _
  · exact gb_pure _

theorem gb_ensureNoncesAll {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) : GB S 0 0 (ensureNoncesAll κ a) := by
  unfold ensureNoncesAll
  refine gb_bind0 gb_get fun st => ?_
  split
  · refine gb_bind0 (gb_forM _ fun v => gb_ite ?_ (gb_pure _)) fun _ =>
      gb_forM _ fun v => gb_ite (gb_ensurePlaces κ a _ _) (gb_pure _)
    split
    · exact gb_ensureLot _ _ _ _
    · exact gb_pure _
  · exact gb_pure _

theorem gb_showSpare {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) (i : Party G) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : GB S 0 0 (showSpare κ a i b acc) := by
  unfold showSpare
  refine gb_bind0 (gb_ensureLot _ _ _ _) fun _ => gb_bind0 gb_get fun st => ?_
  split
  · dsimp only
    split
    · exact gb_bind0 (gb_pure _) fun _ => gb_pure _
    · exact gb_bind0 (gb_hid _) fun σ => gb_bind0 (gb_modify_same (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl)) fun _ => gb_bind0 (gb_lWrite_other _ _ (fun _ _ h => by cases h)) fun _ =>
          gb_bind0 (gb_pure _) fun _ => gb_pure _
  · exact gb_pure _

theorem gb_ensureMaster {S : ℕ} (κ : Fin G.U) (A : Mat) (i : Party G) : GB S 0 0 (ensureMaster κ A i) := by
  unfold ensureMaster
  refine gb_bind0 gb_get fun st => ?_
  split
  · refine gb_bind0 (gb_hid _) fun m => gb_bind0 (gb_modify_same (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)) fun _ => gb_forM _ fun a => gb_ite (gb_pure _) ?_
    refine gb_bind0 (gb_ensureLot _ _ _ _) fun _ => gb_bind0 gb_get fun st' => ?_
    split
    · exact gb_lWrite_other _ _ (fun _ _ h => by cases h)
    · exact gb_pure _
  · exact gb_pure _

/-! ## A step of the preparation's game -/
/-- A commitment point. -/
def isCom : Point G → Bool | .commit .. => true | _ => false

theorem isCom_iff (z : Point G) : isCom z = true ↔ ∃ a op, z = .commit a op := by
  cases z <;> simp [isCom]

/-- The charge of one commitment read. -/
def δR (G : Setting) (S : ℕ) : ℝ≥0∞ := ((S + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig

theorem gb_lHostRun {S : ℕ} (z : Point G) :
    GB S (isCom z).toNat ((isCom z).toNat * δR G S) (fun st => lHostRun z st) := by
  cases z with
  | coins κ i =>
    refine ⟨fun st T _ => ?_, fun st T x hx => ?_⟩
    · show mean (lawWith (RO G) (lHostRun (.coins κ i) st) T) (fun r => ΦT r.1.2) ≤ _
      erw [mean_lawWith_pure]; exact le_self_add
    · have : x ∈ (lawWith (RO G) (lHostRun (.coins κ i) st) T).support := hx
      erw [mem_lawWith_pure] at this; subst this; exact Nat.le_add_right _ _
  | commit e op =>
    have h := gb_lRead (S := S) (Point.commit e op : Point G)
    have hc : ∃ a op', (Point.commit e op : Point G) = .commit a op' := ⟨e, op, rfl⟩
    rw [if_pos hc, if_pos hc] at h
    simp only [isCom, Bool.toNat_true, Nat.cast_one, one_mul]
    exact h
  | _ =>
    exact (gb_lRead (S := S) _).mono (by simp [isCom]) (by simp [isCom])

/-- **A program of the preparation's game, run by the lazy one**, counts its commitment reads and raises `ΦT` by at most
`δR` for each. -/
theorem gb_serveRun {S : ℕ} {α : Type} (p : O G α) :
    ∀ n, Law.Calls isCom p n → GB S n (n * δR G S) (fun st => p.serve lHostRun st) := by
  induction p with
  | ret a =>
    intro n _
    refine ⟨fun st T _ => ?_, fun st T x hx => ?_⟩
    · show mean (lawWith (RO G) (pure (a, st)) T) (fun r => ΦT r.1.2) ≤ _
      rw [mean_lawWith_pure]; exact le_self_add
    · have : x ∈ (lawWith (RO G) (pure (a, st)) T).support := hx
      rw [mem_lawWith_pure] at this; subst this; exact Nat.le_add_right _ _
  | draw q k ih =>
    intro n hc
    refine ⟨fun st T hs => ?_, fun st T x hx => ?_⟩
    · show mean (lawWith (RO G) (Prog.draw q fun b => (k b).serve lHostRun st) T) (fun r => ΦT r.1.2) ≤ _
      simp only [lawWith, mean_bind]
      exact mean_le _ fun b hb => (ih b n (hc b hb)).bound st T hs
    · have : x ∈ (lawWith (RO G) (Prog.draw q fun b => (k b).serve lHostRun st) T).support := hx
      simp only [lawWith, PMF.mem_support_bind_iff] at this
      obtain ⟨b, hb, hx'⟩ := this
      exact (ih b n (hc b hb)).sum st T x hx'
  | ask z k ih =>
    intro n hc
    have hz := gb_lHostRun (S := S) z
    have hn : (isCom z).toNat ≤ n := hc.1
    have hk : ∀ v, GB S (n - (isCom z).toNat) ((n - (isCom z).toNat : ℕ) * δR G S)
        (fun st => (k v).serve lHostRun st) := fun v => ih v _ (hc.2 v)
    have hb := gb_bind (p := fun st => lHostRun z st) (f := fun v => fun st => (k v).serve lHostRun st) hz hk
    have e1 : (isCom z).toNat + (n - (isCom z).toNat) = n := by omega
    have e2 : ((isCom z).toNat : ℝ≥0∞) * δR G S + ((n - (isCom z).toNat : ℕ) : ℝ≥0∞) * δR G S = n * δR G S := by
      rw [← add_mul]; congr 1; exact_mod_cast e1
    rw [e1, e2] at hb
    exact hb

theorem gb_lRun {S : ℕ} {α : Type} (p : O G α) {n : ℕ} (hp : Law.Calls isCom p n) :
    GB S n (n * δR G S) (lRun p) := by
  have h := gb_serveRun (S := S) p n hp
  refine ⟨fun st T hs => ?_, fun st T x hx => ?_⟩
  · rw [lRun_eq]; exact h.bound st T hs
  · rw [lRun_eq] at hx; exact h.sum st T x hx

/-! ## Programs that leave the state -/
/-- A program that leaves the state and whose results satisfy `P`. -/
def FixedP {α : Type} (P : α → Prop) (p : LM G α) : Prop :=
  ∀ st T, ∀ x ∈ (lawWith (RO G) (p.run st) T).support, x.1.2 = st ∧ P x.1.1

theorem fixedP_pure {α : Type} {P : α → Prop} (a : α) (h : P a) : FixedP P (pure a : LM G α) := by
  intro st T x hx
  have : x ∈ (lawWith (RO G) (pure (a, st)) T).support := hx
  rw [mem_lawWith_pure] at this; subst this; exact ⟨rfl, h⟩

theorem fixedP_pure' {α : Type} (a : α) : FixedP (fun _ => True) (pure a : LM G α) := fixedP_pure a trivial

theorem fixedP_bind {α β : Type} {P : α → Prop} {P' : β → Prop} {p : LM G α} {f : α → LM G β}
    (hp : FixedP P p) (hf : ∀ a, P a → FixedP P' (f a)) : FixedP P' (p >>= f) := by
  intro st T x hx
  rw [StateT.run_bind, mem_lawWith_seq] at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨h1, h2⟩ := hp st T y hy
  rw [h1] at hx
  exact hf y.1.1 h2 st y.2 x hx

theorem fixedP_lift {α : Type} (m : O G α) : FixedP (fun _ => True) (StateT.lift m : LM G α) := by
  intro st T x hx
  have : x ∈ (lawWith (RO G) ((fun a => (a, st)) <$> m) T).support := hx
  rw [mem_lawWith_map] at this
  obtain ⟨y, _, rfl⟩ := this; exact ⟨rfl, trivial⟩

theorem fixedP_mono {α : Type} {P P' : α → Prop} {p : LM G α} (h : FixedP P p) (hP : ∀ a, P a → P' a) : FixedP P' p :=
  fun st T x hx => ⟨(h st T x hx).1, hP _ (h st T x hx).2⟩

theorem fixedP_lRead {z : Point G} (hz : ¬ z.Own) : FixedP (fun _ => True) (lRead z) := by
  intro st T x hx
  have : x ∈ (lawWith (RO G) (lRead z st) T).support := hx
  unfold lRead at this
  rw [if_neg hz, mem_lawWith_map] at this
  obtain ⟨y, _, rfl⟩ := this; exact ⟨rfl, trivial⟩

theorem fixedP_foldlM {β γ : Type} (l : List β) {f : γ → β → LM G γ} (h : ∀ acc b, FixedP (fun _ => True) (f acc b))
    (init : γ) : FixedP (fun _ => True) (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact fixedP_pure' _
  | cons b l ih => exact fixedP_bind (h init b) fun acc _ => ih acc

/-- What follows the draw of the sent digests in `drawSent`. -/
theorem drawSent_eq (κ : Fin G.U) (l : Party G) : ∃ R : (Lot G → Dig) → LM G (Sent G),
    drawSent κ l = StateT.lift (sample (unif (Lot G → Dig))) >>= R ∧ ∀ cm, FixedP (fun snt => snt.cm = cm) (R cm) := by
  refine ⟨_, rfl, fun cm => ?_⟩
  refine fixedP_bind (fixedP_lift _) fun bodies _ => fixedP_bind (fixedP_lift _) fun listed0 _ => ?_
  refine fixedP_bind (fixedP_foldlM _ (fun acc j => ?_) _) fun held _ => ?_
  · split
    · exact fixedP_bind (fixedP_bind (fixedP_lift _) fun _ _ => fixedP_pure' _) fun _ _ => fixedP_pure' _
    · exact fixedP_pure' _
  refine fixedP_bind (fixedP_lift _) fun masks _ => fixedP_bind (fixedP_lift _) fun hroots _ => ?_
  refine fixedP_bind (fixedP_foldlM _ (fun acc j => ?_) _) fun roots _ => ?_
  · split
    · rename_i hj
      exact fixedP_bind (fixedP_lRead (by simp [Point.Own])) fun _ _ =>
        fixedP_bind (fixedP_lRead (by simp [Point.Own, hj])) fun _ _ => fixedP_pure' _
    · exact fixedP_pure' _
  refine fixedP_bind (fixedP_lRead (by simp [Point.Own])) fun hd _ =>
    fixedP_bind (fixedP_lRead (by simp [Point.Own])) fun w _ => fixedP_bind (fixedP_lift _) fun u0 _ => ?_
  exact fixedP_pure _ rfl

/-! ## The deal -/
/-- The state after an honest dealer's deal. -/
def setSent (st : LState G) (κ : Fin G.U) (l : Party G) (snt : Sent G) : LState G :=
  let sent' := update st.sent κ (update (st.sent κ) l (some snt))
  let s' := { st.s with dealt := update st.s.dealt κ (update (st.s.dealt κ) l True) }
  { st with sent := sent', s := s' }

/-- The digests at an undrawn lot's label that a sent digest can meet. -/
def dealNear (st : LState G) (κ : Fin G.U) (l : Party G) (a : Lot G) : Set Dig :=
  {e | st.lots κ l a = none ∧ ∃ op, dig st.own ((κ, l, a), op) = some e}

theorem bad_setSent (st : LState G) (κ : Fin G.U) (l : Party G) (snt : Sent G) (h : Bad (setSent st κ l snt)) :
    Bad st ∨ ∃ a, snt.cm a ∈ dealNear st κ l a := by
  rcases h with hc | hp | hh
  · exact .inl (.inl hc)
  · obtain ⟨κ', i, a, snt', op, hs, hl, hd⟩ := hp
    by_cases he : κ' = κ ∧ i = l
    · obtain ⟨rfl, rfl⟩ := he
      simp only [setSent, update_self, Option.some.injEq] at hs
      subst hs
      exact .inr ⟨a, hl, op, hd⟩
    · have hs' : st.sent κ' i = some snt' := by
        by_cases hκ : κ' = κ
        · subst hκ
          have hi : i ≠ l := fun h => he ⟨rfl, h⟩
          simpa [setSent, update, hi] using hs
        · simpa [setSent, update, hκ] using hs
      exact .inl (.inr (.inl ⟨κ', i, a, snt', op, hs', hl, hd⟩))
  · exact .inl (.inr (.inr hh))

theorem dealNear_ncard (st : LState G) (κ : Fin G.U) (l : Party G) :
    ∑ a, (dealNear st κ l a).ncard ≤ SumD st := by
  have h1 : ∀ a, (dealNear st κ l a).ncard ≤ cnt (dig st.own) (κ, l, a) - drawnL st (κ, l, a) := by
    intro a
    by_cases hl : st.lots κ l a = none
    · have hd : drawnL st (κ, l, a) = 0 := by simp [drawnL, hl]
      rw [hd, Nat.sub_zero]
      have hsub : dealNear st κ l a ⊆ {e | ∃ p, dig st.own ((κ, l, a), p) = some e} := fun e he => he.2
      have := encard_le (dig st.own) (κ, l, a)
      have hfin : ({e | ∃ p, dig st.own ((κ, l, a), p) = some e} : Set Dig).Finite := Set.toFinite _
      have h2 := Set.ncard_le_ncard hsub hfin
      have h3 : ({e | ∃ p, dig st.own ((κ, l, a), p) = some e} : Set Dig).ncard ≤ cnt (dig st.own) (κ, l, a) := by
        rw [← hfin.cast_ncard_eq] at this; exact_mod_cast this
      omega
    · have : dealNear st κ l a = ∅ := by
        ext e; simp [dealNear, hl]
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
  calc ∑ a, (dealNear st κ l a).ncard ≤ ∑ a, (cnt (dig st.own) (κ, l, a) - drawnL st (κ, l, a)) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ ≤ SumD st := by
        unfold SumD
        have := Finset.sum_le_sum_of_subset_of_nonneg (s := (univ : Finset (Lot G)).map
          ⟨fun a => ((κ, l, a) : Label G), fun a b h => by simpa using h⟩) (t := univ)
          (f := fun L : Label G => cnt (dig st.own) L - drawnL st L) (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at this
        exact this

/-- A uniform family meets sets, each finite, with chance at most their total size over the space. -/
theorem mean_unif_family_hit_set {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y] (T : ι → Set Y) :
    mean (unif (ι → Y)) (fun ys => ind (∃ i, ys i ∈ T i)) ≤ ((∑ i, (T i).ncard : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  have h := mean_ind_exists_le (univ : Finset ι) (unif (ι → Y)) (fun i ys => ys i ∈ T i)
  simp only [mem_univ, true_and] at h
  refine h.trans ?_
  have hc : ∀ i, mean (unif (ι → Y)) (fun ys => ind (ys i ∈ T i)) ≤ ((T i).ncard : ℝ≥0∞) / Fintype.card Y := by
    intro i
    rw [BadDraw.mean_unif_coord i (fun y => ind (y ∈ T i))]
    exact mean_unif_set (T i) (T i).ncard (by rw [(Set.toFinite (T i)).encard_eq_coe_toFinset_card]; simp [Set.ncard_eq_toFinset_card'])
  calc ∑ i, mean (unif (ι → Y)) (fun ys => ind (ys i ∈ T i)) ≤ ∑ i, ((T i).ncard : ℝ≥0∞) / Fintype.card Y :=
        Finset.sum_le_sum fun i _ => hc i
    _ = ((∑ i, (T i).ncard : ℕ) : ℝ≥0∞) / Fintype.card Y := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]; push_cast; rfl

theorem gbfrom_deal_core {S : ℕ} {β : Type} (st : LState G) (κ : Fin G.U) (l : Party G)
    (R : (Lot G → Dig) → LM G (Sent G)) (hfix : ∀ cm, FixedP (fun snt => snt.cm = cm) (R cm))
    (g : Sent G → LM G β) (hg : ∀ snt, ∃ v, (g snt).run st = pure (v, setSent st κ l snt)) :
    GBFrom S 0 ((S : ℝ≥0∞) / Fintype.card Dig) st ((StateT.lift (sample (unif (Lot G → Dig))) >>= R) >>= g) := by
  intro T
  have hrun : ((StateT.lift (sample (unif (Lot G → Dig))) >>= R) >>= g).run st =
      sample (unif (Lot G → Dig)) >>= fun cm => ((R cm) >>= g).run st := by
    simp only [LawfulMonad.bind_assoc, StateT.run_bind, StateT.run_lift, LawfulMonad.pure_bind]
  rw [hrun]
  have hpt : ∀ cm, ∀ x ∈ (lawWith (RO G) ((R cm >>= g).run st) T).support,
      ∃ snt : Sent G, snt.cm = cm ∧ x.1.2 = setSent st κ l snt := by
    intro cm x hx
    rw [StateT.run_bind, mem_lawWith_seq] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨h1, h2⟩ := hfix cm st T y hy
    rw [h1] at hx
    obtain ⟨v, hv⟩ := hg y.1.1
    rw [hv, mem_lawWith_pure] at hx
    subst hx
    exact ⟨y.1.1, h2, rfl⟩
  refine ⟨fun hs => ?_, fun x hx => ?_⟩
  · rw [mean_lawWith_sample_seq]
    calc mean (unif (Lot G → Dig)) (fun cm => mean (lawWith (RO G) ((R cm >>= g).run st) T) fun x => ΦT x.1.2)
        ≤ mean (unif (Lot G → Dig)) (fun cm => ind (∃ a, cm a ∈ dealNear st κ l a) + ΦT st) := by
          refine mean_mono _ fun cm _ => mean_le _ fun x hx => ?_
          obtain ⟨snt, hcm, hx2⟩ := hpt cm x hx
          rw [hx2]
          unfold ΦT
          refine (ind_mono fun hb => ?_).trans (ind_or_le _ _)
          rcases bad_setSent st κ l snt hb with h | ⟨a', ha'⟩
          · exact .inr h
          · exact .inl ⟨a', hcm ▸ ha'⟩
      _ = mean (unif (Lot G → Dig)) (fun cm => ind (∃ a, cm a ∈ dealNear st κ l a)) + ΦT st := mean_add_const _ _ _
      _ ≤ ((∑ a, (dealNear st κ l a).ncard : ℕ) : ℝ≥0∞) / Fintype.card Dig + ΦT st := by
          gcongr; exact mean_unif_family_hit_set _
      _ ≤ ΦT st + (S : ℝ≥0∞) / Fintype.card Dig := by
          rw [add_comm]; gcongr
          have := dealNear_ncard st κ l
          exact_mod_cast (this.trans (by omega))
  · rw [lawWith_sample_seq, PMF.mem_support_bind_iff] at hx
    obtain ⟨cm, _, hx⟩ := hx
    obtain ⟨snt, _, hx2⟩ := hpt cm x hx
    rw [hx2, add_zero]
    exact le_of_eq rfl

/-- **An honest dealer's deal** raises `ΦT` by at most `S/2^512`: its sent digests, drawn uniformly, meet the dealer's
entries, at most the count, with that chance. -/
theorem gb_deal {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) (l : Party G) :
    GB S 0 ((S : ℝ≥0∞) / Fintype.card Dig) (lazyAct κ a l .deal) := by
  refine gb_of_from fun st => gbfrom_get_bind ?_
  dsimp only
  split
  · exact gbfrom_of_gb ((gb_pure _).mono le_rfl (by simp))
  · obtain ⟨R, hR, hfix⟩ := drawSent_eq κ l
    rw [hR]
    exact gbfrom_deal_core st κ l R hfix _ fun snt => ⟨_, rfl⟩

/-! ## A step of an honest party -/
theorem gb_then0 {α β : Type} {S r : ℕ} {k : ℝ≥0∞} {p : LM G α} {f : α → LM G β} (hp : GB S 0 0 p)
    (hf : ∀ a, GB S r k (f a)) : GB S r k (p >>= f) := by simpa using gb_bind hp hf

theorem gb_zero_le {α : Type} {S r : ℕ} {k : ℝ≥0∞} {p : LM G α} (h : GB S 0 0 p) : GB S r k p :=
  h.mono (Nat.zero_le _) (by simp)

theorem act_isCom (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) (hx : HandsOn x) :
    Law.Calls isCom (act s κ l a x) G.D :=
  (Prog.Calls.of_le (fun z hz => by cases z <;> simp_all [isCom, oH, HidPt]) (act_calls s κ l a x hx)).law

theorem gb_lAct {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) (hx : HandsOn x) :
    GB S G.D (G.D * δR G S) (lAct κ a l x) := by
  unfold lAct
  refine gb_then0 (gb_sync κ) fun _ => gb_then0 gb_get fun st0 => ?_
  have h := gb_bind (gb_lRun (S := S) (act st0.s κ l a x) (act_isCom st0.s κ l a x hx)) fun r =>
    gb_bind0 (gb_modify_same (S := S) (f := fun st => { st with s := r.2 }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)) fun _ => gb_pure r.1
  simpa using h

/-- The charge of an honest step: `D` commitment reads, and a deal. -/
def kAsk (G : Setting) (S : ℕ) : ℝ≥0∞ := G.D * δR G S + (S : ℝ≥0∞) / Fintype.card Dig

/-- **One step of an honest party in the lazy game** counts at most `D` commitment reads and raises `ΦT` by at most
`kAsk`. -/
theorem gb_lazyAct {S : ℕ} (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) :
    GB S G.D (kAsk G S) (lazyAct κ a l x) := by
  have hL : ∀ y (hy : HandsOn y), GB S G.D (kAsk G S) (lAct κ a l y) := fun y hy =>
    (gb_lAct κ a l y hy).mono le_rfl le_self_add
  cases x with
  | deal => exact (gb_deal κ a l).mono (Nat.zero_le _) le_add_self
  | take i =>
    refine gb_then0 gb_get fun st => ?_
    dsimp only
    split_ifs with hi h2
    · exact hL _ hi
    · refine gb_zero_le ?_
      split
      · exact gb_bind0 (gb_modify_same (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ => gb_pure _
      · exact gb_pure _
    · refine gb_zero_le ?_
      split <;> exact gb_pure _
  | spares =>
    refine gb_zero_le (gb_bind0 (gb_ensureSession κ) fun _ => gb_bind0 gb_get fun st => ?_)
    split
    · split_ifs
      · refine gb_bind0 ?_ fun v => gb_pure _
        exact gb_foldlM _ (fun acc i => gb_foldlM _ (fun acc b => gb_ite (gb_showSpare _ _ _ _ _) (gb_pure _)) acc) _
      · exact gb_pure _
    · exact gb_pure _
  | openKeys =>
    exact gb_then0 (gb_ensureSession κ) fun _ => gb_then0 (gb_ensureKeysAll κ a) fun _ => hL _ (by simp [HandsOn])
  | key k ops =>
    exact gb_then0 (gb_ensureSession κ) fun _ => gb_then0 (gb_ensureKeysAll κ a) fun _ => hL _ (by simp [HandsOn])
  | openMasters =>
    refine gb_then0 (gb_ensureSession κ) fun _ => gb_then0 (gb_ensureKeysAll κ a) fun _ =>
      gb_then0 (gb_ensureNoncesAll κ a) fun _ => gb_then0 gb_get fun st => ?_
    have hM := hL .openMasters (by simp [HandsOn])
    split
    · split_ifs
      · exact gb_then0 (gb_forM _ fun i => gb_ite (gb_ensureMaster κ a.2 i) (gb_pure _)) fun _ => hM
      · exact hM
    · exact hM
  | table entries =>
    exact gb_then0 (gb_ensureSession κ) fun _ => gb_then0 (gb_ensureKeysAll κ a) fun _ =>
      gb_then0 (gb_ensureNoncesAll κ a) fun _ => hL _ (by simp [HandsOn])
  | columns j => exact gb_then0 (gb_ensureSession κ) fun _ => hL _ (by simp [HandsOn])
  | decode senders vals => exact gb_then0 (gb_ensureSession κ) fun _ => hL _ (by simp [HandsOn])
  | notarize v M => exact gb_then0 (gb_ensureSession κ) fun _ => hL _ (by simp [HandsOn])
  | finalize v M φ listed chks =>
    exact gb_then0 (gb_ensureSession κ) fun _ => gb_then0 (gb_ensureKeysAll κ a) fun _ =>
      gb_then0 (gb_ensureNoncesAll κ a) fun _ => hL _ (by simp [HandsOn])
  | give i => exact hL _ (by simp [HandsOn])
  | echoDeal d => exact hL _ (by simp [HandsOn])
  | echoPlan π => exact hL _ (by simp [HandsOn])
  | vouch k => exact hL _ (by simp [HandsOn])

/-! ## A move of the adversary -/
/-- The count of a move: one for a call of an oracle, `D` for any other move. -/
def rM (x : Move G) : ℕ := if Move.isHash x then 1 else G.D
/-- The charge of a move. -/
def kM (S : ℕ) (x : Move G) : ℝ≥0∞ := if Move.isHash x then δR G S else kAsk G S

theorem gb_run_map {α β : Type} {S r : ℕ} {k : ℝ≥0∞} {p : LM G α} (hp : GB S r k p) (g : α → β) (st : LState G)
    (T : BTab G) :
    (SumD st + r ≤ S → mean (lawWith (RO G) ((fun x : α × LState G => (g x.1, x.2)) <$> p.run st) T)
      (fun x => ΦT x.1.2) ≤ ΦT st + k) ∧
    ∀ x ∈ (lawWith (RO G) ((fun x : α × LState G => (g x.1, x.2)) <$> p.run st) T).support, SumD x.1.2 ≤ SumD st + r := by
  refine ⟨fun hs => ?_, fun x hx => ?_⟩
  · rw [mean_lawWith_map]; exact hp.bound st T hs
  · rw [mem_lawWith_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact hp.sum st T y hy

theorem pure_move {β : Type} {S : ℕ} (v : β) (st st' : LState G) (T : BTab G) (r : ℕ) (k : ℝ≥0∞)
    (hΦ : ΦT st' ≤ ΦT st) (hs : SumD st' ≤ SumD st) :
    (SumD st + r ≤ S → mean (lawWith (RO G) (pure (v, st') : O G (β × LState G)) T) (fun x => ΦT x.1.2) ≤ ΦT st + k) ∧
    ∀ x ∈ (lawWith (RO G) (pure (v, st') : O G (β × LState G)) T).support, SumD x.1.2 ≤ SumD st + r := by
  refine ⟨fun _ => ?_, fun x hx => ?_⟩
  · rw [mean_lawWith_pure]; exact hΦ.trans le_self_add
  · rw [mem_lawWith_pure] at hx; subst hx; exact hs.trans (Nat.le_add_right _ _)

/-- **A move of the adversary** counts at most `rM` and raises `ΦT` by at most `kM`. -/
theorem lHost_gb {S : ℕ} (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (st : LState G) (T : BTab G) :
    (SumD st + rM x ≤ S → mean (lawWith (RO G) (lHost a sk x st) T) (fun r => ΦT r.1.2) ≤ ΦT st + kM S x) ∧
    ∀ r ∈ (lawWith (RO G) (lHost a sk x st) T).support, SumD r.1.2 ≤ SumD st + rM x := by
  have hδ : ∀ z : Point G, (if ∃ a op, z = .commit a op then 1 else 0) ≤ 1 := fun z => by split <;> omega
  have hk : ∀ z : Point G, (if ∃ a op, z = .commit a op then δR G S else 0) ≤ δR G S := fun z => by split <;> simp
  have hread : ∀ z : Point G, (SumD st + 1 ≤ S → mean (lawWith (RO G) ((fun r : z.Ans × LState G => (some r.1, r.2)) <$>
      (lRead z).run st) T) (fun r => ΦT r.1.2) ≤ ΦT st + δR G S) ∧
      ∀ r ∈ (lawWith (RO G) ((fun r : z.Ans × LState G => (some r.1, r.2)) <$> (lRead z).run st) T).support,
        SumD r.1.2 ≤ SumD st + 1 :=
    fun z => gb_run_map ((gb_lRead (S := S) z).mono (hδ z) (hk z)) _ st T
  cases x with
  | call z =>
    cases z with
    | coins κ i =>
      simp only [rM, kM, Move.isHash, Bool.false_eq_true, if_false, lHost]
      exact pure_move _ _ _ T _ _ le_rfl le_rfl
    | salt κ i l =>
      simp only [rM, kM, Move.isHash, if_true, lHost]
      split_ifs
      · exact hread _
      · exact pure_move _ _ _ T _ _ le_rfl le_rfl
    | _ => simp only [rM, kM, Move.isHash, if_true, lHost]; exact hread _
  | submit κ i sub =>
    simp only [rM, kM, Move.isHash, Bool.false_eq_true, if_false, lHost]
    split_ifs
    · exact pure_move _ _ _ T _ _ (same_phi rfl rfl rfl rfl).1.le (same_phi rfl rfl rfl rfl).2.le
    · exact pure_move _ _ _ T _ _ le_rfl le_rfl
  | ask κ l y =>
    simp only [rM, kM, Move.isHash, Bool.false_eq_true, if_false, lHost]
    split_ifs
    · exact pure_move _ _ _ T _ _ le_rfl le_rfl
    · have h := gb_lazyAct (S := S) κ a l y
      exact ⟨fun hs => h.bound st T hs, fun r hr => h.sum st T r hr⟩
  | sign i m =>
    simp only [rM, kM, Move.isHash, Bool.false_eq_true, if_false, lHost]
    split_ifs
    · refine ⟨fun _ => ?_, fun r hr => ?_⟩
      · rw [mean_lawWith_map]; simp
      · rw [mem_lawWith_map] at hr; obtain ⟨y, _, rfl⟩ := hr; exact Nat.le_add_right _ _
    · exact pure_move _ _ _ T _ _ le_rfl le_rfl

/-! ## The moves of the adversary -/
/-- A potential over a program with two budgets and an invariant that may read what is left of them. -/
theorem mean_lawWith_le_twoB {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (Φ : σ → ℝ≥0∞)
    (I : ℕ → ℕ → σ → Prop) (o : Q → Bool) (δ₁ δ₂ : ℝ≥0∞)
    (hh : ∀ x s n₁ n₂, I n₁ n₂ s → (o x).toNat ≤ n₁ → (!o x).toNat ≤ n₂ →
      mean (h x s) (fun r => Φ r.2) ≤ Φ s + (if o x then δ₁ else δ₂))
    (hi : ∀ x s n₁ n₂, I n₁ n₂ s → (o x).toNat ≤ n₁ → (!o x).toNat ≤ n₂ →
      ∀ r ∈ (h x s).support, I (n₁ - (o x).toNat) (n₂ - (!o x).toNat) r.2) :
    ∀ (p : Prog Q R β) (n₁ n₂ : ℕ) (s : σ), Law.Calls o p n₁ → Law.Calls (fun x => !o x) p n₂ → I n₁ n₂ s →
      mean (lawWith h p s) (fun r => Φ r.2) ≤ Φ s + n₁ * δ₁ + n₂ * δ₂ := by
  intro p
  induction p with
  | ret a =>
    intro n₁ n₂ s _ _ _
    show mean (PMF.pure (a, s)) (fun r => Φ r.2) ≤ _
    rw [mean_pure, add_assoc]; exact le_self_add
  | draw q k ih =>
    intro n₁ n₂ s h1 h2 hs
    simp only [lawWith, mean_bind]
    exact mean_le _ fun b hb => ih b n₁ n₂ s (h1 b hb) (h2 b hb) hs
  | ask x k ih =>
    intro n₁ n₂ s h1 h2 hs
    simp only [lawWith, mean_bind]
    calc mean (h x s) (fun r => mean (lawWith h (k r.1) r.2) fun r => Φ r.2)
        ≤ mean (h x s) (fun r => Φ r.2 + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂)) :=
          mean_mono _ fun r hr => by
            rw [← add_assoc]; exact ih r.1 _ _ r.2 (h1.2 r.1) (h2.2 r.1) (hi x s n₁ n₂ hs h1.1 h2.1 r hr)
      _ = mean (h x s) (fun r => Φ r.2) + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂) :=
          mean_add_const _ _ _
      _ ≤ Φ s + (if o x then δ₁ else δ₂) + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂) := by
          gcongr; exact hh x s n₁ n₂ hs h1.1 h2.1
      _ ≤ Φ s + n₁ * δ₁ + n₂ * δ₂ := by
          have key : (if o x then δ₁ else δ₂) + ((n₁ - (o x).toNat : ℕ) * δ₁ + (n₂ - (!o x).toNat : ℕ) * δ₂) =
              n₁ * δ₁ + n₂ * δ₂ := by
            cases hox : o x
            · have a2 : 1 ≤ n₂ := by simpa [hox] using h2.1
              obtain ⟨m, rfl⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by omega⟩
              simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.sub_zero, Bool.not_false, Bool.toNat_true,
                Nat.add_sub_cancel]
              push_cast; ring
            · have a1 : 1 ≤ n₁ := by simpa [hox] using h1.1
              obtain ⟨m, rfl⟩ : ∃ m, n₁ = m + 1 := ⟨n₁ - 1, by omega⟩
              simp only [if_true, Bool.toNat_true, Nat.sub_zero, Bool.not_true, Bool.toNat_false, Nat.add_sub_cancel]
              push_cast; ring
          rw [add_assoc, key, ← add_assoc]

/-- **The adversary's moves in the lazy game** raise `ΦT` by at most `δR` for each call of an oracle and `kAsk` for each
other move, while the count stays within `S`. -/
theorem serve_movesT {S : ℕ} {β : Type} (a : Rho × Mat) (sk : Party G → G.Γ.SK) (p : Prog (Move G) Move.Reply β)
    (n₁ n₂ : ℕ) (h1 : Law.Calls Move.isHash p n₁) (h2 : Law.Calls (fun x => !Move.isHash x) p n₂) (st : LState G)
    (tr : Trace G) (T : BTab G) (hI : SumD st + n₁ + G.D * n₂ ≤ S) :
    mean (lawWith (RO G) (p.serve (lHostT a sk) (st, tr)) T) (fun r => ΦT r.1.2.1) ≤
      ΦT st + n₁ * δR G S + n₂ * kAsk G S := by
  rw [mean_lawWith_serve]
  refine mean_lawWith_le_twoB (under (RO G) (lHostT a sk)) (fun u => ΦT u.1.1)
    (fun n₁ n₂ u => SumD u.1.1 + n₁ + G.D * n₂ ≤ S) Move.isHash (δR G S) (kAsk G S) (fun x u n₁ n₂ hu c1 c2 => ?_)
    (fun x u n₁ n₂ hu c1 c2 r hr => ?_) p n₁ n₂ ((st, tr), T) h1 h2 hI
  · have hm := (lHost_gb (S := S) a sk x u.1.1 u.2).1 (by
      unfold rM; cases hx : Move.isHash x
      · simp only [hx, Bool.not_false, Bool.toNat_true] at c2; simp only [Bool.false_eq_true, if_false]; nlinarith
      · simp only [hx, Bool.toNat_true] at c1; simp only [if_true]; omega)
    simp only [under, mean_map, lHostT, mean_lawWith_map]
    simpa [kM] using hm
  · simp only [under, PMF.mem_support_map_iff, lHostT] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    rw [mem_lawWith_map] at hr'
    obtain ⟨r'', hr'', rfl⟩ := hr'
    have hs := (lHost_gb (S := S) a sk x u.1.1 u.2).2 r'' hr''
    show SumD r''.1.2 + (n₁ - (Move.isHash x).toNat) + G.D * (n₂ - (!Move.isHash x).toNat) ≤ S
    unfold rM at hs
    cases hx : Move.isHash x
    · simp only [hx, Bool.not_false, Bool.toNat_true] at c2 ⊢
      simp only [hx, Bool.false_eq_true, if_false] at hs
      have : G.D * (n₂ - 1) + G.D = G.D * n₂ := by
        obtain ⟨m, rfl⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by omega⟩; simp [Nat.mul_succ]
      simp only [Bool.toNat_false, Nat.sub_zero]; nlinarith
    · simp only [hx, Bool.toNat_true] at c1 ⊢
      simp only [hx, if_true] at hs
      simp only [Bool.not_true, Bool.toNat_false, Nat.sub_zero]; omega

/-! ## The run -/
theorem sumD_empty : SumD (LState.empty : LState G) = 0 := by
  unfold SumD
  refine Finset.sum_eq_zero fun L _ => ?_
  have : cnt (dig (LState.empty : LState G).own) L = 0 := by
    rw [cnt_eq]; simp [dig, LState.empty]
  omega

theorem phiT_empty : ΦT (LState.empty : LState G) = 0 := by
  unfold ΦT Bad Coll Pend
  simp [dig, LState.empty, ind]

/-- **The run of the lazy game**: `ΦT` at its end is at most `qh δR + qm kAsk` in the mean, for `S = qh + D qm`. -/
theorem run_boundT (𝒜 : Adversary G) (qh qm : ℕ) (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh)
    (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) (a : Rho × Mat) :
    mean (lawWith (RO G) (lPlayT a 𝒜) (fun _ => none)) (fun r => ΦT r.1.last) ≤
      qh * δR G (qh + G.D * qm) + qm * kAsk G (qh + G.D * qm) := by
  unfold lPlayT
  erw [mean_lawWith_seq]
  refine mean_le _ fun k _ => ?_
  erw [mean_lawWith_seq]
  have hs := serve_movesT (S := qh + G.D * qm) a (fun i => (k.1 i).2) (𝒜 (a, fun i => (k.1 i).1)) qh qm (h1 _).law
    (h2 _).law LState.empty [] k.2 (by rw [sumD_empty, zero_add])
  refine le_trans (mean_mono _ fun r _ => ?_) (hs.trans (by rw [phiT_empty, zero_add]))
  erw [mean_lawWith_seq]
  refine mean_le _ fun x _ => ?_
  erw [mean_lawWith_pure]

/-- The bad event of `TablesRare` is a bad state at the end. -/
theorem bad_of_badL (e : LEndingT G) (h : badL e ∧ ¬ e.toEnding.FalseRowsC) : Bad e.last := by
  obtain ⟨hb, hf⟩ := h
  rcases hb with h0 | h1 | h2
  · exact absurd h0 hf
  · obtain ⟨a, op, op', d, hne, ha, hb⟩ := h1
    exact .inl ⟨a, op, op', d, hne, ha, hb⟩
  · exact .inr (.inr h2)

theorem card_dig_nat : Fintype.card Dig = 2 ^ 512 := by
  simp only [Dig, Fintype.card_fun, Fintype.card_fin]
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

theorem card_dig : (Fintype.card Dig : ℝ≥0∞) = 2 ^ 512 := by rw [card_dig_nat]; push_cast; rfl

theorem D_le_perMove (G : Setting) (hK : 1 ≤ G.K) : G.D ≤ G.perMove := by
  unfold Setting.perMove
  have h1 : G.D ≤ G.V + G.K * G.D + 8 := by nlinarith
  have h2 : 1 ≤ (G.N + 8) * (G.Λ + 8) := Nat.succ_le_of_lt (by positivity)
  calc G.D ≤ G.V + G.K * G.D + 8 := h1
    _ = 1 * (G.V + G.K * G.D + 8) := (one_mul _).symm
    _ ≤ (G.N + 8) * (G.Λ + 8) * (G.V + G.K * G.D + 8) := Nat.mul_le_mul_right _ h2

/-! ## `TablesRare` -/
theorem B_toReal_le (qh qm : ℕ) (G : Setting) (hK : 1 ≤ G.K) :
    (qh * δR G (qh + G.D * qm) + qm * kAsk G (qh + G.D * qm)).toReal ≤
      (3 * ((qh + qm * G.perMove : ℕ) : ℝ) ^ 2 + (G.N + 3) * ((qh + qm * G.perMove : ℕ) : ℝ)) / 2 ^ 512 := by
  set S := qh + G.D * qm with hS
  set Q := qh + qm * G.perMove with hQ
  have hD := D_le_perMove G hK
  have hSQ : S ≤ Q := by rw [hS, hQ]; nlinarith
  have hpm : 1 ≤ G.perMove := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hD
  have hqm : qm ≤ Q := by rw [hQ]; nlinarith
  set n : ℕ := qh * (S + (G.N + 1)) + qm * (G.D * (S + (G.N + 1)) + S) with hn
  have hB : qh * δR G S + qm * kAsk G S = (n : ℝ≥0∞) * (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
    simp only [δR, kAsk, div_eq_mul_inv, hn]; push_cast; ring
  have hnQ : n ≤ 2 * Q ^ 2 + (G.N + 1) * Q := by
    have e : n = S * (S + (G.N + 1)) + qm * S := by rw [hn, hS]; ring
    rw [e]; nlinarith
  rw [hB, ENNReal.toReal_mul, ENNReal.toReal_inv, card_dig, ENNReal.toReal_natCast]
  have h2 : ((2 : ℝ≥0∞) ^ 512).toReal = (2 : ℝ) ^ 512 := by simp
  rw [h2, ← div_eq_mul_inv]
  have hn' : (n : ℝ) ≤ 3 * (Q : ℝ) ^ 2 + (G.N + 3) * (Q : ℝ) := by
    have : (n : ℝ) ≤ 2 * (Q : ℝ) ^ 2 + (G.N + 1) * (Q : ℝ) := by exact_mod_cast hnQ
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  gcongr

theorem B_ne_top (qh qm : ℕ) (G : Setting) :
    qh * δR G (qh + G.D * qm) + qm * kAsk G (qh + G.D * qm) ≠ ⊤ := by
  have hc : (Fintype.card Dig : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by rw [card_dig]; simp)
  simp only [δR, kAsk, div_eq_mul_inv]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) hc), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc),
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc⟩)⟩

/-- **The 64-byte events of the lazy game are rare.** -/
theorem tablesRare : TablesRare := by
  intro G fit 𝒜 qh qm hc
  obtain ⟨h1, h2⟩ := hc
  have hK : 1 ≤ G.K := fit.1.2.2.2.1
  refine le_trans ?_ (B_toReal_le qh qm G hK)
  unfold lazyChanceT
  refine ENNReal.toReal_mono (B_ne_top qh qm G) ?_
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]
  erw [mean_lawWith_map, mean_lawWith_sample_seq]
  refine mean_le _ fun a _ => ?_
  refine le_trans (mean_mono _ fun r _ => ?_) (run_boundT 𝒜 qh qm h1 h2 a)
  exact ind_mono (bad_of_badL r.1)

end Freshet.Dealing.Tables
