import Freshet.Dealing.Proof.Bad
import Freshet.Dealing.Proof.BadDraw
import Freshet.Dealing.Proof.Clash
/-! # The own commitment table of the lazy game: collisions are rare (for `TablesRare`)

The lazy game keeps its own table of the commitment oracle. A point's value is drawn uniformly when it is first read, or
written at an honest lot's first use with the digest that its dealer sent at the deal, itself drawn uniformly there. The
bad events of `badL` beside false rows are events of this table: two openings at one label whose values give one digest
(`Coll`), and a late hit (`LState.lateHit`).

This file holds the events on the table's digests and the bound on a single fresh read. -/
noncomputable section
namespace Freshet.Dealing.Tables
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
/-- The lazy game's own table. -/
abbrev Own (G : Setting) := (z : Point G) → Option z.Ans
/-- The digests that the own table gives at commitment points, by label and opening. -/
def dig (o : Own G) (x : Label G × Op) : Option Dig := (o (.commit x.1 x.2)).map Prod.fst
/-- The own table with one more commitment value. -/
def put (o : Own G) (x : Label G × Op) (v : Dig × RangeKeys.Cover G.toSetting) : Own G :=
  update o (.commit x.1 x.2) (some v)
theorem dig_put (o : Own G) (x : Label G × Op) (v : Dig × RangeKeys.Cover G.toSetting) :
    dig (put o x v) = update (dig o) x (some v.1) := by
  funext y
  by_cases h : y = x
  · subst h; simp [dig, put]
  · rw [update_of_ne h]
    have : (Point.commit y.1 y.2 : Point G) ≠ .commit x.1 x.2 := by
      intro e; apply h; injection e with h1 h2; exact Prod.ext h1 h2
    simp only [dig, put, update_of_ne this]

/-- Two openings at one label that give one digest. -/
def Coll (D : Label G × Op → Option Dig) : Prop := ∃ a p p' d, p ≠ p' ∧ D (a, p) = some d ∧ D (a, p') = some d
/-- The number of openings at label `a` that give a digest. -/
def cnt (D : Label G × Op → Option Dig) (a : Label G) : ℕ := Nat.card {p : Op // D (a, p) ≠ none}
/-- The digests at label `a` are at most `cnt` many. -/
theorem encard_le (D : Label G × Op → Option Dig) (a : Label G) :
    ({e | ∃ p, D (a, p) = some e} : Set Dig).encard ≤ cnt D a := by
  let f : {p : Op // D (a, p) ≠ none} → Dig := fun q => (D (a, q.1)).getD 0
  have hsub : ({e | ∃ p, D (a, p) = some e} : Set Dig) ⊆ f '' Set.univ := by
    rintro e ⟨p, hp⟩
    exact ⟨⟨p, by rw [hp]; simp⟩, Set.mem_univ _, by simp [f, hp]⟩
  calc ({e | ∃ p, D (a, p) = some e} : Set Dig).encard ≤ (f '' Set.univ).encard := Set.encard_le_encard hsub
    _ ≤ (Set.univ : Set {p : Op // D (a, p) ≠ none}).encard := Set.encard_image_le f _
    _ = cnt D a := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]; rfl
set_option maxRecDepth 4000 in
/-- **A fresh digest** at an empty place adds a collision only if it meets one of the `cnt` digests at its label. -/
theorem fresh_coll (D : Label G × Op → Option Dig) (x : Label G × Op) (h0 : D x = none) :
    mean (unif Dig) (fun d => ind (Coll (update D x (some d)))) ≤ ind (Coll D) + (cnt D x.1 : ℝ≥0∞) / Fintype.card Dig := by
  by_cases hc : Coll D
  · rw [ind_pos hc]; exact (mean_le_one _ fun _ => ind_le_one _).trans le_self_add
  rw [ind_neg hc, zero_add]
  have hsub : ∀ d, Coll (update D x (some d)) → d ∈ ({e | ∃ p, D (x.1, p) = some e} : Set Dig) := by
    intro d hC
    obtain ⟨a, p, p', e, hne, h1, h2⟩ := hC
    by_cases hx1 : (a, p) = x
    · rw [hx1, update_self] at h1
      have hx2 : (a, p') ≠ x := fun h => hne (by rw [← hx1] at h; exact (Prod.mk.inj h).2.symm)
      rw [update_of_ne hx2] at h2
      have ha : a = x.1 := by rw [← hx1]
      subst ha
      exact ⟨p', by rw [h2, Option.some.inj h1]⟩
    · rw [update_of_ne hx1] at h1
      by_cases hx2 : (a, p') = x
      · rw [hx2, update_self] at h2
        have ha : a = x.1 := by rw [← hx2]
        subst ha
        exact ⟨p, by rw [h1, Option.some.inj h2]⟩
      · rw [update_of_ne hx2] at h2
        exact absurd ⟨a, p, p', e, hne, h1, h2⟩ hc
  calc mean (unif Dig) (fun d => ind (Coll (update D x (some d))))
      ≤ mean (unif Dig) (fun d => ind (d ∈ ({e | ∃ p, D (x.1, p) = some e} : Set Dig))) :=
        mean_ind_mono _ fun d _ h => hsub d h
    _ ≤ (cnt D x.1 : ℝ≥0∞) / Fintype.card Dig := mean_unif_set _ _ (encard_le D x.1)
/-- A fresh digest meets a given one with chance `1 / 2^512`. -/
theorem fresh_hit (d0 : Dig) : mean (unif Dig) (fun d => ind (d = d0)) ≤ 1 / Fintype.card Dig := by
  have := mean_unif_set ({d0} : Set Dig) 1 (by simp)
  simpa only [Set.mem_singleton_iff, Nat.cast_one] using this

/-- A read's value is a digest and a body, drawn uniformly; an event on its digest has the digest's chance. -/
theorem mean_read_digest (g : Dig → ℝ≥0∞) :
    mean (unif (Dig × RangeKeys.Cover G.toSetting)) (fun v => g v.1) = mean (unif Dig) g := by
  rw [mean_unif_prod]; simp only [mean_const]

/-! ## The potential on the lazy game's state -/
section Potential
open Freshet.Dealing.Clash
/-- A dealt lot not yet drawn whose sent digest an own commitment entry at its label already gives: its write will
make two openings give one digest. -/
def Pend (st : LState G) : Prop := ∃ κ i a snt op, st.sent κ i = some snt ∧ st.lots κ i a = none ∧
  dig st.own ((κ, i, a), op) = some (snt.cm a)
/-- The bad state of `TablesRare`: two openings with one digest, a pending sent digest, or a late hit. -/
def Bad (st : LState G) : Prop := Coll (dig st.own) ∨ Pend st ∨ st.lateHit = true
/-- **The potential**: the bad state. -/
def ΦT (st : LState G) : ℝ≥0∞ := ind (Bad st)

/-- The digests that a fresh value at label `a` can meet: those at its label, the one that the label's dealer sent, and
those that honest parties took from it. -/
def Near (st : LState G) (a : Label G) : Set Dig :=
  {e | ∃ p, dig st.own (a, p) = some e} ∪ {e | ∃ snt, st.sent a.1 a.2.1 = some snt ∧ e = snt.cm a.2.2} ∪
    {e | ∃ l, l ∉ G.C ∧ ∃ t, (st.s.proc a.1 l).got a.2.1 = some t ∧ e = t.2.1 a.2.2}

theorem near_encard (st : LState G) (a : Label G) : (Near st a).encard ≤ cnt (dig st.own) a + (G.N + 1) := by
  unfold Near
  refine (Set.encard_union_le _ _).trans ?_
  have h1 := encard_le (dig st.own) a
  have h2 : ({e | ∃ snt, st.sent a.1 a.2.1 = some snt ∧ e = snt.cm a.2.2} : Set Dig).encard ≤ 1 := by
    rcases h : st.sent a.1 a.2.1 with _ | snt
    · simp [h]
    · refine (Set.encard_le_encard (t := {snt.cm a.2.2}) ?_).trans (by simp)
      rintro e ⟨s', hs', rfl⟩; cases hs'; rfl
  have h3 : ({e | ∃ l, l ∉ G.C ∧ ∃ t, (st.s.proc a.1 l).got a.2.1 = some t ∧ e = t.2.1 a.2.2} : Set Dig).encard ≤ G.N := by
    let f : Party G → Dig := fun l => (((st.s.proc a.1 l).got a.2.1).map fun t => t.2.1 a.2.2).getD 0
    have hs : ({e | ∃ l, l ∉ G.C ∧ ∃ t, (st.s.proc a.1 l).got a.2.1 = some t ∧ e = t.2.1 a.2.2} : Set Dig) ⊆
        f '' Set.univ := by
      rintro e ⟨l, _, t, ht, rfl⟩
      exact ⟨l, Set.mem_univ _, by simp [f, ht]⟩
    calc _ ≤ (f '' Set.univ).encard := Set.encard_le_encard hs
      _ ≤ (Set.univ : Set (Party G)).encard := Set.encard_image_le f _
      _ = G.N := by rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc _ ≤ ({e | ∃ p, dig st.own (a, p) = some e} ∪
        {e | ∃ snt, st.sent a.1 a.2.1 = some snt ∧ e = snt.cm a.2.2}).encard + G.N := by gcongr
    _ ≤ (({e | ∃ p, dig st.own (a, p) = some e} : Set Dig).encard + 1) + G.N := by
        gcongr; exact (Set.encard_union_le _ _).trans (by gcongr)
    _ ≤ ((cnt (dig st.own) a : ℕ∞) + 1) + G.N := by gcongr
    _ = (cnt (dig st.own) a : ℕ∞) + (G.N + 1) := by ring
end Potential

/-! ## A read -/
section Read
open Freshet.Dealing.Clash
/-- A fresh digest at an empty place makes a collision only by meeting a digest at its label. -/
theorem coll_update (D : Label G × Op → Option Dig) (x : Label G × Op) (d : Dig) (h : Coll (update D x (some d))) :
    Coll D ∨ ∃ p, D (x.1, p) = some d := by
  by_contra hn
  push Not at hn
  obtain ⟨hc, hd⟩ := hn
  obtain ⟨a, p, p', e, hne, h1, h2⟩ := h
  by_cases hx1 : (a, p) = x
  · rw [hx1, update_self] at h1
    have hx2 : (a, p') ≠ x := fun h => hne (by rw [← hx1] at h; exact (Prod.mk.inj h).2.symm)
    rw [update_of_ne hx2] at h2
    have ha : a = x.1 := by rw [← hx1]
    subst ha
    exact hd p' (by rw [h2, Option.some.inj h1])
  · rw [update_of_ne hx1] at h1
    by_cases hx2 : (a, p') = x
    · rw [hx2, update_self] at h2
      have ha : a = x.1 := by rw [← hx2]
      subst ha
      exact hd p (by rw [h1, Option.some.inj h2])
    · rw [update_of_ne hx2] at h2
      exact hc ⟨a, p, p', e, hne, h1, h2⟩

/-- The state after a fresh read of `v` at `z`. -/
def readSt (st : LState G) (z : Point G) (v : z.Ans) : LState G :=
  { st with own := update st.own z (some v), lateHit := st.lateHit || lateAt st z v }
/-- The state after a fresh read at a commitment point is bad only if the state was, or the read's digest is near. -/
theorem bad_read (st : LState G) (a : Label G) (op : Op) (v : Dig × RangeKeys.Cover G.toSetting)
    (h0 : st.own (.commit a op) = none)
    (h : Bad (readSt st (.commit a op) v)) : Bad st ∨ v.1 ∈ Near st a := by
  have hd : dig (update st.own (.commit a op) (some v)) = update (dig st.own) (a, op) (some v.1) := dig_put st.own (a, op) v
  rcases h with hc | hp | hl
  · simp only [readSt] at hc
    rw [hd] at hc
    rcases coll_update _ _ _ hc with hc' | ⟨p, hp⟩
    · exact .inl (.inl hc')
    · exact .inr (.inl (.inl ⟨p, hp⟩))
  · obtain ⟨κ, i, b, snt, op', hs, hl, hdg⟩ := hp
    simp only [readSt] at hs hl hdg
    rw [hd] at hdg
    by_cases hx : ((κ, i, b), op') = (a, op)
    · rw [hx, update_self] at hdg
      have hb : (κ, i, b) = a := (Prod.mk.inj hx).1
      subst hb
      exact .inr (.inl (.inr ⟨snt, hs, (Option.some.inj hdg)⟩))
    · rw [update_of_ne hx] at hdg
      exact .inl (.inr (.inl ⟨κ, i, b, snt, op', hs, hl, hdg⟩))
  · simp only [readSt, Bool.or_eq_true] at hl
    rcases hl with hl | hl
    · exact .inl (.inr (.inr hl))
    · obtain ⟨κ, i, b⟩ := a
      simp only [lateAt, decide_eq_true_eq] at hl
      obtain ⟨_, l, hlC, t, ht, hv⟩ := hl
      exact .inr (.inr ⟨l, hlC, t, ht, hv⟩)
end Read

section ReadStep
open Freshet.Dealing.Clash
theorem bad_readSt_other (st : LState G) (z : Point G) (v : z.Ans) (hz : ∀ a op, z ≠ .commit a op) :
    Bad (readSt st z v) ↔ Bad st := by
  have hd : dig (readSt st z v).own = dig st.own := by
    funext x
    simp only [readSt, dig]
    rw [update_of_ne (fun e => hz x.1 x.2 e.symm)]
  have hl : lateAt st z v = false := by
    cases z with
    | commit a op => exact absurd rfl (hz a op)
    | _ => rfl
  have hd' : dig (update st.own z (some v)) = dig st.own := hd
  simp only [Bad, Pend, readSt, hd', hl, Bool.or_false]

theorem near_mean (st : LState G) (a : Label G) :
    mean (unif (Dig × RangeKeys.Cover G.toSetting)) (fun v => ind (v.1 ∈ Near st a)) ≤
      ((cnt (dig st.own) a + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig := by
  rw [mean_read_digest (fun d => ind (d ∈ Near st a))]
  exact mean_unif_set _ _ (by push_cast; exact near_encard st a)

/-- **A read** raises `ΦT` by at most `(B + N + 1)/2^512` from a state whose labels hold at most `B` openings each. -/
theorem from_lRead (st : LState G) (z : Point G) (B : ℕ) (hB : ∀ a, cnt (dig st.own) a ≤ B) :
    GoodFrom ΦT st (lRead z) (((B + (G.N + 1) : ℕ) : ℝ≥0∞) / Fintype.card Dig) := by
  intro T hI
  refine ⟨?_, (good_lRead z).inv st T hI⟩
  show mean (lawWith (RO G) (lRead z st) T) (fun r => ΦT r.1.2) ≤ ΦT st + _
  unfold lRead
  by_cases hz : z.Own
  · rw [if_pos hz]
    rcases h : st.own z with _ | v
    · simp only [h]
      rw [mean_lawWith_sample_seq]
      by_cases hc : ∃ a op, z = .commit a op
      · obtain ⟨a, op, rfl⟩ := hc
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
end ReadStep

/-! ## A lot's draw and its write -/
section Lot
open Freshet.Dealing.Clash
/-- **A lot's write** makes no new bad state: a collision with its sent digest was pending. -/
theorem phiT_afterLot (st : LState G) (κ : Fin G.U) (i : Party G) (a : Lot G) (snt : Sent G)
    (hs : st.sent κ i = some snt) (hl : st.lots κ i a = none) (y : G.Bits × Op)
    (w : Dig × RangeKeys.Cover G.toSetting) (hw : w.1 = snt.cm a) :
    ΦT (afterLot st (κ, i, a) y w) ≤ ΦT st := by
  unfold ΦT
  refine ind_mono fun hb => ?_
  have hd : dig (afterLot st (κ, i, a) y w).own = update (dig st.own) ((κ, i, a), y.2) (some w.1) :=
    dig_put st.own ((κ, i, a), y.2) w
  rcases hb with hc | hp | hlh
  · rw [hd] at hc
    rcases coll_update _ _ _ hc with hc' | ⟨p, hp⟩
    · exact .inl hc'
    · exact .inr (.inl ⟨κ, i, a, snt, p, hs, hl, by rw [hp, hw]⟩)
  · obtain ⟨κ', i', a', snt', op', hs', hl', hdg⟩ := hp
    have hne : (κ', i', a') ≠ (κ, i, a) := by
      rintro ⟨⟩
      simp [afterLot, update] at hl'
    have hx : ((κ', i', a'), op') ≠ ((κ, i, a), y.2) := fun h => hne (Prod.mk.inj h).1
    rw [hd, update_of_ne hx] at hdg
    have hl'' : st.lots κ' i' a' = none := by
      by_cases hκ : κ' = κ
      · subst hκ; by_cases hi : i' = i
        · subst hi; have ha : a' ≠ a := fun ha => hne (by rw [ha]); simpa [afterLot, update, ha] using hl'
        · simpa [afterLot, update, hi] using hl'
      · simpa [afterLot, update, hκ] using hl'
    exact .inr (.inl ⟨κ', i', a', snt', op', by simpa [afterLot] using hs', hl'', hdg⟩)
  · exact .inr (.inr (by simpa [afterLot] using hlh))
end Lot

section LotStep
open Freshet.Dealing.Clash
/-- **A lot's draw and its write** keep the invariant and do not raise `ΦT`. -/
theorem good_ensureLot_T (κ : Fin G.U) (A : Mat) (i : Party G) (a : Lot G) : Good ΦT (ensureLot κ A i a) 0 := by
  refine good_of_from fun st => from_get_bind ?_
  split
  · rename_i snt hs hl
    intro T hI
    have hpre := hI.pre (.lot κ i a)
    have hT := hI.lot κ i a hl
    have eh : (hid (G := G) (.lot κ i a)).run st = (fun y => (y, st)) <$> read (Point.draw (κ, i, a) 0) := by
      simp [hid, hidRead, StateT.run, hpre]
    simp only [StateT.run_bind, eh, lWrite, StateT.run_modify, map_eq_bind_pure_comp, bind_assoc, Function.comp,
      pure_bind]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [mean_lawWith_seq, lawWith_read_fresh hT, mean_bind, add_zero]
      refine mean_le _ fun y _ => ?_
      simp only [Function.comp]
      erw [mean_lawWith_pure, mean_lawWith_pure]
      exact phiT_afterLot st κ i a snt hs hl y _ rfl
    · rw [mem_lawWith_seq] at hr
      obtain ⟨r', hr', hr⟩ := hr
      rw [lawWith_read_fresh hT, PMF.mem_support_bind_iff] at hr'
      obtain ⟨y, _, hr'⟩ := hr'
      simp only [Function.comp] at hr'
      erw [mem_lawWith_pure] at hr'
      subst hr'
      erw [mem_lawWith_pure] at hr
      subst hr
      refine ⟨hI.pre, fun κ' i' a' h' => ?_, fun κ' i' a' h' => ?_, fun κ' i' h0 h' => ?_⟩
      · by_cases he : (κ', i', a') = (κ, i, a)
        · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
          simp [update] at h'
        · have hne : (Point.draw (κ', i', a') 0 : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h; exact he rfl
          have hl' : st.lots κ' i' a' = none := by
            by_cases hκ : κ' = κ
            · subst hκ; by_cases hi : i' = i
              · subst hi; have ha : a' ≠ a := fun ha => he (by rw [ha]); simpa [update, ha] using h'
              · simpa [update, hi] using h'
            · simpa [update, hκ] using h'
          simp [update, hne, hI.lot κ' i' a' hl']
      · have hne : (Point.list κ' i' 0 a' : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h
        simp [update, hne, hI.seed κ' i' a' (by simpa using h')]
      · have hne : (Point.list κ' i' 1 ⟨0, h0⟩ : Point G) ≠ .draw (κ, i, a) 0 := by intro h; cases h
        simp [update, hne, hI.master κ' i' h0 (by simpa using h')]
  · exact from_of_good (good_pure _)
end LotStep

end Freshet.Dealing.Tables
