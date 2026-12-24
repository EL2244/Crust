import DealtWrap.LowFirst.Proof.Views
/-! # A new entry of the table keeps the invariant, unless its value was taken -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check
variable {S : Setting} {g : Ctx S} {N n : ℕ} {j : Ideal S}

theorem value_update {T : Table S} {z z' : Oracle S} (h : z' ≠ z) (v) : Table.value (update T z v) z' = T.value z' := by
  cases z' <;> first | rfl | exact update_of_ne h ..
/-- The new value is a digest that was taken. -/
def Clash (j : Ideal S) (z : Oracle S) (v : z.Answer) : Prop :=
  ∃ d ∈ j.1.Taken, Table.value (update j.1.table z (some v)) z = some d
/-- The new value is the digest of the key of a check. -/
def TagClash (j : Ideal S) : (z : Oracle S) → z.Answer → Prop
  | .tag n _, v => ∃ G ∈ j.1.sets n, ¬ G.holds ∧ v = G.dg
  | _, _ => False
theorem clash_le (i : Inv g N n j) (z : Oracle S) : mean z.law (fun v => ind (Clash j z v)) ≤ N * 2⁻¹ ^ 512 := by
  have dig (E : Dig → Prop) (h : ∀ v, E v → v ∈ j.1.Taken) : mean (unif Dig) (fun v => ind (E v)) ≤ N * 2⁻¹ ^ 512 := by
    refine (mean_ind_mono _ fun v _ => h v).trans ((mean_unif_set j.1.Taken N (le_self_add.trans i.room)).trans_eq ?_)
    rw [card_Dig, div_eq_mul_inv, ENNReal.inv_pow]
  cases z
  case digV | dig | request | digL =>
    refine dig _ fun v ⟨d, hd, e⟩ => ?_
    simp only [Table.value, update_self, Option.some.injEq] at e
    exact e ▸ hd
  all_goals exact mean_le _ fun v _ => (ind_neg fun ⟨d, _, e⟩ => nomatch e).trans_le zero_le
theorem Inv.entry (i : Inv g N (n + 1) j) {z : Oracle S} (new : j.1.table z = none) {v : z.Answer} (free : ¬ Clash j z v)
    (free' : ¬ TagClash j z v) : Inv g N n (j.withTable (update j.1.table z (some v))) := by
  have keep (z' v') (e : j.1.table z' = some v') : update j.1.table z (some v) z' = some v' :=
    (update_of_ne (fun c : z' = z => by subst c; cases new.symm.trans e) ..).trans e
  have old (z' d) (hd : d ∈ j.1.Taken) (e : Table.value (update j.1.table z (some v)) z' = some d) : j.1.table.value z' = some d := by
    by_cases c : z' = z
    · subst c; exact (free ⟨d, hd, e⟩).elim
    · exact (value_update c _).symm.trans e
  refine { i with room := ?_, apart := ?_, sets := ?_, records := ?_, tries := ?_ }
  · let extra : Set Dig := {d | Table.value (update j.1.table z (some v)) z = some d}
    have sub : (j.withTable (update j.1.table z (some v))).1.Taken ⊆ j.1.Taken ∪ extra := by
      rintro d (⟨z', e⟩ | e)
      · by_cases c : z' = z
        · subst c; exact .inr e
        · exact .inl (.inl ⟨z', (value_update c _).symm.trans e⟩)
      · exact .inl (.inr e)
    have one : extra.encard ≤ 1 := Set.encard_le_one_iff.2 fun a b ha hb => Option.some.inj (ha.symm.trans hb)
    refine le_trans ?_ i.room
    rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℕ∞), ← add_assoc]
    exact add_le_add ((Set.encard_le_encard sub).trans ((Set.encard_union_le ..).trans (add_le_add le_rfl one))) le_rfl
  · intro a b d ha hb ea eb
    by_cases c : a = z
    · by_cases c' : b = z
      · exact c.trans c'.symm
      · exact (free ⟨d, .inl ⟨b, (value_update c' _).symm.trans eb⟩, c ▸ ea⟩).elim
    · have ea' := (value_update c _).symm.trans ea
      exact i.apart a b d ha hb ea' (old b d (.inl ⟨a, ea'⟩) eb)
  · intro m G hG
    have s := i.sets m G hG
    refine ⟨s.star, s.size, s.loads, s.form, s.sum, fun h l => keep _ _ (s.set h l), fun h l κ e => ?_⟩
    by_cases c : Oracle.tag m κ = z
    · subst c
      exact free' ⟨G, hG, h, Option.some.inj ((update_self _ _ j.1.table).symm.trans e)⟩
    · exact s.shut h l κ ((update_of_ne c _ j.1.table).symm.trans e)
  · intro a k x hx
    obtain ⟨r1, r2, r3, r4⟩ := i.records a k x hx
    exact ⟨r1, r2, keep _ _ r3, r4⟩
  · intro a G hG x hx
    have f := i.tries a G hG x hx
    have dg : x.dg ∈ j.1.Taken := .inr ⟨a, x, hx, .inl rfl⟩
    have dgV : x.dgV ∈ j.1.Taken := .inr ⟨a, x, hx, .inr rfl⟩
    refine ⟨fun u => keep _ _ (f.digV u), fun h k ct d c => f.shut h k ct d (old (.dig a k ct d) _ dg c), fun h => ?_, f.waiting, f.signed,
      f.spoiled, fun u r rq c w mask h1 h2 => keep _ _ (f.released u r rq c w mask h1 h2), f.keeps,
      fun u no κ ct c => f.sealed u no κ ct (old (.digL a κ ct) _ dgV c), fun u r rq c y d s w hw => ?_, f.late, fun u y s => ?_⟩
    · obtain ⟨w, hw, o1, o2, o3⟩ := f.opened h
      exact ⟨w, hw, keep _ _ o1, fun u => keep _ _ (o2 u), fun k ct d => ⟨fun c => (o3 k ct d).1 (old (.dig a k ct d) _ dg c),
        fun c => keep _ _ ((o3 k ct d).2 c)⟩⟩
    · obtain ⟨o1, o2⟩ := f.unlocked u r rq c y d s w hw
      exact ⟨keep _ _ o1, fun κ ct => ⟨fun c => (o2 κ ct).1 (old (.digL a κ ct) _ dgV c), fun c => keep _ _ ((o2 κ ct).2 c)⟩⟩
    · obtain ⟨r, rq, c, d, o⟩ := f.freed u y s
      exact ⟨r, rq, c, d, fun w hw => keep _ _ (o w hw)⟩
/-- The potential grows only at a point that is read early. -/
theorem potential_entry (j : Ideal S) (z : Oracle S) (v : z.Answer) :
    Ψ (j.withTable (update j.1.table z (some v))) ≤ Ψ j + if j.1.Early z then guess S else 0 := by
  have early (y) : (j.withTable (update j.1.table z (some v))).1.Early y ↔ j.1.Early y := by cases y <;> rfl
  have sub (y) (hy : update j.1.table z (some v) y ≠ none ∧ (j.withTable (update j.1.table z (some v))).1.Early y) :
      (y = z ∧ j.1.Early z) ∨ j.1.table y ≠ none ∧ j.1.Early y := by
    by_cases c : y = z
    · exact .inl ⟨c, c ▸ (early y).1 hy.2⟩
    · exact .inr ⟨update_of_ne c (some v) j.1.table ▸ hy.1, (early y).1 hy.2⟩
  unfold Ψ
  split_ifs with e
  · rw [← add_one_mul]
    refine mul_le_mul_left ?_ _
    have : {y | update j.1.table z (some v) y ≠ none ∧ (j.withTable (update j.1.table z (some v))).1.Early y}.encard ≤
        {y | j.1.table y ≠ none ∧ j.1.Early y}.encard + 1 :=
      (Set.encard_le_encard fun y hy => (sub y hy).imp_left And.left).trans (Set.encard_insert_le ..)
    exact_mod_cast this
  · rw [add_zero]
    refine mul_le_mul_left ?_ _
    exact ENat.toENNReal_le.2 (Set.encard_le_encard fun y hy => (sub y hy).resolve_left fun c => e c.2)
/-- The state of the protocol gets the same entry. -/
theorem real_entry (j : Ideal S) (h) {z : Oracle S} (e : j.dealt g h z = none) (v : z.Answer) :
    (j.withTable (update j.1.table z (some v))).real g h = ((j.real g h).1, update (j.real g h).2 z (some v)) := by
  have d : (j.withTable (update j.1.table z (some v))).dealt g h = j.dealt g h := funext fun y => by cases y <;> rfl
  refine Prod.ext rfl (funext fun y => ?_)
  change (Ideal.dealt g _ h y).or (update j.1.table z (some v) y) = update (j.real g h).2 z (some v) y
  rw [d]
  by_cases c : y = z
  · subst c; rw [e, update_self, update_self]; rfl
  · rw [update_of_ne c, update_of_ne c]; rfl
end DealtWrap.LowFirst
