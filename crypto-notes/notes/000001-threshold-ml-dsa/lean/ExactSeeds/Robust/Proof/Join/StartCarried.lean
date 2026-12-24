import ExactSeeds.Robust.Proof.Join.StartNamed
/-! # A new record holds the values of the parts that its batch carries -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Protocol (partsOf)
open SlotBatch.Prep.Design (program flat Carries)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H s u v) {i : G.H}
include R

/-- A carried part comes from a batch that the party has passed and that went on. -/
theorem carried_source {o : (J a.2).D.Order} {p q : Name} (h0 : p.1 ≠ 0)
    (e : nameIn o (u.1.st.party i).books.length (byName (u.1.st.party i).books) p = some q) :
    q.1 < (u.1.st.party i).books.length ∧ q.2 = p.2 ∧ ∃ B Z out held T, (u.1.st.party i).books[q.1]? = some B ∧ B.out = some out ∧
      u.2.2.1.desk.state.1.records (o.source p.1) = some Z ∧ v.1.number i q.1 = v.1.names.idxOf Z.x ∧ Z.x = B.x ∧
      u.2.2.1.desk.state.2 (o.source p.1) = some (held, (J a.2).π.reading.gives Z.req.prog out.shown) ∧
      v.2.1.2.1.batches[v.1.names.idxOf Z.x]? = some T ∧ T.going = true := by
  rw [nameIn, if_neg h0] at e
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨B, hB, hr, ho⟩ := byName_spec hn
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨-, ⟨Z, hZ, hz, -⟩, ⟨T, hT, -⟩, -, hp, -⟩ := (R.party i).record n B hB
  obtain ⟨Z', held, y, k1, k2, -⟩ := hp out ho
  cases (show some Z = some Z' from hZ.symm.trans k1)
  have nb := (number_eq R hB).1
  rw [← hz] at nb
  rw [hr] at k1 k2
  refine ⟨byName_lt hn, rfl, B, Z, out, held, T, hB, ho, k1, nb, hz, k2, nb ▸ hT, ?_⟩
  exact ((R.desks.stage _ T (nb ▸ hT)).2.2.2 _ Z k1 rfl).1.2 (by rw [k2]; simp)

/-- The value that a carried wire has in the record. -/
theorem carried_value (F : (J a.2).Fits a.2) {x : (J a.2).E.Name} {y : (J a.2).E.Request}
    (ht : Taken u.2.2.1 ((J a.2).holder i) x y) {c : (J a.2).E.Car .large} {w : (J a.2).E.Address}
    (hw : y.prog.reads .large c = some w) {Z held gives} (hZ : u.2.2.1.desk.state.1.records w.rid = some Z)
    (hv : u.2.2.1.desk.state.2 w.rid = some (held, gives)) :
    carIn u.2.2.1.desk.state.1 y .large c = valueOf Z held gives .large (w.tag, w.slot) := by
  have e := ht.2.2.2.2.2.1 _ _ _ hw
  dsimp only at e
  split_ifs at e
  obtain ⟨z, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨f, hf, e1'⟩ := Option.bind_eq_some_iff.1 e1
  obtain ⟨rid, Z', held', gives', y', k1, k2, -, k4⟩ := R.tidy.made _ f hf
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (F.programs _ _ (R.tidy.named _ _ k1).2.1).2.1
  rw [k4] at e1'
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.1 e1'
  rw [← ((J a.2).π.ok _ _ ho).2] at hout
  obtain ⟨out', first, rfl⟩ := Option.map_eq_some_iff.1 hout
  obtain ⟨wire, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 first).2
  cases e2
  cases hZ.symm.trans k1
  cases hv.symm.trans k2
  simp only [carIn, hw, Option.bind_some, e1, Option.map_some, Option.getD_some]
  rfl

theorem carIn_eq (F : (J a.2).Fits a.2) {x : (J a.2).E.Name} {y : (J a.2).E.Request}
    (ht : Taken u.2.2.1 ((J a.2).holder i) x y) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = some r)
    (free : ∀ k, ∀ z ∈ partsOf r k, z.1 ≠ (u.1.st.party i).books.length → (u.1.st.party i).mind.hold k z = .free)
    {φ : ℕ → ℕ} (hφ : ∀ b < (u.1.st.party i).books.length, φ b = v.1.number i b) (Z₀ : (J a.2).E.Record) (hy : Z₀.req = y) :
    carIn u.2.2.1.desk.state.1 y = carsOf (J := J) Z₀ (Batch.heldParts v.2.1.2.1.values (onBatch φ r)) := by
  obtain ⟨o, ho, -, hl⟩ := request_eq_some.1 e
  rw [order, ht.1, Option.bind_some] at ho
  have hp := ((J a.2).π.ok _ _ ho).2
  funext c' c
  cases c' with
  | bit => simp [carIn, carsOf, ← hp, program, SlotBatch.laid, flat]
  | small => simp [carIn, carsOf, ← hp, program, SlotBatch.laid, flat]
  | large =>
    cases hw : y.prog.reads .large c with
    | none => simp [carIn, carsOf, hy, hw]
    | some w =>
      simp only [carsOf, hy, hw, Option.isSome_some, if_true]
      have hw' := hw
      rw [← hp] at hw'
      obtain ⟨w₀, hw₀, rfl⟩ := Option.map_eq_some_iff.1 hw'
      replace hw' := hw₀
      clear hw₀
      simp only [flat, true_and] at hw'
      split_ifs at hw' with hc
      obtain ⟨hlt, h0⟩ := hc
      have hget : o.r.attempts[c.1.val]? = some (o.r.attempts.getD c.1 default) := by
        rw [List.getD_eq_getElem _ _ hlt, List.getElem?_eq_getElem hlt]
      obtain ⟨q, hq, n1, n2⟩ := forall₂_left hl hget
      have hq' : (onBatch φ r).attempts.getD c.1 default = (onName φ q.1, onName φ q.2) := by
        simp only [onBatch, List.getD_eq_getElem?_getD, List.getElem?_map, hq, Option.map_some, Option.getD_some]
      have mem := List.mem_of_getElem? hq
      simp only [SlotBatch.Prep.Design.address] at hw'
      generalize o.r.attempts.getD c.1 default = p at *
      by_cases ht' : c.2.val < 768
      · simp only [if_pos ht'] at h0 hw'
        split_ifs at hw' with hn
        cases hw'
        obtain ⟨l1, l2, B, Z, out, held, T, b1, b2, b3, b4, b5, b6, b7, -⟩ := carried_source R h0 n1
        obtain ⟨B', g1, out', g2, g3⟩ := ((R.party i).usable.items q.1).1
          (by rw [free .kept q.1 (List.mem_map_of_mem mem) l1.ne]; simp)
        cases b1.symm.trans g1
        cases b2.symm.trans g2
        rw [gives, ← b5, (R.tidy.named _ _ b3).2.1, l2] at g3
        rw [carried_value R F ht hw b3 b6]
        have hk := ((R.desks.values _ Z T held _ b3 b7 b6).1 p.1.2).1
        have hd : decide (768 ≤ c.2.val) = false := decide_eq_false (by omega)
        simp only [valueOf, SlotBatch.Prep.Design.Picker.reading, hd, SlotBatch.Prep.Design.value, SlotBatch.Prep.Handed.cut, Batch.heldParts, hq', join,
          dif_pos ht', onName, hφ _ l1, b4, l2, hk]
        erw [if_pos g3]
        simp only [Nat.mod_eq_of_lt ht']
        rfl
      · simp only [if_neg ht'] at h0 hw'
        split_ifs at hw' with hn
        cases hw'
        obtain ⟨l1, l2, B, Z, out, held, T, b1, b2, b3, b4, b5, b6, b7, -⟩ := carried_source R h0 n2
        obtain ⟨B', g1, out', g2, g3⟩ := ((R.party i).usable.items q.2).2.1
          (by rw [free .fresh q.2 (List.mem_map_of_mem mem) l1.ne]; simp)
        cases b1.symm.trans g1
        cases b2.symm.trans g2
        rw [gives, ← b5, (R.tidy.named _ _ b3).2.1, l2] at g3
        rw [carried_value R F ht hw b3 b6]
        have hk := ((R.desks.values _ Z T held _ b3 b7 b6).1 p.2.2).2.1
        have hd : decide (768 ≤ c.2.val) = true := decide_eq_true (by omega)
        have hm : c.2.val % 768 = c.2.val - 768 := by have := c.2.2; omega
        have hs : c.2.val - 768 < 512 := by have := c.2.2; omega
        simp only [valueOf, SlotBatch.Prep.Design.Picker.reading, hd, SlotBatch.Prep.Design.value, SlotBatch.Prep.Handed.cut, Batch.heldParts, hq', join,
          dif_neg ht', onName, hφ _ l1, b4, l2, hk, hm, dif_pos hs]
        erw [if_pos g3]
        rfl
end ExactSeeds.Robust.Join.Proof.Start
