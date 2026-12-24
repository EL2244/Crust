import LedgerRules.QuadDefaultCapacity
/-! A full table: R reads fit R rows when the last run ends at file 0. So the declared cap R div C is served. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open Safe PrunedWindows
variable {o : Ops W4} {P : Par}
/-- a zero last row can go -/
theorem shrink {R T X pk Kp} (z : ∀ w, T R w = 0) : let L : Tab := ⟨R, T, X, pk, Kp⟩; let L' : Tab := ⟨R+1, T, X, pk, Kp⟩
    (L'.Holds → L.Holds) ∧ (L'.HoldsK → L.HoldsK) := by
  intro L L'
  have t : ∀ i, i < R → L.term i = L'.term i := fun i h => funext fun e => by
    have : L.word i e.w e.src = L'.word i e.w e.src := by
      unfold Tab.word; split <;> try rfl
      show (if i + 1 < R then T (i+1) _ else 0) = if i + 1 < R + 1 then T (i+1) _ else 0
      rw [if_pos (show i + 1 < R + 1 by omega)]; split; rfl
      rw [show i + 1 = R by omega, z]
    simp only [Tab.term, this]
  have q : ∀ i, i < R → ∀ {l q k a b c}, L'.Eqn i l q k a b c → L.Eqn i l q k a b c := fun i h _ _ _ _ _ _ e => by
    simp only [Tab.Eqn, Tab.sum, t i h] at e ⊢; exact e
  have s : ∀ n, L.stSum n = L'.stSum n ∧ L.beW n = L'.beW n ∧ L.beK n = L'.beK n := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih => simp only [Tab.stSum, Tab.beW, Tab.beK, ih]; exact ⟨rfl, rfl, rfl⟩
  have u : L.stSum R = L'.stSum (R+1) := by rw [Tab.stSum, (s R).1, show L'.T R 275 = 0 from z _, UInt64.zero_xor]
  exact ⟨fun H => ⟨fun i h a b c d e f => q i h (H.eqn i (Nat.lt_succ_of_lt h) a b c d e f), u.trans (H.sum.trans (s 8).2.1.symm),
      fun i h => H.add i (Nat.lt_succ_of_lt h), fun i h => H.bor i (Nat.lt_succ_of_lt h)⟩,
    fun H => ⟨fun i h a b c d e f => q i h (H.eqn i (Nat.lt_succ_of_lt h) a b c d e f), u.trans (H.sum.trans (s 8).2.2.symm),
      fun i h => H.add i (Nat.lt_succ_of_lt h), fun i h => H.bor i (Nat.lt_succ_of_lt h)⟩⟩
def EndZero (l : List Rd) : Prop := ∀ r, l.getLast? = some r → r.prev = .z
theorem row_zero {pk Kp X R} {l : List Rd} (h : l.length < R ∨ l.length = R ∧ EndZero l) (w) : (tabOfReads o pk Kp X (R+1) l).T R w = 0 := by
  have : oAt l R = .z := by
    cases R with
    | zero => rfl
    | succ R =>
      rcases h with h | ⟨h, e⟩
      · simp [oAt, List.getElem?_eq_none (show l.length ≤ R by omega)]
      · cases q : l[R]? with
        | none => simp [oAt, q]
        | some r => simp [oAt, q, e r (by rw [List.getLast?_eq_getElem?, h]; exact q)]
  simp only [tabOfReads, List.getElem?_eq_none (show l.length ≤ R by omega), this, lim_z, ite_self]
theorem tab_full {pk Kp X R l} (w : WiredQuad o pk Kp finB) (h : l.length < R ∨ l.length = R ∧ EndZero l) (g : ∀ r ∈ l, r.Good o X) (s : Runs o none l)
    (b : stL l = (tabOfReads o pk Kp X (R+1) l).beW 8) : (tabOfReads o pk Kp X R l).Holds :=
  (shrink (row_zero (Kp := Kp) (X := fun _ => 0) h)).1 (tab_holds w (by omega) g s b)
/-- the builder answers at R, and the reads are fewer than R or end at file 0 -/
theorem child_full {two files pk Kp} (w : WiredQuad o pk Kp finB) (cap : ∀ w, (files w).length / 3 < 4^14) {R n nonce rows} {ps : Ps W4}
    (h24 : n ≤ 2^24) (c : ps.length ≤ 8) (e : buildQuad o P two true 13 8 R files n ps = some rows) :
    let l := poolR o two files n ps.zipIdx; let L := mkTab o two files pk Kp nonce R n ps; l.length < R ∨ l.length = R ∧ EndZero l →
    L.Holds ∧ ∀ y ∈ ps.zipIdx, Duty L o (chQuad o two files n) n (y.1, if owesQuad n y.1 then some y.2 else none) := fun h =>
  have k := child_complete (nonce := nonce) w cap h24 c e; ⟨(shrink (row_zero (Kp := Kp) (X := fun _ => 0) h)).1 k.1, k.2⟩
theorem runR_end (z : zero o = .z) {files ka b j} : ∀ n go, let l := runR o false files ka b j go n; l.length ≤ n ∧ (l.length = n → EndZero l)
  | 0, _ => by rw [runR]; exact ⟨Nat.le_refl _, fun _ => nofun⟩
  | n+1, go => by
    have ih := runR_end z (files := files) (ka := ka) (b := b) (j := j) n true
    rw [runR]; split
    · exact ⟨Nat.zero_le _, nofun⟩
    · rw [show nxt false n = n from rfl]
      generalize runR o false files ka b j true n = t at *
      refine ⟨Nat.succ_le_succ ih.1, fun h r q => ?_⟩
      cases t with
      | nil => cases h; cases q; rw [chQuad]; exact z
      | cons a t => exact ih.2 (Nat.succ.inj h) r q
theorem poolR_end (z : zero o = .z) {files n} : ∀ ys, let l := poolR o false files n ys; l.length ≤ ys.length * n ∧ (l.length = ys.length * n → EndZero l)
  | [] => ⟨Nat.zero_le _, fun _ => nofun⟩
  | y :: ys => by
    have ih := poolR_end z (files := files) (n := n) ys
    obtain ⟨a, e, h⟩ : ∃ a, poolR o false files n (y :: ys) = a ++ poolR o false files n ys ∧ a.length ≤ n ∧ (a.length = n → EndZero a) := by
      refine ⟨_, rfl, ?_⟩; dsimp only; split
      · exact runR_end z n false
      · exact ⟨Nat.zero_le _, fun _ => nofun⟩
    simp only [e, List.length_append, List.length_cons, Nat.succ_mul] at ih ⊢
    refine ⟨by omega, fun q r u => ?_⟩
    rw [List.getLast?_append] at u
    cases k : (poolR o false files n ys).getLast? <;> rw [k] at u
    · exact h.2 (by omega) r u
    · cases u; exact ih.2 (by omega) _ k
/-- CAPACITY: up to the declared cap R div C, unspent keys fill a table of R rows -/
theorem cap_full (net chid pk Kp nonce R) (hP : P.Ok) (st : (hQuad P false true 13 8 R).start = true) {vs s} {ps : Ps W4}
    (r : Run (opsQuadK net chid pk Kp) P (hQuad P false true 13 8 R) vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ P.room) (l : ps.length = P.C)
    (c : P.x vs.length ≤ R / P.C) : let o := opsQuadK net chid pk Kp; let hr := (hQuad P false true 13 8 R).root o s
    (∀ p ∈ ps, p.1 = true → ∀ w, w < P.x vs.length → (w, nfAt o P p.2.1 w) ∉ shown (acts vs) ∧ nfAt o P p.2.1 w ≠ zero o ∧
      nfAt o P p.2.1 w ≠ oneQuad (val o)) →
    let L := mkTab o false (setOf P false vs) pk Kp nonce R (P.x vs.length) ps
    L.R = R ∧ L.HoldsK ∧ w4 L.X 0 = hr ∧ ∀ y ∈ ps.zipIdx, Duty L o hr (P.x vs.length) (y.1, if owesQuad (P.x vs.length) y.1 then some y.2 else none) := by
  intro o hr f L
  have r' : Run o P (hQuad P false true 13 8 (R+1)) vs s := by
    clear L f hr h c
    induction r with | nil => exact .nil | snoc _ a b ih => exact .snoc ih a b
  obtain ⟨_, a, b⟩ := cap_table net chid pk Kp nonce R hP false st r' h l c f
  have e := poolR_end (o := o) (pk_eq net chid 0 0 0 0) (files := setOf P false vs) (n := P.x vs.length) ps.zipIdx
  have := Nat.le_trans (Nat.mul_le_mul_left P.C c) (Nat.mul_div_le R P.C)
  simp only [List.length_zipIdx, l] at e
  exact ⟨rfl, (shrink (row_zero (Kp := Kp) (X := fun _ => 0) (if q : _ < R then .inl q else .inr ⟨by omega, e.2 (by omega)⟩))).2 a, b⟩
theorem cap_is (R) : (hQuad P false true 13 8 R).cap = R / P.C := rfl
/-- C = 4: index 1,024 at 4,096 rows, 4,096 at 16,384 -/
theorem full_four (net chid pk Kp nonce R) (hR : R = 4096 ∨ R = 16384) {vs s} {ps : Ps W4}
    (r : Run (opsQuadK net chid pk Kp) Par.stdFour (hQuad Par.stdFour false true 13 8 R) vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ Par.stdFour.room)
    (l : ps.length = 4) (c : Par.stdFour.x vs.length ≤ if R = 4096 then 1024 else 4096) :
    let o := opsQuadK net chid pk Kp; let P := Par.stdFour; let hr := (hQuad P false true 13 8 R).root o s
    (∀ p ∈ ps, p.1 = true → ∀ w, w < P.x vs.length → (w, nfAt o P p.2.1 w) ∉ shown (acts vs) ∧ nfAt o P p.2.1 w ≠ zero o ∧
      nfAt o P p.2.1 w ≠ oneQuad (val o)) →
    let L := mkTab o false (setOf P false vs) pk Kp nonce R (P.x vs.length) ps
    L.R = R ∧ L.HoldsK ∧ w4 L.X 0 = hr ∧ ∀ y ∈ ps.zipIdx, Duty L o hr (P.x vs.length) (y.1, if owesQuad (P.x vs.length) y.1 then some y.2 else none) :=
  cap_full net chid pk Kp nonce R stdFour_ok (quadOk_stdFour (R := R)).start r h l (by rcases hR with rfl | rfl <;> exact c)
end LedgerRules.ChainCircuits.ChildWeights
#print axioms LedgerRules.ChainCircuits.ChildWeights.child_full
#print axioms LedgerRules.ChainCircuits.ChildWeights.full_four
