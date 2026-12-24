import ExactSeeds.Proof.ReduceTrueRel
/-! # What the relation gives for one attempt, and how it persists -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx} {L L' : Ledger X} {h h' : Held X.ρ} {y : Nonces} {T : Tab (Cell.V (X := X))} {a : Name}

theorem Stored.made (s : Stored L h y T) {b r z named made ζ ω} (e : L.batch b = some (r, z, named))
    (l : Laid h T b r z named made ζ ω) : Gives Cell.law T (madeT b r y) made := by
  have g := l.drawn.gives l.kept l.fresh l.parts fun i hi => s.nonce (b, i) ⟨r, Ledger.req_eq_some.2 ⟨z, named, e⟩, hi⟩
  rwa [madeA, ← l.nonces] at g
theorem Stored.parts (s : Stored L h y T) (t : L.Att a) : h.parts a = L.parts a := by
  obtain ⟨r, e, -⟩ := t
  obtain ⟨z, n, q⟩ := Ledger.req_eq_some.1 e
  obtain ⟨_, _, _, l⟩ := s.laid _ r z n q
  rw [Ledger.parts, e]; exact l.parts a.2
/-- The places and masks of one part, read from the table. -/
theorem Stored.part (s : Stored L h y T) {x : Name} {r} (e : L.req x.1 = some r) {P : Part} (o : hasSlots r x.2 P) :
    ∃ z named made ζ ω, Laid h T x.1 r z named made ζ ω ∧ Gives Cell.law T (placesT L y x P) (X.ρ.place ω x.2 P) ∧
      Gives Cell.law T (maskT x P) (ζ x.2 P) := by
  obtain ⟨z, n, q⟩ := Ledger.req_eq_some.1 e
  obtain ⟨made, ζ, ω, l⟩ := s.laid _ r z n q
  refine ⟨z, n, made, ζ, ω, l, ?_, (l.masked.part o).gives⟩
  rw [placesT, q]
  exact (s.made q l).bind ((Gives.call l.coins).bind (Gives.pure _ _))
/-- The slots of an attempt with the nonce `y`, masks `ζ`, places `p` and numbers `n`. -/
def slotForm (X : Ctx) (y : Vec 5 ℤ) (ζ : PerSlot Fp) (p : PerSlot (Option ℕ × Option ℕ)) (n : PerSlot (Fin 1088)) : PerSlot Slot
  | .low, j => slotOf X.Γ.σ.low 64 (spotsW (X.w y)) j (ζ .low j) (p .low j, n .low j)
  | .kept, j => slotOf X.Γ.σ.kept 32 (spotsY (keptOf y)) j (ζ .kept j) (p .kept j, n .kept j)
  | .fresh, j => slotOf X.Γ.σ.fresh 32 (spotsY (freshOf y)) j (ζ .fresh j) (p .fresh j, n .fresh j)
theorem Stored.slots (s : Stored L h y T) (w : L.Wf) (t : L.Att a) : ∃ ζ p n, h.slots a = slotForm X (y a) ζ p n ∧
    Gives Cell.law T (allPlacesT L y a) p ∧ Gives Cell.law T (maskT a .low) (ζ .low) ∧
    Gives Cell.law T (maskT (L.parts a).1 .kept) (ζ .kept) ∧ Gives Cell.law T (maskT (L.parts a).2 .fresh) (ζ .fresh) := by
  obtain ⟨r1, e1, o1⟩ := id t
  obtain ⟨r2, e2, o2⟩ := (w.kept a t).1
  obtain ⟨r3, e3, o3⟩ := (w.fresh a t).1
  obtain ⟨_, _, m1, ζ1, ω1, l1, p1, g1⟩ := s.part e1 (P := .low) o1
  obtain ⟨_, _, m2, ζ2, ω2, l2, p2, g2⟩ := s.part e2 (P := .kept) o2
  obtain ⟨_, _, m3, ζ3, ω3, l3, p3, g3⟩ := s.part e3 (P := .fresh) o3
  refine ⟨fun | .low => ζ1 a.2 .low | .kept => ζ2 (L.parts a).1.2 .kept | .fresh => ζ3 (L.parts a).2.2 .fresh, _,
    fun | .low => X.ρ.number ω1 ζ1 a.2 .low | .kept => X.ρ.number ω2 ζ2 (L.parts a).1.2 .kept
        | .fresh => X.ρ.number ω3 ζ3 (L.parts a).2.2 .fresh, ?_, p1.bind (p2.bind (p3.bind (Gives.pure _ _))), g1, g2, g3⟩
  funext P j
  cases P
  · have := congrFun (congrFun (l1.slot a.2) .low) j
    simp only [slotsAt, l1.nonces, if_pos o1] at this
    simp only [Held.slots, slotForm, s.nonce a t]
    exact this
  · have := congrFun (congrFun (l2.slot (L.parts a).1.2) .kept) j
    simp only [slotsAt, ← l2.kept] at this
    simp only [Held.slots, slotForm, s.nonce a t, Held.nonce, keptOf_join, s.parts t]
    exact this
  · have := congrFun (congrFun (l3.slot (L.parts a).2.2) .fresh) j
    simp only [slotsAt, ← l3.fresh] at this
    simp only [Held.slots, slotForm, s.nonce a t, Held.nonce, freshOf_join, s.parts t]
    exact this
theorem slotForm_shift (y : Vec 5 ℤ) (ζ p n) (c : Chal) (δ : PerSlot (ℕ → Fp)) (P : Part) (j : ℕ) :
    (slotForm X y ζ p n P j).shift P (shiftsOf X.s c P) (δ P j) = ζ P j + X.offsets y c δ p P j := by
  cases P <;> exact shift_slotOf ..
theorem join_parts (y : Vec 5 ℤ) : join (keptOf y) (freshOf y) = y := by
  funext i
  simp only [join, keptOf, freshOf]
  split_ifs with c
  · rfl
  · exact congrArg y (Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt c)))
theorem slotForm_mark (y : Vec 5 ℤ) (ζ p n) (side : Bool) (c : Chal) (δ : PerSlot (ℕ → Fp)) (v : PerSlot Fp) :
    (onSlots X.Γ.σ side fun P j => (slotForm X y ζ p n P j).mark (v P j)) = X.marks y side c δ
      (onSlots X.Γ.σ side fun P j => (slotForm X y ζ p n P j).shift P (shiftsOf X.s c P) (δ P j)) v := by
  funext P j
  simp only [Ctx.marks, onSlots]
  split_ifs with o
  · cases P
    · simp only [if_pos o]; exact mark_low X.Γ.σ X.s c j _ _ (δ .low j) _ _
    · simp only [if_pos o]
      have := mark_kept X.Γ.σ X.s c j (ζ .kept j) (p .kept j, n .kept j) (δ .kept j) (v .kept j) (keptOf y) (freshOf y)
      rwa [join_parts] at this
    · simp only [if_pos o]
      have := mark_fresh X.Γ.σ X.s c j (ζ .fresh j) (p .fresh j, n .fresh j) (δ .fresh j) (v .fresh j) (keptOf y) (freshOf y)
      rwa [join_parts] at this
  · rfl

/-! ## Persistence -/

theorem Stored.record (s : Stored L h y T) {c : VCall X} (g : c.isGo = false) (x : c.Ans) : Stored (L.record c x) h y T :=
  ⟨by rw [Ledger.record_batch g]; exact s.laid, by rw [Ledger.record_att g]; exact s.nonce,
    by rw [Ledger.record_batch g]; exact s.empty⟩
/-- A larger ledger holds the true values if its new entries are true. -/
theorem Echoes.grow (e : Echoes L h) (w : L.Wf) (le : L.Le L')
    (top : ∀ a m w, L'.settled a = some (m, w) → L.settled a = some (m, w) ∨ tops (X.w (h.nonce a)) = w)
    (shift : ∀ a side c δ v, L'.shift a side = some (c, δ, v) → L.shift a side = some (c, δ, v) ∨ shiftOf h a side c δ = v)
    (mark : ∀ a side w c v φ, L'.mark a side = some (w, c, v, φ) → L.mark a side = some (w, c, v, φ) ∨ markAt h a side v = φ)
    (low : ∀ a k V, L'.shown a k = some V → L.shown a k = some V ∨
      ∀ g m w, L'.settled a = some (m, w) → L'.low a = some g → lowOf h a g w (X.chal m w).2 k = V)
    (band : ∀ a V mm, L'.whole a = some (V, mm) → L.whole a = some (V, mm) ∨
      ∀ g m w, L'.settled a = some (m, w) → L'.low a = some g → X.truth.band a g (L'.doubtOf a w (X.chal m w).2 V) h = mm)
    (release : ∀ a z, L'.response a = some z → L.response a = some z ∨
      ∀ m w, L'.settled a = some (m, w) → X.z (h.nonce a) (X.chal m w).2 = z) : Echoes L' h := by
  have back {β : Type} {o o' : Option β} {x : β} (k : ∀ {e}, o = some e → o' = some e) (n : o ≠ none) (q : o' = some x) :
      o = some x := by
    obtain ⟨e, p⟩ := Option.ne_none_iff_exists'.1 n
    rw [p, ← k p, q]
  refine ⟨fun a m v q => (top a m v q).elim (e.top a m v) id, fun a s c δ v q => (shift a s c δ v q).elim (e.shift a s c δ v) id,
    fun a s v c u φ q => (mark a s v c u φ q).elim (e.mark a s v c u φ) id, fun a g m v k V q1 q2 q3 => ?_,
    fun a g m v V mm q1 q2 q3 => ?_, fun a m v z q1 q2 => ?_⟩
  · refine (low a k V q3).elim (fun o => ?_) fun o => o g m v q1 q2
    have n := w.shown a k (by simp [o])
    exact e.low a g m v k V (back le.settled (w.low_settled n) q1) (back le.low n q2) o
  · refine (band a V mm q3).elim (fun o => ?_) fun o => o g m v q1 q2
    have n := w.whole_low (a := a) (by simp [o])
    have q := back le.low n q2
    rw [le.doubtOf w (w.low a g q).2.1]
    exact e.band a g m v V mm (back le.settled (w.low_settled n) q1) q o
  · refine (release a z q2).elim (fun o => ?_) fun o => o m v q1
    exact e.release a m v z (back le.settled (w.mark_settled (w.response a (by simp [o])).1.mark) q1) o
/-- Wires that agree on all names in the ledger. -/
theorem Echoes.held (e : Echoes L h) (w : L.Wf) (n : ∀ a, L.Att a → h'.nonce a = h.nonce a ∧ h'.slots a = h.slots a)
    (g : ∀ x, L.Made .gate x → h'.gate x = h.gate x) : Echoes L h' := by
  have t {a e} (q : L.settled a = some e) : L.Att a := (w.settled a (by simp [q])).1
  refine ⟨fun a m v q => ?_, fun a s c δ v q => ?_, fun a s v c u φ q => ?_, fun a x m v k V q1 q2 q3 => ?_,
    fun a x m v V mm q1 q2 q3 => ?_, fun a m v z q1 q2 => ?_⟩
  · rw [(n a (t q)).1]; exact e.top a m v q
  · rw [shiftOf, (n a (w.settled a (w.shift a s (by simp [q])).1).1).2]; exact e.shift a s c δ v q
  · rw [markAt, (n a (w.settled a (w.mark_settled (side := s) (by simp [q]))).1).2]; exact e.mark a s v c u φ q
  · simp only [lowOf, (n a (t q1)).1, g x (w.low a x q2).2.2.1]; exact e.low a x m v k V q1 q2 q3
  · simp only [trueValues, g x (w.low a x q2).2.2.1]; exact e.band a x m v V mm q1 q2 q3
  · rw [(n a (t q1)).1]; exact e.release a m v z q1 q2
end ExactSeeds.Proof.Reduce
