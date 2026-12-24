import ExactSeeds.Proof.ReduceTrueLays
import ExactSeeds.Proof.ReduceRecord
/-! # The relation between the true wires and the table -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

/-! ## The form of a batch -/

/-- The parts for which index `i` of a batch has slots. -/
def hasSlots {N : ℕ} (r : BatchReq N) (i : ℕ) : Part → Prop
  | .low => i < r.attempts.length | .kept => i < r.kept | .fresh => i < r.fresh
/-- Masks for the parts that `o` marks. -/
def pickOn (o : Part → Prop) (l k f : ℕ → Fp) : PerSlot Fp :=
  fun P => if o P then (match P with | .low => l | .kept => k | .fresh => f) else 0
/-- The number of indices that have masks. -/
abbrev maskSpan {N : ℕ} (r : BatchReq N) : ℕ := max r.attempts.length (max r.kept r.fresh)
theorem masksT_pick (b : ℕ) (r : BatchReq X.Γ.N) : masksT b r = readMany (maskSpan r) (fun i =>
    maskT (X := X) (b, i) .low >>= fun l => maskT (b, i) .kept >>= fun k => pickOn (hasSlots r i) l k <$> maskT (b, i) .fresh) 0 := by
  unfold masksT
  congr 1; funext i; congr 1; funext l; congr 1; funext k
  rw [← bind_pure_comp]; congr 1; funext f; congr 1; funext P
  cases P <;> simp only [pickOn, hasSlots] <;> congr
theorem masks_pick {Q : Type} {R : Q → Type} {N : ℕ} (σ : Slots) (r : BatchReq N) : (masks σ r : Prog Q R _) =
    readMany (maskSpan r) (fun i => readMany (σ.count .low) (fun _ => sample (unif Fp)) 0 >>= fun l =>
      readMany (σ.count .kept) (fun _ => sample (unif Fp)) 0 >>= fun k =>
        pickOn (hasSlots r i) l k <$> readMany (σ.count .fresh) (fun _ => sample (unif Fp)) 0) 0 := rfl
/-- The wires after the draws of parts and gates. -/
def heldA (h : Held X.ρ) (b : ℕ) (r : BatchReq X.Γ.N) (named : ℕ → Vec 6 ℤ) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ)
    (g : ℕ → Gate) : Held X.ρ := { h with
  kept := fun x => if x.1 = b then k x.2 else h.kept x
  fresh := fun x => if x.1 = b then f x.2 else h.fresh x
  parts := fun x => if x.1 = b then r.attempts.getD x.2 default else h.parts x
  gate := fun x => if x.1 = b then fun p => (g x.2 p).val + named x.2 p else h.gate x }
/-- The values of the batch. -/
def madeA (h : Held X.ρ) (b : ℕ) (r : BatchReq X.Γ.N) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) : Made :=
  ⟨k, f, fun i => if i < r.attempts.length then h.nonce (b, i) else 0, g⟩
/-- The slots of index `i` of a batch. -/
def slotsAt (made : Made) (ζ : ℕ → PerSlot Fp) (ω : X.ρ.Coins) (i : ℕ) : PerSlot Slot
  | .low, j => slotOf X.Γ.σ.low 64 (spotsW (X.w (made.nonces i))) j (ζ i .low j) (X.ρ.place ω i .low j, X.ρ.number ω ζ i .low j)
  | .kept, j => slotOf X.Γ.σ.kept 32 (spotsY (made.kept i)) j (ζ i .kept j) (X.ρ.place ω i .kept j, X.ρ.number ω ζ i .kept j)
  | .fresh, j =>
    slotOf X.Γ.σ.fresh 32 (spotsY (made.fresh i)) j (ζ i .fresh j) (X.ρ.place ω i .fresh j, X.ρ.number ω ζ i .fresh j)
/-- The wires after the draws of coins and masks. -/
def heldB (h : Held X.ρ) (b : ℕ) (made : Made) (ζ : ℕ → PerSlot Fp) (ω : X.ρ.Coins) : Held X.ρ := { h with
  slot := fun x => if x.1 = b then slotsAt made ζ ω x.2 else h.slot x
  spoils := update h.spoils b (some (made, ζ, ω)) }
theorem truth_go (b : ℕ) (r : BatchReq X.Γ.N) (z : X.ρ.Z) (named : ℕ → Vec 6 ℤ) (h : Held X.ρ) :
    X.truth.go b r z named h = readMany r.kept (fun _ => sample (nonce 3)) 0 >>= fun k =>
      readMany r.fresh (fun _ => sample (nonce 2)) 0 >>= fun f => readMany r.gates (fun _ => sample (unif Gate)) 0 >>= fun g =>
        sample (X.ρ.coins z (madeA (heldA h b r named k f g) b r k f g)) >>= fun ω => masks X.Γ.σ r >>= fun ζ =>
          pure (heldB (heldA h b r named k f g) b (madeA (heldA h b r named k f g) b r k f g) ζ ω) := rfl

/-! ## The relation -/

/-- The batch to which a cell belongs. -/
def Cell.home : Cell X → ℕ
  | .kept x => x.1 | .fresh x => x.1 | .gate x _ => x.1 | .mask x .. => x.1 | .coins b .. => b
/-- The table holds the masks `v` of a part. -/
def MaskIn (T : Tab (Cell.V (X := X))) (x : Name) (P : Part) (v : ℕ → Fp) : Prop :=
  ∀ j, if j < X.Γ.σ.count P then T (.mask x P j) = some (v j) else v j = 0
/-- The table holds the parts and gates of batch `b`. -/
structure DrawnIn (T : Tab (Cell.V (X := X))) (b : ℕ) (r : BatchReq X.Γ.N) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) :
    Prop where
  kept : ∀ i, if i < r.kept then T (.kept (b, i)) = some (k i) else k i = 0
  fresh : ∀ i, if i < r.fresh then T (.fresh (b, i)) = some (f i) else f i = 0
  gates : ∀ i, if i < r.gates then ∀ p, T (.gate (b, i) p) = some (g i p) else g i = 0
/-- The table holds the masks of batch `b`. -/
def MaskedIn (T : Tab (Cell.V (X := X))) (b : ℕ) (r : BatchReq X.Γ.N) (ζ : ℕ → PerSlot Fp) : Prop :=
  ∀ i, if i < maskSpan r then ∃ l, MaskIn T (b, i) .low l ∧ ∃ k, MaskIn T (b, i) .kept k ∧ ∃ f, ζ i = pickOn (hasSlots r i) l k f ∧
    MaskIn T (b, i) .fresh f else ζ i = 0
/-- The wires and the table hold the same batch. -/
structure Laid (h : Held X.ρ) (T : Tab (Cell.V (X := X))) (b : ℕ) (r : BatchReq X.Γ.N) (z : X.ρ.Z) (named : ℕ → Vec 6 ℤ)
    (made : Made) (ζ : ℕ → PerSlot Fp) (ω : X.ρ.Coins) : Prop where
  spoils : h.spoils b = some (made, ζ, ω)
  drawn : DrawnIn T b r made.kept made.fresh made.gates
  coins : T (.coins b z made) = some ω
  masked : MaskedIn T b r ζ
  kept : ∀ i, h.kept (b, i) = made.kept i
  fresh : ∀ i, h.fresh (b, i) = made.fresh i
  gate : ∀ i p, h.gate (b, i) p = (made.gates i p).val + named i p
  parts : ∀ i, h.parts (b, i) = r.attempts.getD i default
  nonces : made.nonces = fun i => if i < r.attempts.length then h.nonce (b, i) else 0
  slot : ∀ i, h.slot (b, i) = slotsAt made ζ ω i
/-- The table and the nonces agree with the wires. -/
structure Stored (L : Ledger X) (h : Held X.ρ) (y : Nonces) (T : Tab (Cell.V (X := X))) : Prop where
  laid : ∀ b r z named, L.batch b = some (r, z, named) → ∃ made ζ ω, Laid h T b r z named made ζ ω
  nonce : ∀ a, L.Att a → y a = h.nonce a
  empty : ∀ c : Cell X, L.batch c.home = none → T c = none
/-- The true value of Shift. -/
def shiftOf (h : Held X.ρ) (a : Name) (side : Bool) (c : Chal) (δ : PerSlot (ℕ → Fp)) : PerSlot Fp :=
  onSlots X.Γ.σ side fun P j => (h.slots a P j).shift P (shiftsOf X.s c P) (δ P j)
/-- The true value of Mark. -/
def markAt (h : Held X.ρ) (a : Name) (side : Bool) (v : PerSlot Fp) : PerSlot (ZMod 2) :=
  onSlots X.Γ.σ side fun P j => (h.slots a P j).mark (v P j)
/-- The true value of Low. -/
def lowOf (h : Held X.ρ) (a g : Name) (w : Tops) (c : Chal) : Vec 6 Fq := fun k =>
  ((both (X.a.2.app (modq (h.nonce a)) k) : Fq) - (w k).val) * (16 : Fq)⁻¹ + (scale c X.s.2 k : ℤ) + (h.gate g k : ℤ)
/-- The ledger holds the true values. -/
structure Echoes (L : Ledger X) (h : Held X.ρ) : Prop where
  top : ∀ a m w, L.settled a = some (m, w) → tops (X.w (h.nonce a)) = w
  shift : ∀ a side c δ v, L.shift a side = some (c, δ, v) → shiftOf h a side c δ = v
  mark : ∀ a side w c v φ, L.mark a side = some (w, c, v, φ) → markAt h a side v = φ
  low : ∀ a g m w k V, L.settled a = some (m, w) → L.low a = some g → L.shown a k = some V → lowOf h a g w (X.chal m w).2 k = V
  band : ∀ a g m w V mm, L.settled a = some (m, w) → L.low a = some g → L.whole a = some (V, mm) →
    X.truth.band a g (L.doubtOf a w (X.chal m w).2 V) h = mm
  release : ∀ a m w z, L.settled a = some (m, w) → L.response a = some z → X.z (h.nonce a) (X.chal m w).2 = z
/-- The relation. -/
def TrueRel (L : Ledger X) (s : Held X.ρ × Unit) (t : Nonces × Tab (Cell.V (X := X))) : Prop :=
  Stored L s.1 t.1 t.2 ∧ Echoes L s.1

/-! ## Reads of a batch that the table holds -/

section Reads
variable {T T' : Tab (Cell.V (X := X))} {b : ℕ} {r : BatchReq X.Γ.N}
theorem MaskIn.gives {x : Name} {P : Part} {v : ℕ → Fp} (h : MaskIn T x P v) : Gives Cell.law T (maskT x P) v :=
  Gives.manyT fun j => by
    have := h j
    split_ifs at this ⊢
    · exact Gives.call this
    · exact this
theorem MaskIn.within {x : Name} {P : Part} {v : ℕ → Fp} (h : MaskIn T x P v) (e : TabWithin T T') : MaskIn T' x P v := fun j => by
  have := h j
  split_ifs at this ⊢
  · exact e _ _ this
  · exact this
theorem MaskedIn.gives {ζ : ℕ → PerSlot Fp} (h : MaskedIn T b r ζ) : Gives Cell.law T (masksT b r) ζ := by
  rw [masksT_pick]
  refine Gives.manyT fun i => ?_
  have := h i
  split_ifs at this ⊢
  · obtain ⟨l, hl, k, hk, f, e, hf⟩ := this
    exact e ▸ hl.gives.bind (hk.gives.bind (hf.gives.map _))
  · exact this
theorem MaskedIn.within {ζ : ℕ → PerSlot Fp} (h : MaskedIn T b r ζ) (e : TabWithin T T') : MaskedIn T' b r ζ := fun i => by
  have := h i
  split_ifs at this ⊢
  · obtain ⟨l, hl, k, hk, f, q, hf⟩ := this
    exact ⟨l, hl.within e, k, hk.within e, f, q, hf.within e⟩
  · exact this
/-- The masks of one part, at an index that has them. -/
theorem MaskedIn.part {ζ : ℕ → PerSlot Fp} (h : MaskedIn T b r ζ) {i : ℕ} {P : Part} (o : hasSlots r i P) : MaskIn T (b, i) P (ζ i P) := by
  have s : i < maskSpan r := by cases P <;> simp only [hasSlots] at o <;> simp [maskSpan, o]
  obtain ⟨l, hl, k, hk, f, e, hf⟩ := (if_pos s).mp (h i)
  rw [e]; unfold pickOn; rw [if_pos o]
  cases P <;> assumption
theorem DrawnIn.within {k f g} (h : DrawnIn T b r k f g) (e : TabWithin T T') : DrawnIn T' b r k f g := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := h.kept i; split_ifs at this ⊢; exacts [e _ _ this, this]
  · have := h.fresh i; split_ifs at this ⊢; exacts [e _ _ this, this]
  · have := h.gates i; split_ifs at this ⊢; exacts [fun p => e _ _ (this p), this]
/-- The values of a batch, read from the table and the nonces. -/
theorem DrawnIn.gives {k f g} (d : DrawnIn T b r k f g) {h : Held X.ρ} {y : Nonces} (hk : ∀ i, h.kept (b, i) = k i)
    (hf : ∀ i, h.fresh (b, i) = f i) (hp : ∀ i, h.parts (b, i) = r.attempts.getD i default)
    (hy : ∀ i < r.attempts.length, y (b, i) = h.nonce (b, i)) : Gives Cell.law T (madeT b r y) (madeA h b r k f g) := by
  let k' (i : ℕ) := if i < r.kept ∧ (b, i) ∈ partsOf r .kept then 0 else k i
  let f' (i : ℕ) := if i < r.fresh ∧ (b, i) ∈ partsOf r .fresh then 0 else f i
  have e : madeFrom b r y k' f' g = madeA h b r k f g := by
    simp only [madeFrom, madeA, Made.mk.injEq, and_true]
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · by_cases u : i < r.kept ∧ (b, i) ∈ partsOf r .kept
      · obtain ⟨l, q⟩ := of_mem_kept u.2
        refine (if_pos u).trans ?_
        rw [if_pos l, hy _ l, Held.nonce, keptOf_join, hp, List.getD_eq_getElem _ _ l, q, hk]
      · exact (if_neg u).trans (if_neg u)
    · by_cases u : i < r.fresh ∧ (b, i) ∈ partsOf r .fresh
      · obtain ⟨l, q⟩ := of_mem_fresh u.2
        refine (if_pos u).trans ?_
        rw [if_pos l, hy _ l, Held.nonce, freshOf_join, hp, List.getD_eq_getElem _ _ l, q, hf]
      · exact (if_neg u).trans (if_neg u)
    · split_ifs with l
      · exact hy i l
      · rfl
  rw [← e]
  refine Gives.bind (a := k') (Gives.manyT fun i => ?_) (Gives.bind (a := f') (Gives.manyT fun i => ?_)
    (Gives.bind (a := g) (Gives.manyT fun i => ?_) (Gives.pure _ _)))
  · have := d.kept i
    by_cases l : i < r.kept <;> by_cases m : (b, i) ∈ partsOf r .kept <;> simp only [k', l, m, if_true, if_false, and_self,
      and_false, false_and] at this ⊢
    exacts [Gives.pure _ _, Gives.call this, this, this]
  · have := d.fresh i
    by_cases l : i < r.fresh <;> by_cases m : (b, i) ∈ partsOf r .fresh <;> simp only [f', l, m, if_true, if_false, and_self,
      and_false, false_and] at this ⊢
    exacts [Gives.pure _ _, Gives.call this, this, this]
  · have := d.gates i
    split_ifs at this ⊢
    · exact Gives.each fun p => Gives.call (this p)
    · exact this
end Reads
end ExactSeeds.Proof.Reduce
