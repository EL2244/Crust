import ExactSeeds.SlotBatch.Statement.Redraw
import ExactSeeds.SlotBatch.Proof.ValuesLate
import ExactSeeds.Proof.RedrawScaled
/-! # Nonce lines in the written draw -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure)
open ExactSeeds.Proof.Batch (Scaled scaled_given scaled_point scaled_unif_point scaled_lines scaled_sub scaled_uses withTop_eq
  shown_range withShown_eq nonce_back digit_iff)
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N}

/-- A search finds the one entry that meets the test. -/
theorem find_iff {α : Type} {l : List α} {p : α → Prop} [DecidablePred p] (once : ∀ a b, p a → p b → a = b) {a : α} :
    (l.find? fun x => p x) = some a ↔ a ∈ l ∧ p a := by
  refine ⟨fun h => ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩, fun ⟨m, h⟩ => ?_⟩
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, m, decide_eq_true h⟩ : (l.find? fun x => p x).isSome)
  rw [e, once b a (by simpa using List.find?_some e) h]
theorem placeOf_iff (s : Start G) (o : Opened) {l : ℕ} {z : Part × ℕ × ℕ} :
    placeOf s o l = some z ↔ z.1 ≠ .low ∧ lineAt G s.r o.top z.1 z.2.1 z.2.2 = some l := by
  refine (find_iff (p := fun z : Part × ℕ × ℕ => lineAt G s.r o.top z.1 z.2.1 z.2.2 = some l) fun a b h h' => ?_).trans
    (and_congr_left fun h => ?_)
  · exact (G.fill s.r).once _ _ _ _ _ (Option.ite_none_right_eq_some.1 h).2 (Option.ite_none_right_eq_some.1 h').2
  · obtain ⟨P, i, t⟩ := z
    obtain ⟨hi, ht, -⟩ := lineAt_some h
    cases P <;> simp [coefficients, made, Part.width, Part.height] at hi ht ⊢ <;> omega
theorem filled_parts (o : Opened) (r : BatchReq N) (w : Part → ℕ → ℕ → ℤ) (γ : ℕ → Gate) {P i t} (hP : P ≠ .low)
    (ht : t < P.width * P.height) : filled (o.parts G r (fun i t => w .kept i t) (fun i t => w .fresh i t) γ) (P, i, t) =
      if o.Fills G r P i then some (w P i t) else none := by
  cases P with
  | low => exact (hP rfl).elim
  | kept | fresh => exact (dif_pos ht).trans (by unfold Opened.parts; dsimp only; split_ifs <;> rfl)
theorem parts_iff (o : Opened) (r : BatchReq N) (w w' : Part → ℕ → ℕ → ℤ) (γ γ' : ℕ → Gate) :
    o.parts G r (fun i t => w .kept i t) (fun i t => w .fresh i t) γ =
      o.parts G r (fun i t => w' .kept i t) (fun i t => w' .fresh i t) γ' ↔
    (∀ P i t, P ≠ .low → o.Fills G r P i → t < P.width * P.height → w P i t = w' P i t) ∧ γ = γ' := by
  unfold Opened.parts
  refine ⟨fun h => ⟨fun P i t hP hF ht => ?_, congrArg (·.2.2) h⟩, fun ⟨h, e⟩ => ?_⟩
  · cases P with
    | low => exact (hP rfl).elim
    | kept =>
      have := congrFun (congrArg (·.1) h) i
      simp only [if_pos hF] at this
      exact congrFun (Option.some.inj this) ⟨t, ht⟩
    | fresh =>
      have := congrFun (congrArg (·.2.1) h) i
      simp only [if_pos hF] at this
      exact congrFun (Option.some.inj this) ⟨t, ht⟩
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) e) <;> dsimp only <;> split_ifs with hF
    exacts [congrArg some (funext fun t => h .kept i t nofun hF t.2), rfl,
      congrArg some (funext fun t => h .fresh i t nofun hF t.2), rfl]

variable (s : Start G) (ξ : Residues)
/-- Line `l` lies at a place of a filled part. -/
def Pinned (l : ℕ) : Prop :=
  ∃ P i t, P ≠ .low ∧ (openedBy s ξ).Fills G s.r P i ∧ lineAt G s.r (topOf G s.r ξ.nonce) P i t = some l
/-- The residue `x` has the top of line `l`, and at a place of a filled part it is the residue of the line. -/
def NonceOn (l : ℕ) (x : Fq) : Prop := window G.k x = window G.k (ξ.nonce l) ∧ (Pinned s ξ l → x = ξ.nonce l)

theorem filled_iff {l : ℕ} (a : ℤ) : (placeOf s (openedBy s ξ) l).bind (filled (partsBy s ξ)) = some a ↔
    Pinned s ξ l ∧ a = nonceOf G.k (ξ.nonce l) := by
  have at' {P i t} (hP : P ≠ .low) (e : lineAt G s.r (topOf G s.r ξ.nonce) P i t = some l) : filled (partsBy s ξ) (P, i, t) =
      if (openedBy s ξ).Fills G s.r P i then some (nonceOf G.k (ξ.nonce l)) else none := by
    refine (filled_parts (openedBy s ξ) s.r (partOf G s.r ξ.nonce id) ξ.hidden hP (lineAt_some e).2.1).trans ?_
    rw [partOf, e]; rfl
  rw [Option.bind_eq_some_iff]
  refine ⟨fun ⟨⟨P, i, t⟩, h, c⟩ => ?_, fun ⟨⟨P, i, t, hP, hF, e⟩, ha⟩ => ⟨(P, i, t), (placeOf_iff ..).2 ⟨hP, e⟩, ?_⟩⟩
  · obtain ⟨hP, e⟩ := (placeOf_iff ..).1 h
    obtain ⟨hF, c⟩ := Option.ite_none_right_eq_some.1 ((at' hP e).symm.trans c)
    exact ⟨⟨P, i, t, hP, hF, e⟩, (Option.some.inj c).symm⟩
  · rw [at' hP e, if_pos hF, ha]
theorem scaled_nonce (hG : G.Sound) (l : ℕ) : ∃ c, l < G.lines s.r →
    Scaled (unif Fq) (NonceOn s ξ l) c (law (nonceLine s (openedBy s ξ) (partsBy s ξ) l)) := by
  have top (hl : l < G.lines s.r) : topOf G s.r ξ.nonce l = window G.k (ξ.nonce l) := if_pos hl
  by_cases pin : Pinned s ξ l
  · refine ⟨(Fintype.card Fq : ℝ≥0∞)⁻¹, fun hl => ?_⟩
    have h : topOf G s.r ξ.nonce l ≠ 0 := by obtain ⟨_, _, _, _, _, e⟩ := pin; exact (lineAt_some e).2.2.2
    have e : nonceLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) (partsBy s ξ) l = pure (ξ.nonce l) := by
      simp only [nonceLine, (filled_iff s ξ _).2 ⟨pin, rfl⟩]
      rw [show (openedBy s ξ).top l = _ from top hl, nonce_back hG.1.1 hG.1.2.1 (top hl ▸ h)]
    rw [e, law_pure]
    exact (scaled_unif_point _).congr fun x => ⟨fun c => c.2 pin, fun c => ⟨by rw [c], fun _ => c⟩⟩
  · refine ⟨(unif Fq).toOuterMeasure {x | window G.k x = window G.k (ξ.nonce l)}, fun hl => ?_⟩
    have e : nonceLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) (partsBy s ξ) l =
        withTop G.k (window G.k (ξ.nonce l)) := by
      rw [← top hl, nonceLine, Option.eq_none_iff_forall_ne_some.2 fun a c => pin ((filled_iff s ξ a).1 c).1]
      rfl
    rw [e, withTop_eq hG.1.1 hG.1.2.1 (show window _ _ < 8 from Nat.mod_lt _ (by decide))]
    exact (scaled_given _ _).congr fun x => ⟨fun c => c.1, fun c => ⟨c, fun h => (pin h).elim⟩⟩
/-- Residues give the same tops and the same filled parts exactly if each line fits. -/
theorem nonce_event (hG : G.Sound) (y : ℕ → Fq) : (topOf G s.r y = topOf G s.r ξ.nonce ∧ ∀ P i t, P ≠ .low →
      (openedBy s ξ).Fills G s.r P i → t < P.width * P.height → partOf G s.r y id P i t = partOf G s.r ξ.nonce id P i t) ↔
    ∀ l < G.lines s.r, NonceOn s ξ l (y l) := by
  refine ⟨fun ⟨a, b⟩ l hl => ?_, fun h => ?_⟩
  · have w : window G.k (y l) = window G.k (ξ.nonce l) := by simpa only [topOf, if_pos hl] using congrFun a l
    refine ⟨w, fun ⟨P, i, t, hP, hF, e⟩ => ?_⟩
    have z : window G.k (ξ.nonce l) ≠ 0 := by simpa only [topOf, if_pos hl] using (lineAt_some e).2.2.2
    have := b P i t hP hF (lineAt_some e).2.1
    simp only [partOf, a, e, Option.elim_some, id_eq] at this
    have e₁ := nonce_back hG.1.1 hG.1.2.1 (s := y l) (by rwa [w])
    rw [this, w] at e₁
    exact e₁.symm.trans (nonce_back hG.1.1 hG.1.2.1 z)
  · have a : topOf G s.r y = topOf G s.r ξ.nonce := funext fun l => by
      unfold topOf
      split_ifs with hl
      exacts [(h l hl).1, rfl]
    refine ⟨a, fun P i t hP hF _ => ?_⟩
    unfold partOf
    rw [a]
    cases e : lineAt G s.r (topOf G s.r ξ.nonce) P i t with
    | none => simp only [Option.elim_none]
    | some l => rw [Option.elim_some, Option.elim_some, (h l (lineAt_some e).2.2.1).2 ⟨P, i, t, hP, hF, e⟩]

/-! ## The values that the program computes from nonce lines -/

variable {s} {o : Opened} {y : ℕ → Fq} (h : topOf G s.r y = o.top)
include h
theorem coeffAt_eq : coeffAt s o y = partOf G s.r y id := by
  funext P i t
  rw [coeffAt, partOf, h]
  rfl
theorem nonceAt_eq : nonceAt s o y = nonceBy s y := by
  funext a t
  simp only [nonceAt, nonceBy, coeffAt_eq h]
theorem nearAt_eq (P : Part) (i : ℕ) : (fun t => if NearAt s o y P i t then 1 else 0) = flagBy s y P i := by
  funext t
  cases P with
  | low =>
    simp only [NearAt, flagBy, nonceAt_eq h]
    by_cases c : t < 6 * 256 <;> simp [c]
  | kept | fresh =>
    simp only [NearAt, flagBy, coeffAt_eq h, partOf]
    cases lineAt G s.r (topOf G s.r y) _ i t with
    | none => exact if_neg (show ¬ kindY 0 ≠ .far by decide)
    | some l => exact if_congr Iff.rfl rfl rfl
end ExactSeeds.SlotBatch.Proof.Batch
