import ExactSeeds.Proof.RedrawLines
/-! # Nonce lines at a spoil -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_pure)
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N}

theorem lineAt_iff {r : BatchReq N} {top : ℕ → ℕ} {P : Part} {i t l : ℕ} : lineAt G r top P i t = some l ↔
    i < made r P ∧ t < P.width * P.height ∧ l < G.lines r ∧ top l ≠ 0 ∧ keptBefore (top · ≠ 0) l = first r P i + t := by
  unfold lineAt
  split_ifs with c
  · simp only [pick_iff, c.1, c.2, true_and]
  · exact ⟨nofun, fun h => (c ⟨h.1, h.2.1⟩).elim⟩
/-- A position holds a coefficient exactly if it is a place of a filled part. -/
theorem filledAt_iff (o : Opened) (r : BatchReq N) (w : Part → ℕ → ℕ → ℤ) (γ : ℕ → Gate) (c : ℕ) (a : ℤ) :
    filledAt r (o.parts G r (fun i t => w .kept i t) (fun i t => w .fresh i t) γ) c = some a ↔
      ∃ P i t, P ≠ .low ∧ o.Fills G r P i ∧ t < P.width * P.height ∧ c = first r P i + t ∧ a = w P i t := by
  unfold filledAt Opened.parts
  refine ⟨fun h => ?_, fun ⟨P, i, t, hP, hF, ht, hc, ha⟩ => ?_⟩
  · split_ifs at h with c1 <;> dsimp only at h <;> split_ifs at h with c2
    · exact ⟨.kept, _, c % 768, nofun, c2, Nat.mod_lt _ (by decide), by simp only [first, if_true]; omega,
        (Option.some.inj h).symm⟩
    · exact nomatch h
    · exact ⟨.fresh, _, (c - 768 * r.kept) % 512, nofun, c2, Nat.mod_lt _ (by decide),
        by simp only [first, reduceCtorEq, if_false]; omega, (Option.some.inj h).symm⟩
    · exact nomatch h
  · have hi := hF.1
    cases P with
    | low => exact (hP rfl).elim
    | kept =>
      simp only [first, if_true, made, Part.width, Part.height] at hc hi ht
      have e1 : c / 768 = i := by omega
      have e2 : c % 768 = t := by omega
      simp only [if_pos (show c < 768 * r.kept by omega), e1, e2, if_pos hF, Option.map_some, ha]
    | fresh =>
      simp only [first, reduceCtorEq, if_false, made, Part.width, Part.height] at hc hi ht
      have e1 : (c - 768 * r.kept) / 512 = i := by omega
      have e2 : (c - 768 * r.kept) % 512 = t := by omega
      simp only [if_neg (show ¬ c < 768 * r.kept by omega), e1, e2, if_pos hF, Option.map_some, ha]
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

theorem filled_iff {l : ℕ} (hl : l < G.lines s.r) (h : topOf G s.r ξ.nonce l ≠ 0) (a : ℤ) :
    filledAt s.r (partsBy s ξ) (keptBefore (topOf G s.r ξ.nonce · ≠ 0) l) = some a ↔
      Pinned s ξ l ∧ a = nonceOf G.k (ξ.nonce l) := by
  refine (filledAt_iff (openedBy s ξ) s.r (partOf G s.r ξ.nonce id) ξ.hidden _ a).trans
    ⟨fun ⟨P, i, t, hP, hF, ht, hc, ha⟩ => ?_, fun ⟨⟨P, i, t, hP, hF, e⟩, ha⟩ => ?_⟩
  · have e := lineAt_iff.2 ⟨hF.1, ht, hl, h, hc⟩
    exact ⟨⟨P, i, t, hP, hF, e⟩, by rw [ha, partOf, e]; rfl⟩
  · exact ⟨P, i, t, hP, hF, (lineAt_iff.1 e).2.1, (lineAt_iff.1 e).2.2.2.2, by rw [ha, partOf, e]; rfl⟩
theorem nonceLine_free {Q : Type} {R : Q → Type} {o : Opened} {v : Parts} {l : ℕ}
    (h : o.top l ≠ 0 → ∀ a, filledAt s.r v (keptBefore (o.top · ≠ 0) l) ≠ some a) :
    (nonceLine s o v l : Prog Q R Fq) = withTop G.k (o.top l) := by
  simp only [nonceLine]
  split_ifs with c
  · rw [c]
  · split
    exacts [(h c _ ‹_›).elim, rfl]
theorem nonceLine_filled {Q : Type} {R : Q → Type} {o : Opened} {v : Parts} {l : ℕ} {a : ℤ} (h : o.top l ≠ 0)
    (e : filledAt s.r v (keptBefore (o.top · ≠ 0) l) = some a) :
    (nonceLine s o v l : Prog Q R Fq) = pure (a + 524287 - G.k + 2 ^ 20 * o.top l : Fq) := by
  simp only [nonceLine, if_neg h, e]
theorem scaled_nonce (hG : G.Sound) (l : ℕ) : ∃ c, l < G.lines s.r →
    Scaled (unif Fq) (NonceOn s ξ l) c (law (nonceLine s (openedBy s ξ) (partsBy s ξ) l)) := by
  have top (hl : l < G.lines s.r) : topOf G s.r ξ.nonce l = window G.k (ξ.nonce l) := if_pos hl
  by_cases pin : Pinned s ξ l
  · refine ⟨(Fintype.card Fq : ℝ≥0∞)⁻¹, fun hl => ?_⟩
    have h : topOf G s.r ξ.nonce l ≠ 0 := by obtain ⟨_, _, _, _, _, e⟩ := pin; exact (lineAt_some e).2.2.2
    have e : nonceLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) (partsBy s ξ) l = pure (ξ.nonce l) := by
      rw [nonceLine_filled s (o := openedBy s ξ) h ((filled_iff s ξ hl h _).2 ⟨pin, rfl⟩),
        show (openedBy s ξ).top l = _ from top hl, nonce_back hG.1.1 hG.1.2.1 (top hl ▸ h)]
    rw [e, law_pure]
    exact (scaled_unif_point _).congr fun x => ⟨fun c => c.2 pin, fun c => ⟨by rw [c], fun _ => c⟩⟩
  · refine ⟨(unif Fq).toOuterMeasure {x | window G.k x = window G.k (ξ.nonce l)}, fun hl => ?_⟩
    have e : nonceLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) (partsBy s ξ) l =
        withTop G.k (window G.k (ξ.nonce l)) := by
      rw [← top hl]
      exact nonceLine_free s fun h a c => pin ((filled_iff s ξ hl h a).1 c).1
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
end ExactSeeds.Proof.Batch
