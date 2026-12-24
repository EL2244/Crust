import Refine.RimeOpen.Proof.JudgeSpares
/-! # The coordinator convicts no honest signer -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}
variable (O : Oracles φ κ) (g : Group (G φ κ)) (t : Record φ κ)

theorem verdict_not {fails : Fin ℓ.n → Prop} {j : Fin ℓ.n} (hj : ¬ fails j) : t.verdict fails ≠ some (.party (j.val + 1)) := by
  intro e
  unfold Record.verdict at e
  cases hf : (Rime.Tie.listOf t.S.1).find? (fun i => decide (i ∉ t.quiet ∧ fails i)) with
  | none =>
    rw [hf] at e
    simp only [Option.map_none] at e; change (if t.quiet = ∅ then none else some Why.nobody) = _ at e
    split at e <;> cases e
  | some i =>
    rw [hf] at e
    simp only [Option.map_some] at e; change some (Why.party (i.val + 1)) = _ at e
    simp only [Option.some.injEq, Why.party.injEq, Nat.add_right_cancel_iff] at e
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    obtain rfl : i = j := Fin.ext e
    exact hj this.2
theorem verdict_none {fails : Fin ℓ.n → Prop} (h : t.verdict fails = none) : ∀ i ∈ t.S.1, ¬ fails i := by
  intro i hi hfi
  unfold Record.verdict at h
  cases hf : (Rime.Tie.listOf t.S.1).find? (fun i => decide (i ∉ t.quiet ∧ fails i)) with
  | some _ => rw [hf] at h; simp at h
  | none =>
    rw [hf] at h
    simp only [Option.map_none] at h; change (if t.quiet = ∅ then none else some Why.nobody) = _ at h
    split at h
    · rename_i hq
      have := List.find?_eq_none.1 hf i (by simp [Rime.Tie.listOf, hi])
      simp [hq, hfi] at this
    · cases h
variable {t}
theorem refuses_unique {r : Res α} {w w' : Why} (h : Refuses r w) (h' : Refuses r w') : w = w' := by
  obtain ⟨e, rfl, rfl⟩ := h; obtain ⟨e', h1, rfl⟩ := h'; cases h1; rfl
theorem gives_spared {r : Res α} {P : α → Prop} (h : Gives r P) (j : Fin ℓ.n) : Spared r j := by
  obtain ⟨x, rfl, -⟩ := h; rintro ⟨e, h, -⟩; cases h
variable [X : rime.Ext] {R : rime.judge.OpenSession → Record φ κ → Prop}
theorem atStep_spared {k : ℕ} {v : Slice (alloc.vec.Vec U8)} {r : Res α} {x'} {kind : Value ℓ (φ.world κ) → Prop} {next : Prop}
    (h : AtStep O g t R k v r x' kind next) {j : Fin ℓ.n} (hns : ¬ t.Fails O g kind j (entry v.val (Rime.Tie.listOf t.S.1) j))
    (hnext : (∀ i ∈ t.S.1, ¬ t.Fails O g kind i (entry v.val (Rime.Tie.listOf t.S.1) i)) → next → Spared r j) : Spared r j := by
  unfold AtStep at h
  split_ifs at h
  · exact fun h' => nomatch refuses_unique h.1 h'
  · cases hv : (t.heard v).verdict fun i => t.Fails O g kind i (entry v.val (Rime.Tie.listOf t.S.1) i) with
    | none => rw [hv] at h; exact hnext (verdict_none (t.heard v) hv) h
    | some w =>
      rw [hv] at h
      exact fun h' => verdict_not (t.heard v) hns (hv.trans (congrArg some (refuses_unique h.1 h')))
/-- A value that does not fail decodes to a value of its kind. -/
theorem decodes {kind : Value ℓ (φ.world κ) → Prop} {i : Fin ℓ.n} {b : Bytes} (h : ¬ t.Fails O g kind i b) :
    ∃ w, kind w ∧ valueBytes w = b ∧ Judged O g t i (t.request i) w := not_not.1 h
variable (y : group.Group)
variable (R) in
/-- A step of the coordinator spares a signer whose value is the model's honest value. -/
def NoFrame : Prop := ∀ x t v (a : Held (G φ κ)) (k : Token ℓ (φ.world κ)) j, R x t → Honest O g t a k j →
  (t.step = 0 → ∀ u', entry v.val (Rime.Tie.listOf t.S.1) j = commitBytes ((keptOf (seenBy O a) g a.toShare k).1,
      (keptOf (seenBy O a) g a.toShare k).2.1, (keptOf (seenBy O a) g a.toShare k).2.2, u') →
    rime.judge.OpenSession.committed x y v ⦃ r _ => Spared r j ⦄) ∧
  (t.step = 2 → ∀ c ∈ (t.batch j).asked, (∀ i, ((vals (seenBy O a) g a.toShare k).nonce i).isSome) → ∀ sig,
    φ.verify (φ.pub a.ks) (ascii "rime/open-65/session") (signed g.gid (j.val + 1) (cont (seenBy O a) g t.S c).ct) sig →
    entry v.val (Rime.Tie.listOf t.S.1) j = revealBytes ((vals (seenBy O a) g a.toShare k).sd, nsOf (seenBy O a) g a.toShare k c.pick, sig) →
    rime.judge.OpenSession.revealed x y v ⦃ r _ => Spared r j ⦄) ∧
  (t.step = 3 → ∀ c ∈ (t.batch j).asked, let sd := fun i => ((t.batch i).sd).getD 0
    sumTest (placeOf ℓ a.i t.S.1) (answersOf (seenBy O a) g a.toShare k (cont (seenBy O a) g t.S c) sd) →
    entry v.val (Rime.Tie.listOf t.S.1) j = signBytes (fun m => (outsOf (seenBy O a) g a.toShare k (cont (seenBy O a) g t.S c) sd m).1) →
    rime.judge.OpenSession.signed x y v ⦃ r _ => Spared r j ⦄)

theorem no_frame (hJ : Judges O g R y) : NoFrame O g R y := by
  intro x t v a k j hx hh
  obtain ⟨s0, s2, s3⟩ := spares O g t a k j hh
  refine ⟨fun e0 u' hv => spec_mono (hJ.committed x t v hx) fun ⟨r, x'⟩ h => atStep_spared O g (R := R) (x' := x') h (hv ▸ s0 e0 u') fun hall hnext => ?_,
    fun e2 c hc hn sig hs hv => spec_mono (hJ.revealed x t v hx) fun ⟨r, x'⟩ h => atStep_spared O g (R := R) (x' := x') h (hv ▸ s2 e2 c hc hn sig hs) fun hall hnext => ?_,
    fun e3 c hc hsum hv => spec_mono (hJ.signed x t v hx) fun ⟨r, x'⟩ h => atStep_spared O g (R := R) (x' := x') h (hv ▸ s3 e3 c hc hsum) fun hall hnext => ?_⟩
  · have (i : Fin ℓ.n) : ∃ w : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig, i ∈ t.S.1 →
        valueBytes (φ := φ) (κ := κ) (.commit w) = entry v.val (Rime.Tie.listOf t.S.1) i ∧ Judged O g t i (t.request i) (.commit w) := by
      by_cases hi : i ∈ t.S.1
      · obtain ⟨w, hk, hb⟩ := decodes O g (hall i hi)
        cases w <;> simp at hk
        exact ⟨_, fun _ => hb⟩
      · exact ⟨(0, 0, fun _ => (0, 0), 0), fun h => absurd h hi⟩
    choose w hw using this
    exact gives_spared (hnext w hw).1 j
  · have (i : Fin ℓ.n) : ∃ w : Seed × List Seed × B 4627, i ∈ t.S.1 →
        valueBytes (φ := φ) (κ := κ) (.reveal w) = entry v.val (Rime.Tie.listOf t.S.1) i ∧ Judged O g t i (t.request i) (.reveal w) := by
      by_cases hi : i ∈ t.S.1
      · obtain ⟨w, hk, hb⟩ := decodes O g (hall i hi)
        cases w <;> simp at hk
        exact ⟨_, fun _ => hb⟩
      · exact ⟨(0, [], 0), fun h => absurd h hi⟩
    choose w hw using this
    have := hnext w hw
    dsimp only at this
    split at this
    · exact fun h' => nomatch refuses_unique this.1 h'
    · exact gives_spared this.1 j
  · have (i : Fin ℓ.n) : ∃ w : Fin ℓ.K → Outcome, i ∈ t.S.1 →
        valueBytes (φ := φ) (κ := κ) (.sign w) = entry v.val (Rime.Tie.listOf t.S.1) i ∧ Judged O g t i (t.request i) (.sign w) := by
      by_cases hi : i ∈ t.S.1
      · obtain ⟨w, hk, hb⟩ := decodes O g (hall i hi)
        cases w <;> simp at hk
        exact ⟨_, fun _ => hb⟩
      · exact ⟨fun _ => .idle, fun h => absurd h hi⟩
    choose w hw using this
    exact gives_spared (hnext w hw).1 j
end Rime.Tie.OpenTie
