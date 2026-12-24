import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Oracle.Basic
/-! The chance that some hashed input is zero or cancels the key that a hashed public key defines. -/
open ENNReal Matrix
namespace Sylvanite
open Privacy

theorem pr_exists_mem_le {α β} (p : PMF α) (l : List β) (E : β → α → Prop) (ε : ℝ≥0∞)
    (h : ∀ x ∈ l, Pr p (E x) ≤ ε) : Pr p (fun a => ∃ x ∈ l, E x a) ≤ l.length * ε := by
  induction l with
  | nil => simp [Pr_false]
  | cons x l ih =>
    calc _ ≤ Pr p (fun a => E x a ∨ ∃ y ∈ l, E y a) := Pr_mono p fun a _ => by simp
      _ ≤ ε + l.length * ε := (Pr_or ..).trans
          (add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])))
      _ = _ := by simp [add_mul, add_comm]

namespace Suite
variable (S : Suite) (kf : PubKey S.H → S.P.Blk → S.P.F)

/-- The table holds a key id, a tag value and an input point `x` with `x = 0` or `k_tag + x = 0`. -/
def BadH (L : Log S.HQ S.HR) : Prop :=
  ∃ pk π κ tag inp rt h r1, (⟨.kid pk π, κ⟩ : Σ q, S.HR q) ∈ L ∧
    (⟨.ht κ tag, rt⟩ : Σ q, S.HR q) ∈ L ∧ S.H.toH rt = some h ∧
    (⟨.h1 κ tag inp, r1⟩ : Σ q, S.HR q) ∈ L ∧
    (S.H.toX r1 = 0 ∨ S.P.tagKey (kf pk) h + S.H.toX r1 = 0)

variable {S kf}

theorem BadH.mono {L L' : Log S.HQ S.HR} (h : L <:+ L') : S.BadH kf L → S.BadH kf L'
  | ⟨pk, π, κ, tag, inp, rt, hh, r1, a, b, c, d, e⟩ =>
    ⟨pk, π, κ, tag, inp, rt, hh, r1, h.subset a, h.subset b, c, h.subset d, e⟩

namespace Bad

/-- The three kinds of entry that matter. -/
inductive Ent (S : Suite)
  | K (pk : PubKey S.H) (κ : S.H.Kid)
  | T (κ : S.H.Kid) (tag : S.H.Tag) (r : S.H.RT)
  | X (κ : S.H.Kid) (tag : S.H.Tag) (x : S.P.F)
  | O

def ent : (Σ q, S.HR q) → Ent S
  | ⟨.kid pk _, κ⟩ => .K pk κ
  | ⟨.ht κ tag, r⟩ => .T κ tag r
  | ⟨.h1 κ tag _, r⟩ => .X κ tag (S.H.toX r)
  | _ => .O

/-- `BadH`, or a table from which one more query reaches it too easily. -/
def Pre (kf : PubKey S.H → S.P.Blk → S.P.F) (l : List (Ent S)) : Prop :=
  (∃ pk pk' κ, .K pk κ ∈ l ∧ .K pk' κ ∈ l ∧ pk ≠ pk') ∨
  (∃ κ tag r r', .T κ tag r ∈ l ∧ .T κ tag r' ∈ l ∧ r ≠ r') ∨
  (∃ κ tag, .X κ tag 0 ∈ l) ∨
  (∃ pk κ tag x, .K pk κ ∈ l ∧ .X κ tag x ∈ l ∧ Fin.tail (kf pk) = 0 ∧ kf pk 0 + x = 0) ∨
  (∃ pk κ tag r h x, .K pk κ ∈ l ∧ .T κ tag r ∈ l ∧ S.H.toH r = some h ∧ .X κ tag x ∈ l ∧
    S.P.tagKey (kf pk) h + x = 0)

theorem tagKey_eq (k : S.P.Blk → S.P.F) (h : Fin S.P.e → S.P.F) :
    S.P.tagKey k h = k 0 + h ⬝ᵥ Fin.tail k := by
  simp [Params.tagKey, Params.mult, dotProduct, Fin.sum_univ_succ, Fin.tail]

theorem pre_of_bad {L : Log S.HQ S.HR} : S.BadH kf L → Pre kf (L.map ent)
  | ⟨pk, _, κ, tag, _, rt, h, r1, a, b, c, d, e⟩ => by
    have a' : Ent.K pk κ ∈ L.map ent := List.mem_map_of_mem a
    have b' : Ent.T κ tag rt ∈ L.map ent := List.mem_map_of_mem b
    have d' : Ent.X κ tag (S.H.toX r1) ∈ L.map ent := List.mem_map_of_mem d
    rcases e with e | e
    · exact .inr (.inr (.inl ⟨κ, tag, e ▸ d'⟩))
    · exact .inr (.inr (.inr (.inr ⟨pk, κ, tag, rt, h, _, a', b', c, d', e⟩)))

variable {l : List (Ent S)}

theorem step_O (hl : ¬ Pre kf l) : ¬ Pre kf (.O :: l) := by
  simpa [Pre] using hl

def HasKid (κ : S.H.Kid) : Ent S → Prop
  | .K _ κ' => κ = κ'
  | .X κ' _ _ => κ = κ'
  | _ => False

theorem step_K (hl : ¬ Pre kf l) {pk κ} (h : Pre kf (.K pk κ :: l)) : ∃ x ∈ l, HasKid κ x := by
  simp only [Pre, List.mem_cons, Ent.K.injEq, reduceCtorEq, false_or] at h
  rcases h with ⟨p, p', k, a | a, b | b, c⟩ | h | h | ⟨p, k, t, x, a | a, b, c⟩ |
    ⟨p, k, t, r, h, x, a | a, b, c, d, e⟩
  · exact absurd (a.1.trans b.1.symm) c
  · exact ⟨_, b, a.2.symm⟩
  · exact ⟨_, a, b.2.symm⟩
  · exact absurd (.inl ⟨p, p', k, a, b, c⟩) hl
  · exact absurd (.inr (.inl h)) hl
  · exact absurd (.inr (.inr (.inl h))) hl
  · exact ⟨_, b, a.2.symm⟩
  · exact absurd (.inr (.inr (.inr (.inl ⟨p, k, t, x, a, b, c⟩)))) hl
  · exact ⟨_, d, a.2.symm⟩
  · exact absurd (.inr (.inr (.inr (.inr ⟨p, k, t, r, h, x, a, b, c, d, e⟩)))) hl

theorem step_X (hl : ¬ Pre kf l) (κ tag) :
    ∃ a b : S.P.F, ∀ x, Pre kf (.X κ tag x :: l) → x = 0 ∨ x = a ∨ x = b := by
  have uK : ∀ p p', .K p κ ∈ l → .K p' κ ∈ l → p = p' := fun p p' a b =>
    by_contra fun c => hl (.inl ⟨p, p', κ, a, b, c⟩)
  have uT : ∀ r r', .T κ tag r ∈ l → .T κ tag r' ∈ l → r = r' := fun r r' a b =>
    by_contra fun c => hl (.inr (.inl ⟨κ, tag, r, r', a, b, c⟩))
  obtain ⟨a, ha⟩ : ∃ a, ∀ p, .K p κ ∈ l → a = -kf p 0 := by
    by_cases h : ∃ p, Ent.K p κ ∈ l
    · obtain ⟨p, hp⟩ := h; exact ⟨-kf p 0, fun p' hp' => by rw [uK p p' hp hp']⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ p r h, .K p κ ∈ l → .T κ tag r ∈ l → S.H.toH r = some h →
      b = -S.P.tagKey (kf p) h := by
    by_cases h : ∃ p r h, Ent.K p κ ∈ l ∧ Ent.T κ tag r ∈ l ∧ S.H.toH r = some h
    · obtain ⟨p, r, h, hp, hr, hh⟩ := h
      refine ⟨-S.P.tagKey (kf p) h, fun p' r' h' hp' hr' hh' => ?_⟩
      obtain rfl := uK p p' hp hp'
      obtain rfl := uT r r' hr hr'
      obtain rfl := Option.some.inj (hh.symm.trans hh')
      rfl
    · exact ⟨0, fun p r h' hp hr hh => absurd ⟨p, r, h', hp, hr, hh⟩ h⟩
  refine ⟨a, b, fun x h => ?_⟩
  simp only [Pre, List.mem_cons, Ent.X.injEq, reduceCtorEq, false_or] at h
  rcases h with h | h | ⟨k, t, c | c⟩ | ⟨p, k, t, y, c, d | d, e⟩ |
    ⟨p, k, t, r, h, y, c, d, e, f | f, g⟩
  · exact absurd (.inl h) hl
  · exact absurd (.inr (.inl h)) hl
  · exact .inl c.2.2.symm
  · exact absurd (.inr (.inr (.inl ⟨k, t, c⟩))) hl
  · obtain ⟨rfl, rfl, rfl⟩ := d
    exact .inr (.inl (by rw [ha p c]; exact eq_neg_of_add_eq_zero_right e.2))
  · exact absurd (.inr (.inr (.inr (.inl ⟨p, k, t, y, c, d, e⟩)))) hl
  · obtain ⟨rfl, rfl, rfl⟩ := f
    exact .inr (.inr (by rw [hb p r h c d e]; exact eq_neg_of_add_eq_zero_right g))
  · exact absurd (.inr (.inr (.inr (.inr ⟨p, k, t, r, h, y, c, d, e, f, g⟩)))) hl

def HitsX (k : S.P.Blk → S.P.F) (r : S.H.RT) : Ent S → Prop
  | .X _ _ x => ∃ h, S.H.toH r = some h ∧ h ⬝ᵥ Fin.tail k = -(k 0 + x)
  | _ => False

theorem step_T (hl : ¬ Pre kf l) (κ tag) (fresh : ∀ r, .T κ tag r ∉ l) :
    ∃ k : S.P.Blk → S.P.F, ∀ r, Pre kf (.T κ tag r :: l) →
      Fin.tail k ≠ 0 ∧ ∃ x ∈ l, HitsX k r x := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ p, .K p κ ∈ l → k = kf p := by
    by_cases h : ∃ p, Ent.K p κ ∈ l
    · obtain ⟨p, hp⟩ := h
      exact ⟨kf p, fun p' hp' => by
        rw [show p = p' from by_contra fun c => hl (.inl ⟨p, p', κ, hp, hp', c⟩)]⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩
  refine ⟨k, fun r h => ?_⟩
  simp only [Pre, List.mem_cons, Ent.T.injEq, reduceCtorEq, false_or] at h
  rcases h with h | ⟨k', t, r₁, r₂, a | a, b | b, c⟩ | h | h |
    ⟨p, k', t, r', h, y, c, d | d, e, f, g⟩
  · exact absurd (.inl h) hl
  · exact absurd (a.2.2.trans b.2.2.symm) c
  · obtain ⟨rfl, rfl, -⟩ := a; exact absurd b (fresh _)
  · obtain ⟨rfl, rfl, -⟩ := b; exact absurd a (fresh _)
  · exact absurd (.inr (.inl ⟨k', t, r₁, r₂, a, b, c⟩)) hl
  · exact absurd (.inr (.inr (.inl h))) hl
  · exact absurd (.inr (.inr (.inr (.inl h)))) hl
  · obtain ⟨rfl, rfl, rfl⟩ := d
    obtain rfl := hk p c
    rw [tagKey_eq] at g
    refine ⟨fun h0 => hl (.inr (.inr (.inr (.inl ⟨p, _, _, y, c, f, h0, ?_⟩)))), _, f, h, e, ?_⟩
    · simpa [h0] using g
    · linear_combination g
  · exact absurd (.inr (.inr (.inr (.inr ⟨p, k', t, r', h, y, c, d, e, f, g⟩)))) hl

theorem fresh_T {L : Log S.HQ S.HR} {κ tag} (h : L.get (.ht κ tag) = none) (r) :
    Ent.T κ tag r ∉ L.map ent := by
  intro hm
  obtain ⟨⟨q, a⟩, hq, e⟩ := List.mem_map.1 hm
  refine Log.get_eq_none.1 h ?_
  have : q = .ht κ tag := by
    cases q <;> simp only [ent, reduceCtorEq, Ent.T.injEq] at e
    rw [e.1, e.2.1]
  exact this ▸ List.mem_keys_of_mem hq

end Bad
open Bad

/-- After `T` queries the table is bad with probability at most `T (T/|Kid| + 3 ε₁ + T εT)`. -/
theorem badH_le {ε₁ εT : ℝ≥0∞} (hs : S.H.Spread ε₁ εT) {α} (c : Comp S.HQ S.HR α) {T : ℕ}
    (hc : c.QBound T) :
    Pr (c.run (ro (unif S.HR)) []) (fun o => S.BadH kf o.2)
      ≤ T * (T / Fintype.card S.H.Kid + 3 * ε₁ + T * εT) := by
  refine le_trans (Pr_mono _ fun o _ h => ⟨o.2, List.suffix_refl _, pre_of_bad h⟩)
    (hazard_nil (unif S.HR) (fun L => Pre kf (L.map ent)) _ T (fun L q hL hl hq => ?_) hc
      (by simp [Pre]))
  have hlen : (((L.map ent).length : ℕ) : ℝ≥0∞) ≤ T := by simpa using hL.le
  have zero : (∀ r, ent (⟨q, r⟩ : Σ q, S.HR q) = .O) →
      Pr (unif S.HR q) (fun r => Pre kf (List.map ent (⟨q, r⟩ :: L))) ≤
        T / Fintype.card S.H.Kid + 3 * ε₁ + T * εT := fun h =>
    (pr_eq_zero fun r _ => by rw [List.map_cons, h r]; exact step_O hl).le.trans zero_le
  cases q with
  | expA => exact zero fun _ => rfl
  | hc => exact zero fun _ => rfl
  | h2 => exact zero fun _ => rfl
  | kid pk π =>
    refine le_trans (Pr_mono _ fun r _ h => step_K hl h) ?_
    refine (pr_exists_mem_le _ _ (fun x r => HasKid r x) (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹
      fun x _ => ?_).trans ?_
    · have one : ∀ κ : S.H.Kid, Pr (PMF.uniformOfFintype S.H.Kid) (· = κ)
          ≤ (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ := fun κ => by
        rw [Pr_eq_tsum, tsum_eq_single κ] <;> simp +contextual
      cases x with
      | K _ κ => exact one κ
      | X κ _ _ => exact one κ
      | T => exact (pr_eq_zero fun _ _ h => h).le.trans zero_le
      | O => exact (pr_eq_zero fun _ _ h => h).le.trans zero_le
    · rw [div_eq_mul_inv, add_assoc]; exact le_add_right (by gcongr)
  | h1 κ tag inp =>
    obtain ⟨a, b, h⟩ := step_X hl κ tag
    refine le_trans (Pr_mono _ fun r _ hr => h _ hr) ?_
    refine ((Pr_or ..).trans (add_le_add (hs.x 0) ((Pr_or ..).trans
      (add_le_add (hs.x a) (hs.x b))))).trans ?_
    exact le_add_right (le_add_left (by rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num]; simp [add_mul]))
  | ht κ tag =>
    obtain ⟨k, h⟩ := step_T hl κ tag (fresh_T hq)
    by_cases hk : Fin.tail k = 0
    · exact (pr_eq_zero fun r _ hr => (h r hr).1 hk).le.trans zero_le
    refine le_trans (Pr_mono _ fun r _ hr => (h r hr).2) ?_
    refine (pr_exists_mem_le _ _ (fun x r => HitsX k r x) εT fun x _ => ?_).trans
      (le_add_left (by gcongr))
    cases x with
    | X _ _ x => exact hs.h _ _ hk
    | K => exact (pr_eq_zero fun _ _ h => h).le.trans zero_le
    | T => exact (pr_eq_zero fun _ _ h => h).le.trans zero_le
    | O => exact (pr_eq_zero fun _ _ h => h).le.trans zero_le

end Suite
end Sylvanite
