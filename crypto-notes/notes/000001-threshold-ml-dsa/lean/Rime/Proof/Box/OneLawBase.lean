import Rime.Proof.Box.One
import Rime.Proof.Box.RenyiEach
open Common.Hop
noncomputable section
namespace Rime.Core
open Classical Function Shared.Games Common
open scoped ENNReal
theorem start_moment {a : ℝ} (ha : 1 < a) (G : Setting) (e e' : Bool) {c : ℝ≥0∞}
    (h : moment a (if e then G.dist.exact else G.dist.given)
      (if e' then G.dist.exact else G.dist.given) 1 ≤ c) :
    moment a (startLaw G e) (startLaw G e') 1 ≤ c := by
  unfold startLaw
  refine (moment_bind_le (d := c) ha (moment_one ha _) fun ⟨rho, A, g⟩ => ?_).trans_eq (one_mul c)
  refine (moment_bind_le (d := c) ha (moment_one ha (count G)) fun r => ?_).trans_eq (one_mul c)
  cases e <;> cases e' <;> exact (Moment.moment_map ha _ _ (fun s => (⟨rho, A, g, r, s⟩ : Start)) 1).trans h
namespace Single
variable {ℓ : Line} {W : World ℓ.n} {mark : Place → ℝ} {φ : Figures}
def Inv (W : World ℓ.n) (φ : Figures) (s : State ℓ) : Prop := s.bound.length ≤ W.qS ∧ (¬ s.lost → φ.Good s.k.A ∧ φ.Even s.k.g) ∧
  ∀ r ∈ s.rows, Open.checkAt ℓ (ℓ.place r.1) (scaled (s.k.s + r.2))
abbrev hash : (y : Bytes) → PMF Out := fun _ => unif Out
theorem keeps (st : Stage) (x : Tries.Call ℓ) (s : State ℓ) (i : Inv W φ s) :
    Lands hash (fun r => Inv W φ r.2 ∧ s.bound.length ≤ r.2.bound.length) (answer W mark st x s) := by
  cases x with
  | f y => exact .map (.all _ fun _ => ⟨i, le_rfl⟩)
  | tries => exact .pure ⟨i, le_rfl⟩
  | deal rest => refine .pure ?_; split_ifs <;> exact ⟨i, le_rfl⟩
  | load j e =>
    refine .pure ?_
    split_ifs with a b
    · refine ⟨⟨i.1, i.2.1, fun r hr => ?_⟩, le_rfl⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact i.2.2 r hr
      · obtain rfl := List.mem_singleton.1 hr; exact b
    · exact ⟨⟨i.1, by simp, i.2.2⟩, le_rfl⟩
    · exact ⟨i, le_rfl⟩
  | bind r mu pick off =>
    simp only [answer]
    split
    · split_ifs with c
      all_goals first
        | exact .map (.all _ fun _ => ⟨⟨by simpa using c.2, i.2⟩, by simp⟩)
        | exact .pure ⟨i, le_rfl⟩
    · exact .pure ⟨i, le_rfl⟩
  | sign m =>
    refine .pure ?_
    split
    · split_ifs
      · exact ⟨i, le_rfl⟩
      · exact ⟨⟨by simpa using i.1, i.2⟩, by simp⟩
    · exact ⟨i, le_rfl⟩
theorem renyi_stages (T : Tools) {a : ℝ} (ha : 1 < a) (st st' : Stage) (weak : Bool) (B : Caller ℓ) {c Λ₀ : ℝ} (hc : 0 ≤ c)
    (same : (st = .fresh ∨ st = .ideal) ↔ (st' = .fresh ∨ st' = .ideal))
    (first : moment a (startLaw (Open.setting ℓ W) (st ≠ .early)) (startLaw (Open.setting ℓ W) (st' ≠ .early)) 1 ≤ xp Λ₀)
    (draw : ∀ (k : Start) key j s mu pick off, φ.Good k.A → φ.Even k.g → Open.checkAt ℓ (ℓ.place j) (scaled s) →
      Mom hash a (draws ℓ mark st k key (ℓ.place j) s mu pick off) (draws ℓ mark st' k key (ℓ.place j) s mu pick off) 1 (xp c)) :
    (stage ℓ W mark φ st true weak).chance B ≤
      Real.exp ((Λ₀ + W.qS * c) / a) * (stage ℓ W mark φ st' true weak).chance B ^ (1 - 1 / a) := by
  have still (x s) (i : Inv W φ s) : Mom hash a (answer W mark st' x s) (answer W mark st' x s)
      (fun r => xp (s.bound.length * c - r.2.bound.length * c)) 1 := .same ha ((keeps st' x s i).mono fun r h =>
    xp_le_one (sub_nonpos.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) hc)))
  refine renyi_on T ha _ (fun s => s.bound.length * c) (Inv W φ) Λ₀ _
    (.bind ha (u := 1) (.sample ha first) fun _ => .same ha (.all _ fun _ => le_rfl))
    (.bind (.all (P := fun _ => True) _ fun _ => trivial) fun k _ => .pure ⟨⟨Nat.zero_le _, by simp, by simp⟩, by simp⟩)
    (fun x s i => (keeps st' x s i).mono fun _ h => h.1) (fun x s i => ?_)
    (fun t i => mul_le_mul_of_nonneg_right (Nat.cast_le.2 i.1) hc) B
  cases x with
  | bind r mu pick off =>
    have := still (.bind r mu pick off) s i
    simp only [answer, same] at this ⊢
    split
    · rename_i t j e hk hr
      by_cases c' : ¬ s.lost ∧ s.bound.length < W.qS
      · simp only [if_pos c']
        have ck := i.2.2 (j, e) (List.mem_of_getElem? hr)
        dsimp only at ck
        have m := draw s.k t j (s.k.s + e) mu pick off (i.2.1 c'.1).1 (i.2.1 c'.1).2 ck
        refine .map ha fun U => ?_
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        exact moment_xp (m U) (by linarith)
      · simp only [if_neg c']; exact .same ha (.pure (by simp [xp_zero]))
    · exact .same ha (.pure (by simp [xp_zero]))
  | _ => exact still _ s i
end Single
end Rime.Core
