import Rime.Estimates.Repair.Proof.ToolLastWorld
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

def Read {Z : Type} {V : Z → Type} (z : Z) (T : Tab V) (v : V z) (T' : Tab V) : Prop :=
  (T z = some v ∧ T' = T) ∨ (T z = none ∧ T' = update T z (some v))
theorem tab_mem {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r : V z × Tab V}
    (hr : r ∈ (tab ν z T).support) : Read z T r.1 r.2 := by
  unfold tab at hr
  cases e : T z with
  | none =>
    rw [e] at hr; simp only [Option.elim, PMF.support_map, Set.mem_image] at hr
    obtain ⟨v, -, rfl⟩ := hr; exact .inr ⟨e, rfl⟩
  | some v =>
    rw [e] at hr; simp only [Option.elim, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact .inl ⟨e, rfl⟩
variable {uf : ℕ → ℕ → Bool} {st : Bool} {s : Book K L D} {T : Tb L D} {f : Bool} {e : List (ℕ × ℕ)}
theorem mem_key {l : L} {r : (Lasting.key (K := K) (D := D) l).Reply × St K L D}
    (hr : r ∈ (world K a b uf st (.key l) (s, T, f, e)).support) :
    r.2.2.2 = (f, e) ∧ ((r.2.1 = s ∧ r.2.2.1 = T) ∨ (l ∈ s.keys ∨ s.keys.length < a) ∧ r.2.1 = s.add l ∧
      ∃ x : Dig, Read (V := Ans) (.inl l) T x r.2.2.1 ∧ r.1 = some (K.gen x).1) := by
  simp only [world] at hr
  by_cases g : l ∈ s.keys ∨ s.keys.length < a
  · rw [if_pos g] at hr; simp only [PMF.support_map, Set.mem_image] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact ⟨rfl, .inr ⟨g, rfl, q.1, tab_mem hq, rfl⟩⟩
  · rw [if_neg g] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
theorem mem_enc {l : L} {d : D} {r : (Lasting.enc (K := K) l d).Reply × St K L D}
    (hr : r ∈ (world K a b uf st (.enc l d) (s, T, f, e)).support) : r.2 = (s, T, f, e) ∨
    s.again l d = none ∧ l ∈ s.keys ∧ s.count l < b ∧ ∃ (x : Dig) (m : Key × Key) (T₁ : Tb L D),
      Read (V := Ans) (.inl l) T x T₁ ∧ Read (V := Ans) (.inr (l, d)) T₁ m r.2.2.1 ∧
      let c := K.enc (K.gen x).1 m.1; let y := if uf (s.keys.idxOf l) (s.count l) then m.2 else c.2
      r.1 = some (c.1, y) ∧ r.2.1 = { s with made := s.made ++ [(l, d, c.1, y)] } ∧ r.2.2.2.1 = (f || decide (c.1 ∈ s.met l)) ∧
      r.2.2.2.2 = if c.1 ∈ s.met l ∨ K.dec (K.gen x).2 c.1 ≠ c.2 then (s.keys.idxOf l, s.count l) :: e else e := by
  simp only [world] at hr
  rcases h : s.again l d with _ | y <;> simp only [h] at hr
  · by_cases g : l ∈ s.keys ∧ s.count l < b
    · rw [if_pos g] at hr
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hq, m, hm, rfl⟩ := hr
      exact .inr ⟨rfl, g.1, g.2, q.1, m.1, q.2, tab_mem hq, tab_mem hm, rfl, rfl, rfl, rfl⟩
    · rw [if_neg g] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact .inl rfl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact .inl rfl
theorem mem_dec {l : L} {ct : K.CT} {r : (Lasting.dec (D := D) l ct).Reply × St K L D}
    (hr : r ∈ (world K a b uf st (.dec l ct) (s, T, f, e)).support) : r.2.2.2 = (f, e) ∧ ((r.2.1 = s ∧ r.2.2.1 = T) ∨
    l ∈ s.keys ∧ r.2.1 = { s with seen := (l, ct) :: s.seen } ∧
      ((st = true ∧ ∃ y, s.given l ct = some y ∧ r.1 = some y ∧ r.2.2.1 = T) ∨
      ((st = false ∨ s.given l ct = none) ∧ ∃ x : Dig, Read (V := Ans) (.inl l) T x r.2.2.1 ∧ r.1 = some (K.dec (K.gen x).2 ct)))) := by
  simp only [world] at hr
  by_cases g : l ∈ s.keys
  · rw [if_pos g] at hr
    cases st
    · simp only [Bool.false_eq_true, if_false, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      exact ⟨rfl, .inr ⟨g, rfl, .inr ⟨.inl rfl, q.1, tab_mem hq, rfl⟩⟩⟩
    · rcases h : s.given l ct with _ | y <;> simp only [if_true, h] at hr
      · simp only [PMF.support_map, Set.mem_image] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        exact ⟨rfl, .inr ⟨g, rfl, .inr ⟨.inr rfl, q.1, tab_mem hq, rfl⟩⟩⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨rfl, .inr ⟨g, rfl, .inl ⟨rfl, y, rfl, rfl, rfl⟩⟩⟩
  · rw [if_neg g] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
end Rime.Estimates.Repair.Last
