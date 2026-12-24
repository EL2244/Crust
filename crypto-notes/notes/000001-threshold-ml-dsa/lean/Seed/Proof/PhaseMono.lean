import Seed.Proof.PhasePoly
import Seed.Proof.PhasePath
/-! # What posts and states say stays true in later states, and what a move keeps -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

theorem Sig.mono (h : σ.Le σ') {i c b} (a : Sig σ i c b) : Sig σ' i c b := a.imp (h.exposed ·) (h.log ·)
theorem Quorum.mono (h : σ.Le σ') {n g} (a : Quorum σ n g) : Quorum σ' n g :=
  let ⟨J, h1, h2, h3⟩ := a; ⟨J, h1, h2, fun i hi => (h3 i hi).mono h⟩
theorem Decoded.mono (h : σ.Le σ') {M : Type} [AddCommGroup M] [Module F M] {n} {W : F → M} {Q Q' : F → Prop}
    (a : Decoded σ n W Q) (hQ : ∀ i, Q i → Q' i) : Decoded σ' n W Q' :=
  let ⟨h0, J, h1, h2, h3⟩ := a; ⟨h0, J, h1, h2, fun i hi => (h3 i hi).imp (h.exposed ·) (hQ i)⟩
theorem RunOk.mono (h : σ.Le σ') {r} (a : RunOk σ r) : RunOk σ' r :=
  ⟨a.1, a.2.1, a.2.2.1, fun i hi => let ⟨ek, h1, h2⟩ := a.2.2.2 i hi; ⟨ek, h1, h2.mono h⟩⟩
theorem AllGood.mono (h : σ.Le σ') {c} (a : AllGood σ c) : AllGood σ' c :=
  ⟨a.1.mono h, a.2.1, fun i hi => let ⟨d, h1, h2⟩ := a.2.2 i hi
    ⟨d, h1, fun j hj => (h2 j hj).imp (h.exposed ·) fun ⟨y, h3, h4⟩ => ⟨y, h.log h3, h4⟩⟩⟩
theorem SquaresOk.mono (h : σ.Le σ') {g} (a : SquaresOk σ g) : SquaresOk σ' g :=
  let ⟨W, h1, h2⟩ := a; ⟨W, h1, h2.mono h fun _ ⟨rd, e⟩ => ⟨rd, h.log e⟩⟩
theorem DigitsOk.mono (h : σ.Le σ') {g ω} (a : DigitsOk σ g ω) : DigitsOk σ' g ω :=
  let ⟨W, h1, h2⟩ := a; ⟨W, h1, h2.mono h fun _ e => h.log e⟩
theorem Said.mono (h : σ.Le σ') {j c b} (hm : c = .sid → σ'.mem j = σ.mem j) (a : Said z σ j c b) : Said z σ' j c b :=
    by
  cases c <;> cases b <;> simp only [Said] at a ⊢
  · exact a
  · exact fun y hy => ⟨(a y hy).1, (a y hy).2.1.mono h, (a y hy).2.2.mono h⟩
  · exact ⟨a.1, a.2.mono h⟩
  · exact ⟨a.1.mono h, a.2⟩
  · exact ⟨a.1.mono h, a.2.1, fun i b id e => let ⟨d, h1, h2, h3, h4, h5⟩ := a.2.2 i b id e
      ⟨d, h1, h2, h3, h4.mono h, h5⟩⟩
  · exact ⟨a.1.mono h, a.2⟩
  · exact fun u hu => let ⟨h1, h2, h3, h4, h5⟩ := a u hu
      ⟨h1, h2, h3, h4, fun i hi => let ⟨y, e1, e2⟩ := h5 i hi; ⟨y, e1, e2.mono h⟩⟩
  · exact ⟨a.1.mono h, a.2⟩
  · exact ⟨a.1.mono h, fun u hu => let ⟨ω, h1, h2⟩ := a.2 u hu; ⟨ω, h1.mono h, h2⟩⟩
  · exact ⟨a.1.mono h, fun u hu => let ⟨W, h1, h2⟩ := a.2 u hu
      ⟨W, h1, h2.mono h fun _ ⟨s, e1, e2⟩ => ⟨s, h.log e1, e2⟩⟩⟩
  · obtain ⟨g, ω, W, h1, h2, h3, h4, h5⟩ := a
    exact ⟨g, ω, W, h1.mono h, h2.mono h, h3, h4.mono h fun _ e => h.log e, by rw [hm rfl]; exact h5⟩
theorem Good.mono (h : σ.Le σ') {j m} (a : Good z σ j m) : Good z σ' j m :=
  { a with
    joins := fun e => ⟨(a.joins e).1.mono h, (a.joins e).2⟩
    held := fun i d e => ⟨(a.held i d e).1, (a.held i d e).2.1.mono h, (a.held i d e).2.2⟩
    values := fun y e => ⟨(a.values y e).1, (a.values y e).2.1.mono h, (a.values y e).2.2⟩
    squares := fun y e => ⟨(a.squares y e).1, (a.squares y e).2.mono h⟩
    gone := fun e => let ⟨y, h1, h2⟩ := a.gone e; ⟨y, h1, h2.mono h⟩
    digits := fun y e => ⟨(a.digits y e).1, (a.digits y e).2.mono h⟩
    seen := fun s i c b e => let ⟨h1, h2, h3, h4, h5⟩ := a.seen s i c b e; ⟨h1, h2, h3, h4.mono h, h5⟩
    revealed := fun e => (a.revealed e).mono h
    left := fun b e => let ⟨X, h1⟩ := a.left b e; ⟨X, h.log h1⟩
    posted := fun e => h.log (a.posted e)
    logged := fun e r r' => h.log (a.logged e r r') }
end Seed.Phase.Game

namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} {q : Plan F τ} {H : Tables F τ} {e : Env F τ} {m n : Member F τ}
  {x : Step → F → Option (Got F τ)} {s : Step} {b : Body F τ} {ps : F → Option (Part F τ)}
  {sl : F → Option (Slice F τ)}
theorem noted_rank {t : Step} (h : t.noted) : t.rank ≤ 6 := by cases t <;> first | decide | cases h
theorem Move.basic (h : Move q H e m x n s b ps sl) :
    n.batch = m.batch ∧ n.out = m.out ∧ b.step = s ∧ m.rank < s.rank ∧ n.found = m.found := by
  cases h with
  | reveal t hl ht => have := noted_rank ht; simp_all [Member.rank, Step.rank, Body.step]; omega
  | digits t a u hl ht => have := noted_rank ht; simp_all [Member.rank, Step.rank, Body.step]; omega
  | deal n hl _ _ hn => subst hn; simp_all [Member.rank, Step.rank, Body.step]
  | _ => simp_all [Member.rank, Step.rank, Body.step, received]
/-- A move keeps the contexts of the steps that the member has posted. -/
theorem Move.context (h : Move q H e m x n s b ps sl) {t : Step} (ht : t.rank ≤ m.rank) :
    context q n t = context q m t := by
  cases h with
  | deal n hl _ _ hn => subst hn; cases t <;> first | rfl | simp [Member.rank, Step.rank, hl] at ht
  | state hl => cases t <;> first | rfl | simp [Member.rank, Step.rank, hl] at ht
  | go W hl => cases t <;> first | rfl | simp [Member.rank, Step.rank, hl] at ht
  | digits u a s hl hu =>
    have := noted_rank hu
    rw [Member.rank, hl] at ht
    cases t <;> first | rfl | exact absurd (ht.trans this) (by decide)
  | _ => rfl
theorem Move.keeps (h : Move q H e m x n s b ps sl) :
    (m.joins.isSome → 2 ≤ m.rank → n.joins = m.joins) ∧ (m.values.isSome → 4 ≤ m.rank → n.values = m.values) ∧
      (s = .deal → n.joins.isSome) ∧ (s = .spread → n.values.isSome) := by
  cases h with
  | deal n hl _ _ hn => subst hn; simp_all [Member.rank, Step.rank]
  | _ => simp_all [Member.rank, Step.rank, received]
theorem Move.seen (h : Move q H e m x n s b ps sl) : n.seen = m.seen ∧ n.twice = m.twice := by
  cases h with
  | deal n hl _ _ hn => subst hn; exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
/-- n is m with other posts noted. -/
def Amends (m n : Member F τ) : Prop := n = { m with seen := n.seen, twice := n.twice }
theorem Amends.refl (m : Member F τ) : Amends m m := rfl
theorem Amends.trans {m' : Member F τ} (h : Amends m n) (h' : Amends n m') : Amends m m' := by
  rw [Amends, h', h]
theorem note_amends (X : Inbox F τ) (c s) : Amends m (note q m X c s) := rfl
theorem late_amends (X : Inbox F τ) (c s) : Amends m (late q m X c s) := by unfold late; split_ifs <;> rfl
theorem noted_amends (X : Inbox F τ) : Amends m (noted q m X) := by
  unfold noted
  split
  · split_ifs <;> rfl
  · rfl
theorem note_seen {X : Inbox F τ} {c : Ctx τ} {s t : Step} {i : F} {v} (h : (note q m X c s).seen t i = some v) :
    m.seen t i = some v ∨ (s = t ∧ m.seen t i = none ∧ i ∈ active q m ∧ ∃ a, (under X c).1 t i = some a ∧ v = (c,
        a.1)) := by
  unfold note at h
  by_cases e : t = s
  · subst e
    simp only [Function.update_self] at h
    cases e : m.seen t i with
    | some u => rw [e] at h; exact .inl h
    | none =>
      rw [e] at h
      change (if i ∈ active q m then _ else none) = _ at h
      split_ifs at h with hi
      obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
      exact .inr ⟨rfl, rfl, hi, a, h1, h2.symm⟩
  · exact .inl (by simpa only [Function.update_of_ne e] using h)
theorem note_keeps {X : Inbox F τ} {c : Ctx τ} {s t : Step} {i : F} {v} (h : m.seen t i = some v) :
    (note q m X c s).seen t i = some v := by
  unfold note
  by_cases e : t = s
  · subst e
    simp only [Function.update_self, h]
    rfl
  · simpa only [Function.update_of_ne e] using h
theorem receive_eq {i : F} {r} (h : receive q H e m x i = some r) : i ∈ active q m ∧ ∃ u v, x .deal i = some (.deal
    r.1, u, v) ∧
    ((i = e.me ∧ r.2 = (some fun κ => (sharing q H (frameOf q m) i (seedOf q e m) κ i).1, true)) ∨
     (i ≠ e.me ∧ q.part u = r.1.1 e.me ∧ r.2 = (u.bind (checked q H (frameOf q m) i r.1 e.me (seedOf q e m)), true)) ∨
     (i ≠ e.me ∧ q.part u ≠ r.1.1 e.me ∧ r.2 = (none, false))) := by
  unfold receive at h
  obtain ⟨hi, h⟩ := Option.ite_none_left_eq_some.1 h
  refine ⟨not_not.1 hi, ?_⟩
  split at h
  · rename_i d u v hx
    split_ifs at h with c1 c2 <;> cases h
    · exact ⟨u, v, hx, .inl ⟨c1, rfl⟩⟩
    · exact ⟨u, v, hx, .inr (.inl ⟨c1, c2, rfl⟩)⟩
    · exact ⟨u, v, hx, .inr (.inr ⟨c1, c2, rfl⟩)⟩
  · cases h
theorem joinsIn_eq {i : F} {k} (h : joinsIn q m x i = some k) : i ∈ active q m ∧ ∃ a, x .join i = some (.join k, a) :=
    by
  unfold joinsIn at h
  split_ifs at h with hi
  split at h <;> cases h
  exact ⟨hi, _, ‹_›⟩
theorem headsIn_eq {i : F} {k} (h : headsIn q m x i = some k) : i ∈ active q m ∧ ∃ a, x .spread i = some (.spread k,
    a) := by
  unfold headsIn at h
  split_ifs at h with hi
  split at h <;> cases h
  exact ⟨hi, _, ‹_›⟩
theorem resultsIn_eq {i : F} {k} (h : resultsIn q m x i = some k) :
    i ∈ active q m ∧ ∃ rd a, x .gather i = some (.gather (some (rd, some k)), a) := by
  unfold resultsIn at h
  split_ifs at h with hi
  split at h <;> cases h
  exact ⟨hi, _, _, ‹_›⟩
theorem digitsIn_eq {i : F} {k} (h : digitsIn q m x i = some k) : i ∈ active q m ∧ ∃ a, x .digits i = some (.digits k,
    a) := by
  unfold digitsIn at h
  split_ifs at h with hi
  split at h <;> cases h
  exact ⟨hi, _, ‹_›⟩
theorem keySlicesIn_eq {i : F} {k} (h : keySlicesIn q e m x i = some k) :
    i ∈ active q m ∧ ∃ u a c, x .spreadKeys i = some (.spreadKeys (some u), a, c) ∧ q.slice (some k) = u e.me := by
  unfold keySlicesIn at h
  split_ifs at h with hi
  split at h
  · exact ⟨hi, _, _, _, ‹_›, of_decide_eq_true (Option.filter_eq_some_iff.1 h).2⟩
  · cases h
theorem keyResultsIn_eq {i : F} {k} (h : keyResultsIn q m x i = some k) :
    i ∈ active q m ∧ ∃ a, x .gatherKeys i = some (.gatherKeys (some k), a) := by
  unfold keyResultsIn at h
  split_ifs at h with hi
  split at h <;> cases h
  exact ⟨hi, _, ‹_›⟩
theorem Move.went (h : Move q H e m x n s b ps sl) (a : m.went) : n.went := by
  cases h with
  | deal n hl _ _ hn => subst hn; exact a
  | digits => rfl
  | _ => exact a
theorem Move.live (h : Move q H e m x n s b ps sl) : m.last ≠ some .show := by
  cases h with
  | reveal t hl he => rw [hl]; rintro ⟨⟩; cases he
  | digits t _ _ hl he => rw [hl]; rintro ⟨⟩; cases he
  | _ => simp [*]
/-- Which fields are set at which step. -/
structure Ranks (m : Member F τ) : Prop where
  fresh : m.rank ≤ 1 → m.joins = none
  fresh' : m.joins = none ∨ m.rank ≤ 2 → m.held = (fun _ => none) ∧ m.shares = fun _ => none
  dealt : 2 ≤ m.rank → m.rank ≤ 5 → m.joins.isSome
  spread : m.values.isSome → 4 ≤ m.rank ∧ m.joins.isSome
  spread' : 4 ≤ m.rank → m.rank ≤ 5 → m.values.isSome
  went : m.went = true ↔ 7 ≤ m.rank ∧ m.rank ≤ 10
  act : 1 ≤ m.rank → m.batch.val ≤ τ.f ∧ #m.out ≤ τ.f
  squares : m.squares.isSome → m.values.isSome
  digits : m.digits.isSome → 8 ≤ m.rank
set_option maxHeartbeats 1600000 in
theorem Move.ranks (h : Move q H e m x n s b ps sl) (hr : Ranks m) : Ranks { n with last := some s } := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hr
  cases h with
  | reveal t hl he => cases t <;> (try cases he) <;> constructor <;> simp_all [Member.rank, Step.rank]
  | digits t _ _ hl he => cases t <;> (try cases he) <;> constructor <;> simp_all [Member.rank, Step.rank]
  | deal n hl _ _ hn => subst hn; constructor <;> simp_all [Member.rank, Step.rank]
  | state hl => constructor <;> simp_all [Member.rank, Step.rank, received, Option.isSome_iff_ne_none]
  | _ => constructor <;> simp_all [Member.rank, Step.rank]
theorem extract_congr {A : Finset F} {sh sh' : F → Option (Shares F τ)} (h : ∀ i ∈ A, sh i = sh' i) :
    extract A sh = extract A sh' := by
  funext κ pl
  exact sum_congr rfl fun i hi => by rw [h i hi]
theorem valuesOf_congr {A : Finset F} {sh sh' : F → Option (Shares F τ)} (h : ∀ i ∈ A, sh i = sh' i) :
    valuesOf q A sh = valuesOf q A sh' := by
  funext v
  simp only [valuesOf, extract_congr h]
theorem maskedOf_congr {A : Finset F} {sh sh' : F → Option (Shares F τ)} (h : ∀ i ∈ A, sh i = sh' i) :
    maskedOf q A sh = maskedOf q A sh' := by
  funext v
  simp only [maskedOf, valuesOf_congr h, extract_congr h]
theorem result_congr {A : Finset F} {u u' : F → Option (Slice F τ)} (h : ∀ i ∈ A, u i = u' i) :
    result A u = result A u' := result_same h
end Seed.Phase
