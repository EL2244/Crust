import LargeTables.Proof.Wire.Ends.Relay.Known

/-! # The records along the positions that a complete release shows -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed)
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {B : Rec R} {toss : Name → Option p.Toss} {j : p.Party} {J : Job R} {chals : List Chal}
  {ρ : Name → Option (Record p)} {v : View p} {r : Record p}

/-- The record after the asks for the positions before i, where S marks those that show and P those that pass. -/
def walked (S P : ℕ → Prop) (r : Record p) : ℕ → Record p
  | 0 => r
  | i + 1 => if S i then { walked S P r i with asked := i + 1, passed := if P i then some i else none } else walked S P r i
theorem walked_same (S P : ℕ → Prop) (r : Record p) (i) : let w := walked S P r i
    w.list = r.list ∧ w.toss = r.toss ∧ w.numbers = r.numbers ∧ w.true = r.true ∧ w.ready = r.ready := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ i ih => rw [walked]; split_ifs <;> exact ih
theorem walked_none {S P : ℕ → Prop} (h : ∀ i, ¬ S i) (i) : walked S P r i = r := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walked, if_neg (h i), ih]
/-- With no pass before, the positions from a to b show up to the first pass. -/
theorem walked_fresh {S P : ℕ → Prop} {a b : ℕ} (hS : ∀ i, S i ↔ (a ≤ i ∧ i < b) ∧ ∀ k < i, ¬ P k) (old : ∀ k < a, ¬ P k) (hp : r.passed = none)
    (ha : r.asked = a) (i) : let w := walked S P r i
    (∀ k, w.passed = some k ↔ k < i ∧ S k ∧ P k) ∧ (w.passed = none → w.asked = max a (min i b)) := by
  induction i with
  | zero => exact ⟨fun k => by simp [walked, hp], fun _ => by simp [walked, ha]⟩
  | succ i ih =>
    rw [walked]
    by_cases s : S i
    · have s' := (hS i).1 s
      rw [if_pos s]
      refine ⟨fun k => ?_, fun _ => by have := s'.1; dsimp only; omega⟩
      dsimp only
      constructor
      · intro e; split_ifs at e with q; cases e; exact ⟨Nat.lt_succ_self _, s, q⟩
      · rintro ⟨lt, -, q⟩
        obtain rfl : k = i := by by_contra ne; exact s'.2 k (by omega) q
        rw [if_pos q]
    · rw [if_neg s]
      refine ⟨fun k => (ih.1 k).trans ⟨fun ⟨x, y⟩ => ⟨by omega, y⟩, fun ⟨x, y⟩ => ⟨by by_contra; exact s ((show k = i by omega) ▸ y.1), y⟩⟩, fun e => ?_⟩
      rw [ih.2 e]
      by_contra ne
      refine s ((hS i).2 ⟨by omega, fun k lt q => ?_⟩)
      have : ∃ k, k < i ∧ P k := ⟨k, lt, q⟩
      have m := Nat.find_spec this
      have ak : a ≤ Nat.find this := by by_contra c; exact old _ (by omega) m.2
      have := (ih.1 _).2 ⟨m.1, (hS _).2 ⟨⟨ak, by omega⟩, fun k' lt' q' => Nat.find_min this lt' ⟨by omega, q'⟩⟩, m.2⟩
      rw [e] at this; cases this

theorem dropLast_le (l : List ℕ) : l.dropLast.sum ≤ l.sum := (List.dropLast_sublist l).sum_le_sum fun _ _ => Nat.zero_le _
theorem passes_congr {u : View p} (e : u.numbers = v.numbers) (k) : J.Passes u k ↔ J.Passes v k := by simp only [Job.Passes, cellOf, e]

variable (C B J chals j v) in
/-- What the state gives for the last message on a true view. -/
structure Ends (r : Record p) : Prop where
  allows : B.Allows C (.send j (.release v) J chals)
  last : B.Last C (.release v) v.list.signers j
  true : True' B v
  list : r.list = v.list
  base : B.bases v.list = some J
  short : v.list.positions.length ≤ 16
  earlier : ∀ u, u.list = v.list → Done C B (.release u) → u.sent ≤ v.counts.dropLast.sum
  before : 1 < v.counts.length → Done C B (.release (before v))
  one : ∀ u ∈ B.opened, u.list = v.list → u = numbered v
variable (e : Ends C B j J chals v r)
include e
theorem Ends.job : B.jobs (.number (numbered v)) = some (J, chals) := e.allows.2.2.2.2.2.2.2.2.2.1
theorem Ends.sent : v.sent ≤ v.list.positions.length := e.allows.2.2.2.2.2.2.1
theorem Ends.numbers : v.numbers = J.numbers chals := by
  obtain ⟨-, y, a, b⟩ := e.true
  cases (Option.mem_def.1 a).symm.trans e.job; exact b
theorem Ends.shows (i) : B.Shows C J chals j v i ↔ (v.counts.dropLast.sum ≤ i ∧ i < v.sent) ∧ ∀ k < i, ¬ J.Passes v k :=
  ⟨fun x => ⟨x.1, x.2.2.2.2⟩, fun x => ⟨x.1, e.last, e.true.1, e.numbers, x.2⟩⟩
variable {n : Name} (k : Known C B toss n r J)
include k
theorem Ends.ready : r.ready = v.counts.dropLast.sum := by
  refine le_antisymm (k.ready.elim (fun z => z ▸ Nat.zero_le _) fun ⟨u, a, b, c⟩ => c ▸ e.earlier u (a.trans e.list) b) ?_
  by_cases z : 1 < v.counts.length
  · have b : Wire.before v = { v with counts := v.counts.dropLast } := if_neg (by omega)
    have := k.upto (Wire.before v) (by rw [b]; exact e.list.symm) (e.before z) (by rw [b]; exact e.true)
    rwa [b] at this
  · rw [show v.counts.dropLast = [] from List.eq_nil_of_length_eq_zero (by simp; omega)]; exact Nat.zero_le _
theorem Ends.dead {i} (h : r.passed = some i) (m) : ¬ B.Shows C J chals j v m := fun x => by
  have x := (e.shows m).1 x
  have := k.early i h; rw [e.ready k] at this
  exact x.2 i (by omega) ((k.verdicts v e.list.symm e.true).2 i h)
/-- The walk from the record with the new count of ready positions. -/
theorem Ends.walk (i) : let w := walked (B.Shows C J chals j v) (J.Passes v) { r with ready := v.sent } i
    (∀ m, w.passed = some m ↔ r.passed = some m ∨ m < i ∧ B.Shows C J chals j v m ∧ J.Passes v m) ∧
      (w.passed = none → w.asked = max v.counts.dropLast.sum (min i v.sent)) := by
  rcases Option.eq_none_or_eq_some r.passed with h | ⟨m, h⟩
  swap
  · rw [walked_none (e.dead k h)]
    exact ⟨fun m' => by simp [e.dead k h], fun z => by simp [h] at z⟩
  · have := walked_fresh (r := { r with ready := v.sent }) (e.shows) (fun m lt => (k.verdicts v e.list.symm e.true).1 h m (by rw [k.asked h, e.ready k]; exact lt)) h
      ((k.asked h).trans (e.ready k)) i
    exact ⟨fun m => (this.1 m).trans (or_iff_right (by simp [h])).symm, this.2⟩
omit k in
theorem Recs.shows (h : Recs C B toss ρ) (hr : ρ v.list.coin = some r) : Recs C (B.sent C j (.release v) J chals) toss
    (update ρ v.list.coin (some (walked (B.Shows C J chals j v) (J.Passes v) { r with ready := v.sent } 16))) := by
  obtain ⟨J₀, k⟩ := h.known _ r hr
  obtain rfl : J = J₀ := Option.some.inj (e.base.symm.trans (e.list ▸ k.base))
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := walked_same (B.Shows C J chals j v) (J.Passes v) { r with ready := v.sent } 16
  obtain ⟨p₁, p₂⟩ := e.walk k 16
  have lt {m} (x : B.Shows C J chals j v m) : m < v.sent := x.1.2
  have s16 : v.sent ≤ 16 := e.sent.trans e.short
  have dl : v.counts.dropLast.sum ≤ v.sent := dropLast_le _
  generalize walked (B.Shows C J chals j v) (J.Passes v) { r with ready := v.sent } 16 = w at *
  dsimp only at w₁ w₂ w₃ w₄ w₅
  have a := e.allows
  have tr (u : View p) (x : u.list = v.list) (t : True' (B.sent C j (.release v) J chals) u) : u.numbers = v.numbers := by
    obtain ⟨o, y, z, q⟩ := t
    rw [sent_jobs, update_of_ne (by nofun), e.one _ o x, e.job] at z
    cases z; exact q.trans e.numbers.symm
  refine h.next a (fun n r' x => ?_) (fun m d => ?_) (fun _ x => .inl x) fun m i x => x.imp id fun ⟨_, _, _, q⟩ => by cases q; exact e.list ▸ k.done
  · by_cases z : n = v.list.coin
    · subst z
      rw [update_self] at x; cases x
      refine ⟨J, w₁ ▸ k.coin, w₁ ▸ done_up k.done, w₁ ▸ k.base, w₂ ▸ k.toss, fun t y d x => ?_, by rw [w₄, w₁, w₂]; exact k.true, fun m => ?_, fun x => ?_,
        .inr ⟨v, (w₁.trans e.list).symm, done_self.2 e.last, w₅⟩, fun u x d _ => ?_, fun u x t => ?_, fun m x => ?_⟩
      · rw [w₁] at d x
        rw [w₃]; exact k.numbers t y ((done_other (by nofun)).1 d) (by rwa [sent_jobs, update_of_ne (by nofun)] at x)
      · rw [p₁, k.passed, w₁]
        refine or_congr Iff.rfl ⟨fun ⟨_, x, y⟩ => ⟨m, x, y, by rw [e.list]⟩, fun ⟨i, x, y, q⟩ => ?_⟩
        cases (Prod.mk.inj q).2; exact ⟨by have := lt x; omega, x, y⟩
      · rw [p₂ x, w₅]; omega
      · rw [w₅]
        by_cases q : u = v
        · rw [q]
        · exact (e.earlier u (x.trans (w₁.trans e.list)) ((done_other (by simpa using q)).1 d)).trans dl
      · have nu := tr u (x.trans (w₁.trans e.list)) t
        simp only [passes_congr nu]
        refine ⟨fun q m l y => ?_, fun m q => ((p₁ m).1 q).elim ((k.verdicts v e.list.symm e.true).2 m) fun y => y.2.2⟩
        have np : r.passed = none := Option.eq_none_iff_forall_ne_some.2 fun m' c => by rw [(p₁ m').2 (.inl c)] at q; cases q
        have ex : ∃ m, J.Passes v m := ⟨m, y⟩
        have l' : Nat.find ex < v.sent := (Nat.find_min' ex y).trans_lt (by rw [p₂ q] at l; omega)
        have lo : v.counts.dropLast.sum ≤ Nat.find ex := by
          by_contra c; exact (k.verdicts v e.list.symm e.true).1 np _ (by rw [k.asked np, e.ready k]; omega) (Nat.find_spec ex)
        rw [(p₁ _).2 (.inr ⟨by omega, (e.shows _).2 ⟨⟨lo, l'⟩, fun _ => Nat.find_min ex⟩, Nat.find_spec ex⟩)] at q; cases q
      · rw [w₅]
        exact ((p₁ m).1 x).elim (fun y => by have := k.early m y; rw [e.ready k] at this; omega) fun y => lt y.2.1
    · rw [update_of_ne z] at x
      refine (h.known n r' x).imp fun _ k' => ?_
      have ne : r'.list ≠ v.list := fun q => z (by rw [← k'.coin, q])
      exact k'.idle h a rfl nofun (fun _ _ => Iff.rfl) (fun _ => or_iff_left fun ⟨_, _, _, q⟩ => ne (Prod.mk.inj q).1)
        fun u x q => (ne (by cases q; exact x.symm)).elim
  · obtain ⟨r', b, c⟩ := h.same (j := j) (J := J) (chals := chals) (fun _ x => by cases x) m d
    by_cases z : m.coin = v.list.coin
    · rw [z, hr] at b; cases b; exact ⟨w, by rw [z, update_self], w₁.trans c⟩
    · exact ⟨r', (update_of_ne z ..).trans b, c⟩

end LargeTables.Wire.Ends.Relay
