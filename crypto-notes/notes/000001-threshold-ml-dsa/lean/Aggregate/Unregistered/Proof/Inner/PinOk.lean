import Aggregate.Unregistered.Statement.Inner.PinDefs

open Finset

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables

def rising (hi : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | lo, [] => Nat.ble lo hi
  | lo, x :: l => Nat.ble lo x.1 && rising hi (x.1 + 1) l

theorem rising_spec {hi : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)} {lo : ℕ}, rising hi lo l = true →
    lo ≤ hi ∧ (l.map Prod.fst).Nodup ∧ ∀ x ∈ l, lo ≤ x.1 ∧ x.1 < hi
  | [], _, h => ⟨Nat.le_of_ble_eq_true h, List.nodup_nil, by simp⟩
  | x :: l, lo, h => by
    rw [rising, Bool.and_eq_true] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    obtain ⟨h2, h3, h4⟩ := rising_spec h.2
    refine ⟨by omega, List.nodup_cons.2 ⟨fun c => ?_, h3⟩, fun y hy => ?_⟩
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 c
      have := (h4 y hy).1
      omega
    · rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := h4 y hy
        omega

namespace Packed
variable (P : Packed)

def cellOk (c : ℕ) : Bool :=
  match P.cell c with
  | .prod a y d => a < 2 ^ P.lr ∧ a - P.mult < 2 ^ P.lm ∧ y + d * 8 < 2 ^ (P.le + 6)
  | .scal l => l.all fun x => x.1 < 2 ^ P.lr ∧ x.2 < 2 ^ (P.le + 6)

def rowCells (ρ : ℕ) : Bool := (P.cells ρ).all fun c => c < 2 ^ P.lc

def lenAt (i : ℕ) : ℕ := if i ≤ P.n then 5 else itemLen P.n P.nq (i - (P.n + 1))

def placeOk (i : ℕ) : Bool :=
  P.n + 1 + nItems P.n P.nq ≤ i ∨ record P.placeTr 16 i + P.lenAt i ≤
    if i + 1 < P.n + 1 + nItems P.n P.nq then record P.placeTr 16 (i + 1) else P.kw0

def kept : List (ℕ × ℕ × ℕ) :=
  ((List.range 4).flatMap fun g => (List.range (if g % 2 = 0 then 5 else 8)).flatMap fun w =>
    (List.range (2 ^ (P.le - P.hc))).map fun h => (g, w, h)).filter fun x =>
      if x.1 < 2 then x.2.2 * 2 ^ P.hc < 2 ^ P.lr
      else x.1 = 3 ∧ x.2.2 * 2 ^ P.hc * 8 < P.nclear

def Numbers : Prop :=
  (12 ≤ P.lr ∧ P.lr ≤ P.le ∧ P.hc ≤ P.le ∧ 3 ≤ P.lm ∧ 3 ≤ P.lmc ∧ 4 ≤ P.n ∧ P.n + 3 ≤ P.lc ∧
    P.nclear ≤ 2 ^ (P.le + 3) ∧ P.KB ≤ 40 ∧ P.kept.length ≤ 2 ^ 6 ∧ P.grind ≤ 56 ∧ P.lm ≤ P.lr) ∧
  ((2 ^ (P.n + 2) ∣ P.we ∧ P.we + 2 ^ (P.n + 2) ≤ 2 ^ P.lr) ∧ (2 ^ P.n ∣ P.wk ∧ P.wk + 2 ^ P.n ≤ 2 ^ P.lr) ∧
    (2 ^ (P.n + 3) ∣ P.wa ∧ P.wa + 2 ^ (P.n + 3) ≤ 2 ^ P.lr) ∧
    (2 ^ 2 ∣ P.ck ∧ P.ck + 2 ^ 2 ≤ 2 ^ P.lr) ∧ (2 ^ P.lmc ∣ P.mc ∧ P.mc + 2 ^ P.lmc ≤ 2 ^ P.lr) ∧
    (2 ^ P.lm ∣ P.mult ∧ P.mult + 2 ^ P.lm ≤ 2 ^ P.lr) ∧ P.one < 2 ^ P.lr) ∧
  ((P.we + 2 ^ (P.n + 2) ≤ P.mc ∨ P.mc + 2 ^ P.lmc ≤ P.we) ∧
    (P.we + 2 ^ (P.n + 2) ≤ P.wk ∨ P.wk + 2 ^ P.n ≤ P.we) ∧
    (P.wk + 2 ^ P.n ≤ P.mc ∨ P.mc + 2 ^ P.lmc ≤ P.wk) ∧
    (P.wa + 2 ^ (P.n + 3) ≤ P.we ∨ P.we + 2 ^ (P.n + 2) ≤ P.wa) ∧
    (P.wa + 2 ^ (P.n + 3) ≤ P.wk ∨ P.wk + 2 ^ P.n ≤ P.wa) ∧
    (P.wa + 2 ^ (P.n + 3) ≤ P.mc ∨ P.mc + 2 ^ P.lmc ≤ P.wa)) ∧
  (2 ^ (P.n + 2) ∣ P.wec ∧ P.wec + 2 ^ (P.n + 2) ≤ 2 ^ P.lc ∧ 2 ^ P.n ∣ P.wkc ∧ P.wkc + 2 ^ P.n ≤ 2 ^ P.lc ∧
    2 ^ (P.n + 3) ∣ P.wac ∧ P.wac + 2 ^ (P.n + 3) ≤ 2 ^ P.lc ∧ P.c0 + P.nc ≤ 2 ^ P.lc) ∧
  (P.mc ≤ P.r0 ∧ P.r0 + P.nr ≤ P.mc + 2 ^ P.lmc ∧ 3328 ≤ P.r0 ∧ 3328 ≤ P.we ∧ 3328 ≤ P.wk ∧ 3328 ≤ P.wa ∧
    3328 ≤ P.one ∧ P.cells P.one = []) ∧
  (P.n + 1 + nItems P.n P.nq ≤ 2 ^ 9 ∧ rising P.nclear P.kw0 P.kw = true)

instance : Decidable P.Numbers := by unfold Numbers; infer_instance

variable {P} {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem alpha_lt {c j y : ℕ} (hc : P.cellOk c = true) (h : Tabs.alpha (P.cell c) j = some y) :
    y < 2 ^ (P.le + 6) := by
  unfold cellOk at hc
  split at hc <;> rename_i e <;> rw [e, Tabs.alpha] at h
  · rename_i a y' d
    split_ifs at h with q
    have h1 := (of_decide_eq_true hc).2.2
    have h2 := Nat.mul_le_mul_left d (show j ≤ 8 by omega)
    obtain rfl := Option.some.inj h
    omega
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (of_decide_eq_true (List.all_eq_true.1 hc x (List.mem_of_getElem? hx))).2

theorem beta_lt (hl : P.lm ≤ P.lr) {c j x : ℕ} (hc : P.cellOk c = true)
    (h : P.tabs.beta (P.cell c) j = some x) : x < 2 ^ P.lm * (2 ^ (P.lr - P.lm + 1) + 8) ∧
      ¬ (2 ^ P.lr ≤ x ∧ x < 2 ^ P.lr + 2 ^ P.lr) := by
  have k2 : 2 ^ P.lm * 2 ^ (P.lr - P.lm + 1) = 2 ^ P.lr * 2 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [mul_add, k2]
  unfold cellOk at hc
  split at hc <;> rename_i e <;> rw [e, Tabs.beta] at h
  · rename_i a y d
    have h1 := of_decide_eq_true hc
    split_ifs at h with q1 q2
    · obtain rfl := Option.some.inj h
      omega
    · obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
      have k3 := Nat.mul_le_mul_left (2 ^ P.lm) (show u + 1 ≤ 8 by omega)
      have e' : a - P.mult + 2 ^ P.lm * (2 ^ (P.lr - P.lm + 1) + (u + 1) - 1) = x :=
        Option.some.inj h
      rw [← add_assoc, Nat.add_sub_cancel, mul_add, k2] at e'
      rw [mul_add] at k3
      omega
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have := (of_decide_eq_true (List.all_eq_true.1 hc z (List.mem_of_getElem? hz))).1
    omega

theorem places (f1 : P.n + 1 + nItems P.n P.nq ≤ 2 ^ 9) (hp : ∀ i < 2 ^ 9, P.placeOk i = true) :
    (∀ i' d, i' + d + 1 < P.n + 1 + nItems P.n P.nq →
      record P.placeTr 16 i' + P.lenAt i' ≤ record P.placeTr 16 (i' + d + 1)) ∧
    ∀ i < P.n + 1 + nItems P.n P.nq, record P.placeTr 16 i + P.lenAt i ≤ P.kw0 := by
  have step : ∀ i < P.n + 1 + nItems P.n P.nq, record P.placeTr 16 i + P.lenAt i ≤
      if i + 1 < P.n + 1 + nItems P.n P.nq then record P.placeTr 16 (i + 1) else P.kw0 :=
    fun i hi => (of_decide_eq_true (hp i (by omega))).resolve_left (by omega)
  have mono : ∀ i' d, i' + d + 1 < P.n + 1 + nItems P.n P.nq →
      record P.placeTr 16 i' + P.lenAt i' ≤ record P.placeTr 16 (i' + d + 1) := by
    intro i' d
    induction d with
    | zero => intro h; have := step i' (by omega); rwa [if_pos h] at this
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := step (i' + d + 1) (by omega)
      rw [if_pos (show i' + d + 1 + 1 < _ from h)] at h2
      exact h1.trans ((Nat.le_add_right _ _).trans h2)
  have last : ∀ i < P.n + 1 + nItems P.n P.nq, record P.placeTr 16 i + P.lenAt i ≤ P.kw0 := by
    intro i hi
    have h2 := step (P.n + nItems P.n P.nq) (by omega)
    rw [if_neg (by omega)] at h2
    rcases Nat.lt_or_ge i (P.n + nItems P.n P.nq) with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
      have := mono i d (by omega)
      rw [← hd] at this
      omega
    · rwa [show i = P.n + nItems P.n P.nq by omega]
  exact ⟨mono, last⟩

theorem cells_nil {ρ : ℕ} (h1 : ρ < P.we ∨ P.we + 2 ^ (P.n + 2) ≤ ρ) (h2 : ρ < P.wk ∨ P.wk + 2 ^ P.n ≤ ρ)
    (h4 : ρ < P.wa ∨ P.wa + 2 ^ (P.n + 3) ≤ ρ) (h3 : ρ < P.r0 ∨ P.r0 + P.nr ≤ ρ) : P.cells ρ = [] := by
  rw [cells, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem ok (hN : P.Numbers) (hr : ∀ ρ < 2 ^ P.lr, P.rowCells ρ = true)
    (hc : ∀ c < 2 ^ P.lc, P.cellOk c = true) (hp : ∀ i < 2 ^ 9, P.placeOk i = true)
    (β : Module.Basis (Fin 64) (ZMod 2) K) {s : ℕ} (hs : s < 2 ^ (P.n + 1)) :
    (P.tabs.rm β s).Ok := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, hb', ⟨c1, c2, c3, c4, c5, c6⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7⟩, ⟨e1, e2, e3, e4, e5, e8, e6, e7⟩, f1, f5⟩ := hN
  obtain ⟨f2, f3, f4⟩ := rising_spec f5
  have p4 : 0 < 2 ^ (P.n + 3) := by positivity
  have p1 : 0 < 2 ^ P.n := by positivity
  have p2 : 0 < 2 ^ (P.n + 2) := by positivity
  have p3 : 0 < 2 ^ P.lmc := by positivity
  have hout : (P.tabs.rm β s).WkOut ↔ ¬ (P.mc ≤ P.wk ∧ P.wk < P.mc + 2 ^ P.lmc) := Iff.rfl
  have hg : ∀ ρ, ∀ i < 32, (P.tabs.rm β s).gamma (32 * ρ + i) = (P.cells ρ)[i]? := by
    intro ρ i hi
    change (P.cells ((32 * ρ + i) / 32))[(32 * ρ + i) % 32]? = _
    rw [show (32 * ρ + i) / 32 = ρ by omega, show (32 * ρ + i) % 32 = i by omega]
  have hcell : ∀ c, P.cellOk c = true := by
    intro c
    rcases lt_or_ge c (2 ^ P.lc) with h | h
    · exact hc c h
    · rw [cellOk, cell, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  obtain ⟨mono, last⟩ := places f1 hp
  refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, max_le (Nat.le_add_left _ _) (Nat.clog_le_of_le_pow a8), a9,
      (by decide : 1 ≤ 7), a10, a11⟩, hb', ⟨?_, fun _ => ?_, ?_⟩, ⟨d1, d2, fun _ => ⟨d3, d4⟩, d5, d6⟩,
    fun ρ hρ i hi => ?_, ⟨e6, fun ρ hρ i hi => ?_⟩,
    ⟨fun i c h => ?_, fun i y h => ?_, fun i x h => ?_⟩, hs,
    ⟨fun i hi => ⟨(last i hi).trans f2, fun i' hi' => Or.inl ?_, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩⟩
  · change ¬ (P.mc ≤ P.we ∧ P.we < P.mc + 2 ^ P.lmc) ∧ ¬ (P.we ≤ P.mc ∧ P.mc < P.we + 2 ^ (P.n + 2))
    omega
  · change (¬ (P.wk ≤ P.we ∧ P.we < P.wk + 2 ^ P.n) ∧ ¬ (P.we ≤ P.wk ∧ P.wk < P.we + 2 ^ (P.n + 2))) ∧
      ¬ (P.mc ≤ P.wk ∧ P.wk < P.mc + 2 ^ P.lmc) ∧ ¬ (P.wk ≤ P.mc ∧ P.mc < P.wk + 2 ^ P.n)
    omega
  · change (¬ (P.we ≤ P.wa ∧ P.wa < P.we + 2 ^ (P.n + 2)) ∧ ¬ (P.wa ≤ P.we ∧ P.we < P.wa + 2 ^ (P.n + 3))) ∧
      (¬ (P.wk ≤ P.wa ∧ P.wa < P.wk + 2 ^ P.n) ∧ ¬ (P.wa ≤ P.wk ∧ P.wk < P.wa + 2 ^ (P.n + 3))) ∧
      ¬ (P.mc ≤ P.wa ∧ P.wa < P.mc + 2 ^ P.lmc) ∧ ¬ (P.wa ≤ P.mc ∧ P.mc < P.wa + 2 ^ (P.n + 3))
    omega
  · change ¬ (P.mc ≤ ρ ∧ ρ < P.mc + 2 ^ P.lmc) at hρ
    rw [hg ρ i hi, cells]
    by_cases w1 : P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2)
    · rw [if_pos w1]
      cases i
      · exact (if_pos ⟨rfl, w1⟩).symm
      · rw [if_neg fun c => Nat.succ_ne_zero _ c.1, if_neg fun c => Nat.succ_ne_zero _ c.1,
          if_neg fun c => Nat.succ_ne_zero _ c.1]; rfl
    · rw [if_neg w1]
      refine Eq.trans ?_ (if_neg fun c => w1 c.2).symm
      by_cases w2 : P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n
      · rw [if_pos w2]
        cases i
        · exact (if_pos ⟨rfl, hout.2 (by omega), w2⟩).symm
        · rw [if_neg fun c => Nat.succ_ne_zero _ c.1, if_neg fun c => Nat.succ_ne_zero _ c.1]; rfl
      · rw [if_neg w2]
        refine Eq.trans ?_ (if_neg fun c => w2 c.2.2).symm
        by_cases w3 : P.wa ≤ ρ ∧ ρ < P.wa + 2 ^ (P.n + 3)
        · rw [if_pos w3]
          cases i
          · exact (if_pos ⟨rfl, w3⟩).symm
          · exact (if_neg fun c => Nat.succ_ne_zero _ c.1).symm
        · rw [if_neg w3, if_neg (by omega)]
          exact (if_neg fun c => w3 c.2).symm
  · rw [hg ρ i hi]
    rcases hρ with h | rfl
    · rw [cells_nil (Or.inl (h.trans_le e4)) (Or.inl (h.trans_le e5)) (Or.inl (h.trans_le e8))
        (Or.inl (h.trans_le e3))]; rfl
    · change (P.cells P.one)[i]? = none
      rw [e7]; rfl
  · change (P.cells (i / 32))[i % 32]? = some c at h
    rcases lt_or_ge (i / 32) (2 ^ P.lr) with q | q
    · exact of_decide_eq_true (List.all_eq_true.1 (hr _ q) c (List.mem_of_getElem? h))
    · rw [cells_nil (Or.inr (hb'.1.2.trans q)) (Or.inr (hb'.2.1.2.trans q))
        (Or.inr (hb'.2.2.1.2.trans q)) (Or.inr (e2.trans (hb'.2.2.2.2.1.2.trans q)))] at h
      exact absurd h (by simp)
  · have := alpha_lt (hcell (i / 16)) h
    rwa [show P.le + 6 = 3 + P.le + 2 + 1 by omega] at this
  · have k1 : 2 ^ P.lm * (2 ^ (P.lr - P.lm + 1) + 8) ≤
        2 ^ (P.lm + Nat.clog 2 (2 ^ (P.lr - P.lm + 1) + 8)) := by
      rw [pow_add 2 P.lm]
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _)
    have := beta_lt a12 (hcell (i / 16)) h
    exact ⟨this.1.trans_le k1, this.2⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi'
    exact mono i' d hi
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact (last i hi).trans (f4 z hz).1
  · simpa [Tabs.rm, tabs, List.map_map, Function.comp_def] using f3
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact (f4 z hz).2

end Packed

end Aggregate.Iop.Inner.Any.Pin
