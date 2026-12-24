import Aggregate.Circuit.Statement.Fidelity.Context
/-! # Outer circuit: the climb of shards and the placing of bitmaps

This module defines the values of the inner hash as the outer circuit computes them (`call`, `chain`, `hashK`), the
climb of a shard descriptor to `top` (`Climbs`) and the shard selector `sel`.
`Climbs` is the climb of item 2 of the outer relation in section 8 of specs/moraine-two-layer.md,
with the inner hash of section 2 of specs/aggregate-proof-system.md.
The module proves that words which meet the rows recorded by `hashIn`
give the digest `hashK` of the absorbed words under the statement's salt
(`spec_hashIn`), that the rows of `climb` force `Climbs`
for digits that are 0 or 1 (`spec_climb`),
and that the rows of `placed` multiply each bitmap word
by `sel` when the digits are variables
(`spec_placed`). -/

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] (X : Model K R)

/-- The output columns of one call of the permutation `X.U`, on a block `m` of at most 16 words. Inputs 0 to 15 take the
words of `m`, with zeros past its end. Inputs 16 to 23 take `cap 0` to `cap 7`, and all later inputs are zero. -/
def call (m : List K) (cap : ℕ → K) : ℕ → K :=
  X.U fun i => if i < 16 then m.getD i 0 else if i < 24 then cap (i - 16) else 0

/-- The output columns of the last of n + 1 chained calls of the permutation on the word list `m`. Each call absorbs the
next 16 words of `m`. It takes as its capacity words the output columns 56 to 63 of the call before it, and the first
call takes `cap`. -/
def chain : ℕ → List K → (ℕ → K) → ℕ → K
  | 0, m, cap => call X m cap
  | n + 1, m, cap => chain n (m.drop 16) fun l => call X (m.take 16) cap (56 + l)

/-- Word `i` of the inner hash Hash(m, dom, 0), under the salt words `salt 0` to `salt 6`, for i < 7. The initial state
has the salt in lanes 17 to 22 and 24, and `dom * 2^16 + m.length * 2^40` in lane 23. The value is output column `49 +
i` of the last of ((m.length - 1) / 16) + 1 calls of the permutation, as `chain` runs them. -/
def hashK (salt : ℕ → K) (dom : ℕ) (m : List K) (i : ℕ) : K :=
  chain X ((m.length - 1) / 16) m (fun l => if l < 6 then salt l else
    if l = 6 then X.wd (dom * 2 ^ 16 + m.length * 2 ^ 40) else salt 6) (49 + i)

open Classical in
/-- `Climbs` says that the digest `cur` climbs to `top` along a list of digits and a list of child pairs. At each step the
pair `k` has 14 words, `cur` equals words 7 to 13 of `k` if the digit is 1 and words 0 to 6 otherwise, and the climb
goes on from `hashK X salt 0x1e k`. With both lists empty, `cur` must equal `top` on seven words, and lists of
different lengths make it false. -/
def Climbs (salt top : ℕ → K) : (ℕ → K) → List K → List (List K) → Prop
  | cur, [], [] => ∀ i < 7, cur i = top i
  | cur, d :: ds, k :: ks => k.length = 14 ∧
      (∀ i < 7, cur i = if d = 1 then k.getD (7 + i) 0 else k.getD i 0) ∧
      Climbs salt top (hashK X salt 0x1e k) ds ks
  | _, _, _ => False

/-- The product, over the digits d_0, d_1, ... of the list, of d_j + (bit l + j of `u`) + 1, where `l` is the last
argument; the empty list gives 1. In characteristic 2 and for digits that are 0 or 1, the value is 1 if each d_j
equals bit l + j of `u`, and 0 otherwise. -/
def sel (u : ℕ) : List K → ℕ → K
  | [], _ => 1
  | d :: ds, l => (d + (if u.testBit l then 1 else 0) + 1) * sel u ds (l + 1)

variable (σ : ℕ → K)

variable {X σ}

theorem vk_var (v : ℕ) : vk σ (var X.O v) = σ v := vk_eq (ev_var v)
theorem vk_nil : vk σ ([] : Lc R) = 0 := vk_eq (by simp)

theorem getD_vk (m : List (Lc R)) (i : ℕ) : (m.map (vk σ)).getD i 0 = vk σ (m.getD i []) := by
  rw [← vk_nil (σ := σ) (R := R), List.getD_map]

theorem spec_openUnit : Spec X σ (openUnit (R := R)) (UnitRel X σ) :=
  fun _ g => ⟨⟨g.ok, g.one, g.plain, g.grp, g.lin, g.pend,
    fun n hn => g.ran n (List.mem_cons_of_mem _ hn), g.ands⟩, g.ran _ List.mem_cons_self⟩

theorem spec_unitA (m : List (Option (Lc R))) (cap : ℕ → Lc R) : Spec X σ (unitA X.O m cap) fun id =>
    (∀ i < 16, algebraMap K R (σ (unitCol id i)) = ev σ ((absorbed X.O id m).getD i [])) ∧
    ∀ c, 49 ≤ c → c < 64 → σ (unitCol id c) =
      call X ((absorbed X.O id m).map (vk σ)) (fun l => vk σ (cap l)) c := by
  refine spec_openUnit.bind fun id => (spec_seq _ _ _ fun g _ => spec_linRow _).bind fun _ =>
    (spec_seq _ _ _ fun g _ => spec_linRow _).bind fun _ => .pure fun _ h2 h1 hu => ?_
  have h1 := forall_of h1
  have h2 := forall_of h2
  have rate : ∀ i < 16, algebraMap K R (σ (unitCol id i)) = ev σ ((absorbed X.O id m).getD i []) := by
    intro i hi
    have h : ∀ a, tie X.O id m i = some a → ev σ a = 0 := fun a ha =>
      h2 (i / 4) (by simp; omega) a (List.mem_map.2 ⟨i % 4, by simp; omega, by
        rw [show 4 * (i / 4) + i % 4 = i by omega, ha]⟩)
    unfold tie at h
    rcases hm : m[i]? with _ | _ | v
    · have := h _ (by rw [hm])
      rw [ev_var] at this
      simp [absorbed, hm, this]
    · simp [absorbed, hm]
    · have := h _ (by rw [hm])
      rw [ev_add, ev_var] at this
      simp only [absorbed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, hm,
        Option.map_some, Option.getD_some]
      linear_combination this - ev σ v * X.two
  refine ⟨rate, fun c h49 h64 => ?_⟩
  rw [hu c h49 h64, call]
  congr 1
  funext i
  by_cases hi : i < 16
  · rw [if_pos (by omega), if_pos hi, getD_vk, vk_eq (rate i hi).symm]
  by_cases hj : i < 24
  · rw [if_pos hj, if_neg hi, if_pos hj]
    have := h1 ((i - 16) / 4) (by simp; omega) _ (List.mem_map.2 ⟨(i - 16) % 4, by simp; omega, rfl⟩)
    rw [show 4 * ((i - 16) / 4) + (i - 16) % 4 = i - 16 by omega, show 16 + (i - 16) = i by omega,
      ev_add, ev_var] at this
    exact (vk_eq (by linear_combination this - algebraMap K R (σ (unitCol id i)) * X.two)).symm
  · simp [hi, hj]

theorem absorbed_fix (id : ℕ) (m : List (Option (Lc R))) :
    List.Forall₂ (fun x a => ∀ v, x = some v → a = v) m (absorbed X.O id m) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [absorbed], fun i _ _ v hv => ?_⟩
  simp only [List.get_eq_getElem] at hv
  simp [absorbed, hv]

theorem chain_congr (n : ℕ) (m : List K) (a b : ℕ → K) (h : ∀ l < 8, a l = b l) :
    chain X n m a = chain X n m b := by
  have e : ∀ m, call X m a = call X m b := fun m => by
    unfold call; congr 1; funext i
    split_ifs
    · rfl
    · exact h _ (by omega)
    · rfl
  cases n <;> simp only [chain, e]

theorem spec_flushIf (b : Bool) : Spec X σ (flushIf X.O b) fun _ => True := by
  unfold flushIf
  split_ifs
  · exact spec_flush
  · exact .pure fun _ => trivial

theorem spec_calls (loop : Bool) (n : ℕ) (m : List (Option (Lc R))) (cap : ℕ → Lc R)
    (hn : 16 * n ≤ m.length) : Spec X σ (calls X.O loop n m cap) fun r =>
    List.Forall₂ (fun x a => ∀ v, x = some v → a = v) m r.1 ∧
    (n = 0 → ∀ i < 16, ev σ (r.1.getD i []) = algebraMap K R (vk σ (r.1.getD i []))) ∧
    ∀ c, 49 ≤ c → c < 64 →
      σ (unitCol r.2 c) = chain X n (r.1.map (vk σ)) (fun l => vk σ (cap l)) c := by
  induction n generalizing m cap with
  | zero =>
    unfold calls
    exact (spec_flushIf _).bind fun _ => (spec_unitA m cap).bind fun id => (spec_flushIf _).bind fun _ =>
      .pure fun _ _ h _ =>
        ⟨absorbed_fix id m, fun _ i hi => by rw [vk_eq (h.1 i hi).symm, h.1 i hi], h.2⟩
  | succ n ih =>
    unfold calls
    refine spec_flush.bind fun _ => (spec_unitA _ cap).bind fun id =>
      (ih (m.drop 16) _ (by simp; omega)).bind fun r => .pure fun _ hr hu _ => ⟨?_, by simp, ?_⟩
    · have := List.rel_append (absorbed_fix (X := X) id (m.take 16)) hr.1
      simpa only [List.take_append_drop] using this
    · intro c h1 h2
      have hl : ((absorbed X.O id (m.take 16)).map (vk σ)).length = 16 := by simp [absorbed]; omega
      rw [hr.2.2 c h1 h2, chain, List.map_append, List.drop_left' hl, List.take_left' hl]
      refine congrFun (chain_congr _ _ _ _ fun l hl => ?_) c
      rw [vk_var, hu.2 _ (by omega) (by omega)]

theorem spec_hashIn (dom : ℕ) (m : List (Option (Lc R))) :
    Spec X σ (hashIn X.O (salt X.O) dom m) fun r =>
    List.Forall₂ (fun x a => ∀ v, x = some v → a = v) m r.1 ∧
    (m.length ≤ 16 → ∀ i < 16, ev σ (r.1.getD i []) = algebraMap K R (vk σ (r.1.getD i []))) ∧
    ∀ i < 7, ev σ (r.2 i) =
      algebraMap K R (hashK X (fun i => σ (stmt (16 + i))) dom (r.1.map (vk σ)) i) := by
  refine (spec_calls _ _ m _ (by omega)).bind fun r => .pure fun h1 h =>
    ⟨h.1, fun hm => h.2.1 (by omega), fun i hi => ?_⟩
  rw [ev_var, h.2.2 _ (by omega) (by omega), hashK, List.length_map, ← h.1.length_eq]
  congr 2
  funext l
  unfold firstCap
  split_ifs
  · exact vk_var _
  · exact vk_eq (ev_const h1 _)
  · exact vk_var _

theorem spec_climb (ds : List (Lc R)) (cur : ℕ → Lc R) :
    Spec X σ (climb X.O (salt X.O) ds cur) fun r => ∀ c top : ℕ → K,
      (∀ d ∈ ds, ev σ d * ev σ d = ev σ d) → (∀ i < 7, ev σ (cur i) = algebraMap K R (c i)) →
      (∀ i < 7, ev σ (r.2 i) = algebraMap K R (top i)) →
      Climbs X (fun i => σ (stmt (16 + i))) top c (ds.map (vk σ)) (r.1.map (·.map (vk σ))) := by
  induction ds generalizing cur with
  | nil =>
    exact .pure fun _ c top _ h1 h2 i hi =>
      (algebraMap K R).injective (by rw [← h1 i hi, ← h2 i hi])
  | cons d ds ih =>
    refine (spec_hashIn _ _).bind fun h => (spec_seq _ _ _ fun i _ => spec_group _ _).bind fun _ =>
      (ih h.2).bind fun r => .pure fun h1 hr hg hh c top hb hc ht =>
        ⟨by simpa using hh.1.length_eq.symm, fun i hi => ?_,
          hr _ top (fun e he => hb e (List.mem_cons_of_mem _ he)) hh.2.2 ht⟩
    have g := forall_of hg i (by simpa using hi)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_add, ev_const h1, X.one,
      map_one, hc i hi, hh.2.1 (by simp) i (by omega), hh.2.1 (by simp) (7 + i) (by omega)] at g
    have hd := hb d List.mem_cons_self
    rw [getD_vk, getD_vk]
    apply (algebraMap K R).injective
    rcases mul_eq_zero.1 (show ev σ d * (ev σ d - 1) = 0 by linear_combination hd) with e | e
    · rw [vk_eq (k := 0) (by simpa using e), if_neg zero_ne_one, ← g, e]; ring
    · have e' : ev σ d = 1 := by linear_combination e
      rw [vk_eq (k := 1) (by simpa using e'), if_pos rfl, ← g, e']
      linear_combination (algebraMap K R (vk σ (h.1.getD i []))) * X.two

theorem ev_side (h1 : σ (stmt 0) = 1) {d : Lc R} (hd : ∃ v, d = var X.O v) (b : Bool) :
    ev σ (side X.O d b) = algebraMap K R (vk σ d + (if b then 1 else 0) + 1) := by
  obtain ⟨v, rfl⟩ := hd
  cases b
  · simp [side, ev_add, ev_const h1, X.one, vk_var]
  · simp only [side, if_true, ev_var, vk_var, map_add, map_one]; linear_combination -X.two

theorem spec_own (u : ℕ) (ds : List (Lc R)) (l : ℕ) (p : Lc R) : Spec X σ (own X.O u ds l p) fun r =>
    (∀ d ∈ ds, ∃ v, d = var X.O v) → ev σ r = ev σ p * algebraMap K R (sel u (ds.map (vk σ)) l) := by
  induction ds generalizing l p with
  | nil => exact .pure fun _ _ => by simp [sel]
  | cons d ds ih =>
    exact (spec_mulKK _ _).bind fun q => (ih _ q).mono fun r h1 hr hq hv => by
      rw [hr fun e he => hv e (List.mem_cons_of_mem _ he), hq, ev_side h1 (hv d List.mem_cons_self),
        List.map_cons, sel, map_mul, mul_assoc]

theorem getD_rel {α β} {P : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ P a b)
    {x y} (h0 : P x y) (i : ℕ) : P (a.getD i x) (b.getD i y) := by
  induction h generalizing i with
  | nil => simpa using h0
  | cons hh _ ih => cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, hh, ih]

theorem spec_placed (ds bits : List (Lc R)) (u : ℕ) : Spec X σ (placed X.O ds bits u) fun p =>
    (∀ d ∈ ds, ∃ v, d = var X.O v) → ∀ i, ev σ (p.getD i []) =
      algebraMap K R (sel u (ds.map (vk σ)) 0) * ev σ (bits.getD i []) := by
  cases ds with
  | nil => exact .pure fun _ _ i => by simp [sel]
  | cons d r =>
    refine (spec_own u r 1 _).bind fun s => (spec_seq _ _ _ fun x _ => spec_mulKK s x).mono
      fun p h1 hp hs hv i => ?_
    rw [getD_rel hp (x := []) (y := []) (by simp) i, hs fun e he => hv e (List.mem_cons_of_mem _ he),
      ev_side h1 (hv d List.mem_cons_self), List.map_cons, sel, map_mul]

theorem forall_right {ι α : Type} {P : α → Prop} {l : List ι} {r : List α}
    (h : List.Forall₂ (fun _ a => P a) l r) : ∀ a ∈ r, P a := by
  induction h with
  | nil => simp
  | cons a _ ih => simpa using ⟨a, ih⟩

end Aggregate.Iop.Fidelity
