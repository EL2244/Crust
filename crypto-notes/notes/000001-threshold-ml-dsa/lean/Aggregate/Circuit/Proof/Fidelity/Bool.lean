import Aggregate.Circuit.Proof.Fidelity.BoolClose
import Aggregate.Circuit.Proof.Fidelity.BoolPins
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.WalkLaws
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree

section
variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E] [Fintype E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K E} {y : R}

theorem t_finish (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y) (n lr0 : ℕ)
    (ev0 ev1 : List (Lc R) → List (Lc R) → Fidelity.M R (Lc R))
    (h0 : ∀ ps pj, Spec X σ (ev0 ps pj) fun _ => True) (h1 : ∀ ps pj, Spec X σ (ev1 ps pj) fun _ => True)
    (l0 l1 : Link R) (tau p1w : List (Lc R)) (value count : Lc R) (pub : Option (List (Lc R))) :
    SpecT X σ (finish X.O lb C n ev0 ev1 l0 l1 tau p1w value count pub) fun m c m' =>
      c.zo.length = n ∧ c.pt.length = 19 ∧ c.zc.length = 20 ∧ c.mv.isSome = pub.isNone ∧
      ∀ (l₀ l₁ : Inner.Link E) (p₁ : ℕ → E), Has φ σ l0.tau n l₀.pl → Has φ σ l1.tau n l₁.pl →
        Has φ σ tau n p₁ → l₀.val = Walk.val φ σ l0.value → l₁.val = Walk.val φ σ l1.value →
        l0.base = 7168 → l1.base = 7168 → l0.logLen = 10 → l1.logLen = 9 →
        Extends X φ σ 10 ev0 l₀ → Extends X φ σ 9 ev1 l₁ → Has φ σ p1w 13 (drop n p₁) →
        Holds X σ count B.s → Messages X φ σ B n pub c → ∃ zo, Has φ σ c.zo n zo ∧
        Runs X (B.boolean n lr0 l₀ l₁ p₁ (Walk.val φ σ value)) (steps X φ n) m
          (⟨drop lr0 (vals φ σ c.pt), drop 13 (vals φ σ c.pt),
            fun k => if k < n then zo k else vals φ σ c.pt (k - n), Walk.val φ σ c.v⟩,
          ⟨0, vals φ σ c.zc, fun k => if k < 6 then vals φ σ c.pt (13 + k) else
            if k < 19 then vals φ σ c.pt (k - 6) else Walk.val φ σ c.lam, Walk.val φ σ c.value⟩) m' := by
  refine monoT (bindT (t_links L Transcript.steps l0 l1) fun _ =>
    bindT (t_zerocheck Transcript.steps L F hy n lr0 l0 l1 tau value) fun Z =>
      t_closing Transcript.steps L F hy n lr0 ev0 ev1 h0 h1 l0 l1 p1w count pub Z) ?_
  rintro - m c m' ⟨_, m1, hs, Z, m2, ⟨lz, hz⟩, e, lp, lc, sm, hc⟩
  refine ⟨e ▸ lz, lp, lc, sm, fun l₀ l₁ p₁ a0 a1 a2 v0 v1 b0 b1 n0 n1 e0 e1 hq hn hM => ?_⟩
  obtain ⟨z, rt, zo, zt, zy, hZ, hk⟩ := hz l₀ l₁ p₁ a0 a1 a2 v0 v1
  rw [a0.1, a1.1, ← two_mul] at hs
  exact ⟨zo, e ▸ hZ.zo, hs.runs (hk _ _ (hc l₀ l₁ _ z rt zo zt zy hZ b0 b1 n0 n1 e0 e1 hq hn hM))⟩

variable [Fintype K]

theorem follows_rounds (N : Named X φ) {M A : Type} (w : ℕ) (parse : (ℕ → E) → M)
    (step : ℕ → A → M → E → A) (ks : List ℕ) (st : A × (ℕ → E)) :
    Follows (boolRounds step ks st) (roundSteps X φ w parse ks.length) := by
  induction ks generalizing st with
  | nil => exact .ret _
  | cons k ks ih =>
    rw [List.length_cons, roundSteps_succ]
    exact .msgE fun _ => .drawE N.lawU_first fun _ => ih _

theorem follows_of (N : Named X φ) {M A : Type} (w : ℕ) (parse : (ℕ → E) → M)
    {step : ℕ → A → M → E → A} {ks : List ℕ} {st : A × (ℕ → E)} {n : ℕ} (h : ks.length = n) :
    Follows (boolRounds step ks st) (roundSteps X φ w parse n) := h ▸ follows_rounds N w parse step ks st

theorem follows_chk {S : Type} {b : Prop} {_ : Decidable b} {p : Prot S} {ss : List (Step K)}
    (h : Follows p ss) : Follows (check b p) ss := .check b fun _ => h

end

theorem half_steps : HalfStepsStmt := by
  intro K R E _ _ _ _ _ _ _ X φ N B n lr0 l₀ l₁ p₁ v₁
  have four : LawU (4 * 4) fun ws : List K => headed (elems X φ ws) :=
    (N.lawU_vec 4).map (Fin.consEquiv fun _ : Fin 4 => E).symm
  refine .skip _ (.drawE (N.lawU_vec _) fun _ => .msg _ _ fun _ => .drawE four fun _ =>
    .bind (follows_of N _ _ (by simp)) fun _ => .msgE fun _ => follows_chk <|
    .bind (follows_of N _ _ (by simp)) fun _ => .bind (follows_of N _ _ (by simp)) fun _ =>
    .msgE fun _ => follows_chk ?_)
  exact .drawE (N.lawU_vec _) fun _ => .bind (follows_of N _ _ (by simp)) fun _ => .msgE fun _ =>
    follows_chk <| .bind (follows_of N _ _ (by simp)) fun _ => .msgE fun _ => follows_chk <|
    .drawE N.lawU_first fun _ => .ret _

section
variable {R : Type} [Field R] [Algebra Fields.K R] {X : Model Fields.K R}
  {φ : R →ₐ[Fields.K] E4} {σ : ℕ → Fields.K}

theorem has_iff {l : List (Lc R)} {n : ℕ} {f : ℕ → E4} : Top.Vals φ σ l n f ↔ Has φ σ l n f :=
  and_congr_right fun _ => forall₂_congr fun _ _ => eq_comm

theorem extends_of {n k : ℕ} {a : Top.Link R} {w l} (h : Top.IsLink X φ σ n k a w l) :
    Extends X φ σ k w l := fun ps pj hl =>
  (h.2.2.2.2 ps pj hl).mono fun _ _ e s j hs hj => e s j (has_iff.2 hs) (has_iff.2 hj)

end

theorem half_sound : HalfStmt := by
  intro R P G _ _ X lb φ σ Y Z each T hr hk hm hY
  have F := fits_words X T.word Z
  have hy : φ (X.O.y 1) = Z.bool8.Y := by rw [T.limb 1 (by norm_num), pow_one]; rfl
  have other : ∀ (links : List (Top.Link R)) s cnt w Φ, (∀ a b, links ≠ [a, b]) →
      SpecT X σ (boolean X.O lb (words X.O) Z.pins.n Z.pins.lr0 each s links cnt w) Φ := by
    intro links s cnt w Φ h
    unfold boolean
    split
    · exact absurd rfl (h _ _)
    · exact monoT (bindT (liftT (spec_need false)) fun _ => pureT _) fun _ _ _ _ ⟨_, _, ⟨h, _⟩, _⟩ =>
        absurd h (by simp)
  have two := fun (s : Top.Session R) a b cnt (w : ℕ → _ → _ → Fidelity.M R (Lc R))
      (hw : ∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) =>
    bindT (liftT (spec_need (X := X) (σ := σ) (a.tau.length == Z.pins.n && b.tau.length == Z.pins.n &&
      s.bind.tau.length == Z.pins.n && s.bind.pJ.length == 13))) fun _ =>
    bindT (t_finish T.laws F hy Z.pins.n Z.pins.lr0 (w 0) (w 1) (hw 0) (hw 1) (ofTop a) (ofTop b)
      s.bind.tau s.bind.pJ s.bind.value cnt (if each then none else some s.pub)) fun c =>
    pureT (⟨⟨.eq ((c.pt.take 13).drop Z.pins.lr0), .eq (c.pt.drop 13), c.zo ++ c.pt.take Z.pins.lr0, c.v⟩,
      ⟨c.zc, c.pt, c.lam, c.value⟩, c.mv.map fun v => ⟨c.zo, c.zc, v⟩⟩ : Top.Closed R)
  have msg : ∀ s links cnt w, (∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) →
      SpecT X σ (Y.boolean s links cnt w) fun _ r _ => r.message.isSome = each ∧
        ∀ a ∈ r.message, a.slot.length = Z.pins.n ∧ a.row.length = 20 ∧ a.row = r.table.row := by
    intro s links cnt w hw
    rw [hY]
    by_cases h : ∃ a b, links = [a, b]
    · obtain ⟨a, b, rfl⟩ := h
      refine monoT (two s a b cnt w hw) ?_
      rintro - m _ _ ⟨_, _, -, c, _, ⟨lz, -, lc, sm, -⟩, rfl, rfl⟩
      refine ⟨by cases each <;> simpa using sm, fun x hx => ?_⟩
      obtain ⟨v, -, rfl⟩ := Option.mem_map.1 hx
      exact ⟨lz, lc, rfl⟩
    · exact other links s cnt w _ fun a b e => h ⟨a, b, e⟩
  refine ⟨?_, fun he s links cnt w hw => monoT (msg s links cnt w hw) fun _ _ r _ h => ?_,
    fun s links cnt w hw => monoT (msg s links cnt w hw) fun _ _ _ _ h => h.1⟩
  swap
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h.1.trans he)
    exact ⟨a, ha, h.2 a ha⟩
  rw [Top.BooleanOk, hY]
  intro s links cnt w hw
  by_cases h : ∃ a b, links = [a, b]
  swap
  · exact other links s cnt w _ fun a b e => h ⟨a, b, e⟩
  obtain ⟨a, b, rfl⟩ := h
  refine monoT (two s a b cnt w hw) ?_
  rintro - m _ _ ⟨_, _, ⟨-, rfl⟩, c, _, ⟨lz, lp, lc, sm, hc⟩, rfl, rfl⟩ a' b' l₀ l₁ p₁ e i0 i1 lt hp hs hM
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using e
  rw [has_iff] at hp
  have lj : s.bind.pJ.length = 13 := by have := hp.1; rw [List.length_append, lt] at this; omega
  have hM' : Messages X φ σ Z.bool8 Z.pins.n (if each then none else some s.pub) c := by
    cases hv : c.mv with
    | none =>
      rw [hv] at hM sm
      obtain ⟨u, hu, hz⟩ := hM
      refine ⟨by simp [hv], fun ws hws => ?_⟩
      obtain rfl : s.pub = ws := by
        cases each
        · exact Option.some.inj hws
        · exact absurd sm (by simp)
      exact ⟨hu.1, u, fun i hi => ⟨(u i).isLt, by rw [hu.2 i hi, T.word _ (u i).isLt]⟩, hz⟩
    | some v =>
      rw [hv] at hM sm
      obtain ⟨zo, zc, h1, h2, h3⟩ := hM
      refine ⟨fun x hx => ?_, fun ws hws => ?_⟩
      swap
      · cases each
        · exact absurd sm (by simp)
        · exact absurd hws (by simp)
      obtain rfl : v = x := by simpa [hv] using hx
      refine h3.trans (sum_congr rfl fun j _ => ?_)
      rw [eqv_ext (has_iff.1 h1).2, msgAt_congr _ (has_iff.1 h2).2]
      rfl
  obtain ⟨zo, hzo, run⟩ := hc l₀ l₁ p₁ (has_iff.1 i0.1) (has_iff.1 i1.1)
    ⟨lt, fun k hk => (vals_left (by omega)).symm.trans (hp.2 k (by omega))⟩ i0.2.2.2.1 i1.2.2.2.1
    i0.2.1 i1.2.1 i0.2.2.1 i1.2.2.1 (extends_of i0) (extends_of i1)
    ⟨lj, fun k hk => (vals_right s.bind.tau _ k).symm.trans (by rw [lt]; exact hp.2 _ (by omega))⟩ hs hM'
  have cut : ∀ {k i : ℕ} (l : List (Lc R)), i < k → vals φ σ (l.take k) i = vals φ σ l i :=
    fun _ h => congrArg φ (evs_take h)
  have rest : ∀ (l : List (Lc R)) (k i : ℕ), vals φ σ (l.drop k) i = vals φ σ l (k + i) :=
    fun _ _ _ => congrArg φ (evs_drop _ _ _)
  refine ⟨_, run, ⟨⟨_, rfl, has_iff.2 ⟨by simp [lp, hk], fun i hi => ?_⟩⟩,
    ⟨_, rfl, has_iff.2 ⟨by simp [lp], fun i _ => rest _ _ _⟩⟩,
    has_iff.2 ⟨by simp [lz, lp, hm]; omega, fun i hi => ?_⟩, rfl⟩,
    ⟨rfl, has_iff.2 ⟨lc, fun _ _ => rfl⟩, lp, has_iff.2 ⟨by simp [lp], fun i hi => ?_⟩, rfl⟩,
    fun x hx => ?_⟩
  · exact (rest _ _ _).trans (cut _ (by omega))
  · show vals φ σ (c.zo ++ c.pt.take Z.pins.lr0) i = if i < Z.pins.n then _ else _
    split_ifs with h
    · exact (vals_left (by omega)).trans (hzo.2 i h)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [Nat.add_sub_cancel_left, ← lz, vals_right]
      exact cut _ (by omega)
  · show vals φ σ (c.pt.drop 13 ++ c.pt.take 13 ++ [c.lam]) i = if i < 6 then _ else if i < 19 then _ else _
    have l6 : (c.pt.drop 13).length = 6 := by simp [lp]
    have l19 : (c.pt.drop 13 ++ c.pt.take 13).length = 19 := by simp [lp]
    split_ifs with h h'
    · exact (vals_left (by omega)).trans ((vals_left (by omega)).trans (rest _ _ _))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [vals_left (by omega), Nat.add_sub_cancel_left, ← l6, vals_right]
      exact cut _ (by omega)
    · obtain rfl : i = 19 := by omega
      have := vals_right (φ := φ) (σ := σ) (c.pt.drop 13 ++ c.pt.take 13) [c.lam] 0
      rwa [l19] at this
  · obtain ⟨v, -, rfl⟩ := Option.mem_map.1 hx
    exact ⟨by simp [← lz], rfl⟩

end Aggregate.Iop.Fidelity.BoolHalf
