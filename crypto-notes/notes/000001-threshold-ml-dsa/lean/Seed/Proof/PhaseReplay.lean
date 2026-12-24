import Seed.Proof.PhaseInv
import Seed.Proof.Dealing.Basic
/-! # The replay step by step, and true dealings -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase
open Classical Finset Seed.Uq
variable {F : Type} [Field F]

section Machine
variable {τ : Types} (q : Plan F τ) (H : Tables F τ) (m : Member F τ) (sd : F → Option τ.Bs)
  (two : Finset F)
def firstCmp : Found F :=
  compare q m .join (.name (nameOf q m)) fun j => (sd j).map fun s => .join (keyPair q H (nameOf q m) j s).1
def badJoins : Finset F := {j ∈ active q m | ∃ c u, m.seen .join j = some (c, .malformed .join u)}
def stage0 : Found F := (m.twice ∪ two ∪ badJoins q m ∪ (firstCmp q H m sd).1, (firstCmp q H m sd).2)
def stage1 : Found F := compare q m .deal (.run (runOf q m)) fun i => (trueDeal q H m sd i).map .deal
def stage3 : Found F :=
  compare q m .spread (.counted (recorded q m)) fun j => some (.spread fun r => q.slice (trueSlices q H m sd j r))
def WholeTrue : Prop := ∀ j ∈ active q m, ∀ i ∈ active q m, (trueShare q H m sd j i).isSome
theorem replay_cases :
    (replay q H m sd two = stage0 q H m sd two ∧ (stage0 q H m sd two ≠ (∅, ∅, ∅) ∨ m.joins = none)) ∨
    (m.joins ≠ none ∧ stage0 q H m sd two = (∅, ∅, ∅) ∧
      ((replay q H m sd two = stage1 q H m sd ∧ stage1 q H m sd ≠ (∅, ∅, ∅)) ∨
      (stage1 q H m sd = (∅, ∅, ∅) ∧ ((replay q H m sd two = statements q H m sd ∧
        (statements q H m sd ≠ (∅, ∅, ∅) ∨ ¬ WholeTrue q H m sd)) ∨
        (statements q H m sd = (∅, ∅, ∅) ∧ WholeTrue q H m sd ∧
          ((replay q H m sd two = stage3 q H m sd ∧ stage3 q H m sd ≠ (∅, ∅, ∅)) ∨
            (stage3 q H m sd = (∅, ∅, ∅) ∧ replay q H m sd two = results q H m sd))))))) := by
  have e : replay q H m sd two = (([stage0 q H m sd two] ++ if m.joins = none then [] else
      [stage1 q H m sd, statements q H m sd] ++ if ¬ WholeTrue q H m sd then [] else
        [stage3 q H m sd, results q H m sd]).find? (· ≠ (∅, ∅, ∅))).getD (∅, ∅, ∅) := by
    unfold replay
    dsimp only
    by_cases hw : WholeTrue q H m sd
    · rw [if_neg (c := ¬ WholeTrue q H m sd) (not_not.2 hw), if_neg (c := ¬ ∀ j ∈ active q m, ∀ i ∈ active q m,
        (trueShare q H m sd j i).isSome = true) (not_not.2 hw)]
      rfl
    · rw [if_pos (c := ¬ WholeTrue q H m sd) hw, if_pos (c := ¬ ∀ j ∈ active q m, ∀ i ∈ active q m,
        (trueShare q H m sd j i).isSome = true) hw]
      rfl
  rw [e]
  generalize stage0 q H m sd two = a, stage1 q H m sd = b, statements q H m sd = c, stage3 q H m sd = d,
    results q H m sd = g
  by_cases h0 : a = (∅, ∅, ∅) <;> by_cases hj : m.joins = none <;> by_cases h1 : b = (∅, ∅, ∅) <;>
    by_cases h2 : c = (∅, ∅, ∅) <;> by_cases hw : WholeTrue q H m sd <;>
    by_cases h3 : d = (∅, ∅, ∅) <;> by_cases h4 : g = (∅, ∅, ∅) <;> simp [*]
variable {q m}
theorem compare_empty {s c b} (h : compare q m s c b = (∅, ∅, ∅)) {j : F} (hj : j ∈ active q m) :
    ∃ y, m.seen s j = some (c, y) ∧ b j = some y := by
  have h1 := filter_eq_empty_iff.1 (congrArg (·.1) h) hj
  have h2 := filter_eq_empty_iff.1 (congrArg (·.2.1) h) hj
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun a => h2 (.inl a)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun a => h2 (.inr a)
  exact ⟨v, hu.trans (congrArg some (by_contra fun a => h1 ⟨u, hu, v, hv, a⟩)), hv⟩

/-- The body of a post that the member has noted. -/
def Member.body (m : Member F τ) (s : Step) (i : F) : Option (Body F τ) := (m.seen s i).map (·.2)
/-- The step s, up to the results, was read. -/
def Proc (m : Member F τ) (s : Step) : Prop := s.rank ≤ 5 ∧ s.rank < m.rank ∧
  (s = .deal ∨ s = .state → m.joins.isSome) ∧ (s = .spread ∨ s = .gather → m.values.isSome)
variable {H} {e : Env F τ} {n : Member F τ} {x : Step → F → Option (Got F τ)} {s : Step}
  {b : Body F τ} {ps : F → Option (Part F τ)} {sl : F → Option (Slice F τ)} {X : Inbox F τ}
theorem note_now {c t} {i : F} (hi : i ∈ active q m) :
    (note q m X c t).seen t i = (m.seen t i <|> ((under X c).1 t i).map (c, ·.1)) := by
  simp only [note, Function.update_self, if_pos hi]
theorem note_other {c} {t u : Step} (h : u ≠ t) : (note q m X c t).seen u = m.seen u := Function.update_of_ne h _ _
theorem noted_other {u : Step} (h : m.last ≠ some u) : (noted q m X).seen u = m.seen u := by
  unfold noted
  split
  · split_ifs
    · exact note_other fun c => h (c ▸ ‹_›)
    · rfl
  · rfl
/-- After a deadline, late posts add no note. -/
theorem late_timely (ht : q.timely) {c s} : (late q m X c s).seen = m.seen := by
  unfold late
  split_ifs with h
  · funext t i
    by_cases e : t = s
    · subst e
      simp only [note, Function.update_self]
      cases e : m.seen t i with
      | some v => rfl
      | none =>
        change (if _ then _ else _) = none
        split_ifs with hi
        · cases e' : (under X c).1 t i with
          | none => rfl
          | some a => have := h.resolve_left (not_not.2 ht) i hi (by rw [e']; rfl); rw [e] at this; cases this
        · rfl
    · exact congrFun (note_other e) i
  · rfl
theorem Move.proc (h : Move q H e m x n s b ps sl) (ht : q.timely) (hr : Ranks m) {t : Step}
    (hp : Proc { n with last := some s } t) : m.last = some t ∨ (Proc m t ∧ m.last ≠ some t) := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have g1 := hr.fresh; have g4 := hr.spread
  cases h with
  | reveal u hl _ a => cases a.resolve_right (not_not.2 ht); cases t <;> simp_all [Proc, Member.rank, Step.rank]
  | digits u _ _ hl _ a => cases a.resolve_right (not_not.2 ht); cases t <;> simp_all [Proc, Member.rank, Step.rank]
  | deal n hl _ _ hn => subst hn; cases t <;> simp_all [Proc, Member.rank, Step.rank]
  | _ => cases t <;> simp_all [Proc, Member.rank, Step.rank, received]
theorem Move.same (h : Move q H e m x n s b ps sl) : (m.last ≠ some .deal → n.held = m.held ∧ n.shares = m.shares) ∧
    (m.last ≠ some .join → n.joins = m.joins) ∧ (m.last ≠ some .state → n.values = m.values) := by
  cases h with
  | deal n hl _ _ hn => subst hn; simp [hl]
  | _ => simp [*, received]
theorem Move.ofJoin (h : Move q H e m x n s b ps sl) (hl : m.last = some .join) (ht : q.timely) :
    (n = m ∧ ∃ j ∈ active q m, joinsIn q m x j = none) ∨
    (n = { m with joins := some (joinsIn q m x) } ∧ (∀ j ∈ active q m, joinsIn q m x j ≠ none) ∧ s = .deal) := by
  cases h with
  | voidJoin _ a => exact .inl ⟨rfl, a⟩
  | deal n _ a _ hn => exact .inr ⟨hn, a, rfl⟩
  | _ => simp_all
theorem Move.ofNone (h : Move q H e m x n s b ps sl) (hl : m.last = none) : s = .join := by
  cases h <;> simp_all
theorem Move.ofDeal (h : Move q H e m x n s b ps sl) (hl : m.last = some .deal) (ht : q.timely) :
    n = received q H e m x ∧ s = .state := by
  cases h with
  | state => exact ⟨rfl, rfl⟩
  | _ => simp_all
theorem Move.ofState (h : Move q H e m x n s b ps sl) (hl : m.last = some .state) (ht : q.timely) :
    n.values.isSome ∨ (n = m ∧ ¬ AllSaid q m x) := by
  cases h with
  | spread => exact .inl rfl
  | voidState _ a => exact .inr ⟨rfl, a⟩
  | _ => simp_all
theorem Move.toVoid (h : Move q H e m x n s (.decide none) ps sl) :
    (m.last = some .join ∧ ∃ j ∈ active q m, joinsIn q m x j = none) ∨ (m.last = some .state ∧ n.values = m.values) ∨
      (m.last = some .gather ∧ q.decCol none (resultsIn q m x) = none) := by
  generalize hb : Body.decide none = b at h
  cases h with
  | voidJoin a c => exact .inl ⟨a, c⟩
  | voidState a => exact .inr (.inl ⟨a, rfl⟩)
  | voidGather a c => exact .inr (.inr ⟨a, c⟩)
  | _ => cases hb
theorem Move.toState {u} (h : Move q H e m x n s (.state u) ps sl) :
    m.last = some .deal ∧ u = statement q H e m x := by
  generalize hb : Body.state u = b at h
  cases h with
  | state a => cases hb; exact ⟨a, rfl⟩
  | _ => cases hb
theorem Move.toGather {u} (h : Move q H e m x n s (.gather u) ps sl) :
    m.last = some .spread ∧ u = if AllCame q e m x then some (q.read (countedOf q m) (headsIn q m x),
      result (active q m) fun j => (x .spread j).bind (·.2.2)) else none := by
  generalize hb : Body.gather u = b at h
  cases h with
  | gather a => cases hb; exact ⟨a, rfl⟩
  | _ => cases hb
theorem receive_of {i : F} {d u v} (hi : i ∈ active q m) (h : x .deal i = some (.deal d, u, v)) :
    ∃ r, receive q H e m x i = some r ∧ r.1 = d ∧ (q.part u = d.1 e.me → r.2.2 = true) := by
  unfold receive
  rw [if_neg (not_not.2 hi), h]
  dsimp only
  split_ifs with c1 c2
  · exact ⟨_, rfl, rfl, fun _ => rfl⟩
  · exact ⟨_, rfl, rfl, fun _ => rfl⟩
  · exact ⟨_, rfl, rfl, fun a => absurd a c2⟩
theorem receive_of' {i : F} {d u} (hi : i ∈ active q m) (h : x .deal i = some u) (h' : u.1 = .deal d) :
    ∃ r, receive q H e m x i = some r ∧ r.1 = d ∧ (q.part u.2.1 = d.1 e.me → r.2.2 = true) :=
  receive_of hi (v := u.2.2) (by rw [h, ← h'])
end Machine

/-! ## Polynomial functions -/
theorem poly_eval {n : ℕ} {P : Polynomial F} (h : P.natDegree < n) : Poly n fun x => P.eval x :=
  ⟨P.coeff, fun x => by simp [Polynomial.eval_eq_sum_range' h, mul_comm]⟩
theorem _root_.Seed.Uq.Poly.exists {n : ℕ} {g : F → F} (h : Poly (n + 1) g) :
    ∃ P : Polynomial F, P.natDegree ≤ n ∧ ∀ x, g x = P.eval x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ k ∈ range (n + 1), Polynomial.monomial k (c k), Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hk)), fun x => ?_⟩
  simp [hc, Polynomial.eval_finsetSum, mul_comm]
theorem poly_sq {n : ℕ} {g : F → F} (h : Poly (n + 1) g) : Poly (2 * n + 1) fun x => g x ^ 2 := by
  obtain ⟨P, h1, h2⟩ := h.exists
  simpa [h2] using poly_eval (P := P ^ 2) (Nat.lt_succ_of_le (Polynomial.natDegree_pow_le.trans (by omega)))
theorem poly_pi {ι : Type} {n : ℕ} {g : F → ι → F} (h : ∀ i, Poly n (g · i)) : Poly n g := by
  choose c hc using h
  exact ⟨fun k i => c i k, fun x => funext fun i => by simp [hc]⟩
theorem poly_basis (f : ℕ) (l : Fin (f + 1)) : Poly (f + 1) fun x : F => (Dealing.basis f l).eval x := by
  refine poly_eval (Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_))
  refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_add_C _).le
theorem poly_columns {C : Type} {f : ℕ} (M : Fin (f + 1) × C → F) :
    Poly (f + 1) fun (l : F) (c : C) => ∑ t, (Dealing.basis f t).eval l * M (t, c) :=
  poly_pi fun c => Poly.sum _ fun t _ => by simpa only [smul_eq_mul, mul_comm] using (poly_basis f t).smul (M (t, c))
theorem poly_slices {C : Type} {f n : ℕ} {M : F → Fin (f + 1) × C → F} (hM : Poly n M) (l : F) :
    Poly n fun (u : F) (c : C) => ∑ t, (Dealing.basis f t).eval l * M u (t, c) :=
  poly_pi fun c => Poly.sum _ fun t _ => (hM.map (LinearMap.proj (t, c))).smul _
theorem result_poly {τ : Types} {A : Finset F} {u : F → Option (Slice F τ)} {W : F → Slice F τ} (hA : 2 * τ.f < #A)
    (hW : Low (2 * τ.f) W) (h : ∀ j ∈ A, u j = some (W j)) : result A u = some (W 0) := result_eq hA hW h
end Seed.Phase

namespace Seed.Phase.Game
open Core
open Classical Finset Common Seed.Uq
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ : w.State} {r : w.τ.Run} {i j : F}

theorem card_nodes_eq (hw : w.Ok N B η) (hr : RunOk σ r) (hi : i ∈ w.act r.1) (κ : Bool) :
    #(nodes w.plan (w.frameR r) κ i) = degree w.τ κ + 1 := by
  have a := card_act hw hr.2.1
  have b : degree w.τ κ ≤ 2 * f := by
    cases κ
    · change f ≤ _; omega
    · exact le_rfl
  obtain ⟨h1, h2⟩ := hw.streamed (w.act r.1) (degree w.τ κ) i hi (by omega)
  rw [← h2]
  exact card_insert_of_notMem fun c => hw.sizes.2.2.2.1 (mem_sdiff.1 (mem_of_mem_erase (h1 c))).1
theorem poly_sharing (hw : w.Ok N B η) (hr : RunOk σ r) (hi : i ∈ w.act r.1) (s : A.Bs) (κ : Bool) :
    Poly (degree w.τ κ + 1) (sharing w.plan (raw z) (w.frameR r) i s κ) :=
  card_nodes_eq hw hr hi κ ▸ poly_through _ _
/-- A true dealing whose ciphertext decapsulates passes the check, and gives the points of the dealer's polynomials. -/
theorem checked_true (hw : w.Ok N B η) (hr : RunOk σ r) (hi : i ∈ w.act r.1) (hj : j ∈ w.act r.1) (ne : i ≠ j)
    {s sj : A.Bs} (hk : r.2 j = some (w.pair r.1 j sj).1) (ho : w.Opens r i j s sj) :
    (parts w.plan (raw z) (w.frameR r) i s j).bind
      (checked w.plan (raw z) (w.frameR r) i (tdeal z r i s) j sj) = some fun κ => tshare z r i s κ j := by
  have j0 : j ≠ 0 := fun c => hw.sizes.2.2.2.1 (c ▸ (mem_sdiff.1 hj).1)
  obtain ⟨c, hc⟩ : ∃ c, c = w.base.kem.encaps (w.pair r.1 j sj).1 (w.coins r i s j) := ⟨_, rfl⟩
  have ho : w.base.kem.decaps (w.pair r.1 j sj).2 c.1 = c.2 := hc ▸ ho.resolve_left ne
  have cap : capsule w.plan (raw z) (w.frameR r) i s j = some c := by
    unfold capsule
    rw [show (w.frameR r).joins j = some _ from hk, hc]
    rfl
  have st : ∀ κ, streamTo w.plan (raw z) (w.frameR r) i s κ j = z.stream r κ i j c.2 := fun κ => by
    unfold streamTo
    rw [cap]
    rfl
  have pt : ∀ κ, z.stream r κ i j (w.base.kem.decaps (w.pair r.1 j sj).2 c.1) +
      (if j ∈ nodes w.plan (w.frameR r) κ i then none else
        some (sharing w.plan (raw z) (w.frameR r) i s κ j - streamTo w.plan (raw z) (w.frameR r) i s κ j)).getD 0 =
        sharing w.plan (raw z) (w.frameR r) i s κ j := fun κ => by
    rw [ho]
    split_ifs with c
    · rw [Option.getD_none, add_zero, sharing, through_node c, if_neg j0, st]
    · rw [Option.getD_some, st, add_sub_cancel]
  rw [parts, if_pos (show j ∈ (w.frameR r).active.erase i from mem_erase.2 ⟨ne.symm, hj⟩), cap, Option.map_some,
    Option.bind_some, checked]
  refine (if_pos fun κ => ⟨by dsimp only; split_ifs <;> simp [*], ?_⟩).trans
    (congrArg some (funext fun κ => congrArg (·.1) (pt κ)))
  let g := z.weigh r κ i (tdeal z r i s).1
  let φ : Point F w.τ →ₗ[F] Blind F w.τ := LinearMap.snd F _ _ + w.base.check (w.act r.1) κ g ∘ₗ LinearMap.fst F _ _
  refine Eq.trans (b := φ (sharing w.plan (raw z) (w.frameR r) i s κ j)) ?_ (congrArg φ (pt κ).symm)
  rw [← through_poly ((poly_sharing hw hr hi s κ).map φ) (card_nodes_eq hw hr hi κ).ge j]
  refine through_congr (fun x hx => ?_) j
  split_ifs with c
  · rw [c.2, sharing, through_node (c.2 ▸ hx), if_pos rfl, if_pos c.1, map_zero]
  · exact if_pos hx
/-- The points of a^2 + ζ under true dealings have degree at most 2f. -/
theorem poly_masked (hw : w.Ok N B η) (hr : RunOk σ r) (sd : F → A.Bs) :
    Poly (2 * f + 1) fun x => maskedOf w.plan (w.act r.1) fun i => some fun κ => tshare z r i (sd i) κ x := by
  have ex : ∀ κ pl, Poly (degree w.τ κ + 1) fun x =>
      extract (τ := w.τ) (w.act r.1) (fun i => some fun κ => tshare z r i (sd i) κ x) κ pl := fun κ pl =>
    Poly.sum _ fun i hi => ((poly_sharing hw hr hi (sd i) κ).map
      (LinearMap.proj pl.1 ∘ₗ LinearMap.fst F _ _)).smul (i ^ pl.2)
  refine poly_pi fun s => ?_
  unfold maskedOf
  cases w.plan.square s with
  | none => exact ⟨0, fun x => by simp⟩
  | some v => exact (poly_sq (ex false _)).add (ex true _)
end Seed.Phase.Game
