import Common.OracleGames.Statement.HashChain
import Common.OracleGames.Proof.SearchBase
import Common.OracleGames.Proof.RelayTop
import Common.Prog
import Common.Oracle
/-! # The bound on HashChain for programs with counted calls

The proof follows the table of all drawn values. A new value lets the table win only by a head equal to an earlier one,
by a head that an earlier entry names, or by ending a witness in its part. -/
noncomputable section
namespace Common.HashChain
open Classical Function Finset
open scoped ENNReal
variable {W X Y T : Type} [Fintype Y] [Nonempty Y] {Γ : Game W X Y T} {z : Sizes} {w : W}

namespace Count
omit [Fintype Y] [Nonempty Y] in
theorem wins_mono {D D' : Finset (X × Y)} (h : D ⊆ D') : Γ.Wins w D → Γ.Wins w D' :=
  Or.imp (fun ⟨a, ha, b, hb, e⟩ => ⟨a, h ha, b, h hb, e⟩) fun ⟨E, hE, e⟩ => ⟨E, hE.trans h, e⟩
/-- The share that a new value at x pays for ending a witness. -/
def share (Γ : Game W X Y T) (w : W) (ε : ℝ) (x : X) : ℝ≥0∞ := if (Γ.part w x).isSome then .ofReal ε else 0
theorem fresh (hz : Γ.Ok z) {ε : ℝ} (hε : ∀ r < z.R, z.ε r ≤ ε) {D : Finset (X × Y)} {x : X}
    (hf : ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b) (hx : ∀ y, (x, y) ∉ D) :
    ∑' y, unif Y y * (if Γ.Wins w (insert (x, y) D) then 1 else 0) ≤
      (if Γ.Wins w D then 1 else 0) + (share Γ w ε x + (z.ν + 1) * D.card * .ofReal z.γ) := by
  by_cases hD : Γ.Wins w D
  · rw [if_pos hD]
    exact (mean_le_of_support _ _ 1 fun y _ => by split_ifs <;> simp).trans le_self_add
  rw [if_neg hD, zero_add, mean_ite]
  let A := {y | ∃ D' ⊆ insert (x, y) D, Γ.wit w D' x}
  let H := D.biUnion fun b => insert (Γ.head b.2) (Γ.names w b.1)
  have hs : {y | Γ.Wins w (insert (x, y) D)} ⊆ A ∪ ⋃ t ∈ H, {y | Γ.head y = t} := by
    intro y hy
    have old {a : X × Y} (ha : a ∈ insert (x, y) D) (hne : a.1 ≠ x) : a ∈ D :=
      (mem_insert.1 ha).resolve_left fun e => hne (e ▸ rfl)
    have near {t} (b : X × Y) (hb : b ∈ D) (ht : t ∈ insert (Γ.head b.2) (Γ.names w b.1)) (e : Γ.head y = t) :
        y ∈ A ∪ ⋃ t ∈ H, {y | Γ.head y = t} :=
      .inr (Set.mem_biUnion (mem_coe.2 (mem_biUnion.2 ⟨b, hb, ht⟩)) e)
    rcases hy with ⟨a, ha, b, hb, hab, e⟩ | ⟨D', hD', x₀, hw⟩
    · rcases mem_insert.1 ha with rfl | ha'
      · exact near b (old hb hab.symm) (mem_insert_self ..) e
      rcases mem_insert.1 hb with rfl | hb'
      · exact near a ha' (mem_insert_self ..) e.symm
      · exact (hD (.inl ⟨a, ha', b, hb', hab, e⟩)).elim
    by_cases hin : (x, y) ∈ D'
    · by_cases e : x₀ = x
      · exact .inl ⟨D', hD', e ▸ hw⟩
      · obtain ⟨b, hb, hne, hn⟩ := hz.linked w D' x₀ hw _ hin (Ne.symm e)
        exact near b (old (hD' hb) hne) (mem_insert_of_mem hn) rfl
    · exact (hD (.inr ⟨D', fun a ha => (mem_insert.1 (hD' ha)).resolve_left fun e => hin (e ▸ ha), x₀, hw⟩)).elim
  refine (MeasureTheory.measure_mono hs).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_))
  · unfold share
    cases e : Γ.part w x with
    | none =>
      have : A = ∅ := Set.eq_empty_of_forall_notMem fun y ⟨D', _, h⟩ => by simpa [e] using (hz.last w D' x h).2
      simp [this]
    | some r =>
      exact (hz.rare w D x r hf (fun h => hD (.inl h)) hx e).trans
        (by simpa using ENNReal.ofReal_le_ofReal (hε r (hz.parts w x r e)))
  · refine (MeasureTheory.measure_biUnion_finset_le H _).trans ((sum_le_sum fun t _ => hz.spread t).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have : H.card ≤ D.card * (z.ν + 1) := card_biUnion_le_card_mul _ _ _ fun b _ =>
      (card_insert_le ..).trans (Nat.add_le_add_right (hz.few w b.1) 1)
    exact_mod_cast this.trans_eq (mul_comm ..)
/-- The entries after the call c with the value y. -/
def noted (c : Probe X) (y : Y) (l : Finset (X × Y)) : Finset (X × Y) :=
  if c matches .look _ then insert (c.point, y) l else l
theorem core (hz : Γ.Ok z) {ε : ℝ} (hε : ∀ r < z.R, z.ε r ≤ ε) (p : Prog (Probe X) (fun _ => Y) Unit) :
    ∀ m k, Law.Calls (fun _ => true) p m → Law.Calls (fun c => (Γ.part w c.point).isSome) p k →
    ∀ (l D : Finset (X × Y)) (U : X → Option Y) (t : ℕ), D.card ≤ t → (∀ x y, (x, y) ∈ D ↔ U x = some y) → l ⊆ D →
    lazy (fun _ => unif Y) ((p.serve answer l).bind fun r => .ret (decide (Γ.Wins w r.2))) U true ≤
      (if Γ.Wins w D then 1 else 0) + (k * .ofReal ε + (z.ν + 1) * (m * (t + m) : ℕ) * .ofReal z.γ) := by
  induction p with
  | ret u =>
    intro m k _ _ l D U t _ _ hl
    change PMF.pure _ true ≤ _
    rw [PMF.pure_apply]
    split_ifs with h h'
    · exact le_self_add
    · exact (h' (wins_mono hl (of_decide_eq_true h.symm))).elim
    all_goals exact zero_le
  | draw q f ih =>
    intro m k hm hk l D U t ht hU hl
    change (q.bind _) true ≤ _
    rw [PMF.bind_apply]
    exact mean_le_of_support _ _ _ fun b hb => ih b m k (hm b hb) (hk b hb) l D U t ht hU hl
  | ask c f ih =>
    intro m k hm hk l D U t ht hU hl
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + (Γ.part w c.point).isSome.toNat := ⟨_, (Nat.sub_add_cancel hk.1).symm⟩
    have h1 : ∀ y, Law.Calls (fun _ => true) (f y) m := hm.2
    have h2 : ∀ y, Law.Calls (fun c => (Γ.part w c.point).isSome) (f y) k := by simpa using hk.2
    change lazy _ (.ask c.point fun y => ((f y).serve answer (noted c y l)).bind _) U true ≤ _
    have sub {D' : Finset (X × Y)} {y} (h : (c.point, y) ∈ D') (h' : l ⊆ D') : noted c y l ⊆ D' := by
      unfold noted
      split_ifs
      exacts [insert_subset h h', h']
    cases h : U c.point with
    | some y =>
      rw [lazy_some _ h]
      refine (ih y m k (h1 y) (h2 y) _ D U t ht hU (sub ((hU _ _).2 h) hl)).trans ?_
      gcongr <;> omega
    | none =>
      rw [lazy_none _ h, PMF.bind_apply]
      have hx : ∀ y, (c.point, y) ∉ D := fun y e => by simp [(hU _ _).1 e] at h
      refine (mean_le_add _ _ _ _ fun y _ => ih y m k (h1 y) (h2 y) _ (insert (c.point, y) D) _ (t + 1)
        ((card_insert_le ..).trans (by omega)) (fun x y' => ?_) (sub (mem_insert_self ..) (hl.trans (subset_insert ..)))).trans
        ((add_le_add_left (fresh hz hε (fun a ha b hb e => ?_) hx) _).trans ?_)
      · by_cases e : x = c.point
        · subst e
          simp [hx y', eq_comm]
        · simp [e, hU]
      · have := ((hU a.1 a.2).1 ha).symm.trans (e ▸ (hU b.1 b.2).1 hb)
        exact Prod.ext e (Option.some.inj this)
      · have e1 : share Γ w ε c.point = ((Γ.part w c.point).isSome.toNat : ℕ) * .ofReal ε := by
          unfold share
          cases (Γ.part w c.point).isSome <;> simp
        have e2 : ((D.card : ℝ≥0∞) + (m * (t + 1 + m) : ℕ)) ≤ ((m + 1) * (t + (m + 1)) : ℕ) := by
          exact_mod_cast (by nlinarith : D.card + m * (t + 1 + m) ≤ (m + 1) * (t + (m + 1)))
        rw [e1, add_assoc, Nat.cast_add k, add_mul]
        refine add_le_add_right (le_trans (le_of_eq (by ring)) (add_le_add_right
          (mul_le_mul_left (mul_le_mul_right e2 (z.ν + 1)) (ENNReal.ofReal z.γ)) _)) _
end Count

namespace Marks
variable {Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}
/-- A program with no call on any path spends nothing, whatever the marks. -/
theorem spends_free {f f' : G → Bool} {t : Prog G RG β} {n : ℕ} {P : β → ℕ → Prop}
    (h0 : Law.Calls (fun _ => true) t 0) (h : Law.Spends f t n P) : Law.Spends f' t n P := by
  induction t generalizing n with
  | ret _ => exact h
  | draw p k ih => exact fun b hb => ih b (h0 b hb) (h b hb)
  | ask x k ih => exact absurd h0.1 (by simp)
theorem calls_down (ν : (z : Z) → PMF (V z)) {t : Prog (G ⊕ Z) (Two RG V) β}
    (h0 : Law.Calls (fun _ => true) t 0) (T : Side V) : Law.Calls (fun _ => true) (down ν t T) 0 := by
  induction t generalizing T with
  | ret _ => trivial
  | draw p k ih => exact fun b hb => ih b (h0 b hb) T
  | ask x k ih => exact absurd h0.1 (by simp)
/-- If the relay answers each call that o marks and k does not with no call, its own calls read the marks o and k. -/
theorem mine_and (W : Relay R RG) {o k : Q → Bool} {c : G → Bool}
    (hz : ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) (W.answer x s) 0) :
    ∀ (p : Prog Q R α) s T n, W.Mine o c p s T n → W.Mine (fun x => o x && k x) c p s T n := by
  intro p
  induction p with
  | ret _ => exact fun _ _ _ _ => trivial
  | draw p f ih => exact fun s T n h b hb => ih b s T n (h b hb)
  | ask x f ih =>
    intro s T n h
    unfold Relay.Mine at h ⊢
    have h' := Law.Spends.imp h fun r m e => ih _ _ _ m e
    by_cases e : o x = true ∧ k x = false
    · exact spends_free (calls_down W.ν (hz x s e.1 (by simp [e.2])) T) h'
    · have e' : (o x && k x) = o x := by
        cases ho : o x <;> cases hk : k x <;> simp_all
      rw [e']
      exact h'
theorem fits_and (W : Relay R RG) {o k : Q → Bool} {a c : G → Bool} {p : Prog Q R α} {n : ℕ}
    (hz : ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) (W.answer x s) 0) (h : W.Fits o a c p 1 n) :
    W.Fits (fun x => o x && k x) a c p 1 n :=
  ⟨fun x s hx => h.1 x s (Bool.and_eq_true_iff.1 hx).1, W.mine_iff.2 (mine_and W hz p _ _ n (W.mine_iff.1 h.2))⟩
end Marks

theorem counted : Counted := by
  have one : ∀ (W X Y T : Type) [Fintype Y] [Nonempty Y] (Γ : Game W X Y T) z P (N M : ℕ) (ε : ℝ), Γ.Ok z → 0 ≤ z.γ →
      0 ≤ ε → (∀ r < z.R, z.ε r ≤ ε) →
      (∀ w, Law.Calls (fun _ => true) (P w) N ∧ Law.Calls (fun c => (Γ.part w c.point).isSome) (P w) M) →
      chance Γ P ≤ M * ε + (z.ν + 1) * N ^ 2 * z.γ := by
    intro W X Y T _ _ Γ z P N M ε hz h0 h1 hε hP
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    change (Γ.ω.bind _) true ≤ _
    rw [PMF.bind_apply]
    refine mean_le_of_support _ _ _ fun w _ => (Count.core hz hε (P w) N M (hP w).1 (hP w).2 ∅ ∅ _ 0 le_rfl (by simp)
      (empty_subset _)).trans ?_
    have no : ¬ Γ.Wins w ∅ := by
      rintro (⟨_, h, _⟩ | ⟨D, hD, x, h⟩)
      · exact notMem_empty _ h
      · exact (hz.last w D x h).1.elim fun _ e => notMem_empty _ (hD e)
    rw [if_neg no, zero_add, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, ← Nat.cast_pow,
      ENNReal.ofReal_natCast, zero_add, sq]
  refine ⟨one, fun Q α R o k p z q n m ε hq h0 h1 hε W X Y T _ _ Γ H hz hH => ?_⟩
  have := one W X Y T Γ z (fun w => (fun _ => ()) <$> (H w).run p) (q + n) (q + m) ε hz h0 h1 hε fun w =>
    ⟨Law.calls_map.2 (by simpa using relayed.1 _ _ _ _ _ (H w) _ _ _ p 1 n q (Marks.fits_and (H w) (hH w).2.2 (hH w).1) hq),
      Law.calls_map.2 (by simpa using relayed.1 _ _ _ _ _ (H w) _ _ _ p 1 m q (Marks.fits_and (H w) (hH w).2.2 (hH w).2.1) hq)⟩
  exact_mod_cast this
end Common.HashChain
