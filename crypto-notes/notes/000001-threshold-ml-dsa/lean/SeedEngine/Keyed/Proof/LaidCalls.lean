import SeedEngine.Keyed.Proof.Laid
/-! The calls of the solvers on the run with keys, pages and own lists. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type} {fill : G.Fill} {Y : G.Paging}

theorem opened_reads (F : K.Fn) (a : G.KeyName) (c : KCall K) (s : G.Real × Option K.Named) :
    (opened X S F c s).Calls (Sum.elim (fun _ => false) fun l => K.keyOf l = a) (perKey a * (KCall.reads c).toNat) := by
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [opened_asks F hc]
    refine (calls_via_one (route_calls F _ (fun _ h => h) fun _ _ _ h => h) (stepReads G X c s.1 a)).map.mono ?_
    simp only [KCall.reads]
    cases c.reads <;> simp
  | fix k => trivial
  | read b x =>
    simp only [opened]
    split_ifs
    all_goals first | trivial | exact (Prog.Calls.call_one _).map.mono (by rcases a with _ | _ | _ <;> simp [KCall.reads, perKey])

theorem laid_reads (F : K.Fn) (a : G.KeyName) {A : K.Reader Y α} {m : ℕ} (hm : A.Calls (Y.mark KCall.reads) m) :
    (exposedLaid X S F fill A).Calls (Sum.elim (fun _ => false) fun l => K.keyOf l = a) (perKey a * m) := by
  refine (Prog.Calls.serve (fun c s => ?_) hm _).map
  rcases c with c | r
  · refine calls_via_one (o := Sum.elim (fun _ => false) fun l => K.keyOf l = a) (fun x => ?_) ?_
    · rcases x with z | l
      · exact Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ _)
      · exact .call (Sum.inr l)
    · rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with k | ⟨i, n, e, e', y, rfl, k⟩ <;> rw [k]
      exacts [opened_reads F a c s, opened_reads F a (.run (.reply i n e' y)) s]
  · exact .map (.call_zero rfl _)

/-- Calls of the hash and steps of honest parties. -/
abbrev hashes : G.Call → Bool := fun | .hash _ => true | _ => false
@[inherit_doc hashes] abbrev steps : G.Call → Bool := fun | .start .. | .join .. | .reply .. => true | _ => false

theorem opened_hashes (hX : X.Shaped) (F : K.Fn) (c : KCall K) {s : G.Real × Option K.Named} (hs : Inv X s.1) :
    (opened X S F c s).Calls Sum.isLeft ((KCall.mark hashes c).toNat +
      (2 + (Fintype.card G.H + 1) * parts G.deep) * (KCall.mark steps c).toNat) := by
  cases c with
  | run c =>
    by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [opened_asks F hc]
    exact (calls_via_one (route_calls F _ (fun _ h => h) fun _ _ _ h => by cases h) (asks_hashes' hX hs c)).map
  | fix k => trivial
  | read b x =>
    simp only [opened]
    split_ifs
    · exact (Prog.Calls.call_zero rfl _).map
    · trivial

omit [G.Chosen] in
theorem expand_calls (z : G.Hash) : (Y.expand z).Calls (fun _ => true) (1 + Y.count) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> try exact (Prog.Calls.call_one _).mono (Nat.le_add_right ..)
  refine .bind (a := 1) (b := Y.count) (.call_one _) fun κ =>
    .map (Prog.Calls.mono (Prog.Calls.each (a := 1) fun p => ?_) (mul_one _).le)
  exact .call_one _

theorem laid_hashes (hX : X.Shaped) (F : K.Fn) {A : K.Reader Y α} {N : Counts} {p : ℕ} (hN : N.Laid p A) :
    (exposedLaid X S F fill A).Calls Sum.isLeft ((1 + Y.count) * N.calls G + p) := by
  let w := 2 + (Fintype.card G.H + 1) * parts G.deep
  have := calls_serve_inv (o' := Sum.isLeft) (univ : Finset (Fin 3))
    ![Y.mark (KCall.mark hashes), Y.mark (KCall.mark steps), Sum.isRight] ![1 + Y.count, (1 + Y.count) * w, 1]
    (I := fun s => Inv X s.1) (h := openedLaid X S F fill) (fun c s hs => ?_) (fun c s hs => ?_) (p := A) (m := ![N.hashes, N.steps, p])
    (fun i _ => by fin_cases i; exacts [hN.1.1, hN.1.2.1, hN.2]) (s := (.first (Classical.arbitrary _), none)) (Inv.first _)
  · refine this.map.mono (le_of_eq ?_)
    simp only [Fin.sum_univ_three, Matrix.cons_val, Counts.calls, w]
    ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val]
    rcases c with c | r
    · refine (Prog.Calls.via (o := Sum.isLeft) (k := 1 + Y.count)
        (m := (KCall.mark hashes c).toNat + w * (KCall.mark steps c).toNat) (fun x => ?_) ?_).mono (le_of_eq ?_)
      · rcases x with z | l
        · exact (calls_via_one (fun c => .call_one _) (expand_calls z)).mono (by simp)
        · exact .call_zero rfl _
      · rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with k | ⟨i, n, e, e', y, rfl, k⟩ <;> rw [k]
        exacts [opened_hashes hX F c hs, opened_hashes hX F (.run (.reply i n e' y)) hs]
      · simp only [Paging.mark, Sum.elim_inl, Sum.isRight_inl, Bool.toNat_false]
        ring
    · exact .map ((Prog.Calls.call_one _).mono (by simp))
  · rcases c with c | r
    · refine Ends.via ?_ _
      rcases openedFilled_cases (X := X) (S := S) (fill := fill) F c s with k | ⟨i, n, e, e', y, rfl, k⟩ <;> rw [k]
      exacts [inv_opened F c s hs, inv_opened F (.run (.reply i n e' y)) s hs]
    · exact fun _ => hs

theorem queriesLaid : QueriesLaid := fun G _ X K F S fill Y T a A => by
  have kc := keyCalls _ _ _ _ _ _ F K.keyOf T (hiddenKeys S) a (exposedLaid X S F fill A)
  exact ⟨(kc 0).1.of_le fun x => by cases x <;> simp,
    fun m hm => (kc _).2.1 ((laid_reads F a hm).of_le fun x => by cases x <;> simp), fun hX N p hN => (kc _).2.2 (laid_hashes hX F hN)⟩

end SeedEngine.Keyed.Proof
