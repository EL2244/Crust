import Refine.Aggregate.Proof.Layers.Sizes
import Refine.Aggregate.Proof.Rounds.WordsBase
import Refine.Aggregate.Proof.Rounds.WordsWords
open Aggregate.Iop.Compile Aggregate.Reader aggregate_verify.outer.keccak_layers aggregate_verify.outer.lincheck

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
open Aggregate.Iop.Fields (E2)
open Aggregate.Iop.WordReading (reads list)

structure TxOk {F T : Type} (J : FrontTx T F) (φ : F → E2) (g : Cell Srt → Val)
    (Rep : T → Tx → Prop) : Prop where
  read : ∀ s t, Rep s t → J.read s ⦃ r s' => Meets Rep (fun x y => φ x = y) r s' (Ref.read.on g t) ⦄
  pow : ∀ s t (deg : U32), Rep s t → 1 ≤ deg.val → deg.val ≤ 64 →
    J.pow s deg ⦃ r s' => Meets Rep (fun _ _ => True) r s' ((Ref.grind (powG deg.val)).on g t) ⦄
  chal : ∀ s t, Rep s t → ¬ t.link.fresh → t.link.read + 2 ≤ 110 →
    J.chal s ⦃ r s' => Meets Rep (fun x y => φ x = y) r s' (Ref.chal.on g t) ⦄
  list : ∀ s t, Rep s t → J.read_list s 64#usize ⦃ r s' =>
    Meets Rep (fun x y => x.val.map φ = List.ofFn y) r s' ((recv (list e2 64)).on g t) ⦄

section Chain
variable {α ε σ γ A B : Type} {Rep : σ → Tx → Prop} {R : α → A → Prop} {g : Cell Srt → Val}

theorem meets_err {e : ε} {s : σ} {o : Option (A × Tx)} (h : o = none) : Meets Rep R (.Err e) s o := by
  subst h; trivial
theorem meets_ok {x : α} {s : σ} {o : Option (A × Tx)} {y : A} {t : Tx} (h : o = some (y, t)) (hR : R x y)
    (ht : Rep s t) : Meets (ε := ε) Rep R (.Ok x) s o := by
  subst h; exact ⟨hR, ht⟩
theorem meets_cases {r : core.result.Result α ε} {s : σ} {o : Option (A × Tx)} (h : Meets Rep R r s o) :
    (∃ e, r = .Err e ∧ o = none) ∨ ∃ x y t, r = .Ok x ∧ o = some (y, t) ∧ R x y ∧ Rep s t := by
  rcases r with x | e <;> rcases o with _ | ⟨y, t⟩
  · exact h.elim
  · exact .inr ⟨x, y, t, rfl, rfl, h.1, h.2⟩
  · exact .inl ⟨e, rfl, rfl⟩
  · exact h.elim
theorem on_bind_none {a : Act A} {t : Tx} (h : a.on g t = none) (k : A → Act B) : (a >>= k).on g t = none := by
  rw [Act.on_bind, h]; rfl
theorem on_bind_some {a : Act A} {t t' : Tx} {y : A} (h : a.on g t = some (y, t')) (k : A → Act B) :
    (a >>= k).on g t = (k y).on g t' := by
  rw [Act.on_bind, h]; rfl

theorem call_cases {f : Result (core.result.Result α ε × σ)} {o : Option (A × Tx)}
    (h : f ⦃ r s => Meets Rep R r s o ⦄) : (∃ e s, f = ok (.Err e, s) ∧ o = none) ∨
      ∃ x s y t, f = ok (.Ok x, s) ∧ o = some (y, t) ∧ R x y ∧ Rep s t := by
  obtain ⟨⟨r, s⟩, e1, h⟩ := spec_imp_exists h
  rcases meets_cases h with ⟨e, rfl, h'⟩ | ⟨x, y, t, rfl, h'⟩
  · exact .inl ⟨e, s, e1, h'⟩
  · exact .inr ⟨x, s, y, t, e1, h'⟩
theorem call_cases3 {R : γ → α → A → Prop} {f : Result (core.result.Result α ε × σ × γ)} {o : Option (A × Tx)}
    (h : f ⦃ r s c => Meets Rep (R c) r s o ⦄) : (∃ e s c, f = ok (.Err e, s, c) ∧ o = none) ∨
      ∃ x s c y t, f = ok (.Ok x, s, c) ∧ o = some (y, t) ∧ R c x y ∧ Rep s t := by
  obtain ⟨⟨r, s, c⟩, e1, h⟩ := spec_imp_exists h
  rcases meets_cases h with ⟨e, rfl, h'⟩ | ⟨x, y, t, rfl, h'⟩
  · exact .inl ⟨e, s, c, e1, h'⟩
  · exact .inr ⟨x, s, c, y, t, e1, h'⟩

theorem branch_ok (x : α) : core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok x) = ok (.Continue x) := rfl
theorem branch_err (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) := rfl
theorem residual_err (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    α (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Chain

variable {F T : Type} {I : aggregate_verify.subfield.Fe F} {φ : F → E2} {J : FrontTx T F}
  {g : Cell Srt → Val} {Rep : T → Tx → Prop} {ly : Layout}

theorem rounds_low (rnd : ℕ → E2 → Act (E2 × E2)) (claim : E2) (n : ℕ) :
    Ref.rounds rnd claim n = Ref.rounds rnd claim n >>= fun o => pure (o.1, fun k => if k < n then o.2 k else 0) := by
  induction n with
  | zero => simp only [Ref.rounds, pure_bind]; exact congrArg _ (Prod.ext rfl (funext fun k => by simp))
  | succ n ih =>
    rw [Ref.rounds, ih]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun o => bind_congr fun d => congrArg _ (Prod.ext rfl (funext fun k => ?_))
    by_cases h1 : k = n
    · subst h1; simp
    · by_cases h2 : k < n
      · simp [h2, Function.update_of_ne h1, show k < n + 1 by omega]
      · simp [h2, Function.update_of_ne h1, show ¬ k < n + 1 by omega]

theorem rounds_add (rnd : ℕ → E2 → Act (E2 × E2)) (claim : E2) (m n : ℕ) :
    Ref.rounds rnd claim (m + n) = Ref.rounds rnd claim m >>= fun o =>
      Ref.rounds (fun k => rnd (m + k)) o.1 n >>= fun o' =>
        pure (o'.1, fun k => if k < m then o.2 k else o'.2 (k - m)) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Ref.rounds, pure_bind]
    exact rounds_low rnd claim m
  | succ n ih =>
    rw [← Nat.add_assoc, Ref.rounds, ih]
    simp only [Ref.rounds, bind_assoc, pure_bind]
    refine bind_congr fun o => bind_congr fun o' => bind_congr fun d => congrArg _ (Prod.ext rfl (funext fun k => ?_))
    by_cases h1 : k = m + n
    · subst h1; simp
    · by_cases h2 : k < m
      · simp [h2, Function.update_of_ne h1]
      · simp [h2, Function.update_of_ne h1, Function.update_of_ne (show k - m ≠ n by omega)]

theorem rounds_congr {rnd rnd' : ℕ → E2 → Act (E2 × E2)} (claim : E2) (n : ℕ) (h : ∀ k < n, rnd k = rnd' k) :
    Ref.rounds rnd claim n = Ref.rounds rnd' claim n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ref.rounds, Ref.rounds, ih fun k hk => h k (by omega), h n (by omega)]

theorem times_none {A : Type} {a : Act A} {t : Tx} {k : ℕ} (h : (times a k).on g t = none) :
    ∀ n, k ≤ n → (times a n).on g t = none := fun n hn => by
  induction hn with
  | refl => exact h
  | step _ ih => exact on_bind_none ih _

theorem rounds_none {rnd : ℕ → E2 → Act (E2 × E2)} {c : E2} {t : Tx} {k : ℕ} (h : (Ref.rounds rnd c k).on g t = none) :
    ∀ n, k ≤ n → (Ref.rounds rnd c n).on g t = none := fun n hn => by
  induction hn with
  | refl => exact h
  | step _ ih => exact on_bind_none ih _

theorem read_some_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (N n : Usize)
    (hn : n.val ≤ N.val) : read_some N I J s n ⦃ r s' =>
      Meets Rep (fun x y => y.length = n.val ∧ tab φ x.val = pt y) r s' ((times Ref.read n.val).on g t) ⦄ := by
  unfold read_some read_some_loop
  step as ⟨z, hz⟩
  apply range_loop _ _ (fun k (p : T × Array F N) => ∃ l t', (times Ref.read k).on g t = some (l, t') ∧ Rep p.1 t' ∧
    l.length = k ∧ tab φ p.2.val = pt l)
  · rintro it it' ⟨s1, a⟩ ⟨l, t', h1, h2, h3, h4⟩ hn
    simp only [read_some_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    exact meets_ok h1 ⟨h3, h4⟩ h2
  · rintro k it it' ⟨s1, a⟩ hk ⟨l, t', h1, h2, h3, h4⟩ hn
    rcases call_cases (hJ.read s1 t' h2) with ⟨e, s2, e1, e2⟩ | ⟨x, s2, y, t2, e1, e2, e3, e4⟩
    · simp only [read_some_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok, e1, branch_err, residual_err]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [uncurry'_pair]
      exact meets_err (times_none (k := k.val + 1) ((on_bind_some h1 _).trans (on_bind_none e2 _)) _ hk)
    · simp only [read_some_loop.body, hn, bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
      step as ⟨a', ha⟩
      refine .inl ⟨_, rfl, l ++ [y], t2, (on_bind_some h1 _).trans (on_bind_some e2 _), e4, by simp [h3], ?_⟩
      have := tab_concat id l y
      simp only [tab, List.map_id, id] at this
      rw [this, ha, Array.set_val_eq, tab_set φ _ _ _ (by simp; omega), h4, e3, h3]
  · simp
  · exact ⟨[], t, rfl, ht, rfl, by rw [Array.repeat_val, tab_replicate_zero φ _ _ hz]; rfl⟩

theorem grind_state {gv : ℕ} (hg : gv ≠ 0) {t t' : Tx} {u : Unit} (h : (Ref.grind gv).on g t = some (u, t')) :
    ¬ t'.link.fresh ∧ t'.link.read = 9 := by
  rw [on_grind hg] at h
  split at h <;> cases h
  exact ⟨not_fresh_drew _ _ _, rfl⟩

theorem round_chal_spec (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (deg : U32) (h1 : 1 ≤ deg.val)
    (h2 : deg.val ≤ 64) : round_chal I J s deg ⦃ r s' =>
      Meets Rep (fun x y => φ x = y) r s' ((Ref.grind (powG deg.val) >>= fun _ => Ref.chal).on g t) ⦄ := by
  unfold round_chal
  rcases call_cases (hJ.pow s t deg ht h1 h2) with ⟨e, s2, e1, e2⟩ | ⟨x, s2, y, t2, e1, e2, -, e4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, e1, branch_err, residual_err]
    exact meets_err (on_bind_none e2 _)
  · simp only [bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
    obtain ⟨f1, f2⟩ := grind_state (powG_ne_zero _) e2
    rw [on_bind_some e2]
    exact hJ.chal s2 t2 e4 f1 (by omega)

theorem round_reads {B : Type} (n deg : ℕ) (k : (Fin n → E2) × E2 → Act B) :
    Ref.round (reads e2 n) deg >>= k = times Ref.read n >>= fun l =>
      (Ref.grind (powG deg) >>= fun _ => Ref.chal) >>= fun r => k (fun i => pt l i, r) := by
  simp only [round_eq, recv_reads, bind_assoc, pure_bind]

theorem eq_round_loop_spec (h : FeOk I φ) (m : Usize) (hm : m.val ≤ 3) (e : F) (a : Array F 3#usize) (x claim one : F)
    (h1 : φ one = 1) : eq_round_loop I ⟨0#usize, m⟩ e a x claim one ⦃ c =>
      φ c = (eqLoop (φ claim) (φ e) (φ x) (tab φ a.val) m.val).1 ⦄ := by
  unfold eq_round_loop
  apply range_loop _ _ (fun k (p : F × F) => (φ p.1, φ p.2) = eqLoop (φ claim) (φ e) (φ x) (tab φ a.val) k)
  · rintro it it' ⟨c, xp⟩ hI hn
    simp only [eq_round_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, congrArg Prod.fst hI⟩
  · rintro k it it' ⟨c, xp⟩ hk hI hn
    simp only [eq_round_loop.body, hn, bind_tc_ok, uncurry_apply_pair]
    step*
    refine .inl ⟨_, rfl, ?_⟩
    rw [eqLoop, ← hI]
    clear hI
    simp only [*, tab_getElem φ]
  · simp
  · simp [eqLoop, h1]

theorem close_loop_spec (h : FeOk I φ) (w a : Array F 5#usize) (x claim one : F) (h1 : φ one = 1) :
    close_loop I ⟨0#usize, 5#usize⟩ w a x claim one ⦃ c =>
      φ c = (closeLoop (φ claim) (φ x) (tab φ w.val) (tab φ a.val) 5).1 ⦄ := by
  unfold close_loop
  apply range_loop _ _ (fun k (p : F × F) => (φ p.1, φ p.2) = closeLoop (φ claim) (φ x) (tab φ w.val) (tab φ a.val) k)
  · rintro it it' ⟨c, xp⟩ hI hn
    simp only [close_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, congrArg Prod.fst hI⟩
  · rintro k it it' ⟨c, xp⟩ hk hI hn
    simp only [close_loop.body, hn, bind_tc_ok, uncurry_apply_pair]
    step*
    refine .inl ⟨_, rfl, ?_⟩
    rw [closeLoop, ← hI]
    clear hI
    simp only [*, tab_getElem φ]
  · simp
  · simp [closeLoop, h1]

theorem eq_round_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim e : F) (n : U32)
    (h1 : 1 ≤ n.val) (h2 : n.val ≤ 3) :
    eq_round I J s claim e n ⦃ r s' c => Meets Rep (fun x y => φ c = y.1 ∧ φ x = y.2) r s'
      ((Ref.eqRound n.val (φ e) (φ claim)).on g t) ⦄ := by
  unfold eq_round
  have hc : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  generalize UScalar.cast .Usize n = m at hc
  rw [Ref.eqRound, round_reads]
  rcases call_cases (read_some_spec h hJ s t ht 3#usize m (by simp; omega)) with
    ⟨e, s2, e1, e2⟩ | ⟨a, s2, l, t2, e1, e2, ⟨hl, ha⟩, e4⟩
  · simp only [lift, bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, e1, branch_err, residual_err]
    exact meets_err (on_bind_none (hc ▸ e2) _)
  rw [on_bind_some (hc ▸ e2)]
  rcases call_cases (round_chal_spec (I := I) hJ s2 t2 e4 n h1 (by omega)) with
    ⟨e, s3, f1, f2⟩ | ⟨x, s3, y, t3, f1, f2, f3, f4⟩
  · simp only [lift, bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, e1, f1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none f2 _)
  rw [on_bind_some f2]
  simp only [lift, bind_tc_ok, uncurry_apply_pair, e1, f1, branch_ok]
  step as ⟨one, h1⟩
  step with eq_round_loop_spec h m (by omega) e a x claim one h1 as ⟨c, hc'⟩
  refine meets_ok rfl ⟨?_, f3⟩ f4
  rw [hc', hc, eqLoop_round n.val _ _ _ _ (fun i => pt l i) (fun i => by rw [ha]), f3]

theorem cubic_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim : F) :
    aggregate_verify.outer.keccak_layers.cubic I J s claim ⦃ r s' c => Meets Rep (fun x y => φ c = y.1 ∧ φ x = y.2) r s'
      ((Ref.cubic (φ claim)).on g t) ⦄ := by
  unfold aggregate_verify.outer.keccak_layers.cubic
  have e0 : Ref.cubic (φ claim) = Ref.read >>= fun a => Ref.read >>= fun b => Ref.read >>= fun c =>
      (Ref.grind (powG 3) >>= fun _ => Ref.chal) >>= fun r =>
        pure (a + r * (φ claim + (r + 1) * (b + (r + 1) * c)), r) := by
    simp only [Ref.cubic, round_eq, recv_three, bind_assoc, pure_bind]
  rw [e0]
  rcases call_cases (hJ.read s t ht) with ⟨e, s1, a1, a2⟩ | ⟨x1, s1, y1, t1, a1, a2, a3, a4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, branch_err, residual_err]
    exact meets_err (on_bind_none a2 _)
  rw [on_bind_some a2]
  rcases call_cases (hJ.read s1 t1 a4) with ⟨e, s2, b1, b2⟩ | ⟨x2, s2, y2, t2, b1, b2, b3, b4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, b1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none b2 _)
  rw [on_bind_some b2]
  rcases call_cases (hJ.read s2 t2 b4) with ⟨e, s3, c1, c2⟩ | ⟨x3, s3, y3, t3, c1, c2, c3, c4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, b1, c1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none c2 _)
  rw [on_bind_some c2]
  rcases call_cases (round_chal_spec (I := I) hJ s3 t3 c4 3#u32 (by simp) (by simp)) with
    ⟨e, s4, d1, d2⟩ | ⟨x4, s4, y4, t4, d1, d2, d3, d4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, b1, c1, d1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none d2 _)
  rw [on_bind_some (a := Ref.grind (powG 3) >>= fun _ => Ref.chal) d2]
  simp only [bind_tc_ok, uncurry_apply_pair, a1, b1, c1, d1, branch_ok]
  step*
  exact meets_ok rfl ⟨by simp only [*], d3⟩ d4

theorem column_round_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim : F) :
    column_round I J s claim ⦃ r s' c => Meets Rep (fun x y => φ c = y.1 ∧ φ x = y.2) r s'
      ((Ref.column (φ claim)).on g t) ⦄ := by
  unfold column_round
  have e0 : Ref.column (φ claim) = Ref.read >>= fun a => Ref.read >>= fun b =>
      (Ref.grind (powG 2) >>= fun _ => Ref.chal) >>= fun r => pure (a + r * (φ claim + b + r * b), r) := by
    simp only [Ref.column, round_eq, recv_two, bind_assoc, pure_bind]
  rw [e0]
  rcases call_cases (hJ.read s t ht) with ⟨e, s1, a1, a2⟩ | ⟨x1, s1, y1, t1, a1, a2, a3, a4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, branch_err, residual_err]
    exact meets_err (on_bind_none a2 _)
  rw [on_bind_some a2]
  rcases call_cases (hJ.read s1 t1 a4) with ⟨e, s2, b1, b2⟩ | ⟨x2, s2, y2, t2, b1, b2, b3, b4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, b1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none b2 _)
  rw [on_bind_some b2]
  rcases call_cases (round_chal_spec (I := I) hJ s2 t2 b4 2#u32 (by simp) (by simp)) with
    ⟨e, s4, d1, d2⟩ | ⟨x4, s4, y4, t4, d1, d2, d3, d4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, b1, d1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none d2 _)
  rw [on_bind_some (a := Ref.grind (powG 2) >>= fun _ => Ref.chal) d2]
  simp only [bind_tc_ok, uncurry_apply_pair, a1, b1, d1, branch_ok]
  step*
  exact meets_ok rfl ⟨by simp only [*], d3⟩ d4

theorem close_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim : F)
    (w : Array F 5#usize) :
    aggregate_verify.outer.keccak_layers.close I J s claim w ⦃ r s' c => Meets Rep (fun x y => φ c = y.1 ∧ φ x = y.2) r s'
      ((Ref.close (fun x => tab φ w.val x) (φ claim)).on g t) ⦄ := by
  unfold aggregate_verify.outer.keccak_layers.close
  rw [Ref.close, round_reads]
  rcases call_cases (read_some_spec h hJ s t ht 5#usize 5#usize le_rfl) with
    ⟨e, s2, e1, e2⟩ | ⟨a, s2, l, t2, e1, e2, ⟨hl, ha⟩, e4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, e1, branch_err, residual_err]
    exact meets_err (on_bind_none e2 _)
  rw [on_bind_some (a := times Ref.read 5) e2]
  rcases call_cases (round_chal_spec (I := I) hJ s2 t2 e4 5#u32 (by simp) (by simp)) with
    ⟨e, s3, f1, f2⟩ | ⟨x, s3, y, t3, f1, f2, f3, f4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, e1, f1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none f2 _)
  rw [on_bind_some (a := Ref.grind (powG 5) >>= fun _ => Ref.chal) f2]
  simp only [bind_tc_ok, uncurry_apply_pair, e1, f1, branch_ok]
  step as ⟨one, h1⟩
  step with close_loop_spec h w a x claim one h1 as ⟨c, hc'⟩
  refine meets_ok rfl ⟨?_, f3⟩ f4
  rw [hc', closeLoop_close _ _ _ _ (fun x => tab φ w.val x) (fun i => pt l i) (fun _ => rfl) (fun i => by rw [ha]), f3]

theorem chal_state {t t' : Tx} {y : E2} (h1 : ¬ t.link.fresh) (h2 : t.link.read + 2 ≤ 110)
    (h : Ref.chal.on g t = some (y, t')) : ¬ t'.link.fresh ∧ t'.link.read = t.link.read + 2 := by
  rw [on_chal_open h1 h2] at h
  cases h
  exact ⟨h1, rfl⟩

theorem chals_spec (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (n : Usize) (h1 : ¬ t.link.fresh)
    (h2 : t.link.read + 2 * n.val ≤ 110) : chals I J s n ⦃ r s' =>
      Meets Rep (fun x y => y.length = n.val ∧ x.val.map φ = y) r s' ((Ref.chals n.val).on g t) ⦄ := by
  unfold chals chals_loop Ref.chals
  apply range_loop _ _ (fun k (p : T × alloc.vec.Vec F) => ∃ t', (times Ref.chal k).on g t = some (p.2.val.map φ, t') ∧
    Rep p.1 t' ∧ p.2.val.length = k ∧ ¬ t'.link.fresh ∧ t'.link.read = t.link.read + 2 * k)
  · rintro it it' ⟨s1, a⟩ ⟨t', a1, a2, a3, -⟩ hn
    simp only [chals_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    exact meets_ok a1 ⟨by simpa using a3, rfl⟩ a2
  · rintro k it it' ⟨s1, a⟩ hk ⟨t', a1, a2, a3, a4, a5⟩ hn
    dsimp only at a1 a2 a3
    rcases call_cases (hJ.chal s1 t' a2 a4 (by omega)) with ⟨e, s2, e1, e2⟩ | ⟨x, s2, y, t2, e1, e2, e3, e4⟩
    · simp only [chals_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok, e1, branch_err, residual_err]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [uncurry'_pair]
      exact meets_err (times_none (k := k.val + 1) ((on_bind_some a1 _).trans (on_bind_none e2 _)) _ hk)
    · simp only [chals_loop.body, hn, bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
      obtain ⟨f1, f2⟩ := chal_state a4 (by omega) e2
      step as ⟨a', ha⟩
      refine .inl ⟨_, rfl, t2, ?_, e4, by simp [ha, a3], f1, by omega⟩
      rw [ha, List.map_append, List.map_singleton, e3]
      exact (on_bind_some a1 _).trans (on_bind_some e2 _)
  · simp
  · exact ⟨t, rfl, ht, rfl, h1, rfl⟩

theorem top_point_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (v : Usize)
    (hv : v.val ≤ 32) :
    top_point I J s v ⦃ r s' => Meets Rep (fun x y => φ x.1 = y.1 ∧ x.2.val.map φ = List.ofFn y.2) r s'
      ((Ref.ground (powG (13 + v.val)) ((Decode.elem e2).pair (reads e2 (9 + v.val)))).on g t) ⦄ := by
  unfold top_point
  have hc : (UScalar.cast .U32 v).val = v.val := by scalar_tac
  have e0 : Ref.ground (powG (13 + v.val)) ((Decode.elem e2).pair (reads e2 (9 + v.val))) =
      Ref.grind (powG (13 + v.val)) >>= fun _ => Ref.chal >>= fun a => Ref.chals (9 + v.val) >>= fun l =>
        pure (a, fun i : Fin (9 + v.val) => pt l i) := by
    rw [ground_eq (powG_ne_zero _) _ (by simp only [w_pair, w_elem, w_reads]; omega), pull_pair, pull_elem, pull_reads]
    simp only [bind_assoc, pure_bind]
  rw [e0]
  simp only [lift, bind_tc_ok]
  step as ⟨d, hd⟩
  have hd' : d.val = 13 + v.val := by omega
  rcases call_cases (hJ.pow s t d ht (by omega) (by omega)) with ⟨e, s1, a1, a2⟩ | ⟨x1, s1, y1, t1, a1, a2, -, a4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, branch_err, residual_err]
    exact meets_err (on_bind_none (hd' ▸ a2) _)
  rw [on_bind_some (hd' ▸ a2)]
  obtain ⟨f1, f2⟩ := grind_state (powG_ne_zero _) a2
  rcases call_cases (hJ.chal s1 t1 a4 f1 (by omega)) with ⟨e, s2, b1, b2⟩ | ⟨x2, s2, y2, t2, b1, b2, b3, b4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, b1, branch_ok, branch_err, residual_err]
    exact meets_err (on_bind_none b2 _)
  rw [on_bind_some b2]
  obtain ⟨f3, f4⟩ := chal_state f1 (by omega) b2
  simp only [bind_tc_ok, uncurry_apply_pair, a1, b1, branch_ok]
  step as ⟨m, hm⟩
  have hm' : m.val = 9 + v.val := by omega
  rcases call_cases (chals_spec (I := I) hJ s2 t2 b4 m f3 (by omega)) with
    ⟨e, s3, c1, c2⟩ | ⟨x3, s3, y3, t3, c1, c2, ⟨c3, c5⟩, c4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, c1, branch_err, residual_err]
    exact meets_err (on_bind_none (hm' ▸ c2) _)
  rw [hm'] at c2
  simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, c1, branch_ok]
  exact meets_ok (on_bind_some c2 _) ⟨b3, c5.trans (ofFn_pt (c3.trans hm')).symm⟩ c4

theorem top_rounds_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (sz : Sizes)
    (hs : SizesOk sz ly) (claim : F) (r0 : Slice F) (hr : r0.length = 9 + ly.fv) :
    top_rounds I J s sz claim r0 ⦃ r s' c =>
      Meets Rep (fun x y => φ c = y.1 ∧ x.length = 9 + ly.fv ∧ tab φ x.val = y.2) r s'
        ((Ref.rounds (fun k => Ref.eqRound (topDeg ly.lu ly.lf k) (tab φ r0.val k)) (φ claim) (9 + ly.fv)).on g t) ⦄ := by
  unfold top_rounds top_rounds_loop
  have hf := fits_small hs.fits
  have hv := hs.v
  step as ⟨i0, hi0⟩
  step as ⟨i1, hi1'⟩
  have hi1 : i1.val = 9 + ly.fv := by omega
  apply range_loop _ _ (fun k (p : T × F × alloc.vec.Vec F) => ∃ t',
    (Ref.rounds (fun k => Ref.eqRound (topDeg ly.lu ly.lf k) (tab φ r0.val k)) (φ claim) k).on g t = some ((φ p.2.1, tab φ p.2.2.val), t') ∧
    Rep p.1 t' ∧ p.2.2.val.length = k)
  · rintro it it' ⟨s1, c, a⟩ ⟨t', a1, a2, a3⟩ hn
    simp only [top_rounds_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    exact meets_ok (hi1 ▸ a1) ⟨rfl, a3.trans hi1, rfl⟩ a2
  · rintro k it it' ⟨s1, c, a⟩ hk ⟨t', a1, a2, a3⟩ hn
    dsimp only at a1 a2 a3
    simp only [top_rounds_loop.body, hn, bind_tc_ok, uncurry_apply_pair]
    have hdeg : (if k < 6#usize then ok (it', 2#u32) else do
        let i8 ← if k < 9#usize then ok 3#u32 else do
          let i9 ← k - 9#usize
          Sizes.top_deg sz i9
        ok (it', i8)) ⦃ it2 d => it2 = it' ∧ d.val = topDeg ly.lu ly.lf k.val ⦄ := by
      split
      · simp [topDeg, show k.val < 6 by scalar_tac]
      split
      · simp [topDeg, show ¬ k.val < 6 by scalar_tac, show k.val < 9 by scalar_tac]
      step as ⟨j, hj⟩
      step with top_deg_spec sz hs as ⟨d, hd⟩
      rw [hd, show j.val + 9 = k.val by scalar_tac]
    step with hdeg as ⟨it2, d, hit, hd⟩
    subst hit
    step as ⟨o, ho'⟩
    have ho : φ o = tab φ r0.val k.val := by rw [ho', tab_getElem φ]
    rcases call_cases3 (eq_round_spec h hJ s1 t' a2 c o d (by rw [hd, topDeg]; split_ifs <;> simp)
      (by rw [hd, topDeg]; split_ifs <;> simp)) with
      ⟨e, s2, c2, e1, e2⟩ | ⟨x, s2, c2, y, t2, e1, e2, ⟨e3, e5⟩, e4⟩
    · rw [ho, hd] at e2
      simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, e1, branch_err, residual_err]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [uncurry'_pair]
      exact meets_err (rounds_none (k := k.val + 1) ((on_bind_some a1 _).trans (on_bind_none e2 _)) _ (by omega))
    · rw [ho, hd] at e2
      simp only [bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
      step as ⟨a', ha⟩
      refine .inl ⟨_, rfl, t2, ?_, e4, by simp [ha, a3]⟩
      rw [ha, tab_concat, a3, e3, e5]
      exact (on_bind_some a1 _).trans (on_bind_some e2 _)
  · simp
  · exact ⟨t, rfl, ht, rfl⟩

theorem cubics_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim : F) :
    cubics I J s claim ⦃ r s' c => Meets Rep (fun x y => φ c = y.1 ∧ tab φ x.val = y.2) r s'
      ((Ref.rounds (fun _ => Ref.cubic) (φ claim) 9).on g t) ⦄ := by
  unfold cubics cubics_loop
  step as ⟨z, hz⟩
  apply range_loop _ _ (fun k (p : T × F × Array F 9#usize) => ∃ t',
    (Ref.rounds (fun _ => Ref.cubic) (φ claim) k).on g t = some ((φ p.2.1, tab φ p.2.2.val), t') ∧ Rep p.1 t')
  · rintro it it' ⟨s1, c, a⟩ ⟨t', a1, a2⟩ hn
    simp only [cubics_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    exact meets_ok a1 ⟨rfl, rfl⟩ a2
  · rintro k it it' ⟨s1, c, a⟩ hk ⟨t', a1, a2⟩ hn
    dsimp only at a1 a2
    simp only [cubics_loop.body, hn, bind_tc_ok, uncurry_apply_pair]
    have hk' : k.val < 9 := hk
    rcases call_cases3 (cubic_spec h hJ s1 t' a2 c) with
      ⟨e, s2, c2, e1, e2⟩ | ⟨x, s2, c2, y, t2, e1, e2, ⟨e3, e5⟩, e4⟩
    · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, e1, branch_err, residual_err]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [uncurry'_pair]
      exact meets_err (rounds_none (k := k.val + 1) ((on_bind_some a1 _).trans (on_bind_none e2 _)) _ hk')
    · simp only [bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
      step as ⟨a', ha⟩
      refine .inl ⟨_, rfl, t2, ?_, e4⟩
      rw [ha, Array.set_val_eq, tab_set φ _ _ _ (by simp; omega), e3, e5]
      exact (on_bind_some a1 _).trans (on_bind_some e2 _)
  · simp
  · exact ⟨t, by rw [Array.repeat_val, tab_replicate_zero φ _ _ hz]; rfl, ht⟩

theorem eq_rounds_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim : F)
    (rt : Slice F) (v : Usize) (hv : v.val ≤ rt.length) :
    eq_rounds I J s claim rt v ⦃ r s' c =>
      Meets Rep (fun x y => φ c = y.1 ∧ x.length = v.val ∧ tab φ x.val = y.2) r s'
        ((Ref.rounds (fun k => Ref.eqRound 2 (tab φ rt.val k)) (φ claim) v.val).on g t) ⦄ := by
  unfold eq_rounds eq_rounds_loop
  apply range_loop _ _ (fun k (p : T × F × alloc.vec.Vec F) => ∃ t',
    (Ref.rounds (fun k => Ref.eqRound 2 (tab φ rt.val k)) (φ claim) k).on g t = some ((φ p.2.1, tab φ p.2.2.val), t') ∧
    Rep p.1 t' ∧ p.2.2.val.length = k)
  · rintro it it' ⟨s1, c, a⟩ ⟨t', a1, a2, a3⟩ hn
    simp only [eq_rounds_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    exact meets_ok a1 ⟨rfl, a3, rfl⟩ a2
  · rintro k it it' ⟨s1, c, a⟩ hk ⟨t', a1, a2, a3⟩ hn
    dsimp only at a1 a2 a3
    simp only [eq_rounds_loop.body, hn, bind_tc_ok, uncurry_apply_pair]
    step as ⟨o, ho'⟩
    have ho : φ o = tab φ rt.val k.val := by rw [ho', tab_getElem φ]
    rcases call_cases3 (eq_round_spec h hJ s1 t' a2 c o 2#u32 (by simp) (by simp)) with
      ⟨e, s2, c2, e1, e2⟩ | ⟨x, s2, c2, y, t2, e1, e2, ⟨e3, e5⟩, e4⟩
    · rw [ho] at e2
      simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, e1, branch_err, residual_err]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [uncurry'_pair]
      exact meets_err (rounds_none (k := k.val + 1) ((on_bind_some a1 _).trans (on_bind_none e2 _)) _ (by omega))
    · rw [ho] at e2
      simp only [bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
      step as ⟨a', ha⟩
      refine .inl ⟨_, rfl, t2, ?_, e4, by simp [ha, a3]⟩
      rw [ha, tab_concat, a3, e3, e5]
      exact (on_bind_some a1 _).trans (on_bind_some e2 _)
  · simp
  · exact ⟨t, rfl, ht, rfl⟩

theorem column_rounds_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (claim : F)
    (n : Usize) :
    column_rounds I J s claim n ⦃ r s' c =>
      Meets Rep (fun x y => φ c = y.1 ∧ x.length = n.val ∧ tab φ x.val = y.2) r s'
        ((Ref.rounds (fun _ => Ref.column) (φ claim) n.val).on g t) ⦄ := by
  unfold column_rounds column_rounds_loop
  apply range_loop _ _ (fun k (p : T × F × alloc.vec.Vec F) => ∃ t',
    (Ref.rounds (fun _ => Ref.column) (φ claim) k).on g t = some ((φ p.2.1, tab φ p.2.2.val), t') ∧
    Rep p.1 t' ∧ p.2.2.val.length = k)
  · rintro it it' ⟨s1, c, a⟩ ⟨t', a1, a2, a3⟩ hn
    simp only [column_rounds_loop.body, hn, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    exact meets_ok a1 ⟨rfl, a3, rfl⟩ a2
  · rintro k it it' ⟨s1, c, a⟩ hk ⟨t', a1, a2, a3⟩ hn
    dsimp only at a1 a2 a3
    simp only [column_rounds_loop.body, hn, bind_tc_ok, uncurry_apply_pair]
    rcases call_cases3 (column_round_spec h hJ s1 t' a2 c) with
      ⟨e, s2, c2, e1, e2⟩ | ⟨x, s2, c2, y, t2, e1, e2, ⟨e3, e5⟩, e4⟩
    · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, e1, branch_err, residual_err]
      refine .inr ⟨_, rfl, ?_⟩
      simp only [uncurry'_pair]
      exact meets_err (rounds_none (k := k.val + 1) ((on_bind_some a1 _).trans (on_bind_none e2 _)) _ (by omega))
    · simp only [bind_tc_ok, uncurry_apply_pair, e1, branch_ok]
      step as ⟨a', ha⟩
      refine .inl ⟨_, rfl, t2, ?_, e4, by simp [ha, a3]⟩
      rw [ha, tab_concat, a3, e3, e5]
      exact (on_bind_some a1 _).trans (on_bind_some e2 _)
  · simp
  · exact ⟨t, rfl, ht, rfl⟩

theorem read_slices_spec (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) :
    read_slices I J s ⦃ r s' =>
      Meets Rep (fun x y => x.val.map φ = List.ofFn y) r s' ((recv (list e2 64)).on g t) ⦄ := by
  unfold read_slices
  rcases call_cases (hJ.list s t ht) with ⟨e, s1, a1, a2⟩ | ⟨x, s1, y, t1, a1, a2, a3, a4⟩
  · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, branch_err, residual_err]
    exact meets_err a2
  have hl : alloc.vec.Vec.len x = 64#usize := by
    have := congrArg List.length a3
    simp only [List.length_map, List.length_ofFn] at this
    scalar_tac
  simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry'_pair, a1, hl, decide_true, check_true, branch_ok]
  exact meets_ok a2 a3 a4

end Refine.Aggregate.Layers
