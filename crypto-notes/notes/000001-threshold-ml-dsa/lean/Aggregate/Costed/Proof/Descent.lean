import Aggregate.Costed.Statement
import Aggregate.Descent.Proof.Players
import Aggregate.Proof.Lazy
import Cost.Proof.Control.All
/-! The descent for programs. -/
noncomputable section
namespace Aggregate.Costed.Proof
open Classical Common Descent Cost Finset Format
open Cost.Data (code)
open Aggregate.Lazy.Proof (only)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {S : Shape} {Named : Type} [Data Place]
  [Nonempty Place] [Data F.List'] [Data F.Salt] [Data D.Entry] [Data D.Trapdoor] [Nonempty D.Trapdoor]
  (M : Format F S Named) (run : F.Held → Named → S.Run)

theorem decode_code {α : Type} [Data α] [Nonempty α] (h : Function.Injective (code : α → Val)) (a : α) :
    decode (code a) = a := Function.leftInverse_invFun h a
theorem code_decode {α : Type} [Data α] [Nonempty α] {v : Val} (h : Codes α v) : code (decode v : α) = v :=
  Function.invFun_eq h

/-- The answers of link to calls. -/
abbrev host {Q : Type} (R : Q → Type) [Data Q] [∀ x, Data (R x)] : (x : Val ⊕ ℕ × Val) → Low R Val
  | .inl v => if h : Codes Q v then code <$> call (R := Two R fun _ => Val) (Sum.inl h.choose) else pure (.num 0)
  | .inr z => call (R := Two R fun _ => Val) (Sum.inr z)
theorem host_code {Q : Type} (R : Q → Type) [Data Q] [∀ x, Data (R x)] (hi : Function.Injective (code : Q → Val)) (x : Q) :
    host R (.inl (code x)) = code <$> call (R := Two R fun _ => Val) (Sum.inl x) := by
  have c : Codes Q (code x) := ⟨x, rfl⟩
  rw [host, dif_pos c]
  exact congrArg (fun y => (code <$> call (R := Two R fun _ => Val) (Sum.inl y) : Low R Val)) (hi c.choose_spec)

theorem looked (h1 : Function.Injective (code : F.List' ⊕ Place → Val)) (h2 : Function.Injective (code : D.Entry → Val))
    {β : Type} [Data β] (T : D.Table) (ν) (tab) (l : List Place) (k : D.Table → β) :
    ((((coded ((Lazy.look (Q := F.List' ⊕ Place) (R := Reply F) (fun b => call (Sum.inr b)) l).bind fun t => .ret (k t))).via
      fun x => (call (Sum.inl x) : Run Val)).via (host (Reply F))).serve (keeps ν) tab).via (Lazy.given T) =
      .ret (code (k (only T l)), tab) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    simp only [Lazy.look, bind_eq, pure_eq, call_bind, ask_bind, bind_assoc', ret_bind, coded, Prog.via]
    rw [host_code _ h1]
    simp only [map_eq, call_bind, ask_bind, ret_bind, serve_ask, keeps, Prog.via, Lazy.given, pure_eq]
    have c : Codes (Reply F (.inr i)) (code (T i)) := ⟨T i, rfl⟩
    erw [dif_pos c]
    rw [show c.choose = T i from h2 c.choose_spec]
    exact ih fun t => k (Function.update t i (T i))

/-- The code that runs c and then the step down. -/
abbrev after (j : ℕ) (c : Code) : Code := .comp (.box (M.top + (j + 1))) (.pair .id c)
theorem exec_after (hM : M.Lawful run) (j : ℕ) (c : Code) (a : Place) (st : Val) (K : D.Trapdoor) (s : F.Salt) (T : D.Table)
    (room : (code a).size + (code K).size ≤ M.room) :
    (M.exec (Reply F) (after M j c) (.pair (.pair (code a) st) (code (K, s)))).via (Lazy.given T) =
      ((M.exec (Reply F) c (.pair (.pair (code a) st) (code (K, s)))).via (Lazy.given T)).bind fun r =>
        .ret (if Codes (M.Said × M.Words) r.1 then code (M.next j a K (only T (M.reads (decode r.1 : M.Said × M.Words).1))
          (decode r.1)) else .num 0, r.2 + M.fee + r.1.size + 4) := by
  have ia : Function.Injective (code : Place → Val) := fun x y e =>
    Sum.inr_injective (hM.codes.1 (congrArg (Val.pair (.num 1)) e))
  simp only [exec, aside, link, Cost.run, bind_eq, pure_eq, map_eq, ret_bind, bind_assoc', Quantum.via_bind, serve_bind,
    Lazy.Proof.via_ret, serve_ret]
  refine congrArg _ (funext fun r => ?_)
  have steps : 1 + r.1.2 + 1 + (M.fee + r.1.1.size + 1) + 1 = r.1.2 + M.fee + r.1.1.size + 4 := by omega
  have low : ¬ M.top + (j + 1) < M.top := by omega
  have ne : M.top + (j + 1) ≠ M.top := by omega
  simp only [library, Val.fst, Val.snd, low, ne, if_false, steps, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  by_cases c : Codes (M.Said × M.Words) r.1.1
  · obtain ⟨y, hy⟩ := id c
    have c' : Codes (Place × D.Trapdoor × M.Said × M.Words) (.pair (code a) (.pair (code K) r.1.1)) := ⟨(a, K, y), by rw [← hy]; rfl⟩
    erw [if_pos ⟨Nat.lt_add_of_pos_right (Nat.succ_pos _), room, c'⟩, if_pos c, decode_code ia, decode_code hM.codes.2.2.1]
    rw [Format.down, map_eq]
    erw [looked hM.codes.1 hM.codes.2.1]
    rfl
  · erw [if_neg fun h => c (let ⟨z, hz⟩ := h.2.2; ⟨z.2.2, (Val.pair.inj (Val.pair.inj hz).2).2⟩), if_neg c]
    rfl

theorem pr_le_one {α : Type} (p : PMF α) (E : α → Prop) : pr p E ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one ((p.toOuterMeasure.mono (Set.subset_univ _)).trans 
    (((p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)).trans ENNReal.ofReal_one.symm).le)

theorem law_eq (P : Program) (E : Out S → Prop) : pr ((M.programs run).law P) E =
    (wp (challenge (M.player M.Said P)) fun r => ind (E (out run r.1 (r.2.elim M.lose M.move)))).toReal := by
  show pr (law run _) E = _
  rw [Descent.law, Descent.Proof.pr_map, Descent.Proof.challenge_then, Env.law_map, Descent.Proof.pr_map, Descent.Proof.pr_law]

/-- The extractor and then the step down. -/
def stepped (j : ℕ) (E : Program) : Program := ⟨E.names, after M j E.plays, E.steps + M.fee + M.long + 4⟩
theorem stepped_cost {j J : ℕ} (hj : j < J) (E : Program) : (stepped M j E).cost ≤ E.cost + M.fee + M.long + J + M.top.size + 9 := by
  have : (M.top + (j + 1)).size ≤ M.top.size + (j + 1) := Nat.size_le.2 (by
    have h1 := Nat.lt_size_self M.top
    have h2 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    rw [pow_add]
    nlinarith [Nat.zero_le M.top])
  simp only [stepped, Program.cost, Code.size]
  omega
theorem stepped_wins (hM : M.Lawful run) (j : ℕ) (E : Program) :
    pr (Env.closed.law (challenge (M.player (M.Said × M.Words) E))) (fun r => ∃ y ∈ r.2, M.Served run j r.1 y) ≤
      pr ((M.programs run).law (stepped M j E)) (Win S j) := by
  have is : Function.Injective (code : M.Said → Val) := fun x y e =>
    congrArg Prod.fst (hM.codes.2.2.2 (a₁ := (x, choice M.more)) (a₂ := (y, choice M.more)) (congrArg (Val.pair · _) e))
  rw [law_eq, Descent.Proof.pr_law]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _)) ?_
  simp only [challenge, player, stepped, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_bind, serve_ret]
  refine wp_mono _ fun n => mean_mono D.world fun z hz => mean_mono (unif F.Salt) fun s _ => ?_
  rw [exec_after M run hM j _ _ _ _ _ _ (hM.fits _ z hz), serve_bind, wp_bind]
  refine wp_mono _ fun r => ?_
  simp only [serve_ret, wp_ret]
  refine ind_mono fun ⟨y, hy, served⟩ => ?_
  split_ifs at hy with ok
  · obtain rfl : decode r.1.1 = y := Option.some.inj hy
    obtain ⟨win, long⟩ := hM.steps j ⟨_, _, _, s, r.2⟩ _ _ (fun β hβ => Lazy.Proof.only_eq _ hβ) served
    rw [if_pos ok.2, if_pos ⟨(Nat.add_le_add_left long _).trans (by omega), _, rfl⟩, decode_code is]
    exact win
  · cases hy

theorem le_value {J g : ℕ} {P : Program} (h : P.cost ≤ g) : pr ((M.programs run).law P) (Win S J) ≤ M.value run J g :=
  le_ciSup (f := fun P : {P : Program // P.cost ≤ g} => pr ((M.programs run).law P.1) (Win S J))
    ⟨1, fun _ ⟨_, e⟩ => e ▸ pr_le_one _ _⟩ ⟨P, h⟩
theorem value_nonneg (J g : ℕ) : 0 ≤ M.value run J g := Real.iSup_nonneg fun _ => Descent.Proof.pr_nonneg _ _

theorem one_level (hM : M.Lawful run) {grow εF εK a J j} (hp : M.Premises run grow εF εK a J) (hj : j < J) (g : ℕ) :
    √(M.value run (j + 1) g) ≤ √(εF g + εK g + M.value run j (grow g + M.fee + M.long + J + M.top.size + 9)) + a g := by
  obtain ⟨f0, k0, a0⟩ := hp.1 g
  refine Real.sqrt_le_iff.2 ⟨by positivity, Real.iSup_le (fun ⟨P, hP⟩ => ?_) (by positivity)⟩
  obtain ⟨E, hE, hk⟩ := (hp.2 j hj).2 g P hP
  have low := (stepped_wins M run hM j E).trans (le_value M run ((stepped_cost M hj E).trans (by omega :
    _ ≤ grow g + M.fee + M.long + J + M.top.size + 9)))
  have split : pr ((M.programs run).law P) (Win S (j + 1)) ≤ εF g + pr ((M.programs run).law P) (Accepted S j) :=
    (Descent.Proof.pr_le_add _ (Descent.Proof.win_split j)).trans (add_le_add_left ((hp.2 j hj).1 g P hP) _)
  have := Descent.Proof.sqrt_add_sq_le f0 (add_nonneg k0 (value_nonneg M run j _)) a0 (Descent.Proof.pr_nonneg _ _)
    (hk.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right low _)) _))
  rw [← add_assoc] at this
  exact (Real.sqrt_le_iff.1 ((Real.sqrt_le_sqrt split).trans this)).2

theorem descends : M.Descends run := by
  intro hM grow εF εK a J g hp
  set up := fun g => grow g + M.fee + M.long + J + M.top.size + 9
  have key : ∀ j ≤ J, ∀ g, √(M.value run j g) ≤ √(∑ k ∈ range j, (εF (up^[k] g) + εK (up^[k] g)) +
      M.value run 0 (up^[j] g)) + ∑ k ∈ range j, a (up^[k] g) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj g
      have e0 : ∀ g, 0 ≤ εF g + εK g := fun g => add_nonneg (hp.1 g).1 (hp.1 g).2.1
      have h4 := Descent.Proof.sqrt_add_sq_le (e0 g) (add_nonneg (sum_nonneg fun k _ => e0 _) (value_nonneg M run _ _))
        (sum_nonneg fun k _ => (hp.1 _).2.2) (value_nonneg M run _ _) (ih (by omega) (up g))
      rw [sum_range_succ', sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      rw [add_comm _ (εF g + εK g), add_assoc (εF g + εK g)]
      linarith [one_level M run hM hp (Nat.lt_of_succ_le hj) g]
  exact (Real.sqrt_le_iff.1 (key J le_rfl g)).2

/-! ## Cost counts work -/
section Tallies
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {m : α → ℕ}
theorem tally_calls {β : Type} {p : Prog Q R β} {c k : ℕ} (h : p.Calls (fun _ => true) c) : Tally (fun _ j => j ≤ k + c) p k := by
  induction p generalizing c k with
  | ret a => exact Nat.le_add_right k c
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => (ih r (c := c - 1) (h.2 r)).mono fun _ j hj => by have : 1 ≤ c := h.1; omega
theorem tally_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls (fun _ => true) 1) {p : Prog Q R α}
    {k k' : ℕ} (s : σ) (hp : Tally (fun a j => j ≤ m a) p k) (hk : k' ≤ k) : Tally (fun r j => j ≤ m r.1) (p.serve h s) k' := by
  induction p generalizing s k k' with
  | ret a => exact hk.trans hp
  | draw l g ih => exact fun b => ih b s (hp b) hk
  | ask x g ih => exact (tally_calls (hh x s)).bind fun r j hj => ih r.1 r.2 (hp r.1) (by omega)
theorem tally_via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, (h x).Calls (fun _ => true) 1) {p : Prog Q R α}
    {k k' : ℕ} (hp : Tally (fun a j => j ≤ m a) p k) (hk : k' ≤ k) : Tally (fun a j => j ≤ m a) (p.via h) k' := by
  induction p generalizing k k' with
  | ret a => exact hk.trans hp
  | draw l g ih => exact fun b => ih b (hp b) hk
  | ask x g ih => exact (tally_calls (hh x)).bind fun r j hj => ih r (hp r) (by omega)
theorem coded_calls {β : Type} [Data β] [Data Q] [∀ x, Data (R x)] {p : Prog Q R β} {c : ℕ} (h : p.Calls (fun _ => true) c) :
    (coded p).Calls (fun _ => true) c := by
  induction p generalizing c with
  | ret a => trivial
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih =>
    refine ⟨h.1, fun w => ?_⟩
    dsimp only
    split_ifs
    exacts [ih _ (h.2 _), trivial]
end Tallies

theorem fair (hM : M.Lawful run) : M.library.Fair := fun j v => by
  simp only [library]
  split_ifs with l h h0
  · exact M.lentFair j v
  · omega
  · refine calls_mono (coded_calls (calls_bind (b := 0) (Lazy.Proof.calls_look (fun _ => ?_) _)
      fun _ => trivial)) ((hM.fair _).trans (Nat.le_add_right _ _))
    exact ⟨le_rfl, fun _ => trivial⟩
  all_goals trivial

theorem exec_tally (hM : M.Lawful run) (c v) (T : D.Table) :
    Tally (fun r j => j ≤ r.2) ((M.exec (Reply F) c v).via (Lazy.given T)) 0 := by
  refine tally_via (m := fun r : Val × ℕ => r.2) (k := 0) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) ?_ le_rfl
  refine Tally.bind (tally_serve (m := fun r : Val × ℕ => r.2) (k := 0) (fun x s => ?_) _ (tally_via (k := 0) (fun x => ?_)
    (Controls.calls _ (fair M run hM) c v) le_rfl) le_rfl) fun _ _ h => h
  · cases x with
    | inl x => exact ⟨le_rfl, fun _ => trivial⟩
    | inr z =>
      simp only [keeps]
      split
      exacts [trivial, fun _ => trivial]
  · cases x with
    | inl x =>
      dsimp only
      split_ifs
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | inr z => exact ⟨le_rfl, fun _ => trivial⟩

theorem salts_tally {α : Type} {m : α → ℕ} (X : Finset F.Salt) (n : ℕ) (p : Prog F.List' (fun _ => F.Salt) α) (k : ℕ) (L)
    (hp : Tally (fun a j => j ≤ m a) p k) :
    wp (p.serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) L)
      (fun r => ind (m r.1 ≤ n ∧ ∃ x ∈ r.2, x.2 ∈ X)) ≤
      if k ≤ n then ind (∃ x ∈ L, x.2 ∈ X) + (n - k : ℕ) * (X.card / Fintype.card F.Salt) else 0 := by
  induction p generalizing k L with
  | ret a =>
    split_ifs with h
    · exact (ind_mono And.right).trans le_self_add
    · exact (ind_false fun w => h (hp.trans w.1)).le
  | draw μ g ih => exact mean_le μ fun b _ => ih b k L (hp b)
  | ask l g ih =>
    refine (mean_mono (unif F.Salt) fun s _ => ih s (k + 1) _ (hp s)).trans ?_
    by_cases h : k + 1 ≤ n
    · have h1 := mean_unif_set (X : Set F.Salt) X.card (by simp)
      simp only [h, if_true, Nat.le_of_succ_le h]
      calc _ ≤ mean (unif F.Salt) fun s => Common.ind (s ∈ (X : Set F.Salt)) + (ind (∃ x ∈ L, x.2 ∈ X) +
            (n - (k + 1) : ℕ) * (X.card / Fintype.card F.Salt)) := by
            refine mean_mono (unif F.Salt) fun s _ => ?_
            rw [← add_assoc]
            exact add_le_add_left ((Common.ind_mono (by simp)).trans (ind_or_le _ _)) _
        _ ≤ _ := by
            rw [mean_add_const, show n - k = n - (k + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul, ← add_assoc _ (_ * _),
              add_comm]
            gcongr
    · simp only [h, if_false]
      exact (mean_const _ _).le.trans bot_le

theorem counts : M.Counts run := by
  refine fun hM g => ⟨fun P => ?_, ?_, fun E X P hP ht => ?_⟩
  · have pos (c : Code) : 1 ≤ c.size := by cases c <;> simp [Code.size]
    have := pos P.names; have := pos P.plays
    unfold Program.cost; omega
  · have := Controls.finite_reductions (g + 2)
    refine Finite.of_injective (β := {M : Reduction // M.size ≤ g + 2} × Fin (g + 1)) (fun P => have h := P.2
      (⟨⟨P.1.names, P.1.plays, .id, .id⟩, by simp only [Reduction.size, Code.size, Program.cost] at h ⊢; omega⟩,
        ⟨P.1.steps, by unfold Program.cost at h; omega⟩)) fun ⟨⟨a, b, c⟩, _⟩ ⟨⟨a', b', c'⟩, _⟩ e => ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq, Reduction.mk.injEq, Fin.mk.injEq, and_true] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    rfl
  · rw [law_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
    simp only [ENNReal.ofReal_natCast, challenge, player, bind_eq, pure_eq, map_eq, wp_bind, wp_ret, sample_bind, wp_draw,
      serve_bind, serve_ret]
    refine (wp_mono _ fun n => mean_le D.world fun z _ => mean_le (unif F.Salt) fun s _ => ?_).trans (wp_const _ _).le
    refine le_trans (wp_mono _ fun r => ind_mono fun h => ?_)
      ((salts_tally (m := fun r : Val × ℕ => r.2) X g _ 0 [] (exec_tally M run hM _ _ _)).trans (by simp [ind]))
    refine ⟨?_, (ht _ _ h).2⟩
    by_contra long
    have : ¬ (n.2 + r.1.2 + r.1.1.size ≤ P.steps ∧ Codes M.Said r.1.1) := fun w => long (by unfold Program.cost at hP; omega)
    rw [if_neg this] at h
    exact hM.loses (ht _ _ h).1

/-- The code of a constant. -/
def quote : Val → Code | .num n => .num n | .pair a b => .pair (quote a) (quote b)
theorem quote_size (v : Val) : (quote v).size = v.size := by
  induction v with
  | num n => rfl
  | pair a b iha ihb => simp only [quote, Code.size, Val.size, iha, ihb]
theorem run_quote (E : Library) (v x : Val) : Cost.run E (quote v) x = .ret (v, v.size) := by
  induction v with
  | num n => rfl
  | pair a b iha ihb => simp only [quote, Cost.run, iha, ihb, bind_eq, pure_eq, ret_bind, Val.size]
/-- The program, with fixed words beside its output. -/
def paired (w : M.Words) (P : Program) : Program := ⟨P.names, .pair P.plays (quote (code w)), P.steps + 2 * (code w).size + 2⟩
theorem paired_cost (w : M.Words) (P : Program) : (paired M w P).cost ≤ P.cost + (3 * (code w).size + 3) := by
  simp only [paired, Program.cost, Code.size, quote_size]
  omega
theorem paired_serves (hM : M.Lawful run) (w : M.Words) (P : Program) (j : ℕ) (E : Out S → Prop)
    (hE : ∀ o, E o → Accepted S j o ∧ S.level o.kid ≠ j + 1) : pr ((M.programs run).law P) E ≤
      pr (Env.closed.law (challenge (M.player (M.Said × M.Words) (paired M w P)))) fun r => ∃ y ∈ r.2, M.Served run j r.1 y := by
  rw [law_eq, Descent.Proof.pr_law]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _)) ?_
  simp only [challenge, player, paired, exec, aside, link, Cost.run, run_quote, bind_eq, pure_eq, map_eq, wp_bind, wp_ret,
    sample_bind, wp_draw, serve_bind, serve_ret, ret_bind, Quantum.via_bind, Lazy.Proof.via_ret]
  refine wp_mono _ fun n => mean_mono D.world fun z _ => mean_mono (unif F.Salt) fun s _ => wp_mono _ fun r =>
    ind_mono fun h => ?_
  split_ifs at h with ok
  · have e : Val.pair r.1.1.1 (code w) = code ((decode r.1.1.1 : M.Said), w) := by rw [← code_decode ok.2]; simp [code, code_decode ok.2]
    refine ⟨(decode r.1.1.1, w), ?_, (hE _ h).1, fun lv => absurd lv (hE _ h).2⟩
    rw [if_pos ⟨by simp only [Val.size]; omega, _, e.symm⟩, e, decode_code hM.codes.2.2.2]
    rfl
  · exact absurd (hE _ h).1.1.1 hM.loses

theorem idles : M.Idles run := by
  intro hM w εK a j c
  refine ⟨fun grow h g P hP => ?_, fun h0 hard g P hP => ⟨paired M w P, (paired_cost M w P).trans (Nat.add_le_add_right hP _), ?_⟩⟩
  · obtain ⟨P', hc, le⟩ := h g P hP
    refine ⟨paired M w P', (paired_cost M w P').trans (Nat.add_le_add_right hc _), le.trans (add_le_add_left (Real.sqrt_le_sqrt
      (add_le_add_right (paired_serves M run hM w P' j _ fun o ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) _)) _)⟩
    exact ⟨⟨⟨h1, h2, h3, h4, Nat.le_succ_of_le h5, h6⟩, fun e => by omega⟩, by omega⟩
  · have h1 := Descent.Proof.pr_le_add ((M.programs run).law P) (E := Accepted S j)
      (F := fun o => Accepted S j o ∧ S.level o.kid ≠ j + 1) (G := fun o => Accepted S j o ∧ S.level o.kid = j + 1)
      fun o ho => (Classical.em _).symm.imp (And.intro ho) (And.intro ho)
    have h2 := Descent.Proof.sqrt_add_sq_le (Descent.Proof.pr_nonneg ((M.programs run).law P)
      fun o => Accepted S j o ∧ S.level o.kid ≠ j + 1) (h0 g).1 (h0 g).2 (Descent.Proof.pr_nonneg _ _) (hard g P hP)
    refine (Real.sqrt_le_sqrt h1).trans (h2.trans (add_le_add_left (Real.sqrt_le_sqrt ?_) _))
    rw [add_comm]
    exact add_le_add_right (paired_serves M run hM w P j _ fun _ h => h) _

theorem win_up {j J : ℕ} (h : j ≤ J) {o : Descent.Out S} (w : Win S j o) : Win S J o :=
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1.trans h, w.2.2.2.2.2⟩

theorem met_at (J : ℕ) : M.Premises run (fun _ => 2) (M.value run J) (M.value run J) 0 J := by
  refine ⟨fun g => ⟨value_nonneg _ _ _ _, value_nonneg _ _ _ _, le_rfl⟩, fun j hj => ⟨fun g P hP => ?_, fun g P hP => ⟨⟨.id, .id, 0⟩, le_rfl, ?_⟩⟩⟩
  · exact (Descent.Proof.pr_mono _ fun o h => win_up hj h.1).trans (le_value M run hP)
  · have h1 : pr ((M.programs run).law P) (Accepted S j) ≤ M.value run J g :=
      (Descent.Proof.pr_mono _ fun o h => win_up hj h.1).trans (le_value M run hP)
    simp only [Pi.zero_apply, add_zero]
    exact Real.sqrt_le_sqrt (h1.trans (le_add_of_nonneg_right (Descent.Proof.pr_nonneg _ _)))
theorem zero_le (J g : ℕ) : M.value run 0 g ≤ M.value run J g :=
  Real.iSup_le (fun P => (Descent.Proof.pr_mono _ fun o h => win_up (Nat.zero_le J) h).trans (le_value M run P.2)) (value_nonneg _ _ _ _)
theorem circle : M.Circle run := fun J => ⟨met_at M run J, zero_le M run J⟩

theorem tests {ι κ : Type} {P : ℕ} (T : Trapdoor ι κ) (t : Tuple ι κ P) : Tests T t := by
  intro hP
  have : NeZero P := ⟨hP.ne'⟩
  refine ⟨fun ⟨a, b, c, g, h⟩ => ⟨a, b, c, _, fun k => Tree.least T t k + (t.phase k - (Tree.least T t k + T.Λ *
    (if ∃ i ∈ t.set, T.star = some i then Tree.divide T t else 0) k : ℤ)).val, g, fun n => if_neg fun ⟨i, hi, e⟩ => n i hi e,
    fun k => ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), le_sub_iff_add_le'.1 (h k), ?_⟩⟩, fun hr ⟨a, b, c, X, ν, g, z, h⟩ => ?_⟩
  · push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · have eq : (if ∃ i ∈ t.set, T.star = some i then Tree.divide T t else 0) = X := by
      split_ifs with s
      · funext k
        obtain ⟨lo, hi, e⟩ := h k
        obtain ⟨d, e'⟩ := (hr s).2.2 X (g s) k
        have w := (hr s).2.1 k
        unfold Tree.most Tree.least at w
        have lo' : 0 ≤ ν k - Tree.least T t k := sub_nonneg.2 lo
        have hi' : ν k - Tree.least T t k < T.Λ := by unfold Tree.least; linarith
        rw [Tree.divide, e, ← Int.cast_sub, ZMod.val_intCast, Int.emod_eq_of_lt (by nlinarith) (by nlinarith), add_sub_assoc,
          add_comm, Int.add_mul_ediv_left _ _ (by linarith), Int.ediv_eq_zero_of_lt lo' hi', zero_add]
      · exact (z fun i hi e => s ⟨i, hi, e⟩).symm
    refine ⟨a, b, c, eq ▸ g, fun k => ?_⟩
    obtain ⟨lo, hi, e⟩ := h k
    rw [eq, e, ← Int.cast_sub, ZMod.val_intCast, show T.Λ * X k + ν k - (Tree.least T t k + T.Λ * X k) =
      ν k - Tree.least T t k by ring]
    have d : 0 ≤ ν k - Tree.least T t k := sub_nonneg.2 lo
    refine le_trans ?_ (sub_le_sub_right hi _)
    have := Int.mul_ediv_add_emod (ν k - Tree.least T t k) P
    have := mul_nonneg (Nat.cast_nonneg (α := ℤ) P) (Int.ediv_nonneg d (Nat.cast_nonneg P))
    omega
end Aggregate.Costed.Proof
