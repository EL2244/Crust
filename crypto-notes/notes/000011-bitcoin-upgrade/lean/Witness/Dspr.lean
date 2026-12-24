import Proof.DsprForms
/-!
Attackers that pin the game of Appendix H, and variants of the game that are lost.
`lone Y D` is the probability `π` that a fixed target is lone.
-/
set_option linter.unusedSectionVars false
open Sylvanite Sylvanite.Privacy ENNReal Classical Finset
namespace Upgrade.Dspr.Witness
variable {S T M Y : Type} [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y] (D : Finset M)

variable (Y) in
noncomputable def lone : ℝ := (1 - 1 / Fintype.card Y) ^ (D.card - 1)

/-! ### The game with other rules -/

variable (S T M Y) in
abbrev Rules := (S × T × M → Y) → S → (c : Call S T M) → State T M → Answer S Y c × State T M

/-- The game, with the calls answered by `a`. -/
noncomputable def gameWith (a : Rules S T M Y) (A : Attacker S T M Y) : PMF (Option Bool) := do
  let H ← PMF.uniformOfFintype (S × T × M → Y)
  let P ← PMF.uniformOfFintype S
  let o ← A.run (fun c s => pure (a H P c s)) {}
  pure (verdict D H P o)

theorem game_eq (A : Attacker S T M Y) : game D A = gameWith D (answer D) A := rfl

/-- Requests under a target's tweak are answered. -/
noncomputable def lateRequests : Rules S T M Y
  | H, P, .request t m, s => if s.revealed then (none, s) else (some (H (P, t, m)), { s with tweaks := t :: s.tweaks })
  | H, P, c, s => answer D H P c s

/-- A target may have the tweak of an earlier request. -/
noncomputable def lateTargets : Rules S T M Y
  | H, P, .target t m, s =>
    if s.revealed ∨ (∃ m', (t, m') ∈ s.targets) ∨ m ∉ D then (none, s)
    else (some (H (P, t, m)), { s with tweaks := t :: s.tweaks, targets := (t, m) :: s.targets })
  | H, P, c, s => answer D H P c s

theorem ex_lone_eq (P : S) (t : T) {m : M} (hm : m ∈ D) :
    Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => if Lone D H P t m then 1 else 0) = miss Y ^ (D.card - 1) := by
  have := ex_look (fun _ => none) (P, t, m) fun (y : Y) H => if ∀ m' ∈ D, H (P, t, m') = y → m' = m then 1 else 0
  refine Eq.trans (by congr!) (this.trans ((ex_congr _ fun v _ => ?_).trans (ex_const _ _)))
  rw [← card_erase_of_mem hm, ← card_image_of_injective (f := fun m' => (P, t, m')) _ fun a b e => by simpa using e,
    ← ex_miss _ v]
  congr! 2 with H
  congr 1
  simp only [forall_mem_image, mem_erase, Option.getD_none, eq_iff_iff]
  refine ⟨fun h z hz e => hz.1 (h z hz.2 ?_), fun h z hz e => by_contra fun n => h ⟨n, hz⟩ ?_⟩
  · rw [lay, fix, Function.update_of_ne (by simp [hz.1])]; exact e
  · rwa [lay, fix, Function.update_of_ne (by simp [n])] at e

/-- If the result is `yes` for a lone target and `no` otherwise. -/
theorem outcome {a : Rules S T M Y} {A : Attacker S T M Y} {t : T} {m : M} (hm : m ∈ D) (yes no : Option Bool)
    (h : ∀ H P, (A.run (fun c s => PMF.pure (a H P c s)) {}).map (verdict D H P) =
      PMF.pure (if Lone D H P t m then yes else no)) (r : Option Bool) :
    (gameWith D a A r).toReal = (if yes = r then lone Y D else 0) + if no = r then 1 - lone Y D else 0 := by
  have l : (miss Y ^ (D.card - 1)).toReal = lone Y D := by rw [toReal_pow, miss_toReal, lone]
  have l1 : miss Y ^ (D.card - 1) ≤ 1 := pow_le_one' tsub_le_self _
  have nl : ∀ P : S, Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => if Lone D H P t m then 0 else 1)
      = 1 - miss Y ^ (D.card - 1) := fun P => by
    refine ENNReal.eq_sub_of_add_eq' one_ne_top ?_
    rw [← ex_lone_eq D P t hm, ← ex_add]
    exact (ex_congr _ fun H _ => by split_ifs <;> simp).trans (ex_const _ _)
  have e : gameWith D a A r = (if yes = r then miss Y ^ (D.card - 1) else 0) + if no = r then 1 - miss Y ^ (D.card - 1) else 0 := by
    rw [← pr_point]
    simp only [gameWith, bind, pr_bind_ex]
    rw [Hidden.ex_comm]
    refine (ex_congr _ fun P _ => ?_).trans (ex_const _ _)
    trans Ex (PMF.uniformOfFintype (S × T × M → Y)) fun H => if (if Lone D H P t m then yes else no) = r then 1 else 0
    · refine ex_congr _ fun H _ => ?_
      rw [← ex_pure _ fun o => if o = r then 1 else 0, ← h, ex_map]
      refine ex_congr _ fun o _ => ?_
      rw [pr_eq_ex]; exact (ex_pure _ _).trans (by congr)
    by_cases y : yes = r <;> by_cases n : no = r <;> simp only [y, n, ite_true, ite_false, add_zero, zero_add]
    · rw [add_tsub_cancel_of_le l1]; exact (ex_congr _ fun H _ => by simp).trans (ex_const _ _)
    · rw [← ex_lone_eq D P t hm]; exact ex_congr _ fun H _ => by by_cases l : Lone D H P t m <;> simp [l, n]
    · rw [← nl P]; exact ex_congr _ fun H _ => by by_cases l : Lone D H P t m <;> simp [l, y]
    · exact (ex_congr _ fun H _ => by by_cases l : Lone D H P t m <;> simp [l, y, n]).trans (ex_const _ _)
  rw [e, toReal_add (by split_ifs; exacts [ne_top_of_le_ne_top one_ne_top l1, zero_ne_top]) (by split_ifs <;> simp), ← l]
  congr 1
  · split_ifs <;> rfl
  · split_ifs
    · rw [toReal_sub_of_le l1 one_ne_top, toReal_one]
    · rfl

/-- With as many messages as hashes, `π ≥ 0.36`. -/
theorem lone_ge (h : D.card = Fintype.card Y) : 0.36 ≤ lone Y D := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Y))
  rw [lone, h, hn, Nat.succ_sub_one]
  rcases n.eq_zero_or_pos with rfl | p
  · norm_num
  have p : (0 : ℝ) < n := by exact_mod_cast p
  have a : (1 + 1 / n : ℝ) ^ n ≤ Real.exp 1 := by simpa using Real.one_add_inv_pow_le_exp (n := n)
  have b : (1 - 1 / (n.succ : ℕ) : ℝ) = (1 + 1 / n : ℝ)⁻¹ := by push_cast; field_simp; ring
  have := Real.exp_one_lt_d9
  rw [b, inv_pow, le_inv_comm₀ (by norm_num) (by positivity)]
  exact a.trans (by norm_num; linarith)

/-! ### Claims without a query -/

/-- Asks for one target and claims it. -/
def blind (t : T) (m : M) : Attacker S T M Y := .query (.target t m) fun _ => .pure (some (t, m))

theorem blind_free (t : T) (m : M) : (blind t m : Attacker S T M Y).Cost cost 0 := .query _ _ 0 fun _ => .pure _ _

/-- Right and wrong claims both occur. -/
theorem blind_odds (t : T) {m : M} (hm : m ∈ D) :
    right D (blind t m : Attacker S T M Y) = lone Y D ∧ wrong D (blind t m : Attacker S T M Y) = 1 - lone Y D := by
  have := outcome D (a := answer D) (A := (blind t m : Attacker S T M Y)) (t := t) hm (some true) (some false) fun H P => by
    by_cases l : Lone D H P t m <;> simp [blind, answer, hm, PMF.pure_map, verdict, l]
  exact ⟨(this _).trans (by simp), (this _).trans (by simp)⟩

/-- The theorem fails if there are few messages. -/
theorem few_messages (t : T) {m : M} (hm : m ∈ D) (h : 4 * D.card ≤ Fintype.card Y) :
    1 / 2 ≤ right D (blind t m : Attacker S T M Y) - wrong D (blind t m : Attacker S T M Y) := by
  have hN : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have n : (1 : ℝ) / Fintype.card Y ≤ 1 := by rw [div_le_one] <;> linarith
  have a := one_add_mul_le_pow (a := -(1 / Fintype.card Y : ℝ)) (by linarith) (D.card - 1)
  have b : ((D.card - 1 : ℕ) : ℝ) * (1 / Fintype.card Y) ≤ 1 / 4 := by
    have : ((4 * (D.card - 1) : ℕ) : ℝ) ≤ Fintype.card Y := by exact_mod_cast le_trans (by omega) h
    rw [mul_one_div, div_le_iff₀ (by linarith)]; push_cast at this; linarith
  rw [(blind_odds D t hm).1, (blind_odds D t hm).2, lone, sub_eq_add_neg 1 (1 / _ : ℝ)]
  linarith

/-- A claim on a message that is not a target counts for nothing. -/
theorem no_target (x : T × M) : game D (.pure (some x) : Attacker S T M Y) = PMF.pure none := by
  simp [game, bind, pure]

/-- What is refused. -/
theorem refusals (H : S × T × M → Y) (P : S) (t : T) (m m' : M) (s : State T M) :
    (s.revealed → answer D H P (.request t m) s = (none, s) ∧ answer D H P (.target t m) s = (none, s)) ∧
    ((t, m') ∈ s.targets → answer D H P (.request t m) s = (none, s)) ∧
    (t ∈ s.tweaks ∨ m ∉ D → answer D H P (.target t m) s = (none, s)) :=
  ⟨fun h => by simp [answer, h], fun h => ite_eq_left (.inr ⟨_, h⟩), fun h => ite_eq_left (.inr h)⟩

/-- What is answered: any number of requests under one tweak, and targets under new tweaks. -/
theorem answers (H : S × T × M → Y) (P : S) (t : T) (m : M) (s : State T M) (h : ¬ s.revealed) :
    ((∀ m', (t, m') ∉ s.targets) → (answer D H P (.request t m) s).1 = some (H (P, t, m))) ∧
    (t ∉ s.tweaks → m ∈ D → (answer D H P (.target t m) s).1 = some (H (P, t, m))) :=
  ⟨fun a => by simp [answer, h, a], fun a b => by simp [answer, h, a, b]⟩

/-! ### Reading all other hashes -/

/-- The answers to a list of calls. -/
def collect (ask : M → Comp (Call S T M) (Answer S Y) (Option Y)) : List M → Comp (Call S T M) (Answer S Y) (List (Option Y))
  | [] => .pure []
  | m :: l => ask m >>= fun y => collect ask l >>= fun ys => .pure (y :: ys)

theorem collect_cost {ask : M → Comp (Call S T M) (Answer S Y) (Option Y)} {w : ℕ} (h : ∀ m, (ask m).Cost cost w) :
    ∀ l, (collect ask l).Cost cost (l.length * w)
  | [] => .pure _ _
  | m :: l => (h m).bind' (fun _ => (collect_cost h l).bind (m := 0) fun _ => .pure _ _) (by simp [add_mul, add_comm])

theorem collect_run {ask : M → Comp (Call S T M) (Answer S Y) (Option Y)} {h} (I : State T M → Prop) (f : M → Option Y)
    (step : ∀ m s, I s → ∃ s', I s' ∧ (ask m).run h s = PMF.pure (f m, s')) :
    ∀ l s, I s → ∃ s', I s' ∧ (collect ask l).run h s = PMF.pure (l.map f, s')
  | [], s, i => ⟨s, i, rfl⟩
  | m :: l, s, i => by
    obtain ⟨s1, i1, e1⟩ := step m s i
    obtain ⟨s2, i2, e2⟩ := collect_run I f step l s1 i1
    exact ⟨s2, i2, by simp [collect, e1, e2]⟩

theorem lone_iff (H : S × T × M → Y) (P : S) (t : T) (m : M) :
    some (H (P, t, m)) ∉ (D.erase m).toList.map (fun z => some (H (P, t, z))) ↔ Lone D H P t m := by
  simp only [List.mem_map, mem_toList, mem_erase, Option.some.injEq, not_exists, not_and, Lone, and_imp]
  exact ⟨fun h z hz e => by_contra fun n => h z n hz e, fun h z n hz e => n (h z hz e)⟩

/-- Claims the target if its hash `y` is not among `ys`. -/
noncomputable def decide' (t : T) (m : M) (y : Option Y) (ys : List (Option Y)) : Attacker S T M Y :=
  .pure (if y ∈ ys then none else some (t, m))

/-- Learns the seed and queries all other messages. -/
noncomputable def search (t : T) (m : M) : Attacker S T M Y :=
  .query (.target t m) fun y => .query .reveal fun P =>
    collect (fun z => .query (.query (P, t, z)) fun v => .pure (some v)) (D.erase m).toList >>= decide' t m y

/-- With `|D| - 1` queries, every lone target is found and no claim is wrong. -/
theorem search_wins (t : T) {m : M} (hm : m ∈ D) :
    (search D t m : Attacker S T M Y).Cost cost (D.card - 1) ∧
    right D (search D t m : Attacker S T M Y) = lone Y D ∧ wrong D (search D t m : Attacker S T M Y) = 0 := by
  have := outcome D (a := answer D) (A := (search D t m : Attacker S T M Y)) (t := t) hm (some true) none fun H P => by
    obtain ⟨s, rfl, e⟩ := collect_run (ask := fun z => .query (.query (P, t, z)) fun v => .pure (some v))
      (h := fun c s => PMF.pure (answer D H P c s)) (· = ⟨[t], [(t, m)], true⟩) (fun z => some (H (P, t, z)))
      (fun z s i => ⟨s, i, by simp [answer]⟩) (D.erase m).toList _ rfl
    have l := lone_iff D H P t m
    simp only [search, Comp.run_query, PMF.pure_bind, Comp.run_bind]
    simp only [answer, hm, Bool.false_eq_true, List.not_mem_nil, not_true, or_self, ite_false] at e ⊢
    rw [e, PMF.pure_bind, decide', Comp.run_pure, PMF.pure_map]
    by_cases k : Lone D H P t m
    · simp only [l.2 k]; simp [verdict, k]
    · simp only [not_not.1 (mt l.1 k)]; simp [verdict, k]
  refine ⟨.query' (fun _ => .query' (fun P => ?_) (zero_add _).le) (zero_add _).le,
    (this _).trans (by simp), (this _).trans (by simp)⟩
  exact (collect_cost (w := 1) (fun _ => .query _ _ 0 fun _ => .pure _ _) _).bind' (m := 0) (fun _ => .pure _ _)
    (by simp [hm])

/-- Requests the other hashes after the target. -/
noncomputable def after (t : T) (m : M) : Attacker S T M Y :=
  .query (.target t m) fun y => collect (fun z => Comp.ask (R := Answer S Y) (.request t z)) (D.erase m).toList >>= decide' t m y

/-- Requests the other hashes before the target. -/
noncomputable def before (t : T) (m : M) : Comp (Call S T M) (Answer S Y) (Option (T × M)) :=
  collect (fun z => Comp.ask (R := Answer S Y) (.request t z)) (D.erase m).toList >>= fun ys =>
    .query (.target t m) fun y => decide' t m y ys

/-- Without the rule on requests, an attacker gains `π` with no query. -/
theorem late_requests_lose (t : T) {m : M} (hm : m ∈ D) :
    (after D t m : Attacker S T M Y).Cost cost 0 ∧
    (gameWith D (lateRequests D) (after D t m : Attacker S T M Y) (some true)).toReal = lone Y D ∧
    (gameWith D (lateRequests D) (after D t m : Attacker S T M Y) (some false)).toReal = 0 := by
  have := outcome D (a := lateRequests D) (A := (after D t m : Attacker S T M Y)) (t := t) hm (some true) none fun H P => by
    obtain ⟨s, ⟨i, j⟩, e⟩ := collect_run (ask := fun z => Comp.ask (R := Answer S Y) (.request t z))
      (h := fun c s => PMF.pure (lateRequests D H P c s)) (fun s => s.targets = [(t, m)] ∧ s.revealed = false)
      (fun z => some (H (P, t, z))) (fun z s i => ⟨{ s with tweaks := t :: s.tweaks }, i, by simp [lateRequests, i.2]⟩)
      (D.erase m).toList ⟨[t], [(t, m)], false⟩ ⟨rfl, rfl⟩
    have l := lone_iff D H P t m
    have a : lateRequests D H P (.target t m) {} = (some (H (P, t, m)), ⟨[t], [(t, m)], false⟩) := by
      simp [lateRequests, answer, hm]
    simp only [after, Comp.run_query, PMF.pure_bind, Comp.run_bind, a]
    rw [e, PMF.pure_bind, decide', Comp.run_pure, PMF.pure_map]
    by_cases k : Lone D H P t m
    · simp only [l.2 k]; simp [verdict, k, i]
    · simp only [not_not.1 (mt l.1 k)]; simp [verdict, k]
  refine ⟨.query' (n := 0) (fun _ => ?_) le_rfl, (this _).trans (by simp), (this _).trans (by simp)⟩
  exact (collect_cost (w := 0) (fun _ => .ask _) _).bind' (m := 0) (fun _ => .pure _ _) (by simp)

/-- Without the rule on targets, the same. -/
theorem late_targets_lose (t : T) {m : M} (hm : m ∈ D) :
    (before D t m : Attacker S T M Y).Cost cost 0 ∧
    (gameWith D (lateTargets D) (before D t m : Attacker S T M Y) (some true)).toReal = lone Y D ∧
    (gameWith D (lateTargets D) (before D t m : Attacker S T M Y) (some false)).toReal = 0 := by
  have := outcome D (a := lateTargets D) (A := (before D t m : Attacker S T M Y)) (t := t) hm (some true) none fun H P => by
    obtain ⟨s, ⟨i, j⟩, e⟩ := collect_run (ask := fun z => Comp.ask (R := Answer S Y) (.request t z))
      (h := fun c s => PMF.pure (lateTargets D H P c s)) (fun s => s.targets = [] ∧ s.revealed = false)
      (fun z => some (H (P, t, z)))
      (fun z s i => ⟨{ s with tweaks := t :: s.tweaks }, i, by simp [lateTargets, answer, i.1, i.2]⟩)
      (D.erase m).toList {} ⟨rfl, rfl⟩
    have l := lone_iff D H P t m
    have a : lateTargets D H P (.target t m) s = (some (H (P, t, m)), ⟨t :: s.tweaks, [(t, m)], false⟩) := by
      simp [lateTargets, hm, i, j]
    simp only [before, Comp.run_bind]
    rw [e, PMF.pure_bind, Comp.run_query, PMF.pure_bind, a, decide', Comp.run_pure, PMF.pure_map]
    by_cases k : Lone D H P t m
    · simp only [l.2 k]; simp [verdict, k]
    · simp only [not_not.1 (mt l.1 k)]; simp [verdict, k]
  refine ⟨?_, (this _).trans (by simp), (this _).trans (by simp)⟩
  exact (collect_cost (w := 0) (fun _ => .ask _) _).bind' (m := 0) (fun _ => .query _ _ 0 fun _ => .pure _ _) (by simp)

/-- In the game itself these requests are refused, and the attacker is as blind as before. -/
theorem late_requests_refused (t : T) {m : M} (hm : m ∈ D) :
    right D (after D t m : Attacker S T M Y) = lone Y D ∧ wrong D (after D t m : Attacker S T M Y) = 1 - lone Y D := by
  have := outcome D (a := answer D) (A := (after D t m : Attacker S T M Y)) (t := t) hm (some true) (some false) fun H P => by
    obtain ⟨s, rfl, e⟩ := collect_run (ask := fun z => Comp.ask (R := Answer S Y) (.request t z))
      (h := fun c s => PMF.pure (answer D H P c s)) (· = ⟨[t], [(t, m)], false⟩)
      (fun _ => none) (fun z s i => ⟨s, i, by simp [answer, i]⟩) (D.erase m).toList _ rfl
    have a : answer D H P (.target t m) {} = (some (H (P, t, m)), ⟨[t], [(t, m)], false⟩) := by simp [answer, hm]
    simp only [after, Comp.run_query, PMF.pure_bind, Comp.run_bind, a]
    rw [e, PMF.pure_bind, decide', Comp.run_pure, PMF.pure_map]
    by_cases k : Lone D H P t m <;> simp [verdict, k]
  exact ⟨(this _).trans (by simp), (this _).trans (by simp)⟩

/-! ### Quantum attackers -/

/-- A classical attacker is a quantum one with any register, with the same meaning and cost. -/
theorem classical_is_quantum (G : Quantum.Reg (S × T × M)) (A : Attacker S T M Y) :
    ∃ B : QAttacker S T M Y G, B.den = A ∧ ∀ q, A.Cost cost q → B.Cost (Quantum.weight 1 cost) q := by
  refine ⟨A.subst fun c => Comp.ask (R := SumR Quantum.OpR (Answer S Y)) (.inr c), ?_, fun q h => h.subst fun c => Comp.Cost.ask (w := Quantum.weight 1 cost) (.inr c)⟩
  rw [QAttacker.den, Quantum.den, Comp.sim_subst]
  generalize G.init = ψ
  induction A with
  | pure a => rfl
  | query c k ih => exact congrArg (Comp.query c) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

/-- The basis state `b` of a qubit. -/
noncomputable def ket (b : Bool) : Quantum.Ket Bool := ⟨Pi.single b 1, by cases b <;> simp⟩

/-- One qubit, and all inputs of `H`. -/
noncomputable abbrev qubit : Quantum.Reg (S × T × M) := { W := Bool, D := univ, init := ket false }

/-- The query that flips the qubit if `H x = y`. -/
noncomputable def flip (x : S × T × M) (y : Option Y) : Quantum.Query (fun _ => Y) (qubit : Quantum.Reg (S × T × M)) where
  at' _ := some x
  σ H := if some (H x) = y then Equiv.swap false true else Equiv.refl _
  dom _ _ _ := mem_univ _
  reads H H' w h := by rw [h x rfl]
  keeps _ _ := rfl

/-- The measurement of the qubit. -/
noncomputable def look : Quantum.Instr Bool where
  n := 2
  K i := Matrix.diagonal (Pi.single (decide (i = 1)) 1)
  sum := by ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, Matrix.diagonal]

theorem born_ket (b : Bool) : (look.born (ket b)).map Prod.fst = PMF.pure (if b then (1 : Fin 2) else 0) := by
  rw [Quantum.Instr.born, PMF.map_comp]
  erw [PMF.map_id]
  ext i
  erw [PMF.ofFintype_apply, PMF.pure_apply]
  cases b <;> fin_cases i <;> simp [look, ket, Matrix.mulVec_diagonal, Pi.single_apply]

theorem readAll_run {Q C σ : Type} [DecidableEq Q] {R : C → Type} {hash : Q → Comp C R Y} {h} {H : Q → Y} {s : σ}
    (e : ∀ x, (hash x).run h s = PMF.pure (H x, s)) :
    ∀ l, ∃ F, (Quantum.readAll (R := fun _ => Y) hash l).run h s = PMF.pure (F, s) ∧ ∀ x ∈ l, F x = H x
  | [] => ⟨_, rfl, by simp⟩
  | x :: l => by
    obtain ⟨F, a, b⟩ := readAll_run e l
    refine ⟨Function.update F x (H x), by simp [Quantum.readAll, e, a], fun z hz => ?_⟩
    by_cases k : z = x
    · simp [k]
    · rw [Function.update_of_ne k, b z ((List.mem_cons.1 hz).resolve_left k)]

/-- Tests the one other message by a query on the register. -/
noncomputable def probe (t : T) (m m' : M) : QAttacker S T M Y qubit :=
  .query (.inr (.target t m)) fun y => .query (.inr .reveal) fun P => .query (.inl (.query (flip (P, t, m') y))) fun _ =>
    .query (.inl (.act look)) fun i : Fin 2 => .pure (if i = 1 then none else some (t, m))

/-- A query on the register is counted once and reads the function of the game. -/
theorem probe_wins (t : T) {m m' : M} (h : m ≠ m') :
    (probe t m m' : QAttacker S T M Y qubit).Cost (Quantum.weight 1 cost) 1 ∧
    (probe t m m' : QAttacker S T M Y qubit).Cost (Quantum.weight 0 cost) 0 ∧
    right {m, m'} (probe t m m' : QAttacker S T M Y qubit).den = 1 - 1 / Fintype.card Y ∧
    wrong {m, m'} (probe t m m' : QAttacker S T M Y qubit).den = 0 := by
  have := outcome {m, m'} (a := answer {m, m'}) (A := (probe t m m' : QAttacker S T M Y qubit).den) (t := t)
    (mem_insert_self _ _) (some true) none fun H P => by
    obtain ⟨F, a, b⟩ := readAll_run (hash := fun x => Comp.ask (R := Answer S Y) (.query x))
      (h := fun c s => PMF.pure (answer {m, m'} H P c s)) (H := H) (s := ⟨[t], [(t, m)], true⟩) (fun x => by simp [answer])
      (univ : Finset (S × T × M)).toList
    have l : Lone {m, m'} H P t m ↔ H (P, t, m') ≠ H (P, t, m) := by simp [Lone, h.symm]
    have a1 : answer {m, m'} H P (.target t m) {} = (some (H (P, t, m)), ⟨[t], [(t, m)], false⟩) := by simp [answer]
    have a2 : answer {m, m'} H P .reveal ⟨[t], [(t, m)], false⟩ = (P, ⟨[t], [(t, m)], true⟩) := rfl
    have k : (ket false).perm ((flip (P, t, m') (some (H (P, t, m)))).σ F) = ket (decide (¬ Lone {m, m'} H P t m)) := by
      simp only [flip, b _ (mem_toList.2 (mem_univ _)), l, Option.some.injEq, not_not]
      refine Subtype.ext (funext fun w => ?_)
      split_ifs with c <;> cases w <;> simp [Quantum.Ket.perm, ket, c]
    simp only [QAttacker.den, Quantum.den, probe, Comp.sim_query, Quantum.step, Comp.run_map, Comp.run_bind, Comp.run_ask,
      PMF.pure_map, PMF.pure_bind, a1, a2]
    erw [a]
    rw [PMF.pure_map, PMF.pure_bind, k]
    erw [Comp.sim_query, Comp.run_bind]
    simp only [Quantum.step, Comp.run_coin, Comp.sim_pure, Comp.run_pure, PMF.pure_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
    erw [← PMF.bind_map (look.born _) Prod.fst fun i : Fin 2 =>
      PMF.pure (verdict {m, m'} H P (if i = 1 then none else some (t, m), ⟨[t], [(t, m)], true⟩)), born_ket, PMF.pure_bind]
    by_cases c : Lone {m, m'} H P t m <;> simp [c, verdict]
  have c : ∀ a, (probe t m m' : QAttacker S T M Y qubit).Cost (Quantum.weight a cost) a := fun a =>
    .query' (fun _ => .query' (fun _ => .query' (n := 0) (fun _ => .query _ _ 0 fun _ => .pure _ _) le_rfl)
      (zero_add _).le) (zero_add _).le
  exact ⟨c 1, c 0, (this _).trans (by simp [lone, h]), (this _).trans (by simp)⟩

/-! ### DM-DSPR and the parameters -/

/-- In DM-DSPR, a query counts once and a message is free. -/
theorem keys_cost {K : Type} (x : K × M) (k : K) : Keys.cost (.inl x) = 1 ∧ Keys.cost (M := M) (.inr k) = 0 := ⟨rfl, rfl⟩

/-- In DM-DSPR, a blind claim has the same odds. -/
theorem keys_blind {K : Type} [Fintype K] [Nonempty M] (k : K) :
    Keys.right (.pure (some k) : Keys.Attacker K M Y) = lone Y (univ : Finset M) := by
  rw [Keys.right, ← pr_point, Keys.pr_game, lone, ← miss_toReal, ← toReal_pow]
  congr 1
  refine (ex_congr _ fun msg _ => ?_).trans (ex_const _ _)
  have := ex_lone_eq (S := Unit) (Y := Y) univ () k (mem_univ (msg k))
  refine Eq.trans (by congr!) ((ex_congr _ fun H _ => ?_).trans this)
  simp [chance, Keys.reduce, Comp.map_def, pr_eq_ex, ex_pure, verdict, Keys.start]

/-- The premises hold for 128-bit seeds, hashes and messages, where the bounds are `2⁻⁷` at `2¹²¹ - 1` classical
and `2⁵⁸` quantum queries. -/
theorem parameters : let B := Fin (2 ^ 128)
    32 ≤ Fintype.card B ∧ Fintype.card B ≤ (univ : Finset B).card ∧
    ((2 ^ 121 - 1 : ℕ) + 1 : ℝ) / Fintype.card B = 1 / 2 ^ 7 ∧ 32 * ((2 ^ 58 : ℕ) : ℝ) ^ 2 / Fintype.card B = 1 / 2 ^ 7 := by
  simp only [card_univ, Fintype.card_fin]; norm_num

end Upgrade.Dspr.Witness
