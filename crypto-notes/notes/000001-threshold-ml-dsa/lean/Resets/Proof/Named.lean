import Resets.Statement.Named
import Resets.Proof.Digests
/-! # The bound for sessions under identifiers -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Prehash
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O I α β σ : Type} {RO : O → Type} [Fintype I] [Nonempty I] {P : Sessions τ O RO} {code : I ↪ ℕ}

theorem beside_answer (E : Env O RO) : (beside I E).answer = under E.answer (keeps fun _ : ℕ => unif I) := by
  funext x ⟨t, s⟩
  rcases x with o | n
  exacts [(keeps_inl E.answer _ o t s).symm, (keeps_inr E.answer _ n t s).symm]
theorem beside_pr (E : Env O RO) (p : Prog (O ⊕ ℕ) (Ids RO I) Prop) : (beside I E).Pr p = (mean E.start fun e =>
    mean (lawWith (under E.answer (keeps fun _ : ℕ => unif I)) p (fun _ => none, e)) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean, beside_answer]; exact congrArg _ (mean_map ..)
theorem repeats_beside {E : Env O RO} (R : Repeats E) : Repeats (beside I E) := by
  have R' := repeats_random fun _ : ℕ => unif I
  have cut : ∀ {γ δ : Type} {l : PMF γ} {g : γ → δ} {a b}, Injective g → l.map g = .pure b → g a = b → l = .pure a := by
    rintro γ δ l g a _ hg e rfl
    have : l.support ⊆ {a} := fun y hy => hg ((PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩))
    exact ext_mean fun φ => by rw [mean_pure, mean_congr l (g' := fun _ => φ a) fun y hy => by rw [this hy], mean_const]
  rintro (o | n) ⟨t, s⟩ _ h₀ <;> obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₀
  · refine ⟨(congrArg (PMF.map _) (R o s r hr).1).trans (PMF.pure_map ..), ?_⟩
    rintro (o' | n') v e
    · exact (congrArg (PMF.map _) ((R o s r hr).2 o' v (cut (a := (v, s)) (fun _ _ y => Prod.ext (Prod.mk.inj y).1
        (Prod.mk.inj (Prod.mk.inj y).2).2) e rfl))).trans (PMF.pure_map ..)
    · exact (congrArg (PMF.map _) (cut (a := (v, t)) (fun _ _ y => Prod.ext (Prod.mk.inj y).1
        (Prod.mk.inj (Prod.mk.inj y).2).1) e rfl)).trans (PMF.pure_map ..)
  · refine ⟨(congrArg (PMF.map _) (R' n t r hr).1).trans (PMF.pure_map ..), ?_⟩
    rintro (o' | n') v e
    · exact (congrArg (PMF.map _) (cut (a := (v, s)) (fun _ _ y => Prod.ext (Prod.mk.inj y).1
        (Prod.mk.inj (Prod.mk.inj y).2).2) e rfl)).trans (PMF.pure_map ..)
    · exact (congrArg (PMF.map _) ((R' n t r hr).2 n' v (cut (a := (v, t)) (fun _ _ y => Prod.ext (Prod.mk.inj y).1
        (Prod.mk.inj (Prod.mk.inj y).2).1) e rfl))).trans (PMF.pure_map ..)
/-- The laws of the protocol's oracles and of identifiers, as one family. -/
def idLaw (ν : (x : O) → PMF (RO x)) : (x : O ⊕ ℕ) → PMF (Ids RO I x) | .inl o => ν o | .inr _ => unif I
def lefts (T : Tab (Ids RO I)) : Tab RO := fun o => T (.inl o)
def rights (T : Tab (Ids RO I)) : Digs ℕ I := fun n => T (.inr n)
attribute [local instance 2000] Classical.propDecidable in
theorem beside_random (ν : (x : O) → PMF (RO x)) (p : Prog (O ⊕ ℕ) (Ids RO I) Prop) :
    (beside I (.random ν)).Pr p = (Env.random (idLaw ν)).Pr p := by
  have := lawWith_abs (h := ro (idLaw (I := I) ν)) (h' := under (ro ν) (keeps fun _ : ℕ => unif I))
    (fun T => (rights T, lefts T)) (fun x T => ?_) p fun _ => none
  · rw [beside_pr, Env.pr_eq_mean]
    refine congrArg _ ((mean_pure ..).trans (Eq.trans ?_ (mean_pure ..).symm))
    exact (congrArg (mean · _) this.symm).trans (mean_map ..)
  rcases x with o | n
  · refine Eq.trans ?_ (keeps_inl (ro ν) _ o (rights T) (lefts T)).symm
    rcases c : T (.inl o) with _ | v
    · rw [ro_none _ c, ro_none (T := lefts T) ν c]
      refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm)
      refine congrArg (PMF.map · (ν o)) (funext fun v => Prod.ext rfl (Prod.ext (funext fun n => update_of_ne Sum.inr_ne_inl ..)
        (funext fun o' => ?_)))
      by_cases e : o' = o
      · subst e; exact (update_self ..).trans (update_self (f := lefts T) ..).symm
      · exact (update_of_ne (fun y => e (Sum.inl.inj y)) ..).trans (update_of_ne (f := lefts T) e ..).symm
    · rw [ro_some _ c, ro_some (T := lefts T) ν c]; refine (PMF.pure_map ..).trans (Eq.trans ?_ (PMF.pure_map ..).symm); rfl
  · refine Eq.trans ?_ (keeps_inr (ro ν) _ n (rights T) (lefts T)).symm
    rcases c : T (.inr n) with _ | v
    · rw [ro_none _ c, ro_none (T := rights T) _ c]
      refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm)
      refine congrArg (PMF.map · (unif I)) (funext fun v => Prod.ext rfl (Prod.ext (funext fun n' => ?_)
        (funext fun o => update_of_ne Sum.inl_ne_inr ..)))
      by_cases e : n' = n
      · subst e; exact (update_self ..).trans (update_self (f := rights T) ..).symm
      · exact (update_of_ne (fun y => e (Sum.inr.inj y)) ..).trans (update_of_ne (f := rights T) e ..).symm
    · rw [ro_some _ c, ro_some (T := rights T) _ c]; refine (PMF.pure_map ..).trans (Eq.trans ?_ (PMF.pure_map ..).symm); rfl

/-! ## The two games agree until two numbers have one identifier -/
def Clash (t : Digs ℕ I) : Prop := Bad (W := fun _ : Empty => Unit) t fun _ => none
theorem not_clash {t : Digs ℕ I} (c : ¬ Clash t) {n m d} (a : t n = some d) (b : t m = some d) : n = m :=
  not_not.1 fun e => c (.inl ⟨n, m, d, e, a, b⟩)
structure Renamed (C : Finset τ.Id) (t : Digs ℕ I) (g : Config (P.named code).plain) (g' : Config P.plain) : Prop where
  pub : g'.log.pub = g.log.pub
  cor : ∀ i, g.log.Corrupt i ↔ i ∈ C
  cor' : ∀ i, g'.log.Corrupt i ↔ i ∈ C
  seen : ∀ i r x o n, .step i r x o n ∈ g.log.events →
    ∃ d, t r.unpair.1 = some d ∧ .step i (Nat.pair (code d) r.unpair.2) x o n ∈ g'.log.events
  came : ∀ i r' x o n, .step i r' x o n ∈ g'.log.events →
    ∃ r d, t r.unpair.1 = some d ∧ r' = Nat.pair (code d) r.unpair.2 ∧ .step i r x o n ∈ g.log.events
  store : ∀ i, (g'.state i).1 = (g.state i).1
  mem : ∀ i n d, t n = some d → (g'.state i).2 (code d) = (g.state i).2 n
  new : ∀ i n, t n = none → (g.state i).2 n = P.fresh
  new' : ∀ i d, (∀ n, t n ≠ some d) → (g'.state i).2 (code d) = P.fresh
  one : ¬ Clash t
variable {C : Finset τ.Id} {t : Digs ℕ I} {g : Config (P.named code).plain} {g' : Config P.plain}
attribute [local instance 2000] Classical.propDecidable in
theorem Renamed.grow (R : Renamed C t g g') {n r} (hr : r ∈ (dig n t).support) (c : ¬ Clash r.2) :
    Renamed C r.2 g g' ∧ r.2 n = some r.1 := by
  have old : ∀ m d, t m = some d → r.2 m = some d := fun _ _ => ro_keeps hr
  refine ⟨⟨R.pub, R.cor, R.cor', fun _ _ _ _ _ a => (R.seen _ _ _ _ _ a).imp fun d y => ⟨old _ _ y.1, y.2⟩,
    fun _ _ _ _ _ a => let ⟨r, d, y⟩ := R.came _ _ _ _ _ a; ⟨r, d, old _ _ y.1, y.2⟩, R.store, fun i m d e => ?_,
    fun i m e => R.new i m ?_, fun i d e => R.new' i d fun m y => e m (old _ _ y), c⟩,
    by rw [(mem_ro _ hr).1, update_self]⟩
  · rcases b : t m with _ | d'
    · rw [R.new i m b]
      exact R.new' i d fun m' y => by obtain rfl := not_clash c (old _ _ y) e; rw [b] at y; cases y
    · cases (old _ _ b).symm.trans e; exact R.mem i m _ b
  · rcases b : t m with _ | d'
    · rfl
    · cases (old _ _ b).symm.trans e
theorem Renamed.same (R : Renamed C t g g') {r r' : ℕ} {d d'} (a : t r.unpair.1 = some d) (b : t r'.unpair.1 = some d')
    (e : Nat.pair (code d) r.unpair.2 = Nat.pair (code d') r'.unpair.2) : r = r' := by
  obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.1 e
  cases code.injective e1
  rw [← Nat.pair_unpair r, ← Nat.pair_unpair r', not_clash R.one a b, e2]
theorem Renamed.logs (R : Renamed C t g g') : Match g.log g'.log where
  card _ := by rw [R.pub]
  given _ x := by rw [R.pub]; exact x
  echo := rfl
  corrupt i := (R.cor' i).trans (R.cor i).symm
  started i r c := fun ⟨_, _, a⟩ => let ⟨k, _, _, _, y⟩ := R.came _ _ _ _ _ a; ⟨k, _, _, y⟩
  both i c y := ⟨fun ⟨_, ⟨_, _, a⟩, _, _, _, b, z⟩ => by
      obtain ⟨k, _, a1, a2, a3⟩ := R.came _ _ _ _ _ a
      obtain ⟨k', _, b1, b2, b3⟩ := R.came _ _ _ _ _ b
      obtain rfl := R.same a1 b1 (a2.symm.trans b2)
      exact ⟨k, ⟨_, _, a3⟩, _, _, _, b3, z⟩,
    fun ⟨_, ⟨_, _, a⟩, _, _, _, b, z⟩ => by
      obtain ⟨_, a1, a2⟩ := R.seen _ _ _ _ _ a
      obtain ⟨_, b1, b2⟩ := R.seen _ _ _ _ _ b
      cases a1.symm.trans b1
      exact ⟨_, ⟨_, _, a2⟩, _, _, _, b2, z⟩⟩
  noted i y := ⟨fun ⟨_, _, _, _, b, z⟩ => let ⟨k, _, _, _, b⟩ := R.came _ _ _ _ _ b; ⟨k, _, _, _, b, z⟩,
    fun ⟨_, _, _, _, b, z⟩ => let ⟨_, _, b⟩ := R.seen _ _ _ _ _ b; ⟨_, _, _, _, b, z⟩⟩
theorem Renamed.stepped (R : Renamed C t g g') {i run x o ns d m} (c : t run.unpair.1 = some d) : Renamed C t
    ⟨g.log.add (.step i run x o ns), update g.state i ((g.state i).1, update (g.state i).2 run.unpair.1 m), g.shared⟩
    ⟨g'.log.add (.step i (Nat.pair (code d) run.unpair.2) x o ns),
      update g'.state i ((g'.state i).1, update (g'.state i).2 (code d) m), g'.shared⟩ := by
  refine ⟨R.pub, fun j => Iff.trans (by simp [Log.Corrupt, Log.add]) (R.cor j),
    fun j => Iff.trans (by simp [Log.Corrupt, Log.add]) (R.cor' j), fun _ _ _ _ _ a => ?_, fun _ _ _ _ _ a => ?_,
    fun j => ?_, fun j n d' e => ?_, fun j n e => ?_, fun j d' e => ?_, R.one⟩
  · rcases List.mem_cons.1 a with a | a
    · cases a; exact ⟨d, c, List.mem_cons_self⟩
    · exact (R.seen _ _ _ _ _ a).imp fun _ y => ⟨y.1, List.mem_cons_of_mem _ y.2⟩
  · rcases List.mem_cons.1 a with a | a
    · cases a; exact ⟨run, d, c, rfl, List.mem_cons_self⟩
    · exact let ⟨r, d, y1, y2, y3⟩ := R.came _ _ _ _ _ a; ⟨r, d, y1, y2, List.mem_cons_of_mem _ y3⟩
  all_goals by_cases a : j = i
  · subst a; simpa using R.store j
  · simpa [a] using R.store j
  · subst a
    simp only [update_self]
    by_cases b : n = run.unpair.1
    · subst b; cases c.symm.trans e; simp
    · rw [update_of_ne b, update_of_ne fun y : code d' = code d => b (not_clash R.one e (code.injective y ▸ c))]; exact R.mem j n d' e
  · simpa [a] using R.mem j n d' e
  · subst a
    simp only [update_self]
    rw [update_of_ne (by rintro rfl; cases c.symm.trans e)]; exact R.new j n e
  · simpa [a] using R.new j n e
  · subst a
    simp only [update_self]
    rw [update_of_ne fun y : code d' = code d => e _ (code.injective y ▸ c)]; exact R.new' j d' e
  · simpa [a] using R.new' j d' e

variable (f : Committee τ → ℕ)
theorem plain_step {O : Type} {RO : O → Type} {P : Sessions τ O RO} (h : (x : O) → σ → PMF (RO x × σ)) {g : Config P.plain}
    {i run x} (c : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) (e : σ) :
    under h (Model.static f : Model P.plain).answer (.step i run x) (g, e) = P.coins.bind fun c =>
      (lawWith h (P.next i (g.state i).1 ((g.state i).2 run.unpair.1) run.unpair.1 (run.unpair.2, x) c) e).map fun y =>
        (some y.1.1, ⟨g.log.add (.step i run x y.1.1.1 y.1.1.2),
          update g.state i ((g.state i).1, update (g.state i).2 run.unpair.1 y.1.2), g.shared⟩, y.2) := by
  simp only [under, answer_step f c, lawWith, lawWith_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun c => ?_)
  rw [serve_onOracles (S := P.plain)]
  simp only [lawWith_bind, lawWith_map, lawWith, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine Eq.trans ?_ (PMF.bind_pure_comp ..); rfl
theorem renamer_step (H : (x : Move P.plain) → σ → PMF (x.Reply × σ)) {i} (hi : i ∉ C) (run x) (u : σ) :
    under H (renamer (code := code) C) (.step i run x) (t, u) = (dig run.unpair.1 t).bind fun r =>
      (H (.step i (Nat.pair (code r.1) run.unpair.2) x) u).map fun y => (y.1, r.2, y.2) := by
  simp only [under, renamer, if_neg hi, lawWith_seq, law_fetch, lawWith_map, lawWith_call, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, comp_def]
def Tie' (C : Finset τ.Id) (u : Config (P.named code).plain × Digs ℕ I × σ) (v : Digs ℕ I × Config P.plain × σ) : Prop :=
  u.2.1 = v.1 ∧ u.2.2 = v.2.2 ∧ Renamed C v.1 u.1 v.2.1
variable (h : (x : O) → σ → PMF (RO x × σ))
theorem renamed_agree (x : Move (P.named code).plain) (u) (v) (y : Tie' C u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tie' C r.2 r'.2 ∨ Clash r'.2.1) 1 0
      (under (under h (keeps fun _ : ℕ => unif I)) (Model.static f : Model (P.named code).plain).answer x u)
      (under (under h (Model.static f : Model P.plain).answer) (renamer C) x v) := by
  obtain ⟨g, t, e⟩ := u
  obtain ⟨_, g', _⟩ := v
  obtain ⟨⟨⟩, ⟨⟩, R⟩ := y
  replace R : Renamed C t g g' := R
  have k1 := keeps_inl h fun _ : ℕ => unif I
  have k2 := keeps_inr h fun _ : ℕ => unif I
  have k3 := fun (p : Prog O RO ((P.Out × List (Note τ)) × P.Mem)) => keeps_law h (fun _ : ℕ => unif I) p
  generalize under h (keeps fun _ : ℕ => unif I) = H at k1 k2 k3 ⊢
  rcases x with (o | n) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · simp only [under, renamer, Model.answer, lawWith_map, lawWith_call, k1, PMF.map_comp]
    exact coupled_maps _ _ _ fun _ _ => .inl ⟨rfl, rfl, rfl, R⟩
  · simp only [under, renamer, Model.answer, lawWith_map, lawWith_call, law_fetch, k2, PMF.map_comp]
    exact coupled_maps _ _ _ fun r hr => or_iff_not_imp_right.2 fun c => ⟨rfl, rfl, rfl, (R.grow hr c).1⟩
  · by_cases hi : i ∈ C
    · rw [under_ret (answer_refused f fun y => y.1 ((R.cor i).2 hi)),
        under_ret (a := (none, t)) (by simp only [renamer]; rw [if_pos hi]; rfl)]
      exact Coupled.pure (.inl ⟨rfl, rfl, rfl, R⟩)
    rw [renamer_step _ hi]
    by_cases d : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ c, ¬ g.log.Started i run c)
    swap
    · obtain ⟨l, c, _, _, a⟩ : x.isLeft ∧ ∃ c, g.log.Started i run c := by
        by_contra b; exact d ⟨fun y => hi ((R.cor i).1 y), fun l c y => b ⟨l, c, y⟩⟩
      obtain ⟨d', a1, a2⟩ := R.seen _ _ _ _ _ a
      have no := answer_refused (S := P.plain) (g := g') (i := i) (run := Nat.pair (code d') run.unpair.2) (x := x) f
        fun y => y.2 l c ⟨_, _, a2⟩
      rw [under_ret (answer_refused f d), dig, ro_some _ a1, PMF.pure_bind, under_ret no, PMF.pure_map]
      exact Coupled.pure (.inl ⟨rfl, rfl, rfl, R⟩)
    rw [plain_step f H d]
    simp only [lawWith_call_seq, k2, k3, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    rw [PMF.bind_comm]
    refine coupled_bind (coupled_support (Coupled.refl _)) ?_
    rintro r _ ⟨rfl, hr⟩
    by_cases c : Clash r.2
    · exact Coupled.of_forall _ fun b hb _ => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; exact .inr c
    obtain ⟨R', has⟩ := R.grow hr c
    rw [plain_step f h ⟨fun y => hi ((R.cor' i).1 y), fun l c ⟨_, _, a⟩ => by
      obtain ⟨k, _, a1, a2, a3⟩ := R'.came _ _ _ _ _ a
      obtain rfl := R'.same has a1 a2
      exact d.2 l c ⟨_, _, a3⟩⟩]
    simp only [Nat.unpair_pair, R'.store i, R'.mem i _ _ has, PMF.map_bind, PMF.map_comp]
    refine coupled_bind (Coupled.refl _) ?_
    rintro c _ rfl
    refine coupled_maps _ _ _ fun y _ => .inl ⟨rfl, rfl, rfl, ?_⟩
    have := R'.stepped (i := i) (x := x) (o := y.1.1.1) (ns := y.1.1.2) (m := y.1.2) has
    rwa [R'.store i] at this
  · rw [under_ret (a := (none, g)) (by simp [Model.answer, Model.static]; rfl), under_ret (a := (none, t)) rfl]
    exact Coupled.pure (.inl ⟨rfl, rfl, rfl, R⟩)
  · exact x.elim

/-! ## The count of identifiers -/
def drawing (x : Move (P.named code).plain) : Bool := x.isOracle || isStep x
theorem table_law (H : (x : Move P.plain) → σ → PMF (x.Reply × σ)) (x : Move (P.named code).plain) (v : Digs ℕ I × σ) :
    (under H (renamer C) x v).map (·.2.1) = .pure v.1 ∨
      drawing x ∧ ∃ n, (under H (renamer C) x v).map (·.2.1) = (dig n v.1).map (·.2) := by
  obtain ⟨t, u⟩ := v
  rcases x with (o | n) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact .inl (by simp only [under, renamer, lawWith_map, lawWith_call, PMF.map_comp]; exact PMF.map_const ..)
  · exact .inr ⟨rfl, n, by simp only [under, renamer, law_fetch, PMF.map_comp]; rfl⟩
  · by_cases hi : i ∈ C
    · exact .inl (by rw [under_ret (a := (none, t)) (by simp only [renamer]; rw [if_pos hi]; rfl), PMF.pure_map])
    · refine .inr ⟨rfl, run.unpair.1, ?_⟩
      rw [renamer_step _ hi, PMF.map_bind]
      exact congrArg _ (funext fun r => (PMF.map_comp ..).trans (PMF.map_const ..))
  · exact .inl (by rw [under_ret (a := (none, t)) rfl, PMF.pure_map])
  · exact x.elim
theorem table_mem (H : (x : Move P.plain) → σ → PMF (x.Reply × σ)) {x : Move (P.named code).plain} {v : Digs ℕ I × σ} {r}
    (hr : r ∈ (under H (renamer C) x v).support) :
    r.2.1 = v.1 ∨ drawing x ∧ ∃ n, ∃ a ∈ (dig n v.1).support, a.2 = r.2.1 := by
  have := (PMF.mem_support_map_iff (·.2.1) _ _).2 ⟨r, hr, rfl⟩
  refine (table_law (C := C) H x v).imp (fun e => ?_) fun ⟨a, n, e⟩ => ⟨a, n, ?_⟩ <;> rw [e] at this
  exacts [(PMF.mem_support_pure_iff ..).1 this, (PMF.mem_support_map_iff ..).1 this]
theorem clash_le (H : (x : Move P.plain) → σ → PMF (x.Reply × σ)) {p : Prog (Move (P.named code).plain) Move.Reply α} {k : ℕ}
    (hp : p.Calls drawing k) (u : σ) : mean (lawWith (under H (renamer C)) p (fun _ => none, u)) (fun r => ind (Clash r.2.1)) ≤
      k * (k * (Fintype.card I : ℝ≥0∞)⁻¹) := by
  refine (mean_lawWith_le_calls (Ψ := fun v : Digs ℕ I × σ => ind (Clash v.1)) (δ := k * (Fintype.card I : ℝ≥0∞)⁻¹)
    (Inv := fun n v => Tab.size v.1 + n ≤ k) (fun x v n l y r hr => le_trans ?_ y) (fun x v n l y => ?_) hp.law hp.law
    (by simp [Tab.size, Tab.dom])).trans (by simp [Clash, Bad])
  · rcases table_mem H hr with e | ⟨b, m, a, ha, e⟩
    · rw [e]; exact add_le_add le_rfl (Nat.cast_le.2 (Nat.sub_le ..))
    · rw [b] at l ⊢
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
      rw [← e, Nat.add_sub_cancel, Nat.cast_add, add_comm (n : ℕ∞), ← add_assoc]
      exact add_le_add (ro_size _ ha) le_rfl
  · rw [← mean_map (under H (renamer C) x v) (·.2.1) fun t => ind (Clash t)]
    rcases table_law (C := C) H x v with e | ⟨b, m, e⟩ <;> rw [e]
    · rw [mean_pure]; exact le_self_add
    · rw [mean_map, b, Bool.toNat_true, Nat.cast_one, one_mul]
      exact draw_le m (le_trans (by simp [Tab.size, Tab.dom]) (le_self_add.trans y))

theorem named_le (E : Env O RO) (A : Adversary (P.named code).plain α) {q s : ℕ} (hA : Counted A q s)
    (V : α → τ.Pub → Prog O RO Prop) (Φ : α → Config P.plain → Prop) {win' win}
    (Φ' : α → Config (P.named code).plain → Prop)
    (hΦ : ∀ a g g', Match g.log g'.log → (∀ i, (g'.state i).1 = (g.state i).1) → Φ' a g → Φ a g')
    (hw' : ∀ a g, win' a g = (· ∧ Φ' a g) <$> onOracles (V a g.log.pub))
    (hw : ∀ a g, win a g = (· ∧ Φ a g) <$> V a g.log.pub) :
    (Model.static f).adv (beside I E) C win' A ≤ (Model.static f).adv E C win (rename C A) + (q + s) ^ 2 / Fintype.card I := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold Model.adv
  rw [beside_pr, Env.pr_eq_mean]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  simp only [Model.game, Model.play, mean_lawWith_seq, mean_lawWith_map, rename]
  rw [keeps_law, mean_map, ← mean_add_const]
  refine mean_mono _ fun ⟨⟨pub, st⟩, e'⟩ _ => ?_
  simp only [serve_map, mean_lawWith_map, mean_lawWith_serve]
  have start : Tie' (P := P) (code := code) C
      (⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, fun _ => P.fresh), ()⟩, fun _ => none, e')
      (fun _ => none, ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, fun _ => P.fresh), ()⟩, e') :=
    ⟨rfl, rfl, rfl, by simp [Log.Corrupt], by simp [Log.Corrupt], by simp, by simp, fun _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [Clash, Bad]⟩
  refine (coupled_run' (Bad := fun v => Clash v.1) (renamed_agree f E.answer) (fun x v b r hr => ?_) _ start _
    (fun r => mean (lawWith E.answer (win r.1 r.2.2.1) r.2.2.2) (fun r => ind r.1) + ind (Clash r.2.1))
    (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans ?_
  · rcases table_mem _ hr with e | ⟨-, m, a, ha, e⟩
    exacts [e ▸ b, e ▸ b.mono (fun _ _ => ro_keeps ha) fun _ _ y => y]
  · rintro ⟨a, g, t, e₁⟩ ⟨_, _, g', _⟩ (⟨⟨⟩, ⟨⟩, ⟨⟩, R⟩ | b)
    · replace R : Renamed C t g g' := R
      refine le_trans ?_ le_self_add
      simp only [hw, hw', mean_lawWith_map, keeps_law, mean_map, R.pub]
      exact mean_mono _ fun _ _ => ind_mono fun y => ⟨y.1, hΦ _ _ _ R.logs R.store y.2⟩
    · exact (mean_le_one _ fun _ => ind_le_one _).trans ((ind_pos b).ge.trans le_add_self)
  · rw [one_mul, add_zero, mean_add]
    refine add_le_add le_rfl ((clash_le _ ((hA _).1.or (hA _).2) _).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_div_of_pos hI, ← Nat.cast_add, ← Nat.cast_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv, Nat.cast_pow, sq, mul_assoc]
theorem rename_cheap (A : Adversary (P.named code).plain α) : Cheap A (rename C A) := by
  have ft : ∀ n t o m, (fetch (Q := Move P.plain) (R := Move.Reply) (fun _ : ℕ => unif I) n t).Calls o m := fun n t o m => by
    unfold fetch; split
    exacts [trivial, fun _ => trivial]
  have key : ∀ (o' : Move (P.named code).plain → Bool) (o : Move P.plain → Bool), (∀ x, o (.oracle x) = o' (.oracle (.inl x))) →
      (∀ i r r' x, o (.step i r' x) = o' (.step i r x)) → ∀ n, (∀ x, (A x).Calls o' n) → ∀ x, (rename C A x).Calls o n := by
    intro o' o h1 h2 n hA x
    refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y t => ?_) (hA x) _).mono (by simp))
    rcases y with (x | m) | ⟨i, run, x⟩ | i | ⟨_, x⟩
    · exact ⟨by rw [h1, one_mul], fun _ => trivial⟩
    · exact ft ..
    · simp only [renamer]; split
      · trivial
      · exact (ft _ _ _ 0).bind_le (fun r => (Prog.Calls.call _).map.mono (by rw [h2 i run])) (by simp)
    · trivial
    · exact x.elim
  exact fun n => ⟨key _ _ (fun _ => rfl) (fun _ _ _ _ => rfl) n, key _ _ (fun _ => rfl) (fun _ _ _ _ => rfl) n⟩
theorem named_forged (E : Env O RO) (A : Adversary (P.named code).plain (Forgery τ)) {q s : ℕ} (hA : Counted A q s) (l : Fin 5) :
    let G : Model (P.named code).plain := .static f; let M : Model P.plain := .static f
    let ε : ℝ := (q + s) ^ 2 / Fintype.card I
    G.adv (beside I E) C (G.unapproved l) A ≤ M.adv E C (M.unapproved l) (rename C A) + ε ∧
    G.adv (beside I E) C (G.unanswered l) A ≤ M.adv E C (M.unanswered l) (rename C A) + ε ∧
    G.adv (beside I E) C (G.unreleased l) A ≤ M.adv E C (M.unreleased l) (rename C A) + ε := by
  have key : ∀ (W' : Log (P.named code).plain → Forgery τ → Prop) (W : Log P.plain → Forgery τ → Prop),
      (∀ w w' a, Match w w' → W' w a → W w' a) → (Model.static f).adv (beside I E) C ((Model.static f).forged l W') A ≤
        (Model.static f).adv E C ((Model.static f).forged l W) (rename C A) + (q + s) ^ 2 / Fintype.card I := fun W' W hW =>
    named_le f E A hA (fun a pub => P.verify pub a.origin.key a.msg a.sig)
      (fun a g => (Model.static f).Protects g.log (strictAt l) a.origin ∧ W g.log a)
      (fun a g => (Model.static f).Protects g.log (strictAt l) a.origin ∧ W' g.log a)
      (fun _ _ _ m _ y => ⟨m.protects f y.1, hW _ _ _ m y.2⟩)
      (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
      fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc]
  exact ⟨key _ _ fun w w' a m => m.new f fun _ _ => m.approved, key _ _ fun w w' a m => m.new f fun c r => (m.answered c r).1,
    key _ _ fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)⟩
theorem named_recovered (E : Env O RO) (A : Adversary (P.named code).plain (Holding τ × β)) {q s : ℕ} (hA : Counted A q s)
    (secret : (τ.Id → P.Store) → Holding τ → β → Prop) :
    let G : Model (P.named code).plain := .static f; let M : Model P.plain := .static f
    G.adv (beside I E) C (G.recovered fun g => secret fun i => (g.state i).1) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (rename C A) + (q + s) ^ 2 / Fintype.card I :=
  named_le f E A hA (fun _ _ => pure True)
    (fun a g => (Model.static f).Protects g.log false a.1 ∧ secret (fun i => (g.state i).1) a.1 a.2)
    (fun a g => (Model.static f).Protects g.log false a.1 ∧ secret (fun i => (g.state i).1) a.1 a.2)
    (fun _ _ _ m k y => ⟨m.protects f y.1, by simp only [k]; exact y.2⟩)
    (fun _ _ => congrArg Prog.ret (true_and _).symm) fun _ _ => congrArg Prog.ret (true_and _).symm

/-! ## The two forms -/
theorem Counted.cheap {O' : Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'} {A : Adversary S α}
    {B : Adversary S' α} {q s : ℕ} (a : Counted A q s) (c : Cheap A B) : Counted B q s :=
  fun x => ⟨(c q).2 (fun x => (a x).1) x, (c s).1 (fun x => (a x).2) x⟩
theorem Counted.capped {Z N D : Type} {W : Z → Type} {S : Scheme τ (O ⊕ Z × N) (Two RO (At W N))}
    {A : Adversary (digested D S) α} {q s : ℕ} (a : Counted A q s) : Capped A q s :=
  fun x => ⟨(a x).1.of_le fun y => by rcases y with (_ | _) | _ | _ | _ <;> simp [Move.isOracle], (a x).2⟩
theorem keyedNamed_holds : KeyedNamed := by
  intro τ O RO P U K T D I _ _ _ _ _ _ _ _ _ code f E C q s R S G M μ E' ε
  obtain ⟨g1, g2, g3⟩ := keyedDigests_holds τ _ _ (P.named code) U K T D f E' C q s (repeats_beside R)
  have join : ∀ {a b c : ℝ}, a ≤ b + (q / Fintype.card K + s / Fintype.card T + (q + s) ^ 2 / Fintype.card D) →
    b ≤ c + (q + s) ^ 2 / Fintype.card I → a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (g2 β secret A hA.capped)
    (named_recovered (P := P) (code := code) f E _ (hA.cheap (g3 _ A)) secret), fun α A => (g3 _ A).trans (rename_cheap (P := P) (code := code) _)⟩
  obtain ⟨h1, h2, h3⟩ := g1 A l hA.capped
  obtain ⟨k1, k2, k3⟩ := named_forged (P := P) (code := code) (C := C) f E _ (hA.cheap (g3 _ A)) l
  exact ⟨join h1 k1, join h2 k2, join h3 k3⟩
theorem paddedNamed_holds : PaddedNamed := by
  intro τ O RO P U K T D I _ _ _ _ _ _ _ _ _ _ _ code lead tell f ν C q s hq ht S G M μ E E' ε
  obtain ⟨g1, g2, g3⟩ := paddedDigests_holds τ _ _ (P.named code) U K T D lead tell f (idLaw ν) C q s hq ht
  simp only [shortAdv, Model.adv, ← beside_random] at g1 g2
  have join : ∀ {a b c : ℝ}, a ≤ b + (q / Fintype.card K + q / Fintype.card T + (q + s) ^ 2 / Fintype.card D) →
    b ≤ c + (q + s) ^ 2 / Fintype.card I → a ≤ c + ε := fun h1 h2 => by simp only [ε]; linarith
  refine ⟨fun A l hA => ?_, fun β secret A hA => join (g2 β secret A hA.capped)
    (named_recovered (P := P) (code := code) f E _ (hA.cheap (g3 _ A)) secret), fun α A => (g3 _ A).trans (rename_cheap (P := P) (code := code) _)⟩
  obtain ⟨h1, h2⟩ := g1 A l hA.capped
  obtain ⟨k1, k2, k3⟩ := named_forged (P := P) (code := code) (C := C) f E _ (hA.cheap (g3 _ A)) l
  exact ⟨join h1 k1, fun hl => ⟨join (h2 hl).1 k2, join (h2 hl).2 k3⟩⟩
end Resets
