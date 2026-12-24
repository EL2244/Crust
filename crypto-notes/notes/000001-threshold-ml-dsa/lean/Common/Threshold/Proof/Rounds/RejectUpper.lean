import Common.Threshold.Proof.Rounds.RejectLoop
import Common.Tools.Calls
/-! # Signers with rejection: the bounds on blame, rounds and numbers -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} {g : Hash F G N → F} {K : ℕ} {name} {s : ℕ}
  {pub : G × (Fin N → G)} {P : Finset (Fin N)} {r : Request (types F G N)} {k : ℕ}
  {M : Model (scheme Φ bad ex)} {l : List (Record (scheme Φ bad ex))}
local notation "𝕂" => coordinator Φ bad ex K name

theorem clean_iff {w : Log (scheme Φ bad ex)} {c} : w.Clean c ↔ ¬ w.Corrupt c :=
  ⟨fun h q => h.2 ⟨c, rfl, q⟩, fun h => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, q⟩ => h (e ▸ q)⟩⟩
/-- The request of a session. -/
abbrev request (Φ : Setting F G N) (pub : G × (Fin N → G)) (P : Finset (Fin N)) (m : ℕ) : Request (types F G N) :=
  ⟨Φ.holding pub.1, (P.toList.take Φ.T).toFinset, m, 0⟩
omit [Fintype F] in
theorem request_sub {m} : (request Φ pub P m).signers ⊆ P := fun _ h =>
  Finset.mem_toList.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
omit [Fintype F] in
theorem request_card {m} (h : Φ.T ≤ #P) : #(request Φ pub P m).signers = Φ.T := by
  rw [List.toFinset_card_of_nodup ((Finset.nodup_toList P).sublist (List.take_sublist _ _)), List.length_take, Finset.length_toList]
  exact min_eq_left h
variable (K name s) in
/-- What holds between sessions. -/
def Rest (k : ℕ) (u : Mail (scheme Φ bad ex)) (l : List (Record (scheme Φ bad ex))) (c : Config (scheme Φ bad ex)) : Prop :=
  Dealt Φ c.log.pub ∧ Inv K name s l c.log.pub k (u, [], c) ∧ ∀ q ∈ l, q.verdict.key = none
theorem Rest.start (C) : ∀ r ∈ (fixed (V := fun _ => F) g (scheme Φ bad ex).setup).support,
    Rest K name s 0 (fun _ => none) [] (start C r) := by
  intro r hr
  rw [fixed_map, PMF.mem_support_map_iff] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  exact ⟨⟨p, Φ.low p (by simpa [sample] using hp), rfl, fun _ => rfl⟩, ⟨⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, Settled.start _ _, nofun⟩, nofun⟩
theorem Rest.moves {a b} (h : Rest K name s k a.1 l a.2) (m : Moves g 𝕂 s M a b) : Rest K name s k b.1 l b.2 := by
  unfold Rest; rw [m.pub]
  exact ⟨h.1, ⟨h.2.1.keys.moves m, h.2.1.settled.moves m, h.2.1.fresh⟩, h.2.2⟩
theorem Rest.close {u c t v k'} {z : Place (scheme Φ bad ex)} (h : Rest K name s k u l c) (i : Inv K name s l c.log.pub k' z)
    (e : v.key = none) : Rest K name s k' z.1 (closing t l v z) z.2.2 := by
  unfold Rest; rw [i.keys.1]
  exact ⟨h.1, ⟨i.keys, i.settled, i.fresh⟩, List.forall_mem_cons.2 ⟨e, h.2.2⟩⟩
theorem lead_leads (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {u c} (t) (h : Rest K name s k u l c) :
    Leads g 𝕂 s M t l ((𝕂).lead c.log.pub s t k) (u, [], c) fun x z => Rest K name s x.2 z.1 (closing t l x.1 z) z.2.2 := by
  cases t with
  | sign h' P m =>
    dsimp only
    split_ifs with a b
    · exact h.close h.2.1 rfl
    · exact h.close h.2.1 rfl
    · obtain rfl := not_not.1 a
      exact (attempts_leads (r := request Φ c.log.pub P m) free h.1 rfl request_sub (request_card (not_lt.1 b)).ge _ _ _ _ h.2.1).mono
        fun _ _ q => h.close q.1 q.2
  | _ => exact h.close h.2.1 rfl
theorem holds_iff {w : Log (scheme Φ bad ex)} (h : ∀ q ∈ l, q.verdict.key = none) {x c} : Holds w l x c ↔ x = Φ.holding w.pub.1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have no : ∀ h' D, ¬ q.Made w h' D := fun _ _ ⟨_, e, _⟩ => by rw [h q List.mem_cons_self] at e; cases e
    simp only [Holds, no, false_and, exists_false, false_imp_iff, implies_true, true_and, false_or]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem goal_le {Q : Log (scheme Φ bad ex) → Record (scheme Φ bad ex) → List (Record (scheme Φ bad ex)) → Prop → Prop} {q c} {E : Prop}
    (h : q.task.Safe M c.log → Authentic c.log (q :: l) → ∀ d ∈ (fixed g ((𝕂).done s M c.log q l)).support, Q c.log q l d → E) :
    fixed g ((𝕂).goal s M (fun w r l d => pure (Q w r l d)) (q :: l) c) True ≤ ind E := by
  by_cases e : E
  · rw [ind_pos e]; exact PMF.coe_le_one _ _
  · rw [goal_zero fun a b d hd x hx => ?_]; · exact zero_le
    obtain rfl : x = _ := by simpa using hx
    exact fun q => e (h a (b trivial) d hd q)
variable {z : Place (scheme Φ bad ex)} {v : Verdict (types F G N)} {h : Holding (types F G N)} {m : ℕ}
theorem good_of (a : Authentic z.2.2.log (closing (.sign h P m) l v z)) {c} (hc : z.2.2.log.Clean c) : Good c z :=
  ⟨clean_iff.1 hc, fun f hf e => a f (List.mem_append_left _ hf) (e ▸ hc)⟩
theorem stands {f : Finding (types F G N)} {c} (hc : c ∈ P) (e : f.who = {c})
    (w : z.2.2.log.Clean c → f.silence ∧ (¬ Holds z.2.2.log l h c ∨ Missed c z)) :
    (𝕂).Stands s z.2.2.log ⟨.sign h P m, z.2.1, v⟩ l 1 f := by
  refine ⟨by simpa [e, Task.parties, Task.old, Task.new] using hc, by simp [e], c, by simp [e], ?_⟩
  by_cases q : z.2.2.log.Clean c
  · exact .inr ⟨(w q).1, fun b => (w q).2.elim (fun a => a (b.1.2.1 _ rfl hc)) fun a => b.2 (.inl a)⟩
  · exact .inl q
theorem Fine.stands (hf : Fine g pub r v z) (hP : r.signers ⊆ P) (a : Authentic z.2.2.log (closing (.sign h P m) l v z)) :
    ∀ f ∈ v.found, (𝕂).Stands s z.2.2.log ⟨.sign h P m, z.2.1, v⟩ l 1 f := fun f q =>
  let ⟨_, x, y, w⟩ := hf.2.1 f q
  Reject.stands (hP x) y fun hc => (w (good_of a hc)).imp_right .inr
theorem Fine.done (hf : Fine g pub r v z) (e : v.found = []) {w rs} :
    ∀ d ∈ (fixed g ((𝕂).done s M w (⟨.sign (Φ.holding pub.1) P r.msg, rs, v⟩ : Record (scheme Φ bad ex)) l)).support, d := by
  obtain ⟨σ, a, b⟩ := hf.2.2 e
  intro d hd
  simp only [Coordinator.done, Option.mem_def.1 a, Option.elim_some, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure,
    Set.mem_singleton_iff] at hd
  exact hd ▸ b
variable (K name s) in
/-- The two goals of local blame, as one predicate: `true` for unsound blame, `false` for incomplete blame. -/
def Blamed : Bool → Log (scheme Φ bad ex) → Record (scheme Φ bad ex) → List (Record (scheme Φ bad ex)) → Prop → Prop
  | true, w, r, l, _ => ∃ f ∈ r.verdict.found, ¬ (𝕂).Stands s w r l 1 f
  | false, w, r, l, done => (𝕂).Due w.pub r.task ∧ r.task.Has {} (fun _ => True) ∧ ¬ done ∧ ∀ f ∈ r.verdict.found, ¬ (𝕂).Stands s w r l 1 f
/-- **Both goals are bounded by a potential for the loop.** -/
theorem blamed_le {rule} (B : Cheaters (scheme Φ bad ex)) (C n) (b : Bool) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (V : Request (types F G N) → ℕ → List (Finset (Fin N)) → Place (scheme Φ bad ex) → ℝ≥0∞)
    (last : ∀ r past z, #r.signers = Φ.T → Past r past → past.length = K →
      ind (if b then ∃ c ∈ name past, c ∈ r.signers → Good c z else ∀ c ∈ name past, c ∈ r.signers → Good c z) ≤ V r 0 past z)
    (step : ∀ l pub P r a past k z, r.signers ⊆ P → #r.signers = Φ.T → value g 𝕂 B.name (model Φ bad ex B.name rule) (.sign r.share P r.msg) l
      (attempt Φ bad ex pub r (Nat.pair B.name k)) z (fun x z => x.elim (fun _ => 0) fun out => V r a (out :: past) z) ≤ V r (a + 1) past z)
    (first : ∀ r z, #r.signers = Φ.T → V r K [] z ≤ ε) :
    (𝕂).adv B (model Φ bad ex B.name rule) (.fixed g) C n
      (fun s => (𝕂).goal s (model Φ bad ex B.name rule) fun w r l d => pure (Blamed K name s b w r l d)) ≤ ε.toReal := by
  have free : ∀ w i run x, run.unpair.1 = B.name → (model Φ bad ex B.name rule).allows w i run x := fun _ _ _ _ => .inl
  refine adv_le B C n _ hε (Rest K name B.name) (Rest.start C) (fun _ _ _ _ h m => h.moves m) (fun _ _ _ _ t h => lead_leads free t h)
    fun k u l c t h => ?_
  have zero : ∀ {q : Record (scheme Φ bad ex)} {c}, (q.task.Safe (model Φ bad ex B.name rule) c.log → Authentic c.log (q :: l) →
      ∀ d ∈ (fixed g ((𝕂).done B.name (model Φ bad ex B.name rule) c.log q l)).support, ¬ Blamed K name B.name b c.log q l d) →
      fixed g ((𝕂).goal B.name (model Φ bad ex B.name rule) (fun w r l d => pure (Blamed K name B.name b w r l d)) (q :: l) c) True = 0 :=
    fun h => le_zero_iff.1 ((goal_le h).trans (ind_neg id).le)
  cases t with
  | sign h' P m =>
    dsimp only
    split_ifs with a a'
    · refine (zero fun safe _ d _ => ?_).le.trans zero_le
      have st : ∀ f ∈ (silent P : List (Finding (types F G N))), (𝕂).Stands B.name c.log ⟨.sign h' P m, [], { found := silent P }⟩ l 1 f := by
        intro f hf
        obtain ⟨c', x, rfl⟩ := mem_silent.1 hf
        exact stands (z := (u, [], c)) x rfl fun _ => ⟨rfl, .inl fun q => a ((holds_iff h.2.2).1 q)⟩
      cases b
      · rintro ⟨-, ⟨has, -⟩, -, no⟩
        have t₁ : _ < h'.com.T := (safe.2.2 _ rfl).1.1
        have t₂ : h'.com.T ≤ #P := (has _ rfl).trans (@card_filter_le _ _ _ (_))
        obtain ⟨c', hc⟩ := Finset.card_pos.1 (((Nat.zero_le _).trans_lt t₁).trans_le t₂)
        have := mem_silent (F := F) (G := G).2 ⟨c', hc, rfl⟩
        exact no _ this (st _ this)
      · exact fun ⟨f, x, y⟩ => y (st f x)
    · refine (zero fun _ _ d _ => ?_).le.trans zero_le
      cases b
      · rintro ⟨-, ⟨has, -⟩, -⟩
        obtain rfl := not_not.1 a
        exact absurd ((has _ rfl).trans (@card_filter_le _ _ _ (_))) (not_le.2 a')
      · exact fun ⟨_, x, _⟩ => nomatch x
    · obtain rfl := not_not.1 a
      have card := request_card (pub := c.log.pub) (m := m) (not_lt.1 a')
      refine (attempts_le (r := request Φ c.log.pub P m) (V := V _) free h.1 rfl request_sub card.ge (fun v k z _ f => zero fun _ au d hd => ?_)
        (fun past k z _ pa len => (goal_le fun _ au d _ q => ?_).trans (last _ past z card pa len))
        (fun a past k z => step l _ P _ a past k z request_sub card) K k [] _ h.2.1 nofun (by simp)).trans (first _ _ card)
      · have st := f.stands (K := K) (name := name) (s := B.name) request_sub au
        cases b
        · rintro ⟨-, -, nd, no⟩
          cases e : v.found with
          | nil => exact nd (f.done e d hd)
          | cons x _ => exact no x (by simp [e]) (st x (by simp [e]))
        · exact fun ⟨x, y, w⟩ => w (st x y)
      · have key : ∀ c' ∈ (request Φ c.log.pub P m).signers, ¬ (𝕂).Stands B.name z.2.2.log ⟨.sign (Φ.holding c.log.pub.1) P m, z.2.1,
            { found := guilty (name past) }⟩ l 1 ⟨{c'}, false⟩ → Good c' z := fun c' hc no =>
          good_of au (by_contra fun q => no (stands (request_sub hc) rfl fun w => absurd w q))
        cases b
        · exact fun c' x y => key c' y (q.2.2.2 _ (mem_guilty.2 ⟨c', x, rfl⟩))
        · obtain ⟨f, x, y⟩ := q
          obtain ⟨c', x', rfl⟩ := mem_guilty.1 x
          exact ⟨c', x', fun w => key c' w y⟩
  | prepare =>
    refine (zero fun _ _ d hd => ?_).le.trans zero_le
    cases b
    · exact fun q => q.2.2.1 (by simpa [Coordinator.done] using hd)
    · exact fun ⟨_, x, _⟩ => nomatch x
  | _ =>
    refine (zero fun _ _ d hd => ?_).le.trans zero_le
    cases b
    · exact fun q => q.1.2.2
    · exact fun ⟨_, x, _⟩ => nomatch x
theorem rejected_nonneg (T : ℕ) : 0 ≤ 1 - (1 - rate bad) ^ T :=
  sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 rate_mem.2) (sub_le_self _ rate_mem.1))

theorem excuses_blame : ExcusesBlame := by
  intro F G _ _ _ _ N Φ bad K rule B C n L M
  refine FixedAndRandom.and ((fixedAndRandom_le _ (ε := 0) fun g => ?_).imp fun E h => le_antisymm h (Env.pr_nonneg _ _)) ?_
  · refine blamed_le (g := g) (ε := 0) B C n true ENNReal.zero_ne_top (fun _ _ _ _ => 0) (fun _ _ _ _ _ _ => by simp [nobody, ind_neg])
      (fun _ _ _ _ _ _ _ _ _ _ => ?_) fun _ _ _ => le_rfl
    exact attempt_value (ψ := fun _ _ => 0) fun _ _ _ _ _ => mean_le _ fun _ _ => value_round_le fun _ _ _ _ => elim_le fun _ _ => le_rfl
  · by_cases hb : Binds Φ
    swap; · exact ⟨fun _ h => absurd h hb, fun _ _ h => absurd h hb⟩
    refine (fixedAndRandom_le _ fun g => ?_).imp fun E h _ => h
    have p0 := rejected_nonneg (bad := bad) Φ.T
    refine (blamed_le (g := g) (ε := .ofReal (1 - (1 - rate bad) ^ Φ.T) ^ K) B C n false (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (fun _ a _ _ => .ofReal (1 - (1 - rate bad) ^ Φ.T) ^ a) (fun _ _ _ _ _ _ => (ind_le_one _).trans (pow_zero _).ge)
      (fun _ _ _ _ a _ _ _ _ e => ?_) fun _ _ _ => le_rfl).trans ?_
    · rw [pow_succ', ← e]; exact excuses_step hb _
    · rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal p0]; exact le_rfl
theorem counts_blame : CountsBlame := by
  intro F G _ _ _ _ N Φ bad K m rule B C n hm L M
  have both : ∀ b : Bool, (b = false → Φ.T * (m - 1) < K) → ∀ g, L.adv B M (.fixed g) C n
      (fun s => L.goal s M fun w r l d => pure (Blamed K (often m) s b w r l d)) ≤ oftenRejects (rate bad) Φ.T K m := by
    intro b hb g
    refine (blamed_le (g := g) (ε := Φ.T * more (.ofReal (rate bad)) K m) B C n b ?_ (counts (.ofReal (rate bad)) m)
      (fun r past z e pa len => ?_) (fun _ _ _ _ _ _ _ _ hP _ => counts_step hP) fun r z e => e ▸ counts_le z).trans ?_
    · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    · unfold ind
      split_ifs with x y y
      · obtain ⟨c, a, q⟩ := y
        exact one_le_counts hm pa a q
      · exact zero_le
      · obtain ⟨c, a⟩ := often_nonempty pa (m := m) (by rw [e, len]; exact hb (by simpa using x))
        exact one_le_counts hm pa a (y c a)
      · exact zero_le
    · simp only [more, oftenRejects, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal rate_mem.1,
        mul_assoc, le_refl]
  refine FixedAndRandom.and (fixedAndRandom_le _ (both true nofun)) ?_
  by_cases h : Φ.T * (m - 1) < K
  · exact (fixedAndRandom_le _ (both false fun _ => h)).imp fun E q _ => q
  · exact ⟨fun _ q => absurd q h, fun _ _ q => absurd q h⟩

theorem two_rounds_each : TwoRoundsEach := by
  intro F G _ _ _ _ N Φ bad ex K name pub s t k
  have via : ∀ {α : Type} (p : Code F G N α), Prog.Calls Act.isRound (p.via fun x => call (Act.oracle x) : Lead Φ bad ex α) 0 := by
    intro α p
    induction p with
    | ret => trivial
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  have one : ∀ r run, (attempt Φ bad ex pub r run).Calls Act.isRound 2 := fun r run =>
    ⟨by simp [Act.isRound], fun o => Prog.Calls.ite trivial fun v => ⟨le_rfl, fun o' => (via _).map⟩⟩
  have all : ∀ r a k past, (attempts Φ bad ex name pub s r a k past).Calls Act.isRound (2 * a) := by
    intro r a
    induction a with
    | zero => exact fun _ _ => trivial
    | succ a ih =>
      refine fun k past => Prog.Calls.bind_le (one _ _) (b := 2 * a) (fun x => ?_) (by omega)
      cases x
      exacts [trivial, ih _ _]
  cases t with
  | sign => exact .ite trivial (.ite trivial (all ..))
  | _ => trivial
theorem numbers : Numbers := by
  have c : Nat.choose 300 100 = Nat.descFactorial 300 100 / Nat.factorial 100 := Nat.choose_eq_descFactorial_div_factorial _ _
  have a : 3 * Nat.choose 300 100 * 2 ^ 127 < 16 ^ 100 := by rw [c]; decide +kernel
  have b : 4 ^ 100 < 3 * Nat.choose 300 100 := by rw [c]; decide +kernel
  have d : 37 ^ 300 * 2 ^ 237 < 64 ^ 300 := by decide +kernel
  have e : 6 ^ 100 < 3 * Nat.choose 300 100 := by rw [c]; decide +kernel
  have f : 125 ^ 300 < 124 ^ 300 * 12 ∧ 124 ^ 300 * 11 < 125 ^ 300 := by decide +kernel
  have five : allRejected (4 / 5) 3 300 = 124 ^ 300 / 125 ^ 300 := by
    rw [allRejected, show (1 - (1 - 4 / 5) ^ 3 : ℝ) = 124 / 125 by norm_num, div_pow]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oftenRejects, one_div_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast a
  · rw [oftenRejects, one_div_pow, mul_one_div, one_lt_div (by positivity)]
    exact_mod_cast b
  · rw [allRejected, show (1 - (1 - 1 / 4) ^ 3 : ℝ) = 37 / 64 by norm_num, div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast d
  · rw [oftenRejects, one_div_pow, mul_one_div, one_lt_div (by positivity)]
    exact_mod_cast e
  · rw [five, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast f.1
  · rw [five, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast f.2
theorem premises_met : PremisesMet := by
  have inj : Injective fun j : Fin 3 => ((j : ℕ) + 1 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨this, ⟨1, ⟨_, inj⟩, 2, (unif (ZMod 5 × ZMod 5)).map fun a => Polynomial.C a.1 + Polynomial.C a.2 * Polynomial.X,
    unif _, fun p hp => ?_⟩, {0}, rfl, fun a b h => by simpa using h, by simp [rate]⟩
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
  exact lt_of_le_of_lt (b := 1) (by compute_degree) (by norm_num)
end Common.Threshold.Rounds.Reject
