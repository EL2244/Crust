import Ogive.Proof.Three.NamesSem
/-! # Lemma 3 (b): digests meet exactly where the requests say so -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {G : (z : Ora .three Γ) → z.Ans} {A : Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {v : Way}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {k : (Γ.Party → Pair) × Vec 6 Fq} {i : Γ.Party} {d : Hash}
  {l : Listed (Ask .three Γ)} {P : Pool Γ}

theorem at_of_listed (T : Tidy v β e) (h : β.lists (i, d) = some l) : ∃ P, β.at i d = some (l, P) := by
  obtain ⟨P, hP, -⟩ := T.lists.lists i d l h
  exact ⟨_, at_of h (by simp only [Books.seat]; rw [hP]; rfl)⟩
/-- The other game holds the same Scores but for the values o. -/
theorem st_get (T : Tidy v β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (x) :
    ∃ f : Scored Γ → Fin 3 → Counts Γ, st x = (β.stages x).map fun y => { y with st := { y.st with o := f y } } := by
  rcases h : β.lists x with _ | l
  · exact ⟨0, by rw [V.nil x h, (T.lists.empty x h).1]; rfl⟩
  · obtain ⟨P, hP⟩ := at_of_listed (i := x.1) (d := x.2) T h
    exact ⟨_, V.other k _ _ l P hk hP⟩
theorem st_rq (T : Tidy v β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (x) (t : ℕ) : (st x)[t]?.map (·.rq) = (β.stages x)[t]?.map (·.rq) := by
  obtain ⟨f, h⟩ := st_get T V hk x
  rw [h, List.getElem?_map, Option.map_map]; rfl
theorem st_length (T : Tidy v β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (x) : (st x).length = (β.stages x).length := by
  obtain ⟨f, h⟩ := st_get T V hk x
  rw [h, List.length_map]
theorem take_get {α : Type} {a b : List α} {t j : ℕ} (h : a.take t = b.take t) (hj : j < t) : a[j]? = b[j]? := by
  simpa [List.getElem?_take, hj] using congrArg (·[j]?) h
theorem met_take (D : TidyDigests β e) {S : Seats Γ} {t : ℕ} {z : Dig Γ} (hz : (e.digs (i, d))[t]? = some z) (M : Met e S d t z.d) {q} (hq : S q ≠ Γ.u) :
    (e.digs (S q, d)).take (t + 1) = (e.digs (i, d)).take (t + 1) := by
  obtain ⟨z', h₁, h₂⟩ := Option.map_eq_some_iff.1 (M q hq)
  exact (D.stages _ _ _ _ _ _ h₁ hz h₂).2.2
theorem sizes_expected (c : Option (Closed Γ)) (q : Fin 3) (rq : Request Γ) : (expected c q rq).sizes = rq.sizes := by cases rq <;> rfl
theorem last_get {α : Type} {a : List α} {t : ℕ} (h : a.length = t + 1) : a.getLast? = a[t]? := by rw [List.getLast?_eq_getElem?, h]; rfl
variable (T : Tidy v β e) (D : TidyDigests β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (h : β.at i d = some (l, P))
include T D V hk h
/-- If two honest places hold the digests z and z' one after the other, then the Claim in z' is true. -/
theorem told_true {t : ℕ} {z z' : Dig Γ} (hz : ∀ q, P.S q ≠ Γ.u → (e.digs (P.S q, d))[t]? = some z ∧ (e.digs (P.S q, d))[t + 1]? = some z') {q} (hq : P.S q ≠ Γ.u) :
    (β.stages (P.S q, d))[t + 1]?.map (·.rq) = some (.later z'.n z'.kit (trueO G A P l.pid k.1 x₀ z.kit z.places (q + 1))) ∧
      firstBit z.places.length (trueBit G A P l.pid k.1 x₀ z.kit z.places) = none := by
  have one (q) (hq : P.S q ≠ Γ.u) : ∃ y told, (β.stages (P.S q, d))[t + 1]? = some y ∧ y.rq = .later z'.n z'.kit told ∧
      z'.told = some (claimOf G A P l.pid k.1 x₀ z.kit z.places q told 0 z.places.length) := by
    obtain ⟨y₀, h₀⟩ := stage_of_dig D (hz q hq).1; obtain ⟨y, hy⟩ := stage_of_dig D (hz q hq).2
    obtain ⟨-, told, hr, -⟩ := T.lists.later _ t y₀ y h₀ hy
    rw [← (D.dig _ _ y z' hy (hz q hq).2).2.1] at hr
    exact ⟨y, told, hy, hr, (V.succ k _ d l _ t y z z' _ _ told hk (at_other T h (listed_of_stage T hy)) (hz q hq).1 hy (hz q hq).2 hr).1⟩
  obtain ⟨q', ne, hq'⟩ := other_honest (at_facts T h).1 q
  obtain ⟨y, told, hy, hr, c⟩ := one q hq; obtain ⟨y', told', -, -, c'⟩ := one q' hq'
  obtain ⟨e₁, e₂⟩ := claimOf_inj G A P l.pid k.1 x₀ z.kit z.places ne.symm (Option.some.inj (c.symm.trans c'))
  exact ⟨by rw [hy, Option.map_some, hr, e₁], truthful_zero.1 e₂⟩
variable {t : ℕ} {y : Scored Γ} {z : Dig Γ} (W : Shut G A x₀ β e cl fun d' t' => d' = d ∧ t' = t) (len : (cl d).length ≤ t)
  (hy : (β.stages (i, d))[t]? = some y) (hz : (e.digs (i, d))[t]? = some z) {β' : Books Γ} (s₁ : β'.stages = st) (s₂ : β'.closed = cl)
include W len hy hz s₁ s₂
theorem closes_of_met (M : Met e P.S d t z.d) : β'.Closes P.S d t y.rq := by
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  have same (q) (hq : P.S q ≠ Γ.u) {j} (hj : j < t + 1) : (e.digs (P.S q, d))[j]? = (e.digs (i, d))[j]? := take_get (met_take D hz M hq) hj
  simp only [Books.Closes, s₁, s₂, st_rq T V hk]
  rcases t with _ | t
  · have : cl d = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [this, List.length_nil, List.getLast?_nil, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, true_and]
    intro q hq
    obtain ⟨y', hy'⟩ := stage_of_dig D ((same q hq Nat.one_pos).trans hz)
    have a := D.dig _ _ y z hy hz; have b := D.dig _ _ y' z hy' ((same q hq Nat.one_pos).trans hz)
    rw [hy', Option.map_some, T.lists.first _ y' hy', T.lists.first _ y hy, ← a.1, ← b.1, ← a.2.1, ← b.2.1]; rfl
  · obtain ⟨z₀, h₀⟩ : ∃ z₀, (e.digs (i, d))[t]? = some z₀ := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hz).1; omega)⟩
    have lt := W.met i d l P t z₀.d h (fun q hq => by rw [same q hq (by omega), h₀]; rfl) (by omega)
    have ln : (cl d).length = t + 1 := by omega
    obtain ⟨c, hc⟩ : ∃ c, (cl d)[t]? = some c := ⟨_, List.getElem?_eq_getElem lt⟩
    obtain ⟨z₁, h₁, sh⟩ := W.closed k i d l P t c hk h hc
    have tt (q) (hq : P.S q ≠ Γ.u) := told_true T D V hk h (fun q hq => ⟨h₁ q hq, (same q hq (by omega)).trans hz⟩) hq
    have own := (tt P.p (seat ▸ hon)).1
    rw [seat, hy, Option.map_some, Option.some.injEq] at own
    refine ⟨ln, fun c' hc' => ?_, fun q hq => ?_⟩
    · rw [last_get ln, hc] at hc'; cases hc'; rw [sh.2.1, (tt P.p (seat ▸ hon)).2]
    · rw [(tt q hq).1, last_get ln, hc, own]; simp only [expected, Option.elim, sh.1]
theorem met_of_closes (C : β'.Closes P.S d t y.rq) : Met e P.S d t z.d := by
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  simp only [Books.Closes, s₁, s₂, st_rq T V hk] at C
  obtain ⟨ln, none, rqs⟩ := C
  intro q hq
  obtain ⟨y', hy', hr⟩ := Option.map_eq_some_iff.1 (rqs q hq)
  obtain ⟨z', hz'⟩ := dig_of_stage D hy'
  have h' := at_other T h (listed_of_stage T hy')
  have a := D.dig _ _ y z hy hz; have b := D.dig _ _ y' z' hy' hz'
  have sz : y'.rq.sizes = y.rq.sizes := by rw [hr, sizes_expected]
  have nk : (z'.n, z'.kit) = (z.n, z.kit) := by rw [a.2.1, b.2.1, sz]
  have a' := V.stage k i d l P t y hk h hy; have b' := V.stage k _ d l _ t y' hk h' hy'
  have fin (c : y'.coin = y.coin) (s : startOf β (P.S q) d t = startOf β i d t) (d₀) : stageOf G d₀ z' = stageOf G d₀ z := by
    have pl : z'.places = z.places := by rw [a.2.2.1, b.2.2.1, a'.1, b'.1, c, s, sz]
    rw [stageOf, stageOf, (Prod.mk.inj nk).1, (Prod.mk.inj nk).2, pl]
  rw [hz', Option.map_some, Option.some.injEq]
  rcases t with _ | t
  · have c : y'.coin = y.coin := by
      rw [T.lists.first _ y' hy', T.lists.first _ y hy] at hr
      simp only [expected] at hr; injection hr
    rw [V.zero _ y z hy hz, V.zero _ y' z' hy' hz', a'.2.1, b'.2.1, c, fin c rfl]
  · obtain ⟨c, hc⟩ : ∃ c, (cl d)[t]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨z₁, h₁, sh⟩ := W.closed k i d l P t c hk h hc
    rw [last_get ln, hc] at none rqs hr
    have tr := truthful_zero.2 (sh.2.1.symm.trans (none c rfl))
    have h₂ := h₁ P.p (seat ▸ hon); rw [seat] at h₂
    obtain ⟨y₁, g₁⟩ := stage_of_dig D h₂; obtain ⟨y₂, g₂⟩ := stage_of_dig D (h₁ q hq)
    obtain ⟨-, told, r₁, -⟩ := T.lists.later _ t y₁ y g₁ hy
    have own := rqs P.p (seat ▸ hon)
    rw [seat, hy, Option.map_some, Option.some.injEq] at own
    rw [r₁] at hr; conv_rhs at own => rw [r₁]
    simp only [expected, Option.elim, sh.1] at hr own
    have coin : y'.coin = y.coin := by
      have e₁ := (T.lists.stage i d l _ y (at_some h).1 hy).2.2.2.2.1.symm.trans (T.lists.stage i d l _ y₁ (at_some h).1 g₁).2.2.2.2.1
      have e₂ := (T.lists.stage _ d l _ y' (at_some h').1 hy').2.2.2.2.1.symm.trans (T.lists.stage _ d l _ y₂ (at_some h').1 g₂).2.2.2.2.1
      rw [Option.some.inj e₁, Option.some.inj e₂, ← (D.dig _ _ y₁ z₁ g₁ h₂).1, ← (D.dig _ _ y₂ z₁ g₂ (h₁ q hq)).1]
    have s := start_eq T D (t + 1) (D.stages _ _ _ _ _ _ (h₁ q hq) h₂ rfl).2.2 (List.getElem?_eq_some_iff.1 (h₁ q hq)).1
    have c₁ := (V.succ k i d l P t y z₁ z _ _ _ hk h h₂ hy hz own).2
    have c₂ := (V.succ k _ d l _ t y' z₁ z' _ _ _ hk h' (h₁ q hq) hy' hz' hr).2
    rw [claimOf_true G A P l.pid k.1 x₀ z₁.kit z₁.places P.p tr] at c₁
    rw [show claimOf G A (sit P q) l.pid k.1 x₀ z₁.kit z₁.places (sit P q).p _ 0 _ = _ from claimOf_true G A P l.pid k.1 x₀ z₁.kit z₁.places q tr] at c₂
    rw [c₁, c₂, fin coin s]
end Ogive.Three.Proof.Naming
