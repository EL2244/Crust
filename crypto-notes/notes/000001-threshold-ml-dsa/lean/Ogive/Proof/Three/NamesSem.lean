import Ogive.Proof.Three.NamesTold
/-! # What the records of lists hold on a fixed table -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting}
variable (G : (z : Ora .three Γ) → z.Ans) (A : Mat) (x₀ : Option Pair) (β : Books Γ) (e : Extra Γ)

/-- The record of a Score as the vault keeps it where it reads requests. -/
def ren (k : (Γ.Party → Pair) × Vec 6 Fq) (pid : Hash) (P : Pool Γ) (y : Scored Γ) : Scored Γ :=
  { y with st := { y.st with o := namedOf P.S P.p (trueO G A P pid k.1 x₀ y.st.kit y.st.places) } }
/-- The digest of a stage from the digest d₀ before it. -/
def stageOf (d₀ : Hash) (z : Dig Γ) : Hash := G (pt (.stage d₀ z.n z.kit (z.places.map (·.2.2.ctilde))))
/-- The values of the records, where st holds the Scores of the other game. -/
structure Valued (st : Γ.Party × Hash → List (Scored Γ)) : Prop where
  stage : ∀ k i d l P t y, β.key = some k → β.at i d = some (l, P) → (β.stages (i, d))[t]? = some y →
    y.st.places = Hop.eval G (picks A k.2 d l y.coin (startOf β i d t) y.rq.sizes.1) ∧ y.d₂ = G (pt (.opened d y.coin)) ∧
    y.st.o = ownOf P.p (trueO G A P l.pid k.1 x₀ y.st.kit y.st.places)
  zero : ∀ x y z, (β.stages x)[0]? = some y → (e.digs x)[0]? = some z → z.d = stageOf G y.d₂ z
  succ : ∀ k i d l P (t : ℕ) y z z' n kit told, β.key = some k → β.at i d = some (l, P) → (e.digs (i, d))[t]? = some z → (β.stages (i, d))[t + 1]? = some y →
    (e.digs (i, d))[t + 1]? = some z' → y.rq = .later n kit told → let c := claimOf G A P l.pid k.1 x₀ z.kit z.places P.p told 0 z.places.length
    z'.told = some c ∧ z'.d = stageOf G (G (pt (.claim z.d c.1 z.places.length 0 c.2))) z'
  label : ∀ k i d l P y z c, β.key = some k → β.at i d = some (l, P) → β.gave (i, d) = some y → (e.digs (i, d)).getLast? = some z → e.lbs (i, d) = some c →
    c.1 = claimOf G A P l.pid k.1 x₀ z.kit z.places P.p y.told (claimed y.n) y.n ∧ c.2.2 = G (pt (.call (G (pt (.claim z.d c.1.1 y.n (claimed y.n) c.1.2))) y.n))
  other : ∀ k i d l P, β.key = some k → β.at i d = some (l, P) → st (i, d) = (β.stages (i, d)).map (ren G A x₀ k l.pid P)
  nil : ∀ x, β.lists x = none → st x = []
/-- The closed stage c holds the true values of the stage z. -/
def Shuts (k : (Γ.Party → Pair) × Vec 6 Fq) (pid : Hash) (P : Pool Γ) (z : Dig Γ) (c : Closed Γ) : Prop :=
  c.st = ⟨z.places, z.kit, trueO G A P pid k.1 x₀ z.kit z.places⟩ ∧ c.first = firstBit z.places.length (trueBit G A P pid k.1 x₀ z.kit z.places) ∧
    (Γ.u ∈ univ.image P.S → c.d = z.d)
/-- All honest parties hold the digest D at the stage number t. -/
def Met (S : Seats Γ) (d : Hash) (t : ℕ) (D : Hash) : Prop := ∀ q, S q ≠ Γ.u → (e.digs (S q, d))[t]?.map (·.d) = some D
/-- The closed stages cl of the other game are those at which all digests meet, but perhaps for the stages in skip. -/
structure Shut (cl : Hash → List (Closed Γ)) (skip : Hash → ℕ → Prop) : Prop where
  closed : ∀ k i d l P (t : ℕ) c, β.key = some k → β.at i d = some (l, P) → (cl d)[t]? = some c →
    ∃ z, (∀ q, P.S q ≠ Γ.u → (e.digs (P.S q, d))[t]? = some z) ∧ Shuts G A x₀ k l.pid P z c
  met : ∀ i d l P t D, β.at i d = some (l, P) → Met e P.S d t D → ¬ skip d t → t < (cl d).length
  nil : ∀ d, β.live d = none → cl d = []

variable {G A x₀ β e} {v : Way}
theorem at_some {i d l P} (h : β.at i d = some (l, P)) : β.lists (i, d) = some l ∧ β.seat i l.pid = some P := by
  simp only [Books.at, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l', h₁, P', h₂, rfl, rfl⟩ := h; exact ⟨h₁, h₂⟩
theorem at_of {i d l P} (h : β.lists (i, d) = some l) (h' : β.seat i l.pid = some P) : β.at i d = some (l, P) := by simp [Books.at, h, h']
/-- The facts on a listed party: it is honest, sits at its place, and the set is seated. -/
theorem at_facts (T : Tidy v β e) {i d l P} (h : β.at i d = some (l, P)) : Seated .three P.S ∧ P.S P.p = i ∧ i ≠ Γ.u ∧ l.more.S = P.S ∧ l.places.length ≤ 64 := by
  obtain ⟨h₁, h₂⟩ := at_some h
  obtain ⟨P₀, hP, sits, -, hS, -, -, len, -⟩ := T.lists.lists i d l h₁
  obtain ⟨P₁, h₃, e₁, s⟩ := seat_p h₂
  obtain rfl : P₀ = P₁ := Option.some.inj (hP.symm.trans h₃)
  have : P.S = P₀.S := by rw [e₁]
  exact ⟨this ▸ (T.blocks.pools _ _ h₃).1, s sits.2, sits.1, hS.trans this.symm, len⟩
/-- Another party of the set that has listed d holds the same list, at its own place. -/
theorem at_other (T : Tidy v β e) {i d l P} (h : β.at i d = some (l, P)) {q : Fin 3} (hq : (β.lists (P.S q, d)).isSome) : β.at (P.S q) d = some (l, sit P q) := by
  obtain ⟨l', h'⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨h₁, h₂⟩ := at_some h
  obtain rfl := T.lists.same _ _ _ _ _ h' h₁
  obtain ⟨P₁, h₃, e₁, -⟩ := seat_p h₂
  have inj : Injective P.S := StrictMono.injective (at_facts T h).1
  have eS : P.S = P₁.S := by rw [e₁]
  refine at_of h' ?_
  have ex : ∃ p, P₁.S p = P.S q := ⟨q, by rw [eS]⟩
  simp only [Books.seat, h₃, Option.map_some, dif_pos ex]
  rw [show ex.choose = q from inj ((congrFun eS _).trans ex.choose_spec), e₁]
theorem listed_of_dig (T : Tidy v β e) {x} {t : ℕ} {z} (h : (e.digs x)[t]? = some z) : (β.lists x).isSome := by
  by_contra c
  rw [(T.lists.empty x (Option.not_isSome_iff_eq_none.1 c)).2.2.2.2.1] at h; simp at h
theorem listed_of_stage (T : Tidy v β e) {x} {t : ℕ} {y} (h : (β.stages x)[t]? = some y) : (β.lists x).isSome := by
  by_contra c
  rw [(T.lists.empty x (Option.not_isSome_iff_eq_none.1 c)).1] at h; simp at h
theorem stage_of_dig (D : TidyDigests β e) {x} {t : ℕ} {z} (h : (e.digs x)[t]? = some z) : ∃ y, (β.stages x)[t]? = some y :=
  ⟨_, List.getElem?_eq_getElem (D.length x ▸ (List.getElem?_eq_some_iff.1 h).1)⟩
theorem dig_of_stage (D : TidyDigests β e) {x} {t : ℕ} {y} (h : (β.stages x)[t]? = some y) : ∃ z, (e.digs x)[t]? = some z :=
  ⟨_, List.getElem?_eq_getElem ((D.length x).symm ▸ (List.getElem?_eq_some_iff.1 h).1)⟩
/-- Equal digests up to a stage give equal starts. -/
theorem start_eq (T : Tidy v β e) (D : TidyDigests β e) {i i' d} : ∀ t : ℕ, (e.digs (i, d)).take t = (e.digs (i', d)).take t → t ≤ (e.digs (i, d)).length →
    startOf β i d t = startOf β i' d t
  | 0, _, _ => rfl
  | t + 1, h, len => by
    obtain ⟨z, hz⟩ : ∃ z, (e.digs (i, d))[t]? = some z := ⟨_, List.getElem?_eq_getElem len⟩
    have hz' : (e.digs (i', d))[t]? = some z := by
      have := congrArg (·[t]?) h; simpa [List.getElem?_take, hz] using this.symm
    obtain ⟨y, hy⟩ := stage_of_dig D hz; obtain ⟨y', hy'⟩ := stage_of_dig D hz'
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (listed_of_dig T hz); obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (listed_of_dig T hz')
    have ih := start_eq T D t (by simpa [List.take_take] using congrArg (List.take t) h) (by omega)
    have e₁ := congrArg Prod.fst (D.dig _ t y z hy hz).2.1; have e₂ := congrArg Prod.fst (D.dig _ t y' z hy' hz').2.1
    show (β.stages (i, d))[t]?.elim 0 (·.done) = (β.stages (i', d))[t]?.elim 0 (·.done)
    rw [hy, hy', Option.elim_some, Option.elim_some, (T.lists.stage i d l t y hl hy).2.2.2.1, (T.lists.stage i' d l' t y' hl' hy').2.2.2.1, ih]
    exact congrArg _ (e₁.symm.trans e₂)
theorem places_le (T : Tidy v β e) {i d l} {t : ℕ} {y : Scored Γ} (hl : β.lists (i, d) = some l) (hy : (β.stages (i, d))[t]? = some y) : y.st.places.length ≤ 64 := by
  obtain ⟨-, -, h₁, -, -, h₂, h₃, -⟩ := T.lists.stage i d l t y hl hy
  obtain ⟨-, -, -, -, -, -, -, len, -⟩ := T.lists.lists i d l hl
  have : (y.st.places.map (·.1)).toFinset ⊆ range 64 := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
    exact mem_range.2 (by have := (h₃ z hz).2.1; omega)
  have := card_le_card this
  rwa [List.toFinset_card_of_nodup (h₂.imp ne_of_lt), List.length_map, card_range] at this
end Ogive.Three.Proof.Naming
