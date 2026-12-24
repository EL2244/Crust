import Ogive.Proof.Three.NamesClose
/-! # The values of the records after a Score and after a Release -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {G : (z : Ora .three Γ) → z.Ans} {A : Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {v : Way}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {k : (Γ.Party → Pair) × Vec 6 Fq} {i : Γ.Party} {d : Hash}
  {l : Listed (Ask .three Γ)} {P : Pool Γ}
variable (T : Tidy v β e) (D : TidyDigests β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (h : β.at i d = some (l, P))
  {kits : Γ.Party × Hash → ℕ} {y₁ : Scored Γ} {z₁ : Dig Γ}

theorem startOf_grown {i' d'} {t : ℕ} (ht : t ≤ (β.stages (i', d')).length) : startOf (noteStage β i d y₁) i' d' t = startOf β i' d' t := by
  rcases t with _ | t
  · rfl
  · show (update β.stages (i, d) (β.stages (i, d) ++ [y₁]) (i', d'))[t]?.elim 0 (·.done) = (β.stages (i', d'))[t]?.elim 0 (·.done)
    rw [get_grown.2 (.inl (List.getElem?_eq_getElem ht)), List.getElem?_eq_getElem ht]
include D V hk h in
theorem Valued.grow (no : β.gave (i, d) = none)
    (a : y₁.st.places = Hop.eval G (picks A k.2 d l y₁.coin (startOf β i d (β.stages (i, d)).length) y₁.rq.sizes.1) ∧ y₁.d₂ = G (pt (.opened d y₁.coin)) ∧
      y₁.st.o = ownOf P.p (trueO G A P l.pid k.1 x₀ y₁.st.kit y₁.st.places))
    (b : β.stages (i, d) = [] → z₁.d = stageOf G y₁.d₂ z₁)
    (c : ∀ z n kit told, (e.digs (i, d)).getLast? = some z → y₁.rq = .later n kit told → let c := claimOf G A P l.pid k.1 x₀ z.kit z.places P.p told 0 z.places.length
      z₁.told = some c ∧ z₁.d = stageOf G (G (pt (.claim z.d c.1 z.places.length 0 c.2))) z₁) :
    Valued G A x₀ (noteStage β i d y₁) (noteDig e i d z₁ kits) (update st (i, d) (st (i, d) ++ [ren G A x₀ k l.pid P y₁])) := by
  have old {α : Type} {a : List α} {t : ℕ} {b} (h : a[t]? = some b) : t < a.length := (List.getElem?_eq_some_iff.1 h).1
  have one {k' l' P'} (hk' : β.key = some k') (h' : β.at i d = some (l', P')) : k' = k ∧ l' = l ∧ P' = P :=
    ⟨Option.some.inj (hk'.symm.trans hk), Prod.mk.inj (Option.some.inj (h'.symm.trans h))⟩
  refine ⟨fun k' i' d' l' P' t y hk' h' hy => ?_, fun x y z hy hz => ?_, fun k' i' d' l' P' t y z z' n kit told hk' h' hz hy hz' hr => ?_,
    fun k' i' d' l' P' y z c hk' h' hy hz hc => ?_, fun k' i' d' l' P' hk' h' => ?_, fun x hx => ?_⟩
  · rcases get_grown.1 hy with o | ⟨o, rfl, rfl⟩
    · rw [startOf_grown (old o).le]; exact V.stage k' i' d' l' P' t y hk' h' o
    · cases o; obtain ⟨rfl, rfl, rfl⟩ := one hk' h'; rw [startOf_grown le_rfl]; exact a
  · rcases get_grown.1 hy with o | ⟨rfl, o, rfl⟩ <;> rcases get_grown.1 hz with o' | ⟨o', o'', rfl⟩
    · exact V.zero x y z o o'
    · subst o'; have := old o; rw [← D.length] at this; omega
    · have := old o'; rw [D.length] at this; omega
    · exact b (List.eq_nil_of_length_eq_zero o.symm)
  · rcases get_grown.1 hy with o | ⟨o, ln, rfl⟩ <;> rcases get_grown.1 hz' with o' | ⟨o', ln', rfl⟩
    · rcases get_grown.1 hz with o'' | ⟨o'', ln, -⟩
      · exact V.succ k' i' d' l' P' t y z z' n kit told hk' h' o'' o o' hr
      · cases o''; have := old o'; omega
    · cases o'; have := old o; rw [← D.length] at this; omega
    · cases o; have := old o'; rw [D.length] at this; omega
    · cases o; obtain ⟨rfl, rfl, rfl⟩ := one hk' h'
      rcases get_grown.1 hz with o'' | ⟨-, ln, -⟩
      · exact c z n kit told ((last_get ln'.symm).trans o'') hr
      · omega
  · have ne : (i', d') ≠ (i, d) := fun c => by cases c; rw [show β.gave (i, d) = _ from hy] at no; cases no
    exact V.label k' i' d' l' P' y z c hk' h' hy (by simpa only [update_of_ne ne] using hz) hc
  · by_cases c : (i', d') = (i, d)
    · cases c; obtain ⟨rfl, rfl, rfl⟩ := one hk' h'
      simp only [noteStage, update_self, List.map_append, List.map_singleton, V.other k' i d l' P' hk' h']
    · simp only [noteStage, update_of_ne c]; exact V.other k' i' d' l' P' hk' h'
  · rw [update_of_ne (by rintro rfl; exact absurd ((at_some h).1.symm.trans hx) (Option.some_ne_none _))]; exact V.nil x hx
theorem ownStage (V : Valued G A x₀ β e st) (T : Tidy v β e) (D : TidyDigests β e) (hk : β.key = some k) (h : β.at i d = some (l, P)) {y z}
    (hy : (β.stages (i, d)).getLast? = some y) (hz : (e.digs (i, d)).getLast? = some z) :
    y.st = ⟨z.places, z.kit, ownOf P.p (trueO G A P l.pid k.1 x₀ z.kit z.places)⟩ ∧ y.d₂ = G (pt (.opened d y.coin)) ∧ y.done = startOf β i d (β.stages (i, d)).length := by
  obtain ⟨t, ln, ht⟩ := last_index hy
  rw [last_get ((D.length _).trans ln)] at hz
  have a := D.dig _ t y z ht hz; have b := V.stage k i d l P t y hk h ht
  have c : z.kit = y.st.kit := by rw [(T.lists.stage i d l t y (at_some h).1 ht).1, ← a.2.1]
  refine ⟨by rw [a.2.2.1, c, ← b.2.2], b.2.1, by rw [ln]; simp only [startOf, ht, Option.elim]⟩
variable {rq : Request Γ} {coin : Fin 3 → Key} {d₂ pb₀ pb : Hash} {done : ℕ} {places : List (ℕ × Attempt × Pick)}
include T D V hk h in
/-- The records after a Score that passed its checks. -/
theorem Valued.score (pre : Pre β e (.score i d rq)) (hb : Hop.eval G (begin d (β.stages (i, d)).getLast? rq) = (coin, d₂, done, pb₀))
    (hp : places = Hop.eval G (picks A k.2 d l coin done rq.sizes.1)) (X : Tables Γ) :
    let y : Scored Γ := ⟨rq, pb, d₂, coin, done + rq.sizes.1, ⟨places, rq.sizes.2, ownOf P.p (trueO G A P l.pid k.1 x₀ rq.sizes.2 places)⟩, X⟩
    Valued G A x₀ (noteStage β i d y) (noteDig e i d (newDig β e i P l.pid d d₂ places G rq coin) kits) (update st (i, d) (st (i, d) ++ [ren G A x₀ k l.pid P y])) := by
  obtain ⟨_, -, no, -, -, -, pre⟩ := pre
  cases rq with
  | first n kit c =>
    simp only [begin, eval_map, eval_H, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, -⟩ := hb
    exact V.grow D hk h no ⟨by rw [pre.1]; exact hp, rfl, rfl⟩ (fun _ => rfl) fun _ _ _ _ _ => nofun
  | later n kit told =>
    obtain ⟨y, hy, -⟩ := pre
    rw [Option.mem_def] at hy
    obtain ⟨t, ln, ht⟩ := last_index hy
    obtain ⟨z, hz⟩ := dig_of_stage D ht
    rw [← last_get ((D.length _).trans ln)] at hz
    obtain ⟨a, b, c⟩ := ownStage V T D hk h hy hz
    simp only [begin, hy, eval_pure, Option.elim, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, -⟩ := hb
    refine V.grow D hk h no ⟨c ▸ hp, b, rfl⟩ (fun o => by rw [o] at hy; cases hy) fun z' n' kit' told' hz' hr => ?_
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    cases hr
    have sp : startPair β e i P l.pid d y.d₂ G (.later n kit told) = (some (claimOf G A P l.pid k.1 x₀ z.kit z.places P.p told 0 z.places.length),
        G (pt (.claim z.d (claimOf G A P l.pid k.1 x₀ z.kit z.places P.p told 0 z.places.length).1 z.places.length 0
          (claimOf G A P l.pid k.1 x₀ z.kit z.places P.p told 0 z.places.length).2))) := by
      simp only [startPair, hy, hz]; rw [a]; rfl
    exact ⟨congrArg Prod.fst sp, congrArg (fun x : Option (Told Γ) × Hash => stageOf G x.2 (newDig β e i P l.pid d y.d₂ places G (.later n kit told) y.coin)) sp⟩
  | release => exact pre.elim
include D V hk h in
/-- The records after a Release. -/
theorem Valued.release {β₁ : Books Γ} {e₁ : Extra Γ} {y z c} (s : β₁.key = β.key ∧ β₁.pools = β.pools ∧ β₁.lists = β.lists ∧ β₁.stages = β.stages ∧ e₁.digs = e.digs)
    (hg : β₁.gave = update β.gave (i, d) (some y)) (hl : e₁.lbs = update e.lbs (i, d) (some c)) (hz : (e.digs (i, d)).getLast? = some z)
    (a : c.1 = claimOf G A P l.pid k.1 x₀ z.kit z.places P.p y.told (claimed y.n) y.n ∧ c.2.2 = G (pt (.call (G (pt (.claim z.d c.1.1 y.n (claimed y.n) c.1.2))) y.n))) :
    Valued G A x₀ β₁ e₁ st := by
  have at' (i d) : β₁.at i d = β.at i d := by simp only [Books.at, Books.seat, s.2.1, s.2.2.1]
  refine ⟨fun k' i' d' l' P' t y hk' h' hy => ?_, fun x y z hy hz => V.zero x y z (s.2.2.2.1 ▸ hy) (s.2.2.2.2 ▸ hz),
    fun k' i' d' l' P' t y z z' n kit told hk' h' hz hy hz' hr => V.succ k' i' d' l' P' t y z z' n kit told (s.1 ▸ hk') (at' .. ▸ h') (s.2.2.2.2 ▸ hz) (s.2.2.2.1 ▸ hy)
      (s.2.2.2.2 ▸ hz') hr, fun k' i' d' l' P' y' z' c' hk' h' hy hz' hc => ?_, fun k' i' d' l' P' hk' h' => s.2.2.2.1 ▸ V.other k' i' d' l' P' (s.1 ▸ hk') (at' .. ▸ h'),
    fun x hx => V.nil x (s.2.2.1 ▸ hx)⟩
  · rw [startOf_congr s.2.2.2.1]; exact V.stage k' i' d' l' P' t y (s.1 ▸ hk') (at' .. ▸ h') (s.2.2.2.1 ▸ hy)
  · rw [hg] at hy; rw [hl] at hc; rw [s.2.2.2.2] at hz'; rw [at'] at h'; rw [s.1] at hk'
    by_cases o : (i', d') = (i, d)
    · cases o; rw [update_self] at hy hc; cases hy; cases hc
      obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h'.symm.trans h))
      obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
      exact a
    · rw [update_of_ne o] at hy hc; exact V.label k' i' d' l' P' y' z' c' hk' h' hy hz' hc
theorem Shut.same {β₁ : Books Γ} {e₁ : Extra Γ} {skip} (W : Shut G A x₀ β e cl skip)
    (s : β₁.key = β.key ∧ β₁.pools = β.pools ∧ β₁.lists = β.lists ∧ β₁.stages = β.stages ∧ e₁.digs = e.digs) (lv : β₁.live = β.live) : Shut G A x₀ β₁ e₁ cl skip := by
  have at' (i d) : β₁.at i d = β.at i d := by simp only [Books.at, Books.seat, s.2.1, s.2.2.1]
  exact ⟨fun k i d l P t c hk h hc => s.2.2.2.2 ▸ W.closed k i d l P t c (s.1 ▸ hk) (at' .. ▸ h) hc,
    fun i d l P t D h M => W.met i d l P t D (at' .. ▸ h) (by unfold Met at M ⊢; exact s.2.2.2.2 ▸ M), fun d h => W.nil d (lv ▸ h)⟩
end Ogive.Three.Proof.Naming
