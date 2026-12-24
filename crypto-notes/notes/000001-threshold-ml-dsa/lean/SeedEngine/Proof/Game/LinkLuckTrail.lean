import SeedEngine.Proof.Game.Tape
/-! The calls of names and of the chain behind a digest: they stand when the digest is used, and they are unique. -/
noncomputable section
namespace SeedEngine.Proof.Game.LinkLuck
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- No two calls gave one digest. -/
def Distinct (T : Tb G) : Prop :=
  ∀ z z' a a' g, T z = some a → T z' = some a' → gives z a = some g → gives z' a' = some g → z = z'

/-- A call of the table holds the digest. -/
def Held (X : G.Profile) (T : Tb G) (g : G.Dg) : Prop := ∃ z, T z ≠ none ∧ g ∈ holds X z

/-- Each call of the later table that gave a digest which is held stood in the earlier table. -/
def Back (X : G.Profile) (T T' : Tb G) : Prop := ∀ z a g, T' z = some a → gives z a = some g → Held X T' g → T z = some a

/-- The table holds the calls of the chain that lead from the name to the replies and digests of the view. -/
inductive Trail (X : G.Profile) (T : Tb G) (P : G.Program) (rid : G.Dg) : G.View → Prop
  | base : Trail X T P rid ⟨rid, []⟩
  | step {v : G.View} {e m} {a : G.Dg × G.Coins × G.Tail} {s : G.Step} : Trail X T P rid v → X.read P (v.len + 1) e = some m →
      T (.chain (v.len + 1) v.now e) = some a → s.e = P.keep (v.len + 1) m → Trail X T P rid ⟨v.rid, v.steps ++ [(s, a.1)]⟩

/-- The values of carried wires, as the calls of names and of the chain define them. -/
inductive Bears (X : G.Profile) (T : Tb G) (t : Streams G) : G.Name → G.Request → G.Dg → G.Cars → Prop
  | mk {x y rid car} (x' : ∀ s, G.Car s → G.Name) (y' : ∀ s, G.Car s → G.Request) (car' : ∀ s, G.Car s → G.Cars)
      (v' : ∀ s, G.Car s → G.View) : X.parse x = some y → T (.name x) = some rid →
      (∀ s c, y.prog.reads s c = none → car s c = 0) →
      (∀ s c, (y.prog.reads s c).isSome → Bears X T t (x' s c) (y' s c) (v' s c).rid (car' s c)) →
      (∀ s c, (y.prog.reads s c).isSome → Trail X T (y' s c).prog (v' s c).rid (v' s c) ∧ (v' s c).len = (y' s c).prog.last ∧
        (v' s c).now = (y.source s c).1 ∧ ∃ u, (y' s c).prog.out s (y.source s c).2 = some u ∧
          car s c = (y' s c).prog.wire u.wire none (values t (y' s c).prog (v' s c).rid (car' s c)).toHand
            ((y' s c).prog.replies (v' s c).seen)) →
      Bears X T t x y rid car

variable {T T' : Tb G} {P P' : G.Program} {rid rid' : G.Dg} {v v' : G.View} {t : Streams G}

theorem now_snoc (r : G.Dg) (l : List (G.Step × G.Dg)) (s : G.Step) (g : G.Dg) : View.now ⟨r, l ++ [(s, g)]⟩ = g := by
  simp [View.now]

theorem len_snoc (r : G.Dg) (v : G.View) (a : G.Step × G.Dg) : View.len ⟨r, v.steps ++ [a]⟩ = v.len + 1 := by
  simp [View.len]

theorem trail_of_leads (h : Leads X T P rid v) : Trail X T P rid v := by
  induction h with
  | base => exact .base
  | step _ _ h1 h2 _ _ ih => exact .step ih h1 h2 rfl

theorem bears_of_carries {x y car} (h : Carries X T t x y rid car) : Bears X T t x y rid car := by
  induction h with
  | mk x' y' car' v' h1 h2 h3 _ h5 ih =>
    exact .mk x' y' car' v' h1 h2 h3 ih fun s c h => ⟨trail_of_leads (h5 s c h).1, (h5 s c h).2⟩

theorem Bears.parse {x y car} (h : Bears X T t x y rid car) : X.parse x = some y := by cases h; assumption

theorem Bears.name {x y car} (h : Bears X T t x y rid car) : T (.name x) = some rid := by cases h; assumption

/-! ## The calls stand -/

theorem Trail.back (hb : Back X T T') (h : Trail X T' P rid v) (hg : Held X T' v.now) : Trail X T P rid v ∧ Held X T' rid := by
  induction h with
  | base => exact ⟨.base, hg⟩
  | step _ h1 h2 h3 ih =>
    rw [now_snoc] at hg
    have := ih ⟨_, h2.trans_ne (Option.some_ne_none _), rfl⟩
    exact ⟨.step this.1 h1 (hb _ _ _ h2 rfl hg) h3, this.2⟩

theorem Bears.back (hb : Back X T T') {x y car} (h : Bears X T' t x y rid car) (hg : Held X T' rid) :
    Bears X T t x y rid car := by
  induction h with
  | @mk x y rid car x' y' car' v' h1 h2 h3 _ h5 ih =>
    have k : ∀ s c, (y.prog.reads s c).isSome → Held X T' (v' s c).now := fun s c h =>
      ⟨.name x, by rw [h2]; simp, y, h1, by
        rw [(h5 s c h).2.2.1]
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, s, c, h, rfl⟩)⟩
    exact .mk x' y' car' v' h1 (hb _ _ _ h2 rfl hg) h3
      (fun s c h => ih s c h ((h5 s c h).1.back hb (k s c h)).2)
      fun s c h => ⟨((h5 s c h).1.back hb (k s c h)).1, (h5 s c h).2⟩

theorem grown_back (hb : Back X T T') {g j p i h z} (hG : Grown T' g j p i h z) (hh : Held X T' h) : Grown T g j p i h z := by
  induction hG with
  | zero => exact .zero
  | succ _ h1 ih => exact .succ (ih ⟨_, h1.trans_ne (Option.some_ne_none _), Or.inr rfl⟩) (hb _ _ _ h1 rfl hh)

/-- A new answer that makes no clash gives no digest that is held. -/
theorem back_update {z : G.Hash} {a : Hash.Ans G z} (h₀ : T z = none) (hc : ¬ Clash X T z a) :
    Back X T (update T z (some a)) := by
  rintro z₀ a₀ g e hg ⟨z', h', hz'⟩
  by_cases k : z₀ = z
  · subst k
    rw [update_self, Option.some.injEq] at e
    subst e
    refine absurd ⟨h₀, g, hg, .inr ⟨z', ?_, hz'⟩⟩ hc
    by_cases k' : z' = z₀
    · exact .inr k'
    · exact .inl (by rwa [update_of_ne k'] at h')
  · rwa [update_of_ne k] at e

theorem distinct_update {z : G.Hash} {a : Hash.Ans G z} (h₀ : T z = none) (hc : ¬ Clash X T z a) (h : Distinct T) :
    Distinct (update T z (some a)) := by
  intro z₁ z₂ a₁ a₂ g e₁ e₂ g₁ g₂
  by_cases k₁ : z₁ = z <;> by_cases k₂ : z₂ = z
  · rw [k₁, k₂]
  · subst k₁
    rw [update_self, Option.some.injEq] at e₁
    subst e₁
    rw [update_of_ne k₂] at e₂
    exact absurd ⟨h₀, g, g₁, .inl ⟨z₂, a₂, e₂, g₂⟩⟩ hc
  · subst k₂
    rw [update_self, Option.some.injEq] at e₂
    subst e₂
    rw [update_of_ne k₁] at e₁
    exact absurd ⟨h₀, g, g₂, .inl ⟨z₁, a₁, e₁, g₁⟩⟩ hc
  · rw [update_of_ne k₁] at e₁
    rw [update_of_ne k₂] at e₂
    exact h _ _ _ _ _ e₁ e₂ g₁ g₂

theorem Distinct.of_update {z : G.Hash} {a : Hash.Ans G z} (h₀ : T z = none) (h : Distinct (update T z (some a))) :
    Distinct T := by
  have k : ∀ z' a', T z' = some a' → update T z (some a) z' = some a' := fun z' a' e => by
    rwa [update_of_ne (by rintro rfl; simp [h₀] at e)]
  exact fun z₁ z₂ a₁ a₂ g e₁ e₂ => h z₁ z₂ a₁ a₂ g (k _ _ e₁) (k _ _ e₂)

/-! ## The calls are unique -/

theorem Trail.len_eq (hT : Distinct T) (h : Trail X T P rid v) (h' : Trail X T P' rid' v') (l : v.len ≠ 0) (l' : v'.len ≠ 0)
    (e : v.now = v'.now) : v.len = v'.len := by
  cases h with
  | base => exact absurd rfl l
  | step _ _ h2 _ =>
    cases h' with
    | base => exact absurd rfl l'
    | step _ _ h2' _ =>
      rw [now_snoc, now_snoc] at e
      have := hT _ _ _ _ _ h2 h2' rfl (congrArg some e.symm)
      rw [len_snoc, len_snoc]
      exact (Hash.chain.inj this).1

theorem Trail.unique (hT : Distinct T) (h : Trail X T P rid v) (h' : Trail X T P' rid' v') (l : v.len = v'.len)
    (e : v.now = v'.now) : rid = rid' ∧ (P = P' → v.seen.map (·.e) = v'.seen.map (·.e)) := by
  induction h generalizing v' with
  | base =>
    cases h' with
    | base => exact ⟨e, fun _ => rfl⟩
    | step => rw [len_snoc] at l; exact absurd l.symm (Nat.succ_ne_zero _)
  | step _ h1 h2 h3 ih =>
    cases h' with
    | base => rw [len_snoc] at l; exact absurd l (Nat.succ_ne_zero _)
    | step k h1' h2' h3' =>
      rw [now_snoc, now_snoc] at e
      obtain ⟨e1, e2, rfl⟩ := Hash.chain.inj (hT _ _ _ _ _ h2 h2' rfl (congrArg some e.symm))
      have := ih k (Nat.succ.inj e1) e2
      refine ⟨this.1, ?_⟩
      rintro rfl
      have m := this.2 rfl
      rw [e1, h1', Option.some.injEq] at h1
      simp only [View.seen, List.map_append, List.map_cons, List.map_nil] at m ⊢
      rw [m, h3, h3', e1, h1]

theorem step_e {u u' : G.Seen} (h : u.map (·.e) = u'.map (·.e)) (r : ℕ) : (u.step r).e = (u'.step r).e := by
  have k : ∀ u : G.Seen, (u.step r).e = if r = 0 then 0 else (u.map (·.e))[r - 1]?.getD 0 := fun u => by
    unfold Seen.step
    split_ifs
    · rfl
    · rw [List.getElem?_map]; cases u[r - 1]? <;> rfl
  rw [k, k, h]

theorem last_ne (hX : X.Ok M) {x y} (h : X.parse x = some y) : y.prog.last ≠ 0 := by
  have := (hX.good x y h).1.shape.depth
  have := y.prog.depth_le_span.trans y.prog.span_le_last
  omega

theorem Bears.unique (hX : X.Ok M) (hT : Distinct T) {x y car x' y' car'} (h : Bears X T t x y rid car)
    (h' : Bears X T t x' y' rid' car') (e : rid = rid') : x = x' ∧ y = y' ∧ car = car' := by
  induction h generalizing x' y' car' rid' with
  | @mk x y rid car x₁ y₁ car₁ v₁ h1 h2 h3 h4 h5 ih =>
    cases h' with
    | mk x₂ y₂ car₂ v₂ k1 k2 k3 k4 k5 =>
      obtain rfl := Hash.name.inj (hT _ _ _ _ _ h2 k2 rfl (congrArg some e.symm))
      obtain rfl := Option.some.inj (h1.symm.trans k1)
      refine ⟨rfl, rfl, funext fun s => funext fun c => ?_⟩
      rcases hr : y.prog.reads s c with _ | a
      · rw [h3 s c hr, k3 s c hr]
      · have hs : (y.prog.reads s c).isSome := by rw [hr]; rfl
        obtain ⟨a1, a2, a3, u, a4, a5⟩ := h5 s c hs
        obtain ⟨b1, b2, b3, u', b4, b5⟩ := k5 s c hs
        have n := a3.trans b3.symm
        have l := a1.len_eq hT b1 (a2 ▸ last_ne hX (h4 s c hs).parse) (b2 ▸ last_ne hX (k4 s c hs).parse) n
        obtain ⟨r, m⟩ := a1.unique hT b1 l n
        obtain ⟨-, e2, e3⟩ := ih s c hs (k4 s c hs) r
        rw [← e2] at b4 b5
        obtain rfl := Option.some.inj (a4.symm.trans b4)
        have q : (y₁ s c).prog.replies (v₁ s c).seen = (y₁ s c).prog.replies (v₂ s c).seen :=
          funext fun p => congrFun (step_e (m (by rw [e2])) _) _
        rw [a5, b5, ← r, ← e3, q]

theorem grown_unique (hT : Distinct T) {g j p p' i h h' z z'} (hG : Grown T g j p i h z) (hG' : Grown T g j p' i h' z')
    (e : h = h') : (∀ k < i, p k = p' k) ∧ z = z' := by
  induction hG generalizing h' z' with
  | zero => cases hG'; exact ⟨fun _ l => absurd l (Nat.not_lt_zero _), rfl⟩
  | @succ i h z a _ h1 ih =>
    cases hG' with
    | succ k h1' =>
      obtain ⟨-, -, -, e1, e2⟩ := Hash.link.inj (hT _ _ _ _ _ h1 h1' rfl (congrArg some e.symm))
      obtain ⟨q1, q2⟩ := ih k e1
      rw [e1, e2, h1', Option.some.injEq] at h1
      refine ⟨fun k l => ?_, by rw [q2, h1]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      exacts [q1 k l, e2]

/-- Each part of a list has its call. -/
theorem grown_at {g j p n h z} (hG : Grown T g j p n h z) {i : ℕ} (hi : i < n) : ∃ h' z', ∃ a : G.Dg × G.K.Λ,
    Grown T g j p i h' z' ∧ T (.link g j (i + 1) h' (p i)) = some a ∧ ∀ k ≤ i, z k = update z' i a.2 k := by
  induction hG with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | @succ n h z a k h1 ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
    · obtain ⟨h', z', a', b1, b2, b3⟩ := ih l
      exact ⟨h', z', a', b1, b2, fun k hk => by rw [update_of_ne (by omega), b3 k hk]⟩
    · exact ⟨h, z, a, k, h1, fun _ _ => rfl⟩

end SeedEngine.Proof.Game.LinkLuck
