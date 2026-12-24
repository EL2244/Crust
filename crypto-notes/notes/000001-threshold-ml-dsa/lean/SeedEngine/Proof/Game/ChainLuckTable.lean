import SeedEngine.Proof.Game.Tape
/-! Views and carried values in a table: what fixes them, and what one new call adds. -/
noncomputable section
namespace SeedEngine.Proof.Game.ChainLuck
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {T T' : Tb G} {t : Streams G} {P P' : G.Program} {rid rid' : G.Dg} {v v' : G.View} {x x' : G.Name}
  {y y' : G.Request} {car car' : G.Cars}

/-- Calls of names and of the chain. -/
def Spine : G.Hash → Prop
  | .name _ | .chain .. => True
  | _ => False

/-- The calls of coins, and the calls of trees that a view may read. -/
def Near : G.Hash → Prop
  | .coin .. => True
  | .link _ _ i .. => i ≤ parts G.deep
  | _ => False

/-- No two calls of names or of the chain gave one digest. -/
def Clean (T : Tb G) : Prop := ∀ z z' a a' g, Spine z → Spine z' → T z = some a → T z' = some a' →
  gives z a = some g → gives z' a' = some g → z = z'

theorem parts_mono {a b : ℕ} (h : a ≤ b) : parts a ≤ parts b := Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem now_snoc (r : G.Dg) (l : List (G.Step × G.Dg)) (a : G.Step × G.Dg) : View.now ⟨r, l ++ [a]⟩ = a.2 := by
  simp [View.now]

theorem seen_snoc (r : G.Dg) (v : G.View) (a : G.Step × G.Dg) : View.seen ⟨r, v.steps ++ [a]⟩ = v.seen ++ [a.1] := by
  simp [View.seen]

theorem grown_mono {g h : G.Dg} {j : G.H} {part : ℕ → G.K.Λ × G.K.Λ} {n : ℕ} {z : ℕ → G.K.Λ}
    (e : ∀ z a, Near z → T z = some a → T' z = some a) (c : Grown T g j part n h z) (hn : n ≤ parts G.deep) :
    Grown T' g j part n h z := by
  induction c with
  | zero => exact .zero
  | succ _ h ih => exact .succ (ih (by omega)) (e _ _ hn h)

theorem grown_unique {g h h' : G.Dg} {j : G.H} {part : ℕ → G.K.Λ × G.K.Λ} {n : ℕ} {z z' : ℕ → G.K.Λ}
    (c : Grown T g j part n h z) (c' : Grown T g j part n h' z') : h = h' ∧ z = z' := by
  induction c generalizing h' z' with
  | zero => cases c'; exact ⟨rfl, rfl⟩
  | succ _ k ih =>
    cases c' with
    | succ d k' =>
      obtain ⟨rfl, rfl⟩ := ih d
      rw [k] at k'
      cases k'
      exact ⟨rfl, rfl⟩

/-- What a step takes beside the answer of the chain. -/
def Next (X : G.Profile) (T : Tb G) (P : G.Program) (rid : G.Dg) (v : G.View) (e : G.Str) (m : G.Msg) (o : G.Expansion)
    (z : G.H → ℕ → G.K.Λ) : Prop :=
  X.read P (v.len + 1) e = some m ∧
  (if P.Linked ∧ v.len + 1 = P.tied + 1 then ∃ b, T (.coin rid false (P.keep (v.len + 1) m (.coin false))) = some b ∧
      o = P.expand false b
    else if P.Linked ∧ v.len + 1 = P.tied + 3 then ∃ b, T (.coin rid true (P.keep (v.len + 1) m (.coin true))) = some b ∧
      o = P.expand true b
    else o = 0) ∧
  ∀ j, if v.len + 1 = P.tied + 4 ∧ j ∈ P.dealers then
    ∃ h, Grown T v.now j ((P.keep (v.len + 1) m).part j) (parts (P.layers j)) h (z j) else z j = 0

theorem Next.mono {e m o z} (hP : P.Shape X) (k : ∀ z a, Near z → T z = some a → T' z = some a)
    (h : Next X T P rid v e m o z) : Next X T' P rid v e m o z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun j => ?_⟩
  · split_ifs at h2 ⊢
    exacts [h2.imp fun _ c => ⟨k _ _ (by trivial) c.1, c.2⟩, h2.imp fun _ c => ⟨k _ _ (by trivial) c.1, c.2⟩, h2]
  · have h3 := h3 j
    split_ifs at h3 ⊢ with c
    · obtain ⟨h, h3⟩ := h3
      exact ⟨h, grown_mono k h3 (parts_mono (hP.dealers j c.2).2.2.1)⟩
    · exact h3

theorem Next.unique {e m o z m' o' z'} (h : Next X T P rid v e m o z) (h' : Next X T P rid v e m' o' z') :
    m = m' ∧ o = o' ∧ z = z' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  obtain rfl : m = m' := Option.some.inj (h1.symm.trans k1)
  refine ⟨rfl, ?_, funext fun j => ?_⟩
  · split_ifs at h2 k2
    rotate_right
    · exact h2.trans k2.symm
    all_goals
      obtain ⟨b, c₁, rfl⟩ := h2
      obtain ⟨b', c₂, rfl⟩ := k2
      rw [Option.some.inj (c₁.symm.trans c₂)]
  · have h3 := h3 j
    have k3 := k3 j
    split_ifs at h3 k3
    · obtain ⟨_, h3⟩ := h3
      obtain ⟨_, k3⟩ := k3
      exact (grown_unique h3 k3).2
    · exact h3.trans k3.symm

theorem leads_rid (c : Leads X T P rid v) : v.rid = rid := by
  induction c with
  | base => rfl
  | step _ _ _ _ _ _ ih => exact ih

/-- In a clean table a digest fixes the name and the view. -/
theorem leads_unique (hc : Clean T) (hx : T (.name x) = some rid) (hx' : T (.name x') = some rid') (hP : x = x' → P = P')
    (c : Leads X T P rid v) (c' : Leads X T P' rid' v') (e : v.now = v'.now) : x = x' ∧ v = v' := by
  induction c generalizing v' with
  | base =>
    cases c' with
    | base =>
      obtain rfl : rid = rid' := e
      exact ⟨Hash.name.inj (hc _ _ _ _ rid (by trivial) (by trivial) hx hx' rfl rfl), rfl⟩
    | step _ _ _ h' =>
      rw [now_snoc] at e
      cases hc _ _ _ _ rid (by trivial) (by trivial) hx h' rfl (congrArg some e.symm)
  | step _ _ h1 h h2 h3 ih =>
    rw [now_snoc] at e
    cases c' with
    | base => cases hc _ _ _ _ rid' (by trivial) (by trivial) hx' h rfl (congrArg some e)
    | step d _ k1 h' k2 k3 =>
      rw [now_snoc] at e
      obtain ⟨-, e₁, rfl⟩ := Hash.chain.inj (hc _ _ _ _ _ (by trivial) (by trivial) h h' rfl (congrArg some e.symm))
      obtain ⟨rfl, rfl⟩ := ih d e₁
      obtain rfl := hP rfl
      obtain rfl : rid = rid' := Option.some.inj (hx.symm.trans hx')
      obtain ⟨rfl, rfl, rfl⟩ := Next.unique ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
      rw [h] at h'
      cases h'
      exact ⟨rfl, rfl⟩

theorem carries_parse (c : Carries X T t x y rid car) : X.parse x = some y ∧ T (.name x) = some rid := by
  cases c with
  | mk _ _ _ _ h1 h2 => exact ⟨h1, h2⟩

/-- In a clean table a name fixes its carried values. -/
theorem carries_unique (hc : Clean T) (c : Carries X T t x y rid car) (c' : Carries X T t x y' rid' car') :
    y = y' ∧ rid = rid' ∧ car = car' := by
  induction c generalizing y' rid' car' with
  | @mk x y rid car x₁ y₁ car₁ v₁ h1 h2 h3 h4 h5 ih =>
    cases c' with
    | mk x₂ y₂ car₂ v₂ k1 k2 k3 k4 k5 =>
      obtain rfl : y = y' := Option.some.inj (h1.symm.trans k1)
      refine ⟨rfl, Option.some.inj (h2.symm.trans k2), funext fun s => funext fun c => ?_⟩
      by_cases r : (y.prog.reads s c).isSome
      · obtain ⟨a1, -, a3, u, a4, a5⟩ := h5 s c r
        obtain ⟨b1, -, b3, u', b4, b5⟩ := k5 s c r
        have p1 := carries_parse (h4 s c r)
        have p2 := carries_parse (k4 s c r)
        obtain ⟨e1, e2⟩ := leads_unique hc p1.2 p2.2 (fun e => by
          rw [Option.some.inj (p1.1.symm.trans (e ▸ p2.1))]) a1 b1 (a3.trans b3.symm)
        obtain ⟨e3, -, e4⟩ := ih s c r (e1 ▸ k4 s c r)
        rw [← e3, a4] at b4
        cases b4
        rw [a5, b5, e2, e4, ← e3]
      · rw [h3 s c (by simpa using r), k3 s c (by simpa using r)]

theorem wire_mem {k : Kind G.H G.σ} (w : G.Wire k) {h : G.Hand} (hh : P.Values h) (e : G.Replies) :
    P.wire w none h e ∈ k.W := by
  refine add_mem (add_mem (add_mem (sum_mem fun U _ => w.piece_mem ..) (sum_mem fun s _ => sum_mem fun c _ => ?_))
    (sum_mem fun s _ => sum_mem fun l _ => ?_)) (w.const_mem e)
  · cases w.carried s c e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hh.1 s c).1
  · cases w.lasting s l e with
    | none => exact zero_mem _
    | some m => exact m.value _ (hh.2 s l)

theorem carries_values (c : Carries X T t x y rid car) : y.prog.Values (values t y.prog rid car).toHand := by
  induction c with
  | @mk x y rid car x₁ y₁ car₁ v₁ h1 h2 h3 h4 h5 ih =>
    refine ⟨fun s c => ⟨?_, rfl⟩, fun s l => zero_mem _⟩
    show car s c ∈ _
    by_cases r : (y.prog.reads s c).isSome
    · obtain ⟨-, -, -, u, -, a5⟩ := h5 s c r
      rw [a5]
      exact wire_mem _ (ih s c r) _
    · rw [h3 s c (by simpa using r)]
      exact zero_mem _

theorem lasted_values {W : G.World} (h : P.Values W.toHand) (l : G.Lass) : P.Values (lasted W l).toHand :=
  ⟨h.1, fun s n => by
    show (if _ then _ else _) ∈ _
    split_ifs with k
    exacts [k, zero_mem _]⟩

/-- The table `T'` holds the calls of `T` that lie behind a digest with the property `A`. -/
structure Back (X : G.Profile) (T T' : Tb G) (A : G.Dg → Prop) : Prop where
  near : ∀ z a, Near z → T z = some a → T' z = some a
  spine : ∀ z a g, Spine z → T z = some a → gives z a = some g → A g → T' z = some a ∧ ∀ g' ∈ holds X z, A g'

variable {A : G.Dg → Prop}

theorem Back.leads (b : Back X T T' A) (hP : P.Shape X) (c : Leads X T P rid v) (h : A v.now) :
    Leads X T' P rid v ∧ A rid := by
  induction c with
  | base => exact ⟨.base, h⟩
  | step _ l h1 k h2 h3 ih =>
    rw [now_snoc] at h
    obtain ⟨k', a⟩ := b.spine _ _ _ (by trivial) k rfl h
    obtain ⟨c, r⟩ := ih (a _ rfl)
    obtain ⟨h1, h2, h3⟩ := Next.mono hP b.near ⟨h1, h2, h3⟩
    exact ⟨.step c l h1 k' h2 h3, r⟩

theorem Back.carries (b : Back X T T' A) (hX : X.Ok M) (c : Carries X T t x y rid car) (h : A rid) :
    Carries X T' t x y rid car := by
  induction c with
  | @mk x y rid car x₁ y₁ car₁ v₁ h1 h2 h3 h4 h5 ih =>
    obtain ⟨k, a⟩ := b.spine _ _ _ (by trivial) h2 rfl h
    have l (s c) (r : (y.prog.reads s c).isSome) := b.leads (hX.good _ _ (carries_parse (h4 s c r)).1).1.shape (h5 s c r).1
      (a _ ⟨y, h1, mem_union_right _ (mem_filter.2 ⟨mem_univ _, s, c, r, (h5 s c r).2.2.1.symm⟩)⟩)
    exact .mk x₁ y₁ car₁ v₁ h1 k h3 (fun s c r => ih s c r (l s c r).2) fun s c r => ⟨(l s c r).1, (h5 s c r).2⟩

/-- A view under a late name has the property `E`. -/
def Free (X : G.Profile) (T : Tb G) (t : Streams G) (early : G.Name → Prop) (las : G.Name → G.Lass)
    (E : G.Program → G.World → G.Seen → Prop) : Prop :=
  ∃ x y rid car v, ¬ early x ∧ Carries X T t x y rid car ∧ Leads X T y.prog rid v ∧
    E y.prog (lasted (values t y.prog rid car) (las x)) v.seen

/-- The coins of a call of the chain give the next view the property `E`. -/
def Hit (X : G.Profile) (T : Tb G) (t : Streams G) (early : G.Name → Prop) (las : G.Name → G.Lass)
    (E : G.Program → G.World → G.Seen → Prop) : (z : G.Hash) → Hash.Ans G z → Prop
  | .chain _ g e, a => ∃ x y rid car v m o z, ¬ early x ∧ Carries X T t x y rid car ∧ Leads X T y.prog rid v ∧ v.now = g ∧
      Next X T y.prog rid v e m o z ∧
      E y.prog (lasted (values t y.prog rid car) (las x)) 
        (v.seen ++ [⟨y.prog.keep (v.len + 1) m, y.prog.coins (v.len + 1) a.2, o, z⟩])
  | _, _ => False

variable {early : G.Name → Prop} {las : G.Name → G.Lass} {E : G.Program → G.World → G.Seen → Prop}

theorem not_near {z : G.Hash} (h : Spine z) : ¬ Near z := by cases z <;> simp_all [Spine, Near]

/-- A new call of a name or of the chain whose digest is new adds one step at most. -/
theorem free_update (hX : X.Ok M) (h0 : ∀ P W, ¬ E P W []) {z : G.Hash} {a : Hash.Ans G z} {g : G.Dg} (hz : Spine z)
    (hg : gives z a = some g) (new : ∀ z' a', Spine z' → T z' = some a' → gives z' a' ≠ some g ∧ g ∉ holds X z')
    (own : g ∉ holds X z) (h : Free X (update T z (some a)) t early las E) : Free X T t early las E ∨ Hit X T t early las E z a := by
  have b : Back X (update T z (some a)) T (· ≠ g) := ⟨fun z' a' n k => by
    rwa [update_of_ne fun e : z' = z => not_near hz (e ▸ n)] at k, fun z' a' g' n k k' ne => by
      by_cases e : z' = z
      · subst e
        rw [update_self] at k
        cases k
        exact absurd (Option.some.inj (k'.symm.trans hg)) ne
      · rw [update_of_ne e] at k
        exact ⟨k, fun g'' m e => (new _ _ n k).2 (e ▸ m)⟩⟩
  obtain ⟨x, y, rid, car, v, h1, h2, h3, h4⟩ := h
  have hP := (hX.good _ _ (carries_parse h2).1).1.shape
  cases h3 with
  | base => exact absurd h4 (h0 _ _)
  | @step v e m a' o w c l k1 k k2 k3 =>
    by_cases e' : Hash.chain (v.len + 1) v.now e = z
    · subst e'
      rw [update_self] at k
      cases k
      obtain ⟨c', r⟩ := b.leads hP c fun e => own e.symm
      rw [seen_snoc] at h4
      exact .inr ⟨x, y, rid, car, v, m, o, w, h1, b.carries hX h2 r, c', rfl, Next.mono hP b.near ⟨k1, k2, k3⟩, h4⟩
    · have k' := k
      rw [update_of_ne e'] at k'
      obtain ⟨c', r⟩ := b.leads hP (.step c l k1 k k2 k3) (by
        rw [now_snoc]; exact fun e => (new _ _ (by trivial) k').1 (congrArg some e))
      exact .inl ⟨x, y, rid, car, _, h1, b.carries hX h2 r, c', h4⟩

/-- Uniform coins give the next view the property with chance at most `ε`, whatever the rest of the step. -/
def Rounds (X : G.Profile) (M : G.Program → G.Matching) (E : G.Program → G.World → G.Seen → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ P W v m o z, P.Good (M P) X → P.Values W.toHand → ¬ E P W v →
    mean (unif G.Coins) (fun k => ind (E P W (v ++ [⟨m, k, o, z⟩]))) ≤ ε

theorem mean_hit {ε : ℝ≥0∞} (hX : X.Ok M) (hr : Rounds X M E ε) (hc : Clean T) (hs : ¬ Free X T t early las E) (r : ℕ) (g : G.Dg)
    (e : G.Str) : mean (Hash.law G (.chain r g e)) (fun a => ind (Hit X T t early las E _ a)) ≤ ε := by
  refine (mean_unif_prod (fun a : G.Dg × G.Coins × G.Tail => ind (Hit X T t early las E (.chain r g e) a))).le.trans
    (mean_le _ fun g' _ => ?_)
  by_cases h : ∃ k, Hit X T t early las E (.chain r g e) (g', k)
  · obtain ⟨-, x, y, rid, car, v, m, o, z, h1, h2, h3, h4, h5, -⟩ := h
    have p := carries_parse h2
    have := hr y.prog _ v.seen (y.prog.keep (v.len + 1) m) o z (hX.good _ _ p.1).1
      (lasted_values (carries_values h2) _) fun k => hs ⟨x, y, rid, car, v, h1, h2, h3, k⟩
    rw [← (hX.good _ _ p.1).1.shape.fair.1 (v.len + 1), mean_map] at this
    refine le_trans (mean_ind_mono _ ?_) this
    rintro k - ⟨x', y', rid', car', v', m', o', z', -, k2, k3, k4, k5, k6⟩
    have p' := carries_parse k2
    obtain ⟨rfl, rfl⟩ := leads_unique hc p.2 p'.2 (fun e => by
      rw [Option.some.inj (p.1.symm.trans (e ▸ p'.1))]) h3 k3 (h4.trans k4.symm)
    obtain ⟨rfl, rfl, rfl⟩ := carries_unique hc h2 k2
    obtain ⟨rfl, rfl, rfl⟩ := h5.unique k5
    exact k6
  · exact mean_le _ fun k _ => (ind_neg fun c => h ⟨k, c⟩).le.trans zero_le

end SeedEngine.Proof.Game.ChainLuck
