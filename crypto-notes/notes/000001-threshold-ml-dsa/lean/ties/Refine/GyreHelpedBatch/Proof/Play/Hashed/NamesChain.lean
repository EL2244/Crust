import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesLinks
/-! # The coins that a call of the function asks -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

/-- The batch that `coinAt` names. -/
def ridAt (k : Notes c) (r : Run c.p) (task b : Bytes) : Rid c.p :=
  ⟨r, c.size (fix 32 task), fun a => (k.list (listing c.M task b)).helperNo (fix 32 task) a (chunks c.M b a)⟩
theorem chain_cases {P : Steps c (Option (Ext Fq) × Notes c) → Prop} (x : Inp)
    (h0 : (∀ (r : Run c.p) task b bs, unwind k.seen (k.seen.length + 1) (x.2.headD []) = some ([ofFn (dig r), task, b], bs) → task.length = 32 →
      b.length = 64 * c.M → ∀ y, trail (g := c.g) (bare c (c.size (fix 32 task))) false (8 * bs.length + 8) [] bs = some y →
        x ≠ coinInput (g := c.g) ⟨.running, [], x.2.headD [], y.1, [], [], 0⟩ y.2 ∧
        (trail (g := c.g) (bare c (c.size (fix 32 task))) true (8 * bs.length + 8) [] bs = none ∨ x.1 ≠ label "degree")) → P (pure (none, k)))
    (h1 : ∀ (r : Run c.p) task b bs, unwind k.seen (k.seen.length + 1) (x.2.headD []) = some ([ofFn (dig r), task, b], bs) → task.length = 32 →
      b.length = 64 * c.M → ∀ y, trail (g := c.g) (bare c (c.size (fix 32 task))) false (8 * bs.length + 8) [] bs = some y →
      (x = coinInput (g := c.g) ⟨.running, [], x.2.headD [], y.1, [], [], 0⟩ y.2 →
        P ((fun v => (some v, k.list (listing c.M task b))) <$> play (.coin (.inl (ridAt k r task b, Input.hashed y.1), y.2)))) ∧
      (x ≠ coinInput (g := c.g) ⟨.running, [], x.2.headD [], y.1, [], [], 0⟩ y.2 → x.1 = label "degree" →
        ∀ y', trail (g := c.g) (bare c (c.size (fix 32 task))) true (8 * bs.length + 8) [] bs = some y' →
        P (play (.coin (.inl (ridAt k r task b, Input.hashed y.1), y.2)) >>= fun u => if x.2 = [x.2.headD [], three (ofFn u)] then
          (fun v => (some v, k.list (listing c.M task b))) <$> play (.coin (.inl (ridAt k r task b, Input.hashed y'.1), y'.2))
          else pure (none, k.list (listing c.M task b))))) : P (coinAt k x) := by
  have ite' {C : Prop} [Decidable C] {p q} (h : C → P p) (h' : ¬ C → P q) : P (if C then p else q) := by
    by_cases t : C
    · rw [if_pos t]; exact h t
    · rw [if_neg t]; exact h' t
  unfold coinAt
  extract_lets d
  generalize un : unwind k.seen _ d = u at h0 h1
  rcases u with _ | ⟨_ | ⟨kid, _ | ⟨task, _ | ⟨b, _ | _⟩⟩⟩, bs⟩
  any_goals exact h0 fun _ _ _ _ e => by cases e
  conv => arg 1; whnf
  have same {r' : Run c.p} {task' b' bs'} (e : some ([kid, task, b], bs) = some ([ofFn (dig r'), task', b'], bs')) :
      kid = ofFn (dig r') ∧ task = task' ∧ b = b' ∧ bs = bs' := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
    simp only [List.cons.injEq, and_true] at e1
    exact ⟨e1.1, e1.2.1, e1.2.2, e2⟩
  generalize hr : some? _ = w
  rcases w with _ | r
  · refine h0 fun r' _ _ _ e => ?_
    obtain ⟨_, e', -⟩ := some?_exists (R := fun r : Run c.p => ofFn (dig r) = kid) ⟨r', (same e).1.symm⟩
    exact absurd (e'.symm.trans hr) nofun
  obtain rfl : ofFn (dig r) = kid := (some?_spec hr :)
  refine ite' (fun len => h0 fun _ _ _ _ e l1 l2 => ?_) fun len => ?_
  · obtain ⟨-, rfl, rfl, -⟩ := same e
    exact (len.elim (· l1) (· l2)).elim
  obtain ⟨l1, l2⟩ := not_or.1 len
  replace h1 := h1 r task b bs rfl (not_not.1 l1) (not_not.1 l2)
  replace h0 (h : ∀ y, trail (g := c.g) (bare c (c.size (fix 32 task))) false (8 * bs.length + 8) [] bs = some y →
        x ≠ coinInput (g := c.g) ⟨.running, [], x.2.headD [], y.1, [], [], 0⟩ y.2 ∧
        (trail (g := c.g) (bare c (c.size (fix 32 task))) true (8 * bs.length + 8) [] bs = none ∨ x.1 ≠ label "degree")) :=
    h0 fun _ _ _ _ e _ _ => by obtain ⟨-, rfl, -, rfl⟩ := same e; exact h
  extract_lets k' rid K coin
  generalize e1 : trail (g := c.g) K false _ _ _ = t₁ at h0 h1
  generalize e2 : trail (g := c.g) K true _ _ _ = t₂ at h0 h1
  rcases t₁ with _ | y
  · exact h0 nofun
  refine ite' (h1 y rfl).1 fun ne => ?_
  rcases t₂ with _ | y'
  · exact h0 fun _ e => by cases e; exact ⟨ne, .inl rfl⟩
  exact ite' (fun lb => h0 fun _ e => by cases e; exact ⟨ne, .inr lb⟩) fun lb => (h1 y rfl).2 ne (not_not.1 lb) y' rfl
attribute [local irreducible] trail signOn unwind batch coinInput in
/-- The calls of `coinAt`: each coin that it asks has its point at the place that the request gives, and it gives a value just if
the input is the point of a coin. -/
theorem coinAt_spec (m : Mirror D ω k t B) {x v} (I : Tab c → Trace c → Prop) (i : I B.T t)
    (keep : ∀ ρ V tag z T₁ t₁, B.T.Le T₁ → Later D.u t t₁ → CoinIs D k' T₁ ρ V tag z → T₁ (.coin (.inl (ρ, V), tag)) = none → I T₁ t₁ →
      ∀ y, I (update T₁ (.coin (.inl (ρ, V), tag)) (some y)) (t₁.taken (.front z)))
    (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inr (.val x)))) (coinAt k x) B) t ((v, k'), B') t') (nb : ¬ t'.bad) :
    I B'.T t' ∧ t'.read = t.read ∧ B'.s = B.s ∧ B'.C = B.C ∧ B.T.Le B'.T ∧ (∃ l, k' = k.list l) ∧
      (v = none → ∀ t'', Later D.u t' t'' → (∀ z, Spot.dig z ∈ t''.read → Spot.dig z ∈ t.read) → Spot.back x ∈ t''.read → ¬ t''.bad →
        Never D k' t'' B'.T x) := by
  have quiet (e : (none, k) = (v, k') ∧ B = B' ∧ t = t') : I B'.T t' ∧ t'.read = t.read ∧ B'.s = B.s ∧ B'.C = B.C ∧ B.T.Le B'.T ∧ ∃ l, k' = k.list l := by
    obtain ⟨e, rfl, rfl⟩ := e
    cases e; exact ⟨i, rfl, rfl, rfl, .refl _, [], by simp [Notes.list]⟩
  -- the last clause follows from a refutation of what coinAt finds
  have last (a : Later D.u t t') (no : v = none → ∀ k₂ t₂ T₂ ρ V tag, Stable k' k₂ → B'.T.Le T₂ → Numbered D k₂ t₂ → Seen D k₂ t₂ → ∀ (τ : TaskName) b W,
      unwind k.seen (k.seen.length + 1) (x.2.headD []) = some ([ofFn (dig ρ.run), ofFn τ, b], W.filterMap broadcast) → b.length = 64 * c.M →
      ρ.task = c.size τ → RidIs D k₂ ρ (ofFn (D.O.digest (label "batch") [ofFn (dig ρ.run), ofFn τ, b])) → V = Input.hashed W →
      ¬ ((∃ i, tag = .coin i ∧ trail (g := c.g) (bare c ρ.task) false (8 * (W.filterMap broadcast).length + 8) [] (W.filterMap broadcast) = some (W.map dull, tag) ∧
          x = coinInput (g := c.g) ⟨.running, [], x.2.headD [], W.map dull, [], [], 0⟩ tag) ∨
        (tag = .degree ∧ (trail (g := c.g) (bare c ρ.task) false (8 * (W.filterMap broadcast).length + 8) [] (W.filterMap broadcast)).isSome ∧
          trail (g := c.g) (bare c ρ.task) true (8 * (W.filterMap broadcast).length + 8) [] (W.filterMap broadcast) = some (W.map dull, tag) ∧
          x = (label "degree", [x.2.headD [], three (ofFn ((priorCoin T₂ ρ V).getD 0))])))) :
      v = none → ∀ t'', Later D.u t' t'' → (∀ z, Spot.dig z ∈ t''.read → Spot.dig z ∈ t.read) → Spot.back x ∈ t''.read → ¬ t''.bad →
        Never D k' t'' B'.T x := by
    intro hv t₁ l dg bk nb₁ k₂ t₂ T₂ st l' nb₂ le N sn ρ V tag ci
    obtain ⟨τ, b, W, h1, h2, h3, h4, h5, h6⟩ := coin_found m ((a.trans l).keeps m.numbered.apart nb₁) dg bk l' nb₂ sn ci
    exact no hv k₂ t₂ T₂ ρ V tag st le N sn τ b W h1 h2 h3 h4 h5 h6
  have flat {P₁ P₂ P₃ P₄ P₅ P₆ P₇ : Prop} (h : (P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆) ∧ P₇) : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ := by tauto
  have fx (τ : TaskName) : fix 32 (ofFn τ) = τ := List.ofFn_injective (ofFn_fix _ _ (by simp))
  revert g
  refine chain_cases (P := fun p => Go D.u false (serveT (serve ω (whereOf D.zero k (.inr (.val x)))) p B) t ((v, k'), B') t' → _) x
    (fun no g => ?_) fun r task b bs hu l1 l2 ⟨Y, tag⟩ hy => ?_
  · have e := serves_pure.1 g
    refine flat ⟨quiet e, last (e.2.2 ▸ .refl t) fun _ _ _ _ ρ _ _ _ _ _ _ τ b W h h2 h3 _ _ f => ?_⟩
    have no := no _ _ _ _ h (by simp) h2
    rw [fx, ← h3] at no
    rcases f with ⟨_, -, f, e⟩ | ⟨-, f, f', e⟩
    · exact (no _ f).1 e
    · obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 f
      exact (no _ f).2.elim (fun n => absurd (f'.symm.trans n) nofun) fun n => n (congrArg Prod.fst e)
  obtain ⟨τ, rfl⟩ : ∃ τ : TaskName, task = ofFn τ := ⟨fix 32 task, (ofFn_fix _ _ l1).symm⟩
  let k₁ := k.list (listing c.M (ofFn τ) b)
  let ρ₀ : Rid c.p := ⟨r, c.size τ, fun a => k₁.helperNo τ a (chunks c.M b a)⟩
  rw [show ridAt k r (ofFn τ) b = ρ₀ by unfold ridAt; rw [fx]]
  rw [fx] at hy ⊢
  have lk := unwind_links (fun y hy => (m.seen y hy).1) hu
  have rid : RidIs D k₁ ρ₀ (ofFn (D.O.digest (label "batch") [ofFn (dig r), ofFn τ, b])) :=
    ⟨τ, b, l2, rfl, List.subset_append_right _ _, fun _ => rfl, rfl, lk.first⟩
  -- what a later point of a coin has in common with this reading
  have common {ρ : Rid c.p} {τ' : TaskName} {b'} {W : List (Input c.k)} (h : unwind k.seen (k.seen.length + 1) (x.2.headD []) =
      some ([ofFn (dig ρ.run), ofFn τ', b'], W.filterMap broadcast)) (h3 : ρ.task = c.size τ') :
      ρ.run = r ∧ τ' = τ ∧ b' = b ∧ bs = W.filterMap broadcast ∧ ρ.task = c.size τ := by
    obtain ⟨e, e'⟩ := Prod.mk.inj (Option.some.inj (hu.symm.trans h))
    simp only [List.cons.injEq, and_true] at e
    obtain rfl := List.ofFn_injective e.2.1
    exact ⟨Fin.ext (dig_inj (run_lt _) (run_lt _) e.1.symm), rfl, e.2.2.symm, e', h3⟩
  have point {last Y tag} (h : trail (g := c.g) (bare c ρ₀.task) last (8 * bs.length + 8) [] bs = some (Y, tag)) {T₁ z}
      (e : x.2.headD [] = dgOf D (ofFn (D.O.digest (label "batch") [ofFn (dig r), ofFn τ, b])) (Input.hashed Y) →
        z = coinPoint D T₁ ρ₀ (ofFn (D.O.digest (label "batch") [ofFn (dig r), ofFn τ, b])) (Input.hashed Y) tag)
      (p : (∀ i, tag ≠ .coin i) → (priorCoin T₁ ρ₀ (Input.hashed Y)).isSome) : CoinIs D k₁ T₁ ρ₀ (Input.hashed Y) tag z := by
    obtain ⟨⟨f, n⟩, br, -, -⟩ := query_trail h
    have n' : (skel c ρ₀.task).run Y = .coin tag fun r => (f r).map nil forget := by rw [← bare_skel, n]; rfl
    obtain ⟨a1, a2⟩ := links_linked (k := k₁) (W := Y) (by rw [br]; exact lk)
    exact ⟨_, Y, _, rid, walks_of (n' ▸ nofun) (trail_keeps h (fun U ps p => by simp at p) rfl).1, a1, n', rfl, e (a2.trans (dgOf_hashed _ _).symm), p⟩
  -- one call of the coin hash at a point
  have toss {V tag u B₁ B₂ t₁ t₂} (k1 : k' = k₁) (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inr (.val x)))) (play (.coin (.inl (ρ₀, V), tag))) B₁) t₁ (u, B₂) t₂)
      (ci : CoinIs D k₁ B₁.T ρ₀ V tag (if tag = .degree then x else coinInput (g := c.g) ⟨.running, [], x.2.headD [], V, [], [], 0⟩ tag))
      (h : I B₁.T t₁ ∧ t₁.read = t.read ∧ B₁.s = B.s ∧ B₁.C = B.C ∧ B.T.Le B₁.T ∧ Later D.u t t₁) :
      (I B₂.T t₂ ∧ t₂.read = t.read ∧ B₂.s = B.s ∧ B₂.C = B.C ∧ B.T.Le B₂.T ∧ Later D.u t t₂) ∧ B₂.T (.coin (.inl (ρ₀, V), tag)) = some u := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := coin_call g
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
    refine ⟨?_, a3⟩
    rcases a5 with ⟨e, rfl⟩ | ⟨e1, e2, z, t₃, g1, g2⟩
    · exact ⟨e ▸ b1, b2, a1.trans b3, a2.trans b4, b5.trans a4, b6⟩
    · obtain ⟨rfl, rfl⟩ := go_pure.1 g1
      obtain rfl := g2 ci.cut
      exact ⟨e2 ▸ keep _ _ _ _ _ _ b5 b6 (k1 ▸ ci) e1 b1 u, b2, a1.trans b3, a2.trans b4, b5.trans a4, b6.trans (steady_later.taken _ _)⟩
  have start : I B.T t ∧ t.read = t.read ∧ B.s = B.s ∧ B.C = B.C ∧ B.T.Le B.T ∧ Later D.u t t := ⟨i, rfl, rfl, rfl, .refl _, .refl _⟩
  have done (k1 : k' = k₁) (h : I B'.T t' ∧ t'.read = t.read ∧ B'.s = B.s ∧ B'.C = B.C ∧ B.T.Le B'.T ∧ Later D.u t t') (no) :=
    flat (And.intro ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, (⟨_, k1⟩ : ∃ l, k' = k.list l)⟩ (last h.2.2.2.2.2 no))
  have cls : ∃ i, tag = .coin i := by
    obtain ⟨⟨f, n⟩, -, cl, -⟩ := query_trail hy
    exact (coin_class (n := ρ₀.task) (by rw [← bare_skel, n]; rfl)).2 fun e => by simp [e] at cl
  obtain ⟨j, rfl⟩ := cls
  have first : CoinIs D k₁ B.T ρ₀ (Input.hashed Y) (.coin j)
      (if Tag.coin j = .degree then x else coinInput (g := c.g) ⟨.running, [], x.2.headD [], Input.hashed Y, [], [], 0⟩ (.coin j)) :=
    point hy (fun e => by rw [if_neg nofun, e]; simp only [coinPoint, coinInput]) fun n => absurd rfl (n j)
  refine ⟨fun _ g => ?_, fun hx lb ⟨Y', tag'⟩ hy' g => ?_⟩
  · obtain ⟨u, g', e⟩ := serves_map.1 g
    cases e
    exact done rfl (toss rfl g' first start).1 nofun
  have notCoin {ρ : Rid c.p} {τ' b'} {W : List (Input c.k)} {tag} (h : unwind k.seen (k.seen.length + 1) (x.2.headD []) =
      some ([ofFn (dig ρ.run), ofFn τ', b'], W.filterMap broadcast)) (h3 : ρ.task = c.size τ') : ¬ ∃ i, tag = .coin i ∧ trail (g := c.g) (bare c ρ.task) false
      (8 * (W.filterMap broadcast).length + 8) [] (W.filterMap broadcast) = some (W.map dull, tag) ∧
        x = coinInput (g := c.g) ⟨.running, [], x.2.headD [], W.map dull, [], [], 0⟩ tag := fun ⟨_, _, f, e'⟩ => by
    obtain ⟨-, -, -, rfl, e⟩ := common (b' := b') h h3
    rw [e] at f
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (f.symm.trans hy))
    exact hx e'
  obtain ⟨u, B₁, t₁, g1, g2⟩ := serves_bind.1 g
  have qo : QOnto [] (bare c ρ₀.task) := by unfold bare signOn; exact query_batch c.g _ _ _ _ _ _
  obtain ⟨rfl, q1, q2⟩ := query_last qo hy hy'
  have prior {T₁ : Tab c} (h : T₁ (.coin (.inl (ρ₀, Input.hashed Y), .coin j)) = some u) : priorCoin T₁ ρ₀ (Input.hashed Y') = some u := by
    unfold priorCoin; rw [q1, ← show Tag.coin j = _ from q2]; exact h
  rcases (show _ ∨ _ from Classical.em (x.2 = [x.2.headD [], three (ofFn u)])) with ok | ok
  · rw [if_pos ok] at g2
    obtain ⟨u', g3, e⟩ := serves_map.1 g2
    cases e
    obtain ⟨h1, h2⟩ := toss rfl g1 first start
    refine done rfl (toss rfl g3 (point hy' (fun e => ?_) fun _ => by rw [prior h2]; rfl) h1).1 nofun
    rw [if_pos rfl]
    exact Prod.ext lb (ok.trans (by simp only [coinPoint, prior h2, ← e, Option.getD_some]))
  · rw [if_neg ok] at g2
    obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g2
    cases e
    obtain ⟨h1, h2⟩ := toss rfl g1 first start
    refine done rfl h1 fun _ k₂ t₂ T₂ ρ V tag st le N sn τ' b' W h _ h3 h4 h5 f => f.elim (notCoin h h3) fun ⟨_, _, f, e⟩ => ok ?_
    obtain ⟨e1, rfl, rfl, rfl, e2⟩ := common h h3
    rw [e1] at h4
    obtain rfl := rid_back N sn h4 (rid.mono st)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (f.symm.trans hy'))
    rw [h5, ← hashed_dull, prior (le _ _ h2)] at e
    exact congrArg Prod.snd e
end Refine.GyreHelpedBatch.Play.Hashed
