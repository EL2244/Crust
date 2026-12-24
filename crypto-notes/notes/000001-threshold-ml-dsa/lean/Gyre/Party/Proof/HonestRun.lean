import Gyre.Party.Proof.HonestTags
import Gyre.Party.Proof.HonestParts
import Gyre.Party.Proof.HonestClear
/-! # An honest batch: runs of rounds -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}
open Gyre.Circuit (Circ)
open Gyre.Engine (byShows)
open Gyre.Engine.Witness (Leads)

variable (O H E Ends dec assemble K) in
/-- Rounds with the event `next` lead from one state to another, and each logs a message. -/
def Goes (c : Lead) (xs : ℕ → Member) (c' : Lead) (xs' : ℕ → Member) : Prop :=
  ∃ n, n + c.log.length ≤ c'.log.length ∧ ∀ m, drive O H E Ends dec assemble K.me (m + n) c xs = drive O H E Ends dec assemble K.me m c' xs'
theorem Goes.refl {c xs} : Goes O H E Ends dec assemble K c xs c xs := ⟨0, by omega, fun _ => rfl⟩
theorem Goes.trans {c xs c' xs' c'' xs''} (h : Goes O H E Ends dec assemble K c xs c' xs') (h' : Goes O H E Ends dec assemble K c' xs' c'' xs'') :
    Goes O H E Ends dec assemble K c xs c'' xs'' := by
  obtain ⟨n, l, h⟩ := h; obtain ⟨n', l', h'⟩ := h'
  exact ⟨n' + n, by omega, fun m => by rw [← add_assoc, h, h']⟩
theorem Goes.one {c xs c' xs'} (h : round O H E Ends dec assemble K.me c xs = (.next, c', xs'))
    (l : c'.log.length = c.log.length + 1) : Goes O H E Ends dec assemble K c xs c' xs' :=
  ⟨1, by omega, fun m => by rw [drive, h]⟩
theorem Goes.last {c xs c' xs' r} (h : Goes O H E Ends dec assemble K c xs c' xs') (e : round O H E Ends dec assemble K.me c' xs' = r)
    (ne : r.1 ≠ .next) : ∃ n, n + c.log.length ≤ c'.log.length + 1 ∧ drive O H E Ends dec assemble K.me n c xs = r := by
  obtain ⟨n, l, h⟩ := h
  refine ⟨1 + n, by omega, by rw [h, drive, e]; split <;> simp_all⟩
theorem shownOn_map {S S' : Type} (φ : S → S') (P : Plan S) (l n) : shownOn (P.map φ) l n = shownOn P l n := by cases P <;> rfl

variable (O K) in
/-- What `show_step` gives. -/
structure Opened (c d : Lead) (own : List Bytes) (ys : ℕ → Member) (V : Bytes) (v : List Two) (note) (k : List Fq → Plan Two)
    (locked : Bool) (shown : ℕ) (ap : Option Bytes) : Prop where
  (calm : K.Calm d) (caught : K.Caught d) (mode : d.mode = .running) (view : d.view = O.view V 6 (pack (v.map (pt 0))))
  (lock : d.locked = locked) (count : d.shown = shown) (set : d.set = c.set) (tried : d.tried = c.tried) (len : d.log.length = c.log.length)
  (thin : Thin d ∧ own.length ≤ 128 ∧ ∀ b ∈ own, b.length ≤ 2 ^ 32)
  (mem : ∀ i ∈ K.L, let P := (Plan.show v note k).map (pt i)
    K.At O i V P locked shown c.log.length ap (ys i) ∧ (own.getD (K.L.idxOf i) []).length < 2 ^ 32 - 1 ∧ ∀ y, K.Is O i y →
      y.opened O (K.run O i V P locked shown) (if locked then 3 + shown else 2) (v.map (pt i)) (own.getD (K.L.idxOf i) []) = some (v.map (pt 0)))
theorem show_opened (hK : K.Fine O) (hd : Keeps dec) {c : Lead} {xs : ℕ → Member} {V : Bytes} {v : List Two} {note} {k : List Fq → Plan Two}
    {locked shown ap} (h : K.Ready O H E Ends c xs V (.show v note k) locked shown ap) (low : ((Plan.show v note k).map Prod.fst).Low K.B.f)
    (hv : v.length ≤ 2 ^ 24) (hsh : shown ≤ 3) : ∃ d own ys, Opened O K c d own ys V v note k locked shown ap ∧
      let e := afterOpening H E c d own (v.map (pt 0)) ((k (v.map (pt 0))).map Prod.snd)
      round O H E Ends dec assemble K.me c xs = (e.1, e.2, ys) := by
  obtain ⟨d, own, ys, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := show_step (assemble := assemble) hK hd h
    (fun a ha => low.1 _ (List.mem_map_of_mem ha)) hv hsh
  exact ⟨d, own, ys, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, e⟩
/-- A member takes the opened values. -/
theorem run_opened {c d own ys V v note k locked shown ap} (h : Opened O K c d own ys V v note k locked shown ap) {i : ℕ} (hi : i ∈ K.L)
    {z : Member} (hz : K.Is O i z) (id : Identity) : let P := (Plan.show v note k).map (pt i)
    z.run O E Ends (some id) (K.run O i V P locked shown) 6 (own.getD (K.L.idxOf i) []) = .ok (z.enter O E Ends (some id) ⟨[], []⟩
      (K.run O i (O.view V 6 (pack (v.map (pt 0)))) P locked shown) ((k (v.map (pt 0))).map (pt i))) := by
  have e := (h.mem i hi).2.2 z hz
  generalize own.getD (K.L.idxOf i) [] = b at e ⊢
  simp only [Member.run, Cast.run, Plan.map, Member.showKind] at e ⊢
  rw [if_neg (by simp)]
  erw [e]; rfl
theorem opened_ready (hK : K.Fine O) {c d own ys V v note k locked shown ap} (h : Opened O K c d own ys V v note k locked shown ap)
    (hl : 1 ≤ c.log.length ∧ c.log.length < 2 ^ 20) {X : Lead} {N : Plan Two} {l' : Bool} (calm : K.Calm X) (caught : K.Caught X)
    (thin : Thin X) (len : X.log.length = c.log.length) (view : X.view = d.view) (plan : X.plan = N.map Prod.snd) (lock : X.locked = l')
    (count : X.shown = shownOn N l' shown) (few : shownOn N l' shown ≤ 3)
    (next : (k (v.map (pt 0)) = N ∧ l' = locked) ∨ (k (v.map (pt 0)) = .lock N ∧ l' = true))
    (kind : (∀ u g, N ≠ .sum u g) ∧ (∀ g, N ≠ .coin g) ∧ (∀ g, N ≠ .lock g) ∧ (∀ g, N ≠ .ask g) ∧ N ≠ .stop) :
    K.Ready O H E Ends (X.send [6] own .running).2 ys (O.view V 6 (pack (v.map (pt 0)))) N l' (shownOn N l' shown) ap := by
  refine ⟨{ calm with }, rfl, view.trans h.view, plan, lock, count, by simp [Lead.send, len]; omega,
    thin.send _ (by simp) h.thin.2.1 h.thin.2.2, fun i hi => (h.mem i hi).1.stored, fun u g e => absurd e (kind.1 u g),
    fun i hi => ?_⟩
  obtain ⟨a, small, -⟩ := h.mem i hi
  rw [delivery_send calm caught _ _ _ hi, len, show (X.send [6] own .running).2.log.length = c.log.length + 1 by simp [Lead.send, len]]
  refine arrive_run a (by omega) 6 small fun z n a hz => ?_
  have en := entered (E := E) (Ends := Ends) (id := K.id O i n) hK a.toIs a.approved a.stored hz (O.view V 6 (pack (v.map (pt 0))))
    ((Plan.show v note k).map (pt i)) (N.map (pt i)) l' shown (by rwa [shownOn_map]) ⟨[], []⟩
    (by cases N <;> simp_all [Plan.map]) (by cases N <;> simp_all [Plan.map]) fun _ _ _ _ => ⟨n, rfl⟩
  rw [shownOn_map, a.seen] at en
  refine ⟨_, _, (run_opened h hi a.toIs _).trans ?_, en⟩
  rcases next with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e] <;> rfl

theorem kind_of {N : Plan Two} {b d Q} (s : Shape (N.map (pt 0)) b d) (e : Leads (N.map (pt 0)) Q) (nc : ∀ g, N ≠ .coin g) :
    (∃ u g, N = .sum u g) ∨ ∃ g, N = .echo g := by
  cases N <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩ | exact absurd rfl (nc _) | exact s.elim | exact e.elim
/-- From sums to the opening that precedes the lock. -/
theorem to_lock (hK : K.Fine O) {Q : Plan Fq → Prop} {ap} : ∀ (d : ℕ) {M : Plan Two} {V b c xs}, K.Ready O H E Ends c xs V M false 0 ap →
    (M.map Prod.fst).Low K.B.f → Shape (M.map (pt 0)) b d → Leads (M.map (pt 0)) Q → ¬ Zero O V (M.map (pt 0)) →
    ((∃ u g, M = .sum u g) ∨ ∃ g, M = .echo g) → c.log.length + d < 2 ^ 19 →
    ∃ c' xs' V' u g P, Goes O H E Ends dec assemble K c xs c' xs' ∧ K.Ready O H E Ends c' xs' V' (.show u [] g) false 0 ap ∧
      ((Plan.show u [] g).map Prod.fst).Low K.B.f ∧ u.length ≤ 2 ^ 24 ∧ g (u.map (pt 0)) = .lock P ∧ Q (P.map (pt 0)) ∧
      c'.log.length ≤ c.log.length + d + 1 ∧ c'.set = c.set := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro M V b c xs h low sh le nz kind hl
  rcases kind with ⟨v, k, rfl⟩ | ⟨P, rfl⟩
  · obtain ⟨d0, hv, sh⟩ := sh
    have low' := low.2 (v.map (pt 0))
    have go : ∀ V' N b', Then O (O.view V 3 (pack (v.map (pt 0)))) (k (v.map (pt 0))) V' N → (N.map Prod.fst).Low K.B.f →
        Shape (N.map (pt 0)) b' (d - 1) → Leads (N.map (pt 0)) Q → ¬ Zero O V' (N.map (pt 0)) → (∀ g, N ≠ .coin g) →
        ∃ c' xs' V' u g P, Goes O H E Ends dec assemble K c xs c' xs' ∧ K.Ready O H E Ends c' xs' V' (.show u [] g) false 0 ap ∧
          ((Plan.show u [] g).map Prod.fst).Low K.B.f ∧ u.length ≤ 2 ^ 24 ∧ g (u.map (pt 0)) = .lock P ∧ Q (P.map (pt 0)) ∧
          c'.log.length ≤ c.log.length + d + 1 ∧ c'.set = c.set := fun V' N b' t l s e z nc => by
      have kind : (∃ u g, N = .sum u g) ∨ ∃ g, N = .echo g := kind_of s e nc
      obtain ⟨c₁, x₁, r, h₁, l₁, s₁, -⟩ := sum_step (dec := dec) (assemble := assemble) hK h (fun a ha => low.1 _ (List.mem_map_of_mem ha))
        (by simpa using hv) (by omega) t kind
      obtain ⟨c', xs', V'', u, g, P, g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih (d - 1) (by omega) h₁ l s e z kind (by omega)
      exact ⟨c', xs', V'', u, g, P, (Goes.one r l₁).trans g1, g2, g3, g4, g5, g6, by omega, g8.trans s₁⟩
    simp only [Plan.map, Leads, Zero] at sh le nz low'
    by_cases hc : ∃ f, k (v.map (pt 0)) = .coin f
    · obtain ⟨f, e⟩ := hc
      simp only [e, Plan.map, Leads, Zero, Shape, Plan.Low, not_or] at sh le nz low'
      refine go _ _ false (.inr ⟨f, e, rfl, rfl⟩) (low' _) (sh.2 _) (le _ nz.1) nz.2 fun g e' => ?_
      have := sh.2 (O.challenge (O.view V 3 (pack (v.map (pt 0)))))
      simp [e', Plan.map, Shape] at this
    · exact go _ _ true (.inl ⟨rfl, rfl⟩) low' sh le nz fun g e => hc ⟨g, e⟩
  · obtain ⟨u', g', e, hu, x⟩ := sh
    cases P <;> simp only [Plan.map, reduceCtorEq, Plan.show.injEq] at e
    rename_i u note g
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨c₁, x₁, r, h₁, l₁, s₁, -⟩ := echo_step (dec := dec) (assemble := assemble) hK h (by omega) (by simp [shownOn]) fun _ => rfl
    have le : Leads ((g (u.map (pt 0))).map (pt 0)) Q := le
    have sh2 : ∃ P, g (u.map (pt 0)) = .lock P := by
      replace x : (g (u.map (pt 0))).map (pt 0) = .stop ∨ ∃ P, (g (u.map (pt 0))).map (pt 0) = .lock P := x
      revert le x; generalize g (u.map (pt 0)) = Z; intro le x
      cases Z <;> simp [Plan.map, Leads] at x le ⊢
    obtain ⟨P, e⟩ := sh2
    refine ⟨c₁, x₁, _, u, g, P, .one r l₁, h₁, low, by simpa using hu, e, by simpa [e, Plan.map, Leads] using le, by omega, ?_⟩
    rw [s₁]; simp [Plan.map, Lead.enter, h.lock]

/-- An opening after the lock that leads to another node with a message. -/
theorem show_next (hK : K.Fine O) (hd : Keeps dec) {c xs V v note k shown ap} (h : K.Ready O H E Ends c xs V (.show v note k) true shown ap)
    (low : ((Plan.show v note k).map Prod.fst).Low K.B.f) (hv : v.length ≤ 2 ^ 24) (hsh : shown ≤ 3) (hl : c.log.length < 2 ^ 20)
    {N : Plan Two} (e : k (v.map (pt 0)) = N) (few : shownOn N true shown ≤ 3)
    (kind : (∃ u n g, N = .show u n g) ∨ (∃ u g, N = .tell u g) ∨ ∃ r t s, N = .store r t s) :
    ∃ c' xs' V', round O H E Ends dec assemble K.me c xs = (.next, c', xs') ∧ K.Ready O H E Ends c' xs' V' N true (shownOn N true shown) ap ∧
      c'.log.length = c.log.length + 1 ∧
      c'.set = (({ c with set := Lead.feed (shown = 1) c.set (v.map (pt 0)) } : Lead).enter H E (N.map Prod.snd)).set ∧
      c'.tried = c.tried + if ∃ u g, N = .show u [] g then 0 else c.set.length := by
  obtain ⟨d, own, ys, o, r⟩ := show_opened (assemble := assemble) hK hd h low hv hsh
  have hl' : 1 ≤ c.log.length ∧ c.log.length < 2 ^ 20 := ⟨by have := h.long; omega, hl⟩
  have t : d.task = c.task := o.calm.task.trans h.calm.task.symm
  rw [e] at r
  rcases kind with ⟨u, n, g, rfl⟩ | ⟨u, g, rfl⟩ | ⟨a, t, s, rfl⟩
  · simp only [afterOpening, Plan.map] at r
    by_cases hn : n = []
    · rw [if_pos hn, enter_show _ _ _ _ (by simp [o.lock])] at r
      refine ⟨_, ys, _, r, opened_ready hK o hl' { o.calm with } o.caught o.thin.1 o.len rfl rfl o.lock (by simp [o.lock, o.count, shownOn]) few
        (.inl ⟨e, rfl⟩) (by simp), by simp [Lead.send, o.len], ?_, by simp [Lead.send, o.tried, hn]⟩
      simp [Lead.send, Lead.enter, Plan.map, hn, o.lock, h.lock, o.set, h.count]
    · rw [if_neg hn, enter_show _ _ _ _ (by simp [o.lock])] at r
      refine ⟨_, ys, _, r, opened_ready hK o hl' { o.calm with } o.caught o.thin.1 o.len rfl rfl o.lock (by simp [o.lock, o.count, shownOn]) few
        (.inl ⟨e, rfl⟩) (by simp), by simp [Lead.send, o.len], ?_, by simp [Lead.send, o.tried, hn, feed_length, o.set]⟩
      simp [Lead.send, Lead.enter, Plan.map, hn, o.lock, h.lock, t]
  all_goals
    simp only [afterOpening, Plan.map, Lead.enter] at r
    exact ⟨_, ys, _, r, opened_ready hK o hl' { o.calm with } o.caught o.thin.1 o.len rfl rfl o.lock o.count few (.inl ⟨e, rfl⟩) (by simp),
      by simp [Lead.send, o.len], by simp [Lead.send, Lead.enter, Plan.map, o.set, h.count], by simp [Lead.send, o.tried, feed_length, o.set]⟩
/-- The openings of a circuit after the lock, up to its last. -/
theorem shows_run (hK : K.Fine O) (hd : Keeps dec) {α : Type} {kk : α → Plan Fq} {ap} : ∀ (cc : Circ Fq α) {M : Plan Two} {note V shown c xs},
    K.Ready O H E Ends c xs V M true shown ap → (M.map Prod.fst).Low K.B.f → M.map (pt 0) = byShows kk cc note → TruePlain cc →
    cc.run.1 ≠ [] → 1 ≤ shown → shown + cc.run.1.length ≤ 4 → c.log.length + cc.run.1.length < 2 ^ 20 →
    ∃ c' xs' V' u n g shown', Goes O H E Ends dec assemble K c xs c' xs' ∧ K.Ready O H E Ends c' xs' V' (.show u n g) true shown' ap ∧
      ((Plan.show u n g).map Prod.fst).Low K.B.f ∧ u.length ≤ 2 ^ 24 ∧ shown' ≤ 3 ∧ (g (u.map (pt 0))).map (pt 0) = kk cc.run.2 ∧
      c'.log.length + 1 = c.log.length + cc.run.1.length ∧ c'.tried = c.tried ∧
      Lead.feed (shown' = 1) c'.set (u.map (pt 0)) = feedAll (shown = 1) c.set cc.run.1 := by
  intro cc
  induction cc with
  | ret a => intro _ _ _ _ _ _ _ _ _ _ ne; exact absurd rfl ne
  | ask r f ih =>
    intro M note V shown c xs h low e pl _ s1 s4 hl
    obtain ⟨p1, p2, p3⟩ := pl
    have val : r.value = r.plain := by simp [Circuit.Round.value, p1]
    cases M <;> simp only [Plan.map, byShows, reduceCtorEq, Plan.show.injEq] at e
    rename_i u n g
    obtain ⟨e1, rfl, e3⟩ := e
    have e4 := congrFun e3 r.plain
    have hu : u.length ≤ 2 ^ 24 := by rw [← e1] at p2; simpa using p2
    simp only [Circ.run, val, List.length_cons] at s4 hl ⊢
    cases hf : f r.plain with
    | ret a =>
      exact ⟨c, xs, V, u, n, g, shown, .refl, h, low, hu, by omega, by rw [e1, e4, hf]; rfl, by simp [Circ.run], rfl, by simp [Circ.run, feedAll, e1]⟩
    | ask r' f' =>
      rw [hf] at e4
      cases hg : g r.plain <;> simp only [hg, Plan.map, byShows, reduceCtorEq, Plan.show.injEq] at e4
      rename_i u' n' g'
      obtain ⟨-, rfl, -⟩ := id e4
      have len : 1 ≤ (f r.plain).run.1.length := by simp [hf, Circ.run]
      obtain ⟨c₁, x₁, V₁, rd, h₁, l₁, t₁, t₂⟩ := show_next (assemble := assemble) hK hd h low hu (by omega) (by omega) (e1 ▸ hg)
        (by simp [shownOn]; omega) (.inl ⟨_, _, _, rfl⟩)
      have low' := low.2 r.plain
      simp only [hg] at low'
      obtain ⟨c', xs', V', u'', n'', g'', s', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := ih r.plain (note := []) h₁ low'
        (by rw [hf]; simp only [Plan.map, byShows, Plan.show.injEq]; exact ⟨e4.1, trivial, e4.2.2⟩) p3 (by simp [hf, Circ.run]) (by simp [shownOn])
        (by simp [shownOn]; omega) (by omega)
      rw [← hf]
      refine ⟨c', xs', V', u'', n'', g'', s', (Goes.one rd l₁).trans g1, g2, g3, g4, g5, g6, by omega, by rw [g8, t₂]; simp, ?_⟩
      rw [g9, t₁, feedAll]
      simp [Lead.enter, Plan.map, h.lock, shownOn, e1, show shown ≠ 0 by omega]
end Gyre.Party
