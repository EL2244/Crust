import Rime.Estimates.Proof.Box.ManyJoinLaw
open Common
noncomputable section
namespace Rime.Estimates.Rest.Core.Many
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Rest.Core.Join Finset
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)}
structure Fits (c : Content ρ W) (e : Pair) (x : Plan) (a : Att) : Prop where
  mu : a.mu = c.mu
  pick : x.1 = a.pick
  len : a.coins.length = #c.honest
  sum : a.Z.isSome ↔ a.pick.isSome ∧ a.coins.all id
  flags : x.2.1 = if a.pick.isSome then a.coins else []
  out : x.2.2 = a.pick.bind fun y => a.Z.map (release ρ.L y.c e)
  seen : a.pick.isSome → a.seen = c.signed.image c.rank
structure Same (c c' : Content ρ W) : Prop where
  S : c'.S = c.S
  mu : c'.mu = c.mu
  spoilt : c'.spoilt = c.spoilt
  signed : c'.signed = c.signed
  bound : ∀ j, (c'.w j).isSome = (c.w j).isSome
  early : c.plan = none → c'.w = c.w
  picks : c'.plan.map (fun p k => (p k).1) = c.plan.map fun p k => (p k).1
  member : ∀ j, (c.w j).isSome → j ∈ c.honest
  signers : c.signed ⊆ c.honest
  full : c.plan.isSome → ∀ j ∈ c.honest, (c.w j).isSome
  clean : c.spoilt = false → c.plan = none → c.signed = ∅
theorem Same.honest {c c' : Content ρ W} (h : Same c c') : c'.honest = c.honest := by rw [Content.honest, h.S]; rfl
theorem Same.rank {c c' : Content ρ W} (h : Same c c') : c'.rank = c.rank := funext fun _ => by rw [Content.rank, h.honest]; rfl
theorem Same.rest {c c' : Content ρ W} (h : Same c c') (E) : Many.rest C' c' E = Many.rest C' c E := by rw [Many.rest, h.honest, h.S]; rfl
theorem Same.plan {c c' : Content ρ W} (h : Same c c') : c'.plan.isSome = c.plan.isSome := by
  simpa using congrArg Option.isSome h.picks
variable (C') in
structure Rel (s : State ρ W (Content ρ W)) (u : Relay ρ W × Core.State) : Prop where
  live : s.lost = false
  lost : u.2.lost = false
  rho : u.2.rho = s.k.rho
  A : u.2.A = s.k.A
  g : u.2.g = some s.k.g
  star : u.2.star = fun _ => Common.image s.k.A s.k.s
  y : u.1.y = s.k.y
  asked : u.1.asked = s.asked
  dealt : u.2.dealt = s.img.map fun img => (Common.image s.k.A s.k.s, ∑ C, img C)
  dealt' : u.1.dealt = s.img.isSome
  shares : s.shares = fun i => (u.1.shares i).map (Core.Join.fill C' s.k.s i)
  had : s.img = none → ∀ i, u.1.shares i = none
  full : s.contents ≠ [] → ∀ i ∉ W.C, (u.1.shares i).isSome
  set : u.2.set = s.set
  len : u.1.contents.length = s.contents.length
  cap : s.contents.length ≤ W.qS
  next : u.1.next = u.2.atts.length
  count : u.2.atts.length = s.contents.countP (·.plan.isSome) * ρ.K
  each : ∀ (m : ℕ) c, s.contents[m]? = some c → ∃ c' n, u.1.contents[m]? = some (c', n) ∧ Same c c' ∧
    ∀ p ∈ c.plan, ∀ k : Fin ρ.K, ∃ a, u.2.atts[n + k]? = some a ∧ Fits c (rest C' c u.1.shares) (p k) a
  apart : ∀ (m m' : ℕ) c n c' n', u.1.contents[m]? = some (c, n) → u.1.contents[m']? = some (c', n') → c.plan.isSome →
    c'.plan.isSome → ∀ k k' : Fin ρ.K, n + k = n' + k' → m = m'
  cover : ∀ j < u.2.atts.length, ∃ (m : ℕ) (c : _) (n : ℕ) (k : Fin ρ.K), u.1.contents[m]? = some (c, n) ∧ c.plan.isSome ∧ j = n + k
variable {s : State ρ W (Content ρ W)} {u : Relay ρ W × Core.State}
theorem Fits.shown {c : Content ρ W} {e x a} (f : Fits c e x a) (hc : c.signed ⊆ c.honest) (hp : a.pick.isSome) :
    a.shown ↔ c.honest ⊆ c.signed ∧ x.2.2.isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hp
  rw [f.out, hy, Option.bind_some, Option.isSome_map, f.sum, ← seen_all hc, ← f.seen hp, ← f.len, Att.shown]
  simp only [hp, true_and, List.all_eq_true, id]
  refine ⟨fun h => ⟨fun r hr => (h r hr).1, fun b hb => ?_⟩, fun h i hi => ⟨h.1 i hi, ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simpa [hi] using (h i hi).2
  · simpa [hi] using h.2 _ (List.getElem_mem hi)
theorem Rel.back (h : Rel C' s u) {m : ℕ} {c' n} (e : u.1.contents[m]? = some (c', n)) : ∃ c, s.contents[m]? = some c ∧ Same c c' ∧
    ∀ p ∈ c.plan, ∀ k : Fin ρ.K, ∃ a, u.2.atts[n + k]? = some a ∧ Fits c (rest C' c u.1.shares) (p k) a := by
  have hm : m < s.contents.length := h.len ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨d, n', e', f⟩ := h.each m _ (List.getElem?_eq_getElem hm)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  exact ⟨_, List.getElem?_eq_getElem hm, f⟩
theorem Rel.wins (h : Rel C' s u) {weak : Bool} {x : Bytes} (w : ∀ c ∈ s.contents, if weak then x.take 64 ≠ c.mu.bytes else
    ∀ p ∈ c.plan, ∀ k, c.Released k → ∀ y ∈ (p k).1, y.point ≠ x) : Core.Wins (.claim weak) u.2 x := by
  have find : ∀ a ∈ u.2.atts, ∃ c ∈ s.contents, c.signed ⊆ c.honest ∧ ∃ p ∈ c.plan, ∃ k e, Fits c e (p k) a := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨m, c', n, k, e, hp, rfl⟩ := h.cover j hj
    obtain ⟨c, e', same, f⟩ := h.back e
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (same.plan ▸ hp)
    obtain ⟨a, g, g'⟩ := f p hp k
    rw [List.getElem?_eq_getElem hj] at g
    exact ⟨c, List.mem_of_getElem? e', same.signers, p, hp, k, _, Option.some.inj g ▸ g'⟩
  cases weak
  · intro a ha sh y hy e
    obtain ⟨c, hc, sub, p, hp, k, _, f⟩ := find a ha
    have := (f.shown sub (by rw [Option.mem_def.1 hy]; rfl)).1 sh
    exact (w c hc p hp k ⟨this.1, p, hp, this.2⟩ y (f.pick ▸ hy) e).elim
  · intro a ha
    obtain ⟨c, hc, -, p, -, k, _, f⟩ := find a ha
    rw [f.mu]; exact w c hc
theorem get_set {α : Type} {l : List α} {m m' : ℕ} {a b : α} (h : (l.set m a)[m']? = some b) :
    m' = m ∧ b = a ∨ m' ≠ m ∧ l[m']? = some b := by
  by_cases e : m = m'
  · subst e; rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 h).1)] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne e] at h; exact .inr ⟨Ne.symm e, h⟩
theorem Rel.change (h : Rel C' s u) {m : ℕ} {c c' d d' : Content ρ W} {n n' : ℕ} (e : s.contents[m]? = some c)
    (e' : u.1.contents[m]? = some (c', n)) (same : Same d d') {l : List Att} {set : Cover}
    (len : l.length = u.2.atts.length + if c.plan.isNone ∧ d.plan.isSome then ρ.K else 0) (keep : c.plan.isSome → d.plan.isSome ∧ n' = n)
    (new : c.plan.isNone → d.plan.isSome → n' = u.2.atts.length)
    (stay : ∀ j < u.2.atts.length, (c.plan.isSome → ∀ k : Fin ρ.K, n + k ≠ j) → l[j]? = u.2.atts[j]?)
    (fits : ∀ p ∈ d.plan, ∀ k : Fin ρ.K, ∃ a, l[n' + k]? = some a ∧ Fits d (rest C' d u.1.shares) (p k) a) :
    Rel C' { s with contents := s.contents.set m d, set := set }
      ({ u.1 with contents := u.1.contents.set m (d', n'), next := l.length }, { u.2 with atts := l, set := set }) := by
  have hm := (List.getElem?_eq_some_iff.1 e).1
  have hm' : m < u.1.contents.length := h.len ▸ hm
  have was : c'.plan.isSome = c.plan.isSome := by
    obtain ⟨x, a, b, -⟩ := h.back e'
    rw [b.plan, Option.some.inj (a.symm.trans e)]
  have inside : ∀ (i : ℕ) x y, u.1.contents[i]? = some (x, y) → x.plan.isSome → ∀ k : Fin ρ.K, y + k < u.2.atts.length :=
    fun i x y a b k => by
      obtain ⟨z, -, a, f⟩ := h.back a
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (a.plan ▸ b)
      obtain ⟨_, g, -⟩ := f p hp k
      exact (List.getElem?_eq_some_iff.1 g).1
  have other : ∀ (i : ℕ) x y, i ≠ m → u.1.contents[i]? = some (x, y) → x.plan.isSome → d.plan.isSome → ∀ k k' : Fin ρ.K,
      y + k ≠ n' + k' := fun i x y ne a b b' k k' g => by
    cases z : c.plan.isSome
    · have := inside i x y a b k; have := new (by simpa using z) b'; omega
    · exact ne (h.apart i m x y c' n a e' b (was ▸ z) k k' ((keep z).2 ▸ g))
  refine { h with
    full := fun _ => h.full (List.ne_nil_of_length_pos (by omega)), set := rfl, len := by simp [h.len], cap := by simpa using h.cap
    next := rfl, count := ?_, each := fun i x f => ?_, apart := fun i i' x y x' y' a a' b b' k k' g => ?_, cover := fun j hj => ?_ }
  · have := h.count
    have pos : c.plan.isSome → 0 < s.contents.countP (·.plan.isSome) := fun z => List.countP_pos_iff.2 ⟨c, List.mem_of_getElem? e, z⟩
    simp only [len, this, List.countP_set hm, (List.getElem?_eq_some_iff.1 e).2]
    rcases z : c.plan with _ | p <;> rcases z' : d.plan with _ | p' <;> simp_all [add_mul, Nat.sub_add_cancel]
  · rcases get_set f with ⟨rfl, rfl⟩ | ⟨ne, f⟩
    · exact ⟨d', n', List.getElem?_set_self hm', same, fits⟩
    · obtain ⟨x', y, a, b, f⟩ := h.each i x f
      refine ⟨x', y, (List.getElem?_set_ne ne.symm).trans a, b, fun p hp k => ?_⟩
      have b' : x'.plan.isSome := by rw [b.plan, Option.mem_def.1 hp]; rfl
      exact (stay _ (inside i x' y a b' k) fun z k' g => ne (h.apart i m x' y c' n a e' b' (was ▸ z) k k' g.symm)).symm ▸ f p hp k
  · rcases get_set a with ⟨z, q⟩ | ⟨ne, q⟩ <;> rcases get_set a' with ⟨z', q'⟩ | ⟨ne', q'⟩
    · exact z.trans z'.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q; exact (other i' x' y' ne' q' b' (same.plan ▸ b) k' k g.symm).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q'; exact (other i x y ne q b (same.plan ▸ b') k k' g).elim
    · exact h.apart i i' x y x' y' q q' b b' k k' g
  · by_cases lt : j < u.2.atts.length
    · obtain ⟨i, x, y, k, a, b, rfl⟩ := h.cover j lt
      by_cases z : i = m
      · subst z
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans e'))
        obtain ⟨b', rfl⟩ := keep (was ▸ b)
        exact ⟨i, d', n', k, List.getElem?_set_self hm', same.plan ▸ b', rfl⟩
      · exact ⟨i, x, y, k, (List.getElem?_set_ne (Ne.symm z)).trans a, b, rfl⟩
    · change j < l.length at hj
      split_ifs at len with z
      · exact ⟨m, d', n', ⟨j - n', by have := new z.1 z.2; omega⟩, List.getElem?_set_self hm', same.plan ▸ z.2,
          by have := new z.1 z.2; simp only; omega⟩
      · omega
theorem Rel.start (h : Rel C' s u) (S mu) (hc : s.contents.length < W.qS) (hs : ∀ i ∉ W.C, (u.1.shares i).isSome) :
    Rel C' { s with contents := s.contents ++ [⟨S, mu, fun _ => none, none, false, ∅⟩] }
      ({ u.1 with contents := u.1.contents ++ [(⟨S, mu, fun _ => none, none, false, ∅⟩, 0)] }, u.2) := by
  have old : ∀ (i : ℕ) x y, (u.1.contents ++ [((⟨S, mu, fun _ => none, none, false, ∅⟩ : Content ρ W), 0)])[i]? = some (x, y) →
      x.plan.isSome → u.1.contents[i]? = some (x, y) := fun i x y a b => by
    rw [List.getElem?_append] at a
    split_ifs at a
    · exact a
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.1 (List.mem_of_getElem? a)); simp at b
  refine { h with
    full := fun _ => hs, len := by simp [h.len], cap := by simpa using hc, count := by simpa using h.count, each := fun i x f => ?_
    apart := fun i i' x y x' y' a a' b b' => h.apart i i' x y x' y' (old _ _ _ a b) (old _ _ _ a' b') b b', cover := fun j hj => ?_ }
  · simp only [List.getElem?_append, h.len] at f ⊢
    split_ifs at f ⊢ with z
    · exact h.each i x f
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? f)
      obtain z : i - s.contents.length = 0 := by have := (List.getElem?_eq_some_iff.1 f).1; simpa using this
      exact ⟨_, 0, by rw [z]; rfl, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, nofun, empty_subset _, nofun, fun _ _ => rfl⟩, nofun⟩
  · obtain ⟨i, x, y, k, a, b⟩ := h.cover j hj
    exact ⟨i, x, y, k, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, b⟩
end Rime.Estimates.Rest.Core.Many
