import Rime.Proof.Box.OneJoinLaw
noncomputable section
namespace Rime.Core.Single
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Join
open scoped ENNReal
variable {ℓ : Line}
structure Fits (b : Bound ℓ) (m : Fin ℓ.K) (c : Option Pick × Fate) (a : Att) : Prop where
  mu : a.mu = b.mu
  pick : c.1 = a.pick
  one : a.coins.length = 1
  sum : a.Z.isSome → a.coins.all id
  seen : 0 ∈ a.seen → b.signed
  out : b.out m = shows a.pick a.Z c.2
structure Rel (s : State ℓ) (u : Relay ℓ × Core.State) : Prop where
  live : s.lost = false
  lost : u.2.lost = false
  rho : u.2.rho = s.k.rho
  A : u.2.A = s.k.A
  A' : u.1.A = s.k.A
  g : u.2.g = some s.k.g
  star : u.2.star = fun _ => image s.k.A s.k.s
  r : u.1.r = s.k.r
  asked : u.1.asked = s.asked
  dealt : u.2.dealt = s.key.map (image s.k.A s.k.s, ·)
  dealt' : u.1.dealt = s.key.isSome
  rows : u.1.rows = s.rows
  empty : s.key = none → s.rows = []
  set : u.2.set = s.set
  len : u.1.bound.length = s.bound.length
  len' : u.2.atts.length = s.bound.length * ℓ.K
  each : ∀ n b, s.bound[n]? = some b → ∃ c, u.1.bound[n]? = some (c, b.signed) ∧
    ∀ m : Fin ℓ.K, ∃ a, u.2.atts[n * ℓ.K + m]? = some a ∧ Fits b m (c m) a
theorem slot_lt {n N K : ℕ} (h : n < N) (m : Fin K) : n * K + m < N * K :=
  calc n * K + m < n * K + K := by omega
    _ = (n + 1) * K := by ring
    _ ≤ N * K := Nat.mul_le_mul_right _ h
theorem slot_inj {n n' K : ℕ} {m m' : Fin K} (h : n * K + m = n' * K + m') : n = n' := by
  rcases lt_trichotomy n n' with e | e | e
  · have := slot_lt e m; omega
  · exact e
  · have := slot_lt e m'; omega
theorem Rel.wins {s : State ℓ} {u} (h : Rel s u) {weak : Bool} {x : Bytes} (w : Wins weak s x) : Core.Wins (.claim weak) u.2 x := by
  have find : ∀ a ∈ u.2.atts, ∃ b ∈ s.bound, ∃ m c, Fits b m c a := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hj' := hj; rw [h.len'] at hj'
    have hK : 0 < ℓ.K := Nat.pos_of_ne_zero fun e => by simp [e] at hj'
    have hn : j / ℓ.K < s.bound.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hj')
    obtain ⟨c, -, e⟩ := h.each _ _ (List.getElem?_eq_getElem hn)
    obtain ⟨a, e, f⟩ := e ⟨j % ℓ.K, Nat.mod_lt _ hK⟩
    rw [show j / ℓ.K * ℓ.K + j % ℓ.K = j from Nat.div_add_mod' j _, List.getElem?_eq_getElem hj] at e
    exact ⟨_, List.getElem_mem hn, _, _, Option.some.inj e ▸ f⟩
  cases weak
  · intro a ha sh p hp e
    obtain ⟨b, hb, m, c, f⟩ := find a ha
    have := w b hb (f.seen (sh 0 (by rw [f.one]; omega)).1) m (p, _) (by rw [f.out, shows, Option.mem_def.1 hp]; rfl)
    exact this e
  · intro a ha
    obtain ⟨b, hb, m, c, f⟩ := find a ha
    rw [f.mu]; exact w b hb
theorem Rel.bind {s : State ℓ} {u} (h : Rel s u) (mu : Dig) (d : Fin ℓ.K → Join.Drawn) (no : Fin ℓ.K → Fate) (set : Cover)
    (hd : ∀ m, (d m).coins.length = 1 ∧ ((d m).Z.isSome → (d m).coins.all id)) :
    Rel { s with bound := s.bound ++ [⟨mu, fun m => shows (d m).pick (d m).Z (no m), false⟩], set := set }
      ({ u.1 with bound := u.1.bound ++ [(fun m => ((d m).pick, no m), false)] },
        { u.2 with atts := u.2.atts ++ List.ofFn fun m => (d m).att mu, set := set }) := by
  refine { h with set := rfl, len := by simp [h.len], len' := by simp [h.len', add_mul], each := fun n b e => ?_ }
  simp only at e ⊢
  by_cases hn : n < s.bound.length
  · rw [List.getElem?_append_left hn] at e
    obtain ⟨c, e, f⟩ := h.each n b e
    refine ⟨c, by rwa [List.getElem?_append_left (h.len ▸ hn)], fun m => ?_⟩
    rw [List.getElem?_append_left (h.len' ▸ slot_lt hn m)]; exact f m
  · obtain rfl : n = s.bound.length := by
      have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    rw [List.getElem?_concat_length] at e
    obtain rfl := Option.some.inj e
    refine ⟨_, by rw [← h.len, List.getElem?_concat_length], fun m => ⟨(d m).att mu, ?_, rfl, rfl, (hd m).1, (hd m).2, ?_, rfl⟩⟩
    · rw [← h.len', List.getElem?_append_right (by omega)]; simp
    · simp [Drawn.att]
theorem peeked_fits {b : Bound ℓ} {m c a} (f : Fits b m c a) :
    c.1.map (fun p => (p, Fate.result ((((peeked 0 a).bind (·.2)).map .accept).getD c.2))) = b.out m := by
  rw [f.out, shows, f.pick]
  rcases e : a.pick with _ | p
  · rfl
  · have c₀ : a.pick.isSome ∧ 0 < a.coins.length := ⟨by simp [e], by rw [f.one]; omega⟩
    simp only [peeked, if_pos c₀, Option.bind_some, Option.map_some]
    split_ifs with sh
    · rfl
    · rcases e' : a.Z with _ | Z
      · rfl
      · refine (sh fun i hi => ?_).elim
        simp only [see, if_pos c₀] at hi ⊢
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 f.one
        have := f.sum (by simp [e'])
        obtain rfl : i = 0 := by rw [f.one] at hi; omega
        simp_all
theorem Rel.sign {s : State ℓ} {u} (h : Rel s u) {n b c} (e : s.bound[n]? = some b) (e' : u.1.bound[n]? = some (c, b.signed))
    {l : List Att} (hl : l.length = u.2.atts.length)
    (hl' : ∀ j, l[j]? = if ∃ m : Fin ℓ.K, n * ℓ.K + m = j then u.2.atts[j]?.map (see 0) else u.2.atts[j]?) :
    Rel { s with bound := s.bound.set n { b with signed := true } }
      ({ u.1 with bound := u.1.bound.set n (c, true) }, { u.2 with atts := l }) := by
  refine { h with len := by simp [h.len], len' := by simp [hl, h.len'], each := fun n' b' f => ?_ }
  simp only at f ⊢
  have hn := (List.getElem?_eq_some_iff.1 e).1
  by_cases hn' : n = n'
  · subst hn'
    rw [List.getElem?_set_self hn] at f
    obtain rfl := Option.some.inj f
    obtain ⟨c', f, f'⟩ := h.each n b e
    obtain rfl : c' = c := by rw [e'] at f; exact (Prod.mk.inj (Option.some.inj f)).1.symm
    refine ⟨c', List.getElem?_set_self (h.len ▸ hn), fun m => ?_⟩
    obtain ⟨a, g, g'⟩ := f' m
    refine ⟨see 0 a, by rw [hl', if_pos ⟨m, rfl⟩, g]; rfl, ?_⟩
    unfold see; split_ifs <;> exact { g' with seen := fun _ => rfl }
  · rw [List.getElem?_set_ne hn'] at f
    obtain ⟨c', f, f'⟩ := h.each n' b' f
    refine ⟨c', by rwa [List.getElem?_set_ne hn'], fun m => ?_⟩
    rw [hl', if_neg fun ⟨m', g⟩ => hn' (slot_inj g)]; exact f' m
end Rime.Core.Single
