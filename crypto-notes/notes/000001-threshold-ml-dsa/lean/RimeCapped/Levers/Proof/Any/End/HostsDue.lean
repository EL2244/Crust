import RimeCapped.Levers.Statement.Any.Bound
import RimeCapped.Levers.Proof.End.HostsSolver
/-! # Any T of N: the attempts that may still cost calls of H -/
noncomputable section
namespace RimeCapped.Levers.Any.Count
open Classical Finset Function Common
open RimeCapped.Count (mem_map mem_pure)
variable {G : Sharing} {s s' : Sim.State G} {a a' : Party G → ℕ}

/-- The attempt n may still be revealed. -/
def Waits (s : Sim.State G) (n : Name G) : Prop := ∃ u ∈ s.log.attempts n, u.stage ∈ [.drawn, .dropped, .kept]
/-- The calls that the name n may still cost: a search and a list before it is drawn, and a list until it is revealed. -/
def weight (s : Sim.State G) (a : Party G → ℕ) (n : Name G) : ℕ :=
  (if ¬ s.lost ∧ a n.1 ≤ n.2 then 2 * G.ρ.G + 2 ^ 19 else 0) + if Waits s n then 2 * G.ρ.G else 0
def due (s : Sim.State G) (a : Party G → ℕ) : ℕ := ∑ n ∈ G.C.1ᶜ ×ˢ range G.ρ.Qa, weight s a n
/-- Each attempt has a number under the cap, and members of teams are holders. -/
def Named (s : Sim.State G) : Prop := ∀ n u, s.log.attempts n = some u → n.2 < G.ρ.Qa ∧ (u.team.isSome → n.1 ∉ G.C.1)
theorem due_le (h : ∀ n, weight s' a' n ≤ weight s a n) : due s' a' ≤ due s a := sum_le_sum fun n _ => h n
theorem due_lt {n : Name G} {k : ℕ} (h : ∀ m ≠ n, weight s' a' m ≤ weight s a m) (h1 : n.1 ∉ G.C.1) (h2 : n.2 < G.ρ.Qa)
    (d : weight s' a' n + k ≤ weight s a n) : due s' a' + k ≤ due s a := by
  have m : n ∈ G.C.1ᶜ ×ˢ range G.ρ.Qa := mem_product.2 ⟨mem_compl.2 h1, mem_range.2 h2⟩
  rw [due, due, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, add_right_comm]
  exact add_le_add d (sum_le_sum fun x hx => h x (ne_of_mem_erase hx))
theorem due_out {n : Name G} (h : ∀ m ≠ n, weight s' a' m ≤ weight s a m) (h1 : n.1 ∈ G.C.1) : due s' a' ≤ due s a :=
  sum_le_sum fun x hx => h x fun e => mem_compl.1 (mem_product.1 hx).1 (e ▸ h1)
theorem due_start (h1 : 1 ≤ G.ρ.T) (h2 : G.ρ.T < G.N) (e : ∀ n, s.log.attempts n = none) : due s a ≤ (2 * G.ρ.G + 2 ^ 19) * (holders G * G.ρ.Qa) := by
  refine (sum_le_card_nsmul _ _ (2 * G.ρ.G + 2 ^ 19) fun n _ => ?_).trans_eq ?_
  · rw [weight, if_neg (show ¬ Waits s n by simp [Waits, e]), add_zero]; split_ifs <;> omega
  · rw [card_product, card_range, card_compl, G.C.2, Fintype.card_fin, holders, smul_eq_mul, mul_comm]
    congr 2; omega
theorem weight_le {n : Name G} (lost : s.lost → s'.lost) (l : ∀ i, a i ≤ a' i) (w : Waits s' n → Waits s n) : weight s' a' n ≤ weight s a n := by
  unfold weight
  refine add_le_add ?_ ?_ <;> split_ifs with x y <;> first | rfl | omega | skip
  exacts [absurd ⟨mt lost x.1, (l _).trans x.2⟩ y, absurd (w x) y]

/-- A lost simulator stays lost, no attempt starts to wait, and the names stay sound. -/
def Calm (s s' : Sim.State G) : Prop := (s.lost → s'.lost) ∧ (∀ n, Waits s' n → Waits s n) ∧ (Named s → Named s')
theorem Calm.refl (s : Sim.State G) : Calm s s := ⟨id, fun _ => id, id⟩
theorem Calm.due (h : Calm s s') (l : ∀ i, a i ≤ a' i) : due s' a' ≤ due s a := due_le fun n => weight_le h.1 l (h.2.1 n)
/-- One attempt moves on and keeps its team. -/
theorem calm_put {n : Name G} {u v : Core.Attempt G G.ρ.Index} (hu : s.log.attempts n = some u) (e : s'.log.attempts = update s.log.attempts n (some v))
    (team : v.team = u.team) (lost : s.lost → s'.lost) (w : v.stage ∈ [.drawn, .dropped, .kept] → u.stage ∈ [.drawn, .dropped, .kept]) : Calm s s' := by
  refine ⟨lost, fun m ⟨x, hx, c⟩ => ?_, fun k m x hx => ?_⟩ <;> rw [e] at hx <;> by_cases c' : m = n
  · subst c'; rw [update_self] at hx; cases hx; exact ⟨u, hu, w c⟩
  · rw [update_of_ne c'] at hx; exact ⟨x, hx, c⟩
  · subst c'; rw [update_self] at hx; cases hx; exact team ▸ k m u hu
  · rw [update_of_ne c'] at hx; exact k m x hx
/-- A new attempt leaves the others as they wait. -/
theorem drawn_calm {n : Name G} {ℓ join k keys v w} (hn : n.2 < G.ρ.Qa) (e : s'.log = s.log.drawn n ℓ join k keys v w) :
    (∀ m ≠ n, Waits s' m → Waits s m) ∧ (Named s → Named s') := by
  have old {m x} (hx : (s.log.drawn n ℓ join k keys v w).attempts m = some x) : ∃ y, (s.log.put n ⟨ℓ, none, .drawn, none, v⟩).attempts m = some y ∧
      x.stage = y.stage ∧ (x.team.isSome → y.team.isSome ∨ m.1 ∉ G.C.1) := by
    rcases join with _ | j
    · exact ⟨x, hx, rfl, .inl⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    refine ⟨y, hy, ?_⟩
    split_ifs with c
    exacts [⟨rfl, fun _ => .inr (mem_sdiff.1 c.1).2⟩, ⟨rfl, .inl⟩]
  refine ⟨fun m hm ⟨x, hx, c⟩ => ?_, fun h m x hx => ?_⟩ <;> rw [e] at hx <;> obtain ⟨y, hy, e1, e2⟩ := old hx
  · exact ⟨y, (update_of_ne hm _ _).symm.trans hy, e1 ▸ c⟩
  by_cases c : m = n
  · subst c
    cases (update_self ..).symm.trans hy
    exact ⟨hn, fun z => (e2 z).resolve_left nofun⟩
  · have := h m y ((update_of_ne c _ _).symm.trans hy)
    exact ⟨this.1, fun z => (e2 z).elim this.2 id⟩

variable {early : Bool} {S : Source G} {A : Mat}
/-- The counts of attempts. -/
def att (b : Box.State S) (i : Party G) : ℕ := (b.books i).att
theorem att_update (f : Party G → Books G.ρ) {i : Party G} {v : Books G.ρ} (h : (f i).att ≤ v.att) (j : Party G) :
    (f j).att ≤ (update f i v j).att := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]
theorem mem_bind {α β : Type} {p : PMF α} {f : α → PMF β} {b : β} (h : b ∈ (p >>= f).support) :
    ∃ a ∈ p.support, b ∈ (f a).support := (PMF.mem_support_bind_iff _ _ _).1 h
/-- A draw that is not refused counts one attempt. -/
theorem draw_att {i ℓ arm} {b : Box.State S} {r} (hr : r ∈ (Box.answer early S A (.draw i ℓ arm) b).support) :
    (∀ j, att b j ≤ att r.2 j) ∧ (r.1.isSome → att b i < att r.2 i) := by
  simp only [Box.answer] at hr
  split_ifs at hr
  · obtain ⟨x, rfl⟩ := mem_map hr
    exact ⟨att_update _ (Nat.le_succ _), fun _ => by simp only [att, update_self]; exact Nat.lt_succ_self _⟩
  · rw [mem_pure hr]; exact ⟨fun _ => le_rfl, nofun⟩
theorem mem_elim {α β : Type} {o : Option α} {p : PMF β} {f : α → PMF β} {b : β} (h : b ∈ (o.elim p f).support) :
    b ∈ p.support ∨ ∃ a, b ∈ (f a).support := by
  cases o
  exacts [.inl h, .inr ⟨_, h⟩]
theorem refine_books {n I} {b : Box.State S} {r} (hr : r ∈ (Box.answer early S A (.refine n I) b).support) : r.2.books = b.books := by
  simp only [Box.answer] at hr
  obtain hr | ⟨u, hr⟩ := mem_elim hr
  · rw [mem_pure hr]
  · obtain ⟨b', hb, hr⟩ := mem_bind hr
    obtain ⟨x, -, hr⟩ := mem_bind hr
    rw [mem_pure hr]
    obtain hb | ⟨v, hb⟩ := mem_elim hb
    · rw [mem_pure hb]
    · obtain ⟨x, rfl⟩ := mem_map hb; rfl
theorem respond_att {n c} {b : Box.State S} {r} (hr : r ∈ (Box.answer early S A (.respond n c) b).support) (j) :
    att b j ≤ att r.2 j := by
  simp only [Box.answer] at hr
  obtain hr | ⟨u, hr⟩ := mem_elim hr
  · rw [mem_pure hr]
  · obtain hr | ⟨v, hr⟩ := mem_elim hr
    · rw [mem_pure hr]
    · obtain ⟨z, -, hr⟩ := mem_bind hr
      rw [mem_pure hr]
      exact att_update _ (by exact le_rfl) j
/-- The counts of attempts do not fall. -/
theorem att_le (c : Box.Call G) (b : Box.State S) {r} (hr : r ∈ (Box.answer early S A c b).support) (j) : att b j ≤ att r.2 j := by
  cases c with
  | books i => rw [mem_pure hr]
  | slot i => rw [mem_pure hr]; dsimp only; split; exacts [att_update _ (by exact le_rfl) j, le_rfl]
  | close i ℓ => rw [mem_pure hr]; dsimp only; split; exacts [att_update _ (by exact le_rfl) j, le_rfl]
  | draw i ℓ arm => exact (draw_att hr).1 j
  | refine n I => rw [att, att, refine_books hr]
  | respond n c => exact respond_att hr j
end RimeCapped.Levers.Any.Count
