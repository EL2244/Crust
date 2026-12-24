import RimeCapped.Statement.Any.Bound
import RimeCapped.Proof.End.HostsSolver
/-! # Any T of N: the attempts that may still cost calls of H -/
noncomputable section
namespace RimeCapped.Any.Count
open Classical Finset Function Common RimeCapped.Count
variable {G : Sharing} {s s' : Sim.State G} {a a' : Party G → ℕ}

/-- The attempt n may still be drawn, or it leads a team whose challenge input will be passed on. -/
def Due (s : Sim.State G) (a : Party G → ℕ) (n : Name G) : Prop :=
  (¬ s.lost ∧ a n.1 ≤ n.2) ∨ ∃ t ∈ s.log.teams n, t.aim = none ∧ t.val.o = none
def due (s : Sim.State G) (a : Party G → ℕ) : ℕ := #{n ∈ G.C.1ᶜ ×ˢ range G.ρ.Qa | Due s a n}
/-- Each team bears the name of a drawn attempt of a holder. -/
def Named (s : Sim.State G) (a : Party G → ℕ) : Prop := ∀ m, (s.log.teams m).isSome → m.1 ∉ G.C.1 ∧ m.2 < a m.1 ∧ m.2 < G.ρ.Qa
theorem due_le (h : ∀ n, Due s' a' n → Due s a n) : due s' a' ≤ due s a :=
  card_le_card fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1, h n (mem_filter.1 hn).2⟩
theorem due_lt (h : ∀ n, Due s' a' n → Due s a n) {n : Name G} (h1 : n.1 ∉ G.C.1) (h2 : n.2 < G.ρ.Qa) (d : Due s a n)
    (d' : ¬ Due s' a' n) : due s' a' < due s a :=
  card_lt_card ⟨fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1, h n (mem_filter.1 hn).2⟩,
    fun e => d' (mem_filter.1 (e (mem_filter.2 ⟨mem_product.2 ⟨mem_compl.2 h1, mem_range.2 h2⟩, d⟩))).2⟩
theorem due_start (h1 : 1 ≤ G.ρ.T) (h2 : G.ρ.T < G.N) : due s a ≤ holders G * G.ρ.Qa := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product, card_range, card_compl, G.C.2, Fintype.card_fin, holders]
  congr 1; omega

/-- The teams stay, and a lost simulator stays lost. -/
def Calm (s s' : Sim.State G) : Prop := s'.log.teams = s.log.teams ∧ (s.lost → s'.lost)
theorem Calm.due (h : Calm s s') (l : ∀ i, a i ≤ a' i) (n : Name G) : Due s' a' n → Due s a n :=
  Or.imp (fun d => ⟨mt h.2 d.1, (l _).trans d.2⟩) fun d => h.1 ▸ d
theorem Calm.named (h : Calm s s') (l : ∀ i, a i ≤ a' i) (k : Named s a) : Named s' a' := fun m hm =>
  let ⟨h1, h2, h3⟩ := k m (h.1 ▸ hm); ⟨h1, h2.trans_le (l _), h3⟩
/-- One team is set, and a lost simulator stays lost. -/
def Sets (m : Name G) (t : Core.Team G (Sim.Toss G)) (s s' : Sim.State G) : Prop :=
  s'.log.teams = update s.log.teams m (some t) ∧ (s.lost → s'.lost)
theorem Sets.due {m t} (h : Sets m t s s') (l : ∀ i, a i ≤ a' i) (d : t.aim = none → t.val.o = none → Due s a m) (n : Name G) :
    Due s' a' n → Due s a n := by
  rintro (e | ⟨t', e, e1, e2⟩)
  · exact .inl ⟨mt h.2 e.1, (l _).trans e.2⟩
  · rw [h.1] at e
    by_cases hn : n = m
    · subst hn; rw [update_self] at e; cases e; exact d e1 e2
    · rw [update_of_ne hn] at e; exact .inr ⟨t', e, e1, e2⟩
theorem Sets.not_due {m t} (h : Sets m t s s') (l : m.2 < a' m.1) (d : ¬ (t.aim = none ∧ t.val.o = none)) : ¬ Due s' a' m := by
  rintro (e | ⟨t', e, e'⟩)
  · exact e.2.not_gt l
  · rw [h.1, update_self] at e; cases e; exact d e'
theorem Sets.named {m t} (h : Sets m t s s') (l : ∀ i, a i ≤ a' i) (k : Named s a) (hm : m.1 ∉ G.C.1 ∧ m.2 < a' m.1 ∧ m.2 < G.ρ.Qa) :
    Named s' a' := fun n hn => by
  by_cases e : n = m
  · exact e ▸ hm
  · rw [h.1, update_of_ne e] at hn
    exact let ⟨h1, h2, h3⟩ := k n hn; ⟨h1, h2.trans_le (l _), h3⟩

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
end RimeCapped.Any.Count
