import Sylvanite.Proof.Impl.Tokens.DeskFactsBase
/-! The clients in the two worlds of `exchanged`. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
variable {D P : ℕ} {m m' : Mem}

abbrev Folk := ℕ → Option (accept.Config × Mem)

theorem now_mono {a b : ℕ∞} (h : m'.now a = m.now a) (e : b ≤ a) : m'.now b = m.now b := funext fun i => by
  have := congrArg (min · b) (congrFun h i)
  simpa only [Mem.now, min_assoc, min_eq_right e] using this

theorem now_top (h : m'.now ⊤ = m.now ⊤) : m'.purse false = m.purse false := funext fun i =>
  Fin.ext (by simpa [Mem.now] using congrFun h i)

theorem same_but_lead (h : m'.rest = m.rest) (e : m'.purse false = m.purse false) : m' = { m with lead := m'.lead } := by
  obtain ⟨a, b, c, d, f⟩ := m'
  simp only [Mem.rest, Prod.mk.injEq] at h e ⊢
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  congr; funext x; cases x <;> assumption

/-- `B n` bounds the tokens that visits to the name can still take. -/
structure Folks (D : ℕ) (N : ℕ → Name) (B : ℕ → ℕ∞) (a a' : Folk) : Prop where
  π : Injective fun n => (N n).now
  ρ : Injective fun n => (N n).rest
  plain : ∀ n, (N n).veiled = false → (N n).now = (N n).rest ∧ B n = ⊤
  none : ∀ n, a n = none → a' (N n).rest = none ∧ (N n).veiled = false
  rest : ∀ n c m, a n = some (c, m) → ∃ m', a' (N n).rest = some (c, m') ∧ m'.rest = m.rest ∧ ((N n).blurred = false → m'.lead = m.lead)
  now : ∀ n c m, a n = some (c, m) → ∃ m', a' (N n).now = some (c, m') ∧ m'.now (B n) = m.now (B n)
  lead : ∀ n c, a n = some c → c.2.lead.val ≤ D
  lead' : ∀ n c, a' n = some c → c.2.lead.val ≤ D

variable {N : ℕ → Name} {B B' : ℕ → ℕ∞} {a a' : Folk} {n : ℕ} {c : accept.Config} {u u' : Mem}

theorem Folks.whole (x : Folks D N B a a') (v : (N n).veiled = false) (e : a n = some (c, m)) (e' : a' (N n).rest = some (c, m')) :
    m' = { m with lead := m'.lead } := by
  obtain ⟨_, f, r, -⟩ := x.rest n c m e
  obtain ⟨_, g, w⟩ := x.now n c m e
  rw [(x.plain n v).1, e'] at g; rw [e'] at f; cases f; cases g
  rw [(x.plain n v).2] at w
  exact same_but_lead r (now_top w)

theorem Folks.less (x : Folks D N B a a') (h : ∀ n, B' n ≤ B n) (t : ∀ n, (N n).veiled = false → B' n = ⊤) : Folks D N B' a a' :=
  { x with
    plain := fun n v => ⟨(x.plain n v).1, t n v⟩
    now := fun n c m e => (x.now n c m e).imp fun _ y => ⟨y.1, now_mono y.2 (h n)⟩ }

/-- The client of the name `n` changes, and in the other world the client `i`. -/
theorem Folks.change (x : Folks D N B a a') {i} (e : a n = some (c, m)) (e' : a' i = some (c, m')) (l : u.lead = m.lead) (l' : u'.lead = m'.lead)
    (b : ∀ y ≠ n, B' y = B y) (t : (N n).veiled = false → B' n = ⊤) (le : B' n ≤ B n)
    (r : if (N n).rest = i then u'.rest = u.rest else u.rest = m.rest ∧ u'.rest = m'.rest)
    (w : if (N n).now = i then u'.now (B' n) = u.now (B' n) else u.purse false = m.purse false ∧ u'.purse false = m'.purse false) :
    Folks D N B' (update a n (some (c, u))) (update a' i (some (c, u'))) := by
  refine ⟨x.π, x.ρ, fun y v => ⟨(x.plain y v).1, ?_⟩, fun y h => ?_, fun y d k h => ?_, fun y d k h => ?_, fun y d h => ?_, fun y d h => ?_⟩
  · by_cases z : y = n
    · exact z ▸ t (z ▸ v)
    · exact (b y z).trans (x.plain y v).2
  · have z : y ≠ n := by rintro rfl; simp at h
    rw [update_of_ne z] at h
    refine ⟨?_, (x.none y h).2⟩
    rw [update_of_ne, (x.none y h).1]
    rintro rfl; simp [(x.none y h).1] at e'
  · by_cases z : y = n
    · subst z
      cases (update_self ..).symm.trans h
      obtain ⟨k', f, p, q⟩ := x.rest y _ _ e
      split at r
      · subst i; cases e'.symm.trans f
        exact ⟨u', update_self .., r, fun v => l'.trans ((q v).trans l.symm)⟩
      · exact ⟨k', by rwa [update_of_ne ‹_›], p.trans r.1.symm, fun v => (q v).trans l.symm⟩
    · rw [update_of_ne z] at h
      obtain ⟨k', f, p, q⟩ := x.rest y _ _ h
      by_cases o : (N y).rest = i
      · subst i; cases e'.symm.trans f
        rw [if_neg fun o => z (x.ρ o).symm] at r
        exact ⟨u', update_self .., r.2.trans p, fun v => l'.trans (q v)⟩
      · exact ⟨k', by rwa [update_of_ne o], p, q⟩
  · have pf {k k' : Mem} {q} (h : k.purse false = k'.purse false) : k.now q = k'.now q := by unfold Mem.now; rw [h]
    by_cases z : y = n
    · subst z
      cases (update_self ..).symm.trans h
      obtain ⟨k', f, p⟩ := x.now y _ _ e
      split at w
      · subst i; exact ⟨u', update_self .., w⟩
      · exact ⟨k', by rwa [update_of_ne ‹_›], (now_mono p le).trans (pf w.1).symm⟩
    · rw [update_of_ne z] at h
      obtain ⟨k', f, p⟩ := x.now y _ _ h
      rw [b y z]
      by_cases o : (N y).now = i
      · subst i; cases e'.symm.trans f
        rw [if_neg fun o => z (x.π o).symm] at w
        exact ⟨u', update_self .., (pf w.2).trans p⟩
      · exact ⟨k', by rwa [update_of_ne o], p⟩
  · rw [update_apply] at h; split at h
    · cases h; exact l ▸ x.lead n _ e
    · exact x.lead y d h
  · rw [update_apply] at h; split at h
    · cases h; exact l' ▸ x.lead' i _ e'
    · exact x.lead' y d h

theorem Folks.map (x : Folks D N B a a') (f : Mem → Mem) (l : ∀ m, (f m).lead = m.lead)
    (r : ∀ m m', m'.rest = m.rest → (f m').rest = (f m).rest) (w : ∀ m, (f m).purse false = m.purse false) :
    Folks D N B (fun n => (a n).map fun c => (c.1, f c.2)) (fun n => (a' n).map fun c => (c.1, f c.2)) := by
  refine ⟨x.π, x.ρ, x.plain, fun y h => ?_, fun y d k h => ?_, fun y d k h => ?_, fun y d h => ?_, fun y d h => ?_⟩
  · have := x.none y (Option.map_eq_none_iff.1 h); simp [this]
  all_goals
    replace h := Option.map_eq_some_iff.1 h
    obtain ⟨⟨d, k⟩, h, ⟨⟩⟩ := h
  · obtain ⟨k', g, p, q⟩ := x.rest y _ _ h
    exact ⟨f k', by simp [g], r _ _ p, fun v => by simp [l, q v]⟩
  · obtain ⟨k', g, p⟩ := x.now y _ _ h
    exact ⟨f k', by simp [g], by unfold Mem.now at *; simpa only [w] using p⟩
  · exact l k ▸ x.lead y _ h
  · exact l k ▸ x.lead' y _ h

/-- A new period: all names have one address again. -/
theorem Folks.turn (x : Folks D N B a a') {N' : ℕ → Name} {t t'} (e : era P t' ≠ era P t)
    (h : ∀ n, (N' n).now = (N n).rest ∧ (N' n).rest = (N n).rest ∧ (N' n).veiled = false ∧ (N' n).blurred = (N n).blurred) :
    Folks D N' (fun _ => ⊤) (fun n => (a n).map fun c => (c.1, c.2.later P t t')) (fun n => (a' n).map fun c => (c.1, c.2.later P t t')) := by
  have l (m : Mem) : (m.later P t t').lead = m.lead := by simp [Mem.later, e]
  refine ⟨fun y z o => x.ρ (by simpa only [h] using o), fun y z o => x.ρ (by simpa only [h] using o),
    fun y _ => by simp [h], fun y g => ?_, fun y d k g => ?_, fun y d k g => ?_, fun y d g => ?_, fun y d g => ?_⟩
  · have := x.none y (Option.map_eq_none_iff.1 g); simp [this, h]
  all_goals
    replace g := Option.map_eq_some_iff.1 g
    obtain ⟨⟨d, k⟩, g, ⟨⟩⟩ := g
  · obtain ⟨k', o, p, q⟩ := x.rest y _ _ g
    simp only [Mem.rest, Prod.mk.injEq] at p
    exact ⟨k'.later P t t', by simp [o, h], by simp [Mem.later, e, Mem.rest, p], fun v => by rw [l, l, q ((h y).2.2.2 ▸ v)]⟩
  · obtain ⟨k', o, p, q⟩ := x.rest y _ _ g
    simp only [Mem.rest, Prod.mk.injEq] at p
    exact ⟨k'.later P t t', by simp [o, h], by funext i; simp [Mem.later, e, Mem.now, p]⟩
  · exact l k ▸ x.lead y _ g
  · exact l k ▸ x.lead' y _ g

end Sylvanite.Tok.Desk
