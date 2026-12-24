import Nunatak.Engine.Keygen.Proof.Sound.Rounds
import Nunatak.Engine.Keygen.Proof.Games
/-! # The history of a run, and a false statement that passes

Each honest party of a run reached its state by steps that the tables explain, on inputs whose part from the other honest
party is what that party sent (`Hist`). In such a run, a false statement that passes shows a collision or a call of `Chain`
that left a doomed state. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yb : Type} (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The history of honest party `i` in the run `r`: its `n` steps, from the states `st` on the inputs `ib`. -/
structure Hist (r : Run G κ Yb) (T : Table G κ) (i : Party) (n : ℕ) (st : ℕ → PState G κ) (ib : ℕ → Outbox G κ) : Prop where
  zero : st 0 = .init i r.roles (st 0).fresh
  step : ∀ m < n, Ok (allowed F c r.coins i r.tables.2 T) ((st m).step (fun _ => none) expandA (ib m)) (r.sent m i, st (m + 1))
  now : r.party i = st n ∨ r.party i = (st n).stop
  quiet : ∀ m, n ≤ m → r.sent m i = fun _ => none
  link : ∀ m < n, ∀ x, ib m (third i c) = some x →
    r.sent (m - 1) (third i c) i = some x ∧ (3 ≤ m → (st m).sid = (r.party (third i c)).sid)
/-- Each honest party of the run has a history. -/
def RunInv (r : Run G κ Yb) (T : Table G κ) : Prop := ∀ i, i ≠ c → ∃ n st ib, Hist F c expandA r T i n st ib
/-- What the bad event reads of a run. -/
def view (r : Run G κ Yb) : View G κ Yb := ⟨r.roles, r.coins, ((r.party (c + 1)).fresh, (r.party (c + 2)).fresh), r.tables.2⟩
/-- The tables of the oracles and of the honest pair's records only grow. -/
def Grows (a b : Tables G Yb × Table G κ) : Prop :=
  (∀ x y, a.2 x = some y → b.2 x = some y) ∧ ∀ s x y, a.1.2 s x = some y → b.1.2 s x = some y

variable {F c expandA} {r : Run G κ Yb} {T : Table G κ} {i : Party} {n : ℕ} {st : ℕ → PState G κ} {ib : ℕ → Outbox G κ}
theorem allowed_mono {a b : Tables G Yb × Table G κ} (h : Grows a b) (coins : Party → Party → κ.Coins) (i : Party) :
    ∀ x y, allowed F c coins i a.1.2 a.2 x y → allowed F c coins i b.1.2 b.2 x y
  | .oracle x, y, e => h.1 x y e
  | .derive .., _, e => e
  | .seed p k s, y, e => by
    simp only [allowed] at e ⊢
    split_ifs at e ⊢
    · obtain ⟨v, e1, e2⟩ := e; exact ⟨v, h.2 _ _ _ e1, e2⟩
    · exact e
  | .keypair _, _, e => e
  | .encaps .., _, e => e
  | .decaps .., _, e => e
theorem RunInv.grow (h : RunInv F c expandA r T) {tb : Tables G Yb} {T' : Table G κ} (g : Grows (r.tables, T) (tb, T')) :
    RunInv F c expandA { r with tables := tb } T' := fun i hi =>
  let ⟨n, st, ib, h⟩ := h i hi
  ⟨n, st, ib, h.zero, fun m hm => (h.step m hm).mono (allowed_mono g r.coins i), h.now, h.quiet, h.link⟩
theorem runInv_init (roles : Roles) (coins : Party → Party → κ.Coins) (fresh : Party → Str32) (key : Str32) (tb : Tables G Yb) :
    RunInv F c expandA ⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none, tb⟩ T := fun i _ =>
  ⟨0, fun _ => .init i roles (fresh i), fun _ _ => none, rfl, fun _ h => absurd h (Nat.not_lt_zero _), .inl rfl, fun _ _ => rfl,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

namespace Hist
variable (h : Hist F c expandA r T i n st ib)
include h
theorem frame {m : ℕ} (hm : m < n) : Frame (st m) (st (m + 1)) := post_step _ _ _ _ _ _ (h.step m hm)
theorem base {m : ℕ} (hm : m ≤ n) : (st m).me = i ∧ (st m).roles = r.roles ∧ (st m).fresh = (st 0).fresh ∧
    (st m).stopped = false ∧ (st m).stage = m := by
  induction m with
  | zero => rw [h.zero]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    obtain ⟨⟨e1, e2, e3, e4⟩, e5, -⟩ := h.frame (m := m) (by omega)
    exact ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, by rw [e5, h5]⟩
theorem late {m m' : ℕ} (h3 : 3 ≤ m) (l : m ≤ m') (hm : m' ≤ n) :
    (st m').sid = (st m).sid ∧ (st m').keys = (st m).keys ∧ ∀ k, k + 1 < m → (st m').got k = (st m).got k := by
  induction m', l using Nat.le_induction with
  | base => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ m' l ih =>
    obtain ⟨h1, h2, h4⟩ := ih (by omega)
    have hs := (h.base (m := m') (by omega)).2.2.2.2
    obtain ⟨e1, e2, e3⟩ := (h.frame (m := m') (by omega)).2.2 (by omega)
    exact ⟨e1.trans h1, e2.trans h2, fun k hk => (e3 k (by omega)).trans (h4 k hk)⟩
theorem party : (r.party i).me = (st n).me ∧ (r.party i).roles = (st n).roles ∧ (r.party i).fresh = (st n).fresh ∧
    (r.party i).stage = (st n).stage ∧ (r.party i).sid = (st n).sid ∧ (r.party i).keys = (st n).keys ∧
    (r.party i).got = (st n).got := by
  rcases h.now with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem stage : (r.party i).stage = n := h.party.2.2.2.1.trans (h.base le_rfl).2.2.2.2
theorem lt_of_sent {m : ℕ} {j : Party} {x : Msg G κ} (e : r.sent m i j = some x) : m < n := by
  by_contra l
  rw [h.quiet m (by omega)] at e
  cases e
theorem same {m : ℕ} {p : Fin 3} (hm : m ≤ n) (l : (if p = 2 then 3 else 2) + 1 < m) : Same p (st m) (r.party i) := by
  obtain ⟨a1, a2, -, -, a3, a4, a5⟩ := h.party
  obtain ⟨b1, b2, -⟩ := h.base hm
  obtain ⟨c1, c2, -⟩ := h.base le_rfl
  obtain ⟨d1, d2, d3⟩ := h.late (m := m) (by split_ifs at l <;> omega) hm le_rfl
  refine ⟨by rw [a1, b1, c1], by rw [a2, b2, c2], a3.trans d1, a4.trans d2, ?_⟩
  unfold bodyOf
  rw [a5, d3 _ l, a2, b2, c2]
/-- A party that has answered round 2 has its run's name and its key with the corrupt party from broadcasts that hold its
fresh string. -/
theorem key (hi : i ≠ c) (h3 : 3 ≤ n) : ∃ b₀ b₁, T (.sha r.roles b₀ b₁) = some (r.party i).sid ∧
    (b₀ i).1 = (r.party i).fresh ∧ (r.party i).keys (third i c) = keyOf F c r.coins i b₀ b₁ (r.party i).sid := by
  have s0 := h.step 0 (by omega)
  have s1 := h.step 1 (by omega)
  have s2 := h.step 2 (by omega)
  obtain ⟨a0, -, -, -, a1⟩ := h.base (m := 0) (by omega)
  obtain ⟨b0, -, -, -, b1⟩ := h.base (m := 1) (by omega)
  obtain ⟨c0, c2, -, -, c1⟩ := h.base (m := 2) (by omega)
  unfold PState.step at s0 s1 s2
  rw [a1] at s0; rw [b1] at s1; rw [c1] at s2
  obtain ⟨-, -, l, e0⟩ := post₀ _ _ _ s0
  obtain ⟨-, -, e1⟩ := post₁ _ _ _ _ s1
  obtain ⟨b₀, b₁, e2, e3, e4⟩ := round₂_key c0 hi s2
  obtain ⟨-, -, p1, -, p2, p3, -⟩ := h.party
  obtain ⟨q1, q2, -⟩ := h.late (m := 3) le_rfl h3 le_rfl
  rw [a0] at e0; rw [b0] at e1
  refine ⟨b₀, b₁, by rw [p2, q1, ← c2]; exact e2, ?_, by rw [p2, p3, q1, q2]; exact e4⟩
  rw [e3, p1, (h.base le_rfl).2.2.1]
  exact congrArg (fun o => (o.getD default).1) (e1.trans e0)
end Hist

theorem third_third : ∀ i c : Party, i ≠ c → third (third i c) c = i := by decide
/-- The step of an honest party keeps the histories. -/
theorem RunInv.after (h : RunInv F c expandA r T) (hi : i ≠ c) (hd : ¬ (r.party i).done) {bad : Option (Msg G κ)}
    {honest : Bool} {o : Option (Outbox G κ × PState G κ)} (ho : Ev (allowed F c r.coins i r.tables.2 T)
      ((r.party i).step (fun _ => none) expandA (inboxOf c r i bad honest)).run o) :
    RunInv F c expandA (r.after i (r.party i).stage o) T := by
  obtain ⟨n, st, ib, H⟩ := h i hi
  have hn : r.party i = st n := H.now.resolve_right fun e => hd (.inl (by rw [e]; rfl))
  have ne := third_ne i c hi
  intro j hj
  by_cases e : j = i
  · subst e
    rcases o with _ | ⟨out, st'⟩
    · refine ⟨n, st, ib, H.zero, H.step, .inr ?_, H.quiet, fun m hm x hx => ?_⟩
      · simp only [Run.after, update_self, hn]
      · simpa only [Run.after, update_of_ne ne.2] using H.link m hm x hx
    · refine ⟨n + 1, update st (n + 1) st', update ib n (inboxOf c r j bad honest), ?_, fun m hm => ?_, .inl ?_,
        fun m hm => ?_, fun m hm x hx => ?_⟩
      · simp only [update_of_ne (Nat.succ_ne_zero n).symm]; exact H.zero
      · rw [update_of_ne (by omega : m ≠ n + 1)]
        by_cases em : m = n
        · subst em
          simp only [Run.after, H.stage, update_self]
          rw [← hn]; exact ho
        · simp only [Run.after, H.stage, update_of_ne em, update_of_ne (by omega : m + 1 ≠ n + 1)]
          exact H.step m (by omega)
      · simp only [Run.after, update_self]
      · simp only [Run.after, H.stage, update_of_ne (by omega : m ≠ n)]
        exact H.quiet m (by omega)
      · have hs : ∀ k, (r.after j (r.party j).stage (some (out, st'))).sent k (third j c) = r.sent k (third j c) := fun k => by
          simp only [Run.after]
          by_cases ek : k = (r.party j).stage
          · rw [ek, update_self, update_of_ne ne.2]
          · rw [update_of_ne ek]
        rw [hs, update_of_ne (by omega : m ≠ n + 1)]
        simp only [Run.after, update_of_ne ne.2]
        by_cases em : m = n
        · subst em
          rw [update_self] at hx
          simp only [inboxOf, if_neg ne.1, if_true, H.stage] at hx
          split_ifs at hx with z
          exact ⟨hx, fun l => hn ▸ z.2.2.resolve_left (by omega)⟩
        · rw [update_of_ne em] at hx
          exact H.link m (by omega) x hx
  · have ej : third j c = i := by
      have : ∀ i j c : Party, i ≠ c → j ≠ c → j ≠ i → third j c = i := by decide
      exact this i j c hi hj e
    obtain ⟨n', st', ib', H'⟩ := h j hj
    have hs : ∀ k, (r.after i (r.party i).stage o).sent k j = r.sent k j := fun k => by
      rcases o with _ | ⟨out, st''⟩
      · rfl
      simp only [Run.after]
      by_cases ek : k = (r.party i).stage
      · rw [ek, update_self, update_of_ne e]
      · rw [update_of_ne ek]
    have hp : (r.after i (r.party i).stage o).party j = r.party j := by
      rcases o with _ | ⟨out, st''⟩ <;> exact update_of_ne e _ _
    have hr : (r.after i (r.party i).stage o).roles = r.roles ∧ (r.after i (r.party i).stage o).coins = r.coins ∧
        (r.after i (r.party i).stage o).tables = r.tables := by rcases o with _ | ⟨out, st''⟩ <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨n', st', ib', hr.1 ▸ H'.zero, fun m hm => by rw [hr.2.1, hr.2.2, hs]; exact H'.step m hm, hp ▸ H'.now,
      fun m hm => (hs m).trans (H'.quiet m hm), fun m hm x hx => ?_⟩
    obtain ⟨l1, l2⟩ := H'.link m hm x hx
    rw [ej] at l1 l2 ⊢
    have lt := H.lt_of_sent l1
    rcases o with _ | ⟨out, st''⟩
    · exact ⟨l1, fun l => by simp only [Run.after, update_self]; exact l2 l⟩
    · simp only [Run.after, H.stage, update_self, update_of_ne lt.ne]
      refine ⟨l1, fun l => (l2 l).trans ((post_step _ _ _ _ _ _ ho).2.2 ?_).1.symm⟩
      rw [H.stage]; omega
theorem view_after (hi : i ≠ c) {ib : Outbox G κ} {τ : (x : PCall G κ) → x.Reply → Prop} {o : Option (Outbox G κ × PState G κ)}
    (ho : Ev τ ((r.party i).step (fun _ => none) expandA ib).run o) (s : ℕ) : view c (r.after i s o) = view c r := by
  have : ∀ j, ((r.after i s o).party j).fresh = (r.party j).fresh := fun j => by
    by_cases e : j = i
    · subst e
      rcases o with _ | ⟨out, st'⟩
      · simp only [Run.after, update_self]; rfl
      · simp only [Run.after, update_self]; exact (post_step _ _ _ _ _ _ ho).1.2.2.1
    · rcases o with _ | ⟨out, st'⟩ <;> simp only [Run.after, update_of_ne e]
  unfold view
  rw [this, this]
  rcases o with _ | ⟨out, st'⟩ <;> rfl

end Nunatak.Engine.Keygen.Sound
