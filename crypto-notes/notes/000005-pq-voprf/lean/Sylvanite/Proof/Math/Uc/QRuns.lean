import Sylvanite.Spec.Math.Uc.QRuns
import Sylvanite.Proof.Math.Uc.QMixGameCost
/-! Costs in which a run of queries of one class is charged once, and the program that remembers its
last answer. -/
namespace Sylvanite.Comp
variable {X X' K K' α β σ : Type} {RX : X → Type} {RX' : X' → Type}

/-- How queries are charged: `e` for entering a class, nothing inside it or for an idle query, and `w`
otherwise. -/
structure Tariff (X K : Type) where
  cls : X → Option K
  idle : X → Prop
  w : X → ℕ
  e : ℕ

/-- Cost at most `n` when the class `s` is paid for. -/
inductive Runs (t : Tariff X K) : Option K → Comp X RX α → ℕ → Prop
  | pure (s a n) : Runs t s (pure a) n
  | hit (x f k n) : t.cls x = some k → (∀ r, Runs t (some k) (f r) n) → Runs t (some k) (query x f) n
  | idle (s x f n) : t.idle x → (∀ r, Runs t s (f r) n) → Runs t s (query x f) n
  | pay (s x f n m) : t.w x + n ≤ m → (∀ r, Runs t none (f r) n) → Runs t s (query x f) m
  | enter (s k c n m) : t.e + n ≤ m → Runs t (some k) c n → Runs t s c m
  | sample {γ : Type} (s) (p : PMF γ) (f n) : (∀ b, Runs t s (f b) n) → Runs t s (sample p f) n

/-- All queries are idle or, if `s` is a class, in it. -/
inductive Within (t : Tariff X K) (s : Option K) : Comp X RX α → Prop
  | pure (a) : Within t s (pure a)
  | query (x f) : t.idle x ∨ (s ≠ none ∧ t.cls x = s) → (∀ r, Within t s (f r)) → Within t s (query x f)
  | sample {γ : Type} (p : PMF γ) (f) : (∀ b, Within t s (f b)) → Within t s (sample p f)

variable {t : Tariff X K} {t' : Tariff X' K'} {s : Option K} {c : Comp X RX α} {n m : ℕ}

namespace Within
theorem bind {f : α → Comp X RX β} (h : Within t s c) (hf : ∀ a, Within t s (f a)) : Within t s (c >>= f) := by
  induction h with
  | pure a => exact hf a
  | query x g hx _ ih => exact .query _ _ hx ih
  | sample p g _ ih => exact .sample _ _ ih

theorem map (h : Within t s c) (f : α → β) : Within t s (f <$> c) := h.bind fun _ => .pure _
theorem coin (p : PMF α) : Within t s (Comp.coin p : Comp X RX α) := .sample _ _ fun _ => .pure _
theorem ask {x : X} (h : t.idle x ∨ (s ≠ none ∧ t.cls x = s)) : Within t s (Comp.ask x : Comp X RX _) :=
  .query _ _ h fun _ => .pure _

theorem of_none (h : Within t none c) : Within t s c := by
  induction h with
  | pure a => exact .pure _
  | query x g hx _ ih => exact .query _ _ (.inl (hx.resolve_right fun e => e.1 rfl)) ih
  | sample p g _ ih => exact .sample _ _ ih

theorem runs {P : α → Prop} {f : α → Comp X RX β} (h : Within t s c) (hP : c.Ends P)
    (hf : ∀ a, P a → Runs t s (f a) n) : Runs t s (c >>= f) n := by
  induction h with
  | pure a => cases hP with | pure _ e => exact hf a e
  | query x g hx _ ih =>
    cases hP with | query _ _ e =>
    rcases hx with hx | ⟨h0, hx⟩
    · exact .idle _ _ _ _ hx fun r => ih r (e r)
    · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 h0
      exact .hit _ _ _ _ hx fun r => ih r (e r)
  | sample p g _ ih => cases hP with | sample _ _ e => exact .sample _ _ _ _ fun b => ih b (e b)

end Within

namespace Runs
theorem mono (h : Runs t s c n) (e : n ≤ m) : Runs t s c m := by
  induction h generalizing m with
  | pure s a n => exact .pure ..
  | hit x f k n hx _ ih => exact .hit _ _ _ _ hx fun r => ih r e
  | idle s x f n hx _ ih => exact .idle _ _ _ _ hx fun r => ih r e
  | pay s x f n m' hx h _ => exact .pay _ _ _ _ _ (hx.trans e) h
  | enter s k c n m' hx h _ => exact .enter _ _ _ _ _ (hx.trans e) h
  | sample s p f n _ ih => exact .sample _ _ _ _ fun b => ih b e

theorem any (h : Runs t none c n) : Runs t s c n := by
  generalize e : (none : Option K) = z at h
  induction h with
  | pure s a n => exact .pure ..
  | hit => cases e
  | idle s x f n hx _ ih => exact .idle _ _ _ _ hx fun r => ih r e
  | pay s x f n m' hx h _ => exact .pay _ _ _ _ _ hx h
  | enter s k c n m' hx h _ => exact .enter _ _ _ _ _ hx h
  | sample s p f n _ ih => exact .sample _ _ _ _ fun b => ih b e

theorem bind_ends {P : α → Prop} {f : α → Comp X RX β} (h : Runs t s c n) (hP : c.Ends P)
    (hf : ∀ a, P a → Runs t none (f a) m) : Runs t s (c >>= f) (n + m) := by
  induction h with
  | pure s a n => cases hP with | pure _ e => exact ((hf a e).mono (Nat.le_add_left ..)).any
  | hit x g k n hx _ ih => cases hP with | query _ _ e => exact .hit _ _ _ _ hx fun r => ih r (e r)
  | idle s x g n hx _ ih => cases hP with | query _ _ e => exact .idle _ _ _ _ hx fun r => ih r (e r)
  | pay s x g n m' hx _ ih =>
    cases hP with | query _ _ e => exact .pay _ _ _ (n + m) _ (by omega) fun r => ih r (e r)
  | enter s k c n m' hx _ ih => exact .enter _ k _ (n + m) _ (by omega) (ih hP)
  | sample s p g n _ ih => cases hP with | sample _ _ e => exact .sample _ _ _ _ fun b => ih b (e b)

theorem bind {f : α → Comp X RX β} (h : Runs t s c n) (hf : ∀ a, Runs t none (f a) m) :
    Runs t s (c >>= f) (n + m) := h.bind_ends (.triv _) fun a _ => hf a
theorem bind' {f : α → Comp X RX β} {l} (h : Runs t s c n) (hf : ∀ a, Runs t none (f a) m) (e : n + m ≤ l) :
    Runs t s (c >>= f) l := (h.bind hf).mono e
theorem map (h : Runs t s c n) (f : α → β) : Runs t s (f <$> c) n := h.bind (m := 0) fun _ => .pure ..
theorem coin (p : PMF α) : Runs t s (Comp.coin p : Comp X RX α) n := .sample _ _ _ _ fun _ => .pure ..

theorem of_cost (h : c.Cost t.w n) : Runs t s c n := by
  induction h generalizing s with
  | pure a n => exact .pure ..
  | query q k n _ ih => exact .pay _ _ _ n _ le_rfl fun r => ih r
  | sample p k n _ ih => exact .sample _ _ _ _ fun b => ih b

theorem ask (x : X) (h : t.w x ≤ n) : Runs t s (Comp.ask x : Comp X RX _) n :=
  of_cost ((Cost.ask x).mono h)

theorem of_within {k} (h : Within t (some k) c) : Runs t s c t.e := by
  have := h.runs (.triv _) (n := 0) (f := Pure.pure) fun _ _ => .pure ..
  rw [bind_pure] at this
  exact .enter _ k _ 0 _ le_rfl this

theorem of_idle (h : Within t none c) : Runs t s c 0 := by
  have := h.runs (.triv _) (n := 0) (f := Pure.pure) fun _ _ => .pure ..
  rw [bind_pure] at this
  exact this.any

/-- A handler that keeps `I`, sends classes into classes, and multiplies costs by at most `a`. -/
theorem sim_inv {h : ∀ x, σ → Comp X' RX' (RX x × σ)} {g : K → K'} {I : σ → Prop} {a : ℕ}
    (hI : ∀ x u, I u → (h x u).Ends (I ·.2)) (he : t'.e ≤ a * t.e)
    (hi : ∀ x u, I u → t.idle x → Within t' none (h x u))
    (hc : ∀ x k u, I u → t.cls x = some k → Within t' (some (g k)) (h x u))
    (hw : ∀ x u, I u → Runs t' none (h x u) (a * t.w x)) (hr : Runs t s c n) {u} (hu : I u) :
    Runs t' (s.map g) (c.sim h u) (a * n) := by
  induction hr generalizing u with
  | pure s a n => exact .pure ..
  | hit x f k n hx _ ih => exact (hc x k u hu hx).runs (hI x u hu) fun o ho => ih _ ho
  | idle s x f n hx _ ih => exact (hi x u hu hx).of_none.runs (hI x u hu) fun o ho => ih _ ho
  | pay s x f n m hx _ ih =>
    exact (((hw x u hu).bind_ends (hI x u hu) fun o ho => ih _ ho).mono
      (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hx)).any
  | enter s k c n m hx _ ih =>
    exact .enter _ (g k) _ (a * n) _ ((Nat.add_le_add_right he _).trans
      (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hx)) (ih hu)
  | sample s p f n _ ih => exact .sample _ _ _ _ fun b => ih b hu

theorem sim {h : ∀ x, σ → Comp X' RX' (RX x × σ)} {g : K → K'} (he : t'.e ≤ t.e)
    (hi : ∀ x u, t.idle x → Within t' none (h x u))
    (hc : ∀ x k u, t.cls x = some k → Within t' (some (g k)) (h x u))
    (hw : ∀ x u, Runs t' none (h x u) (t.w x)) (hr : Runs t s c n) (u) :
    Runs t' (s.map g) (c.sim h u) n := by
  simpa using sim_inv (a := 1) (I := fun _ => True) (fun _ _ _ => .triv _) (by omega)
    (fun x u _ => hi x u) (fun x k u _ => hc x k u) (fun x u _ => by simpa using hw x u) hr (u := u) trivial

theorem subst {h : ∀ x, Comp X' RX' (RX x)} {g : K → K'} (he : t'.e ≤ t.e)
    (hi : ∀ x, t.idle x → Within t' none (h x)) (hc : ∀ x k, t.cls x = some k → Within t' (some (g k)) (h x))
    (hw : ∀ x, Runs t' none (h x) (t.w x)) (hr : Runs t s c n) : Runs t' (s.map g) (c.subst h) n := by
  induction hr with
  | pure s a n => exact .pure ..
  | hit x f k n hx _ ih => exact (hc x k hx).runs (.triv _) fun o _ => ih o
  | idle s x f n hx _ ih => exact (hi x hx).of_none.runs (.triv _) fun o _ => ih o
  | pay s x f n m hx _ ih => exact (((hw x).bind ih).mono hx).any
  | enter s k c n m hx _ ih => exact .enter _ (g k) _ n _ (by omega) ih
  | sample s p f n _ ih => exact .sample _ _ _ _ ih

end Runs

noncomputable def memo (p : X → Prop) (c : Comp X RX α) : Comp X RX α := Prod.fst <$> c.sim (reuse p) none

theorem cost_reuse (p : X → Prop) (w x) (u : Option (Σ x, RX x)) : (reuse p x u).Cost w (w x) := by
  unfold reuse; split_ifs
  · split; exacts [.pure _ _, (Cost.ask _).map _]
  · exact (Cost.ask _).map _

open Classical in
theorem Runs.cost_sim {p : X → Prop} {t : Tariff X X} (hc : ∀ x k, t.cls x = some k → p x ∧ k = x ∧ t.w x ≤ t.e)
    (hi : ∀ x, t.idle x → ¬ p x ∧ t.w x = 0) {s} (h : Runs t s c n) (u) :
    (c.sim (reuse p) u).Cost t.w (n + if s = none ∨ s = u.map (·.1) then 0 else t.e) := by
  induction h generalizing u with
  | pure s a n => exact .pure _ _
  | sample s q f n _ ih => exact .sample _ _ _ fun b => ih b u
  | enter s k c n m hx _ ih => exact (ih u).mono (by split_ifs <;> omega)
  | pay s x f n m hx _ ih =>
    exact ((cost_reuse p _ x u).bind fun o => (ih o.1 o.2).mono (m := n) (by simp)).mono (by omega)
  | idle s x f n hx _ ih =>
    rw [sim_query, reuse, if_neg (hi x hx).1, bind_map_left]
    exact .query' (ih · u) (by rw [(hi x hx).2]; omega)
  | hit x f k n hx _ ih =>
    obtain ⟨hp, rfl, hw⟩ := hc x k hx
    rw [sim_query, reuse, if_pos hp]
    split
    · exact ih _ u
    · rename_i e
      rw [bind_map_left, if_neg]
      · exact .query' (n := n) (fun r => (ih r _).mono (by simp)) (by omega)
      · rintro (h | h)
        · cases h
        · rcases u with _ | ⟨y, r⟩
          · cases h
          · obtain rfl : k = y := by simpa using h
            simp at e

theorem Runs.cost_memo {p : X → Prop} {t : Tariff X X} (hc : ∀ x k, t.cls x = some k → p x ∧ k = x ∧ t.w x ≤ t.e)
    (hi : ∀ x, t.idle x → ¬ p x ∧ t.w x = 0) (h : Runs t none c n) : (memo p c).Cost t.w n := by
  simpa [memo] using (h.cost_sim hc hi none).map Prod.fst

/-- Remembering adds no call. -/
theorem Cost.memo {p : X → Prop} {w} (h : c.Cost w n) : (memo p c).Cost w n :=
  (Cost.sim (cost_reuse p w) h _).map _

open Classical in
/-- Against an oracle that answers `p` by a fixed function, nothing changes. -/
theorem run_memo {p : X → Prop} {g : ∀ x, σ → PMF (RX x × σ)} {H : ∀ x, p x → RX x}
    (hg : ∀ x hx s, g x s = PMF.pure (H x hx, s)) (c : Comp X RX α) (s : σ) :
    (memo p c).run g s = c.run g s := by
  suffices ∀ u : Option (Σ x, RX x), (∀ e ∈ u, ∀ hx, e.2 = H e.1 hx) →
      (Prod.fst <$> c.sim (reuse p) u).run g s = c.run g s from this none nofun
  induction c generalizing s with
  | pure a => intro u _; rfl
  | sample q f ih => intro u hu; exact congrArg (PMF.bind q) (funext fun b => ih b s u hu)
  | query x f ih =>
    intro u hu
    rw [sim_query, _root_.map_bind, reuse]
    split_ifs with hp
    · rw [run_query, hg x hp, PMF.pure_bind]
      split
      · rename_i r e
        have : r = H x hp := by
          rcases u with _ | ⟨y, r'⟩
          · simp at e
          · have := List.of_mem_dlookup e
            simp only [Option.toList_some, List.mem_singleton] at this
            cases this
            exact hu _ rfl hp
        exact this ▸ ih _ s u hu
      · rw [bind_map_left]
        change ((query x fun r => _).run g s) = _
        rw [run_query, hg x hp, PMF.pure_bind]
        exact ih _ s _ (fun _ e _ => by cases Option.some.inj e; rfl)
    · rw [bind_map_left]
      change ((query x fun r => _).run g s) = _
      rw [run_query, run_query]
      exact congrArg _ (funext fun o => ih _ _ u hu)

end Sylvanite.Comp
