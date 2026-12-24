import Flurry.Proof.RebaseHook
import Common.MLDSA
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Basic
import Common.Prog
import Common.Laws
/-! # Rebase, part 4: the relation between the two games, and the rules that carry it through a step -/
noncomputable section
open Common
namespace Flurry.Rebase
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {A : Mat}

/-- What the relation needs of the public states. -/
structure Fine (m : Mem G) : Prop where
  offers : ∀ o a, m.offers o = some a → o < m.next ∧ a.i ∉ G.C ∧ m.keys o = none
  keys : ∀ κ k, m.keys κ = some k → κ < m.next ∧ k.i ∉ G.C
  tokens : ∀ τ a, m.tokens τ = some a → a.bound ≠ none → ∃ k, m.keys a.key = some k ∧ k.done ≠ none
/-- The share of each finished key is its base plus the honest dealers' part. -/
def Shares (g : Ora G) (m : Mem G) (F b : ℕ → Share) : Prop :=
  ∀ κ k, m.keys κ = some k → k.done ≠ none → F κ = b κ + off g k.i k.grp k.D k.kid k.ds
def Rel (g : Ora G) (s t : Mem G × Mid G) : Prop := ∃ m K F b l F' b' l',
  s = (m, alter K F b l) ∧ t = (m, alter K F' b' l') ∧ Fine m ∧ Shares g m F b'
theorem Rel.mk {g : Ora G} {m : Mem G} {F b' : ℕ → Share} (hm : Fine m) (hs : Shares g m F b') (K b l F' l') :
    Rel g (m, alter K F b l) (m, alter K F' b' l') := ⟨m, K, F, b, l, F', b', l', rfl, rfl, hm, hs⟩

/-- A change of one key that keeps its fields, and keeps it finished or not. -/
theorem Fine.touch {m m' : Mem G} (h : Fine m) {κ : ℕ} {k k' : Key G} (hk : m.keys κ = some k) (hi : k'.i = k.i)
    (hd : k.done ≠ none → k'.done ≠ none) (e1 : m'.next = m.next) (e2 : m'.offers = m.offers)
    (e3 : m'.keys = update m.keys κ (some k'))
    (e4 : ∀ τ a, m'.tokens τ = some a → a.bound ≠ none → m.tokens τ = some a ∨ a.key = κ ∧ k'.done ≠ none) : Fine m' where
  offers o a ha := by
    rw [e2] at ha; obtain ⟨h1, h2, h3⟩ := h.offers o a ha
    refine ⟨e1 ▸ h1, h2, ?_⟩
    rw [e3, update_of_ne (fun e => by rw [e, hk] at h3; cases h3), h3]
  keys κ' k'' h' := by
    rw [e3] at h'; rw [e1]
    by_cases e : κ' = κ
    · subst e; rw [update_self] at h'; cases h'; exact ⟨(h.keys _ _ hk).1, hi ▸ (h.keys _ _ hk).2⟩
    · rw [update_of_ne e] at h'; exact h.keys _ _ h'
  tokens τ a ha hb := by
    rw [e3]
    rcases e4 τ a ha hb with h' | ⟨e, h'⟩
    · obtain ⟨k0, h1, h2⟩ := h.tokens τ a h' hb
      by_cases e : a.key = κ
      · rw [e, hk] at h1; cases h1; exact ⟨k', by rw [e, update_self], hd h2⟩
      · exact ⟨k0, by rw [update_of_ne e, h1], h2⟩
    · exact ⟨k', by rw [e, update_self], h'⟩
theorem Shares.touch {g : Ora G} {m m' : Mem G} {F b : ℕ → Share} (h : Shares g m F b) {κ : ℕ} {k k' : Key G}
    (hk : m.keys κ = some k) (e3 : m'.keys = update m.keys κ (some k')) (e : k'.toOpening = k.toOpening ∧ k'.i = k.i ∧
      k'.kid = k.kid ∧ k'.done = k.done) : Shares g m' F b := by
  intro κ' k'' h' hd
  rw [e3] at h'
  by_cases e' : κ' = κ
  · subst e'; rw [update_self] at h'; cases h'
    have := h _ _ hk (e.2.2.2 ▸ hd)
    rw [this, e.1, e.2.1, e.2.2.1]
  · rw [update_of_ne e'] at h'; exact h _ _ h' hd
/-- The key κ gets a new share and a new base that fit. -/
theorem Shares.set {g : Ora G} {m m' : Mem G} {F b : ℕ → Share} (h : Shares g m F b) {κ : ℕ} {k' : Key G}
    (e3 : m'.keys = update m.keys κ (some k')) {x y : Share} (e : y = x + off g k'.i k'.grp k'.D k'.kid k'.ds) :
    Shares g m' (update F κ y) (update b κ x) := by
  intro κ' k'' h' hd
  rw [e3] at h'
  by_cases e' : κ' = κ
  · subst e'; rw [update_self] at h'; cases h'; rw [update_self, update_self, e]
  · rw [update_of_ne e'] at h'; rw [update_of_ne e', update_of_ne e']; exact h _ _ h' hd

section Go
variable (g : Ora G) (Φ Φ' : Option α × Mem G × Mid G → ℝ≥0∞)
abbrev Whole (G : Setting) := Act (Mem G × Mid G) (Plain G)
/-- The mean of Φ after p at g is at most the mean of Φ' after p' at the shifted oracle. -/
def Go (p p' : Whole G α) (s t : Mem G × Mid G) : Prop :=
  mean (Common.fixed g (p.run s)) Φ ≤ mean (Common.fixed (after g) (p'.run t)) Φ'
variable {g Φ Φ'} {s t : Mem G × Mid G} {m : Mem G} {K K' : Mid G}
theorem go_pure {a : α} (h : Φ (some a, s) ≤ Φ' (some a, t)) : Go g Φ Φ' (pure a) (pure a) s t := by
  simpa only [Go, act_run_pure, fx_pure, mean_pure] using h
theorem go_mem {f f' : Mem G → Whole G α} (h : Go g Φ Φ' (f m) (f' m) (m, K) (m, K')) :
    Go g Φ Φ' (mem >>= f) (mem >>= f') (m, K) (m, K') := by
  simpa only [Go, act_run_bind, mem_run, pure_bind] using h
theorem go_need {o : Option β} {f f' : β → Whole G α} (hn : Φ (none, s) ≤ Φ' (none, t))
    (h : ∀ a, o = some a → Go g Φ Φ' (f a) (f' a) s t) : Go g Φ Φ' (need o >>= f) (need o >>= f') s t := by
  cases o with
  | none => simpa only [Go, act_run_bind, need_run, pure_bind, fx_pure, mean_pure] using hn
  | some a => simpa only [Go, act_run_bind, need_run, pure_bind] using h a rfl
theorem go_test {p : Prop} {f f' : Unit → Whole G α} (hn : Φ (none, s) ≤ Φ' (none, t))
    (h : p → Go g Φ Φ' (f ()) (f' ()) s t) : Go g Φ Φ' (test p >>= f) (test p >>= f') s t :=
  go_need hn fun _ e => h (by by_contra hp; simp [hp] at e)
theorem go_put {m' : Mem G} {f f' : Unit → Whole G α} (h : Go g Φ Φ' (f ()) (f' ()) (m', K) (m', K')) :
    Go g Φ Φ' (put m' >>= f) (put m' >>= f') (m, K) (m, K') := by
  simpa only [Go, act_run_bind, put_run, pure_bind] using h
theorem go_last {Φ Φ' : Option Unit × Mem G × Mid G → ℝ≥0∞} {m' : Mem G}
    (h : Φ (some (), m', K) ≤ Φ' (some (), m', K')) : Go g Φ Φ' (put m') (put m') (m, K) (m, K') := by
  simpa only [Go, put_run, fx_pure, mean_pure] using h
/-- Two parts whose distributions are images of one distribution. -/
theorem go_sec {γ : Type} {p p' : MidAct G β} {f f' : β → Whole G α} (μ : PMF γ) (v : γ → Option β) (u u' : γ → Mid G)
    (e : Common.fixed g (p.run K) = μ.map fun x => (v x, u x))
    (e' : Common.fixed (after g) (p'.run K') = μ.map fun x => (v x, u' x))
    (hn : ∀ x, v x = none → Φ (none, m, u x) ≤ Φ' (none, m, u' x))
    (h : ∀ x a, v x = some a → Go g Φ Φ' (f a) (f' a) (m, u x) (m, u' x)) :
    Go g Φ Φ' (sec p >>= f) (sec p' >>= f') (m, K) (m, K') := by
  simp only [Go, act_run_bind, sec_run, fx_bind, fx_map, e, e', mean_bind, mean_map]
  refine mean_mono _ fun x _ => ?_
  cases hv : v x with
  | none => simpa only [fx_pure, mean_pure] using hn x hv
  | some a => exact h x a hv
theorem go_one {p p' : MidAct G β} {f f' : β → Whole G α} {a : β} {u u' : Mid G}
    (e : Common.fixed g (p.run K) = PMF.pure (some a, u)) (e' : Common.fixed (after g) (p'.run K') = PMF.pure (some a, u'))
    (h : Go g Φ Φ' (f a) (f' a) (m, u) (m, u')) : Go g Φ Φ' (sec p >>= f) (sec p' >>= f') (m, K) (m, K') :=
  go_sec (PMF.pure ()) (fun _ => some a) (fun _ => u) (fun _ => u') (by rw [e, PMF.pure_map]) (by rw [e', PMF.pure_map])
    (fun _ h => by cases h) fun _ _ e => by cases e; exact h
theorem go_blind {p : MidAct G β} (hp : ABlind p) {f f' : β → Whole G α} {F b l F' b' l'}
    (hn : ∀ K, Φ (none, m, alter K F b l) ≤ Φ' (none, m, alter K F' b' l'))
    (h : ∀ a K, Go g Φ Φ' (f a) (f' a) (m, alter K F b l) (m, alter K F' b' l')) :
    Go g Φ Φ' (sec p >>= f) (sec p >>= f') (m, alter K F b l) (m, alter K F' b' l') :=
  go_sec (Common.fixed g (p.run K)) (·.1) (fun r => alter r.2 F b l) (fun r => alter r.2 F' b' l')
    (hp g g (agree_self g) K F b l) (hp g _ (agree_after g) K F' b' l') (fun x _ => hn x.2) fun x a _ => h a x.2
end Go
end Flurry.Rebase
