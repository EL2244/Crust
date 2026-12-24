import Ogive.Proof.Three.RowsPost
import Ogive.Proof.Three.TidyClosed
/-! # One Score: the law of its tables, and the law of the cell after it -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Function Common Common.Hop Three.Front
open Finset hiding image
variable {Γ : Setting} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {k : (Γ.Party → Pair) × Vec 6 Fq}
  {i : Γ.Party} {d₁ : Hash} {l : Listed (Ask .three Γ)} {P : Pool Γ} {z : Dig Γ} {μ : (z : Dug) → PMF (Dug.Ans Γ z)}

theorem seated_at (t : Tidy tabled β e) (h : β.at i d₁ = some (l, P)) : Seated .three P.S := by
  obtain ⟨P₀, m, s, -⟩ := seat_pool (at_iff.1 h).2; exact s ▸ (t.blocks.pools _ _ m).1
/-- A record with the digest of z is z, at the same stage of the same list. -/
theorem same_record (t : Tidy tabled β e) (same : SameStage e i d₁ z) {i' d'} {n : ℕ} {z'} (h : (e.digs (i', d'))[n]? = some z') (d : z'.d = z.d) :
    d' = d₁ ∧ i' ≠ i ∧ n = (β.stages (i, d₁)).length ∧ z' = z := by
  obtain ⟨rfl, ne, tk⟩ := same i' d' n (by rw [h, Option.map_some, d])
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have len : n = (e.digs (i, d')).length := by have := congrArg List.length tk; simp at this; omega
  refine ⟨rfl, ne, len.trans ((t.digests (by decide)).length _), ?_⟩
  have := congrArg (·[n]?) tk
  simp only [List.getElem?_take, Nat.lt_succ_self, if_true, h] at this
  rw [len, List.getElem?_concat_length] at this; exact Option.some.inj this
/-- The place has sent its tables on the digest. -/
def Sent (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (d₁ : Hash) (P : Pool Γ) (z : Dig Γ) (q : Fin 3) : Prop :=
  (q ≠ P.p ∧ P.S q ≠ Γ.u) ∧ (e.digs (P.S q, d₁))[(β.stages (i, d₁)).length]? = some z
variable (t : Tidy tabled β e) (hk : β.key = some k) (h : β.at i d₁ = some (l, P)) (same : SameStage e i d₁ z)
include t hk h same
theorem sent_of_shown {f T} (s : Shown g (a, x₀, β, e, w) (l.pid, z.d) f T) : ∃ q, Sent β e i d₁ P z q ∧ f = tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z q := by
  obtain ⟨k', i', d', l', P', n, z', y, h₁, h₂, h₃, -, h₅, h₆, -⟩ := s
  obtain ⟨rfl, ne, rfl, rfl⟩ := same_record t same h₃ (Prod.mk.inj h₅).2.symm
  obtain rfl : k' = k := Option.some.inj (h₁.symm.trans hk)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := at_facts t.lists h₂; obtain ⟨b₁, b₂, b₃, -⟩ := at_facts t.lists h
  obtain rfl := t.lists.same _ _ _ _ _ a₁ b₁
  have eS : P.S P'.p = i' := (congrFun (b₂.symm.trans a₂) _).trans a₃
  exact ⟨P'.p, ⟨⟨fun c => ne (by rw [← eS, c, b₃]), eS ▸ a₄⟩, eS ▸ h₃⟩, h₆.trans (congrFun (tab_seat (at_iff.1 h).2 (at_iff.1 h₂).2) _)⟩
omit same in
theorem shown_of_sent {q} (s : Sent β e i d₁ P z q) : ∃ y, (β.stages (P.S q, d₁))[(β.stages (i, d₁)).length]? = some y ∧
    Shown g (a, x₀, β, e, w) (l.pid, z.d) (tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z q) y.T := by
  have lt : (β.stages (i, d₁)).length < (β.stages (P.S q, d₁)).length :=
    (List.getElem?_eq_some_iff.1 s.2).1.trans_eq ((t.digests (by decide)).length _)
  obtain ⟨l', hl⟩ : ∃ l', β.lists (P.S q, d₁) = some l' := Option.ne_none_iff_exists'.1 fun c => by rw [(t.lists.empty _ c).1] at lt; cases lt
  obtain rfl := t.lists.same _ _ _ _ _ hl (at_iff.1 h).1
  obtain ⟨P₀, m, -⟩ := seat_pool (at_iff.1 h).2
  obtain ⟨P', hP⟩ := seat_of m (P.S q)
  have h' := at_iff.2 ⟨hl, hP⟩
  obtain ⟨-, a₂, a₃, -⟩ := at_facts t.lists h'
  have eq : P'.p = q := StrictMono.injective (seated_at t h) ((congrFun ((at_facts t.lists h).2.1.symm.trans a₂) _).trans a₃)
  exact ⟨_, List.getElem?_eq_getElem lt, k, _, d₁, l', P', _, z, _, hk, h', s.2, List.getElem?_eq_getElem lt, rfl,
    by rw [eq]; exact (congrFun (tab_seat (at_iff.1 h).2 hP) _).symm, rfl⟩
theorem score_law (hs : z.places.length ≤ 64) (post : Post g (a, x₀, β, e, w) μ) :
    (μ (.inr (l.pid, z.d))).map (tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p) = tablesLaw (seen .late a.2 g w) a.2 β e i P l.pid k.1 x₀ d₁ z true := by
  obtain ⟨-, -, pi, hu⟩ := at_facts t.lists h
  have hp : P.S P.p ≠ Γ.u := pi ▸ hu
  have hK := (post (l.pid, z.d)).1.mono (K' := fun y => ∀ q, Sent β e i d₁ P z q → ∀ x, tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z q (x + y) =
    tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z q x) fun y hy f T s => by obtain ⟨q, r, rfl⟩ := sent_of_shown t hk h same s; exact hy q r
  rw [tablesLaw, if_pos rfl]
  by_cases last : IsLast β e i P d₁ z
  · have sent (q) (n : q ≠ P.p) (u : P.S q ≠ Γ.u) : Sent β e i d₁ P z q := by
      obtain ⟨z', m, d⟩ := Option.map_eq_some_iff.1 (last q n u)
      exact ⟨⟨n, u⟩, (same_record t same m d).2.2.2 ▸ m⟩
    obtain ⟨Y, hY⟩ : ∃ Y : Fin 3 → Scored Γ, ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[(β.stages (i, d₁)).length]? = some (Y q) ∧
        Shown g (a, x₀, β, e, w) (l.pid, z.d) (tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z q) (Y q).T := by
      refine ⟨fun q => if c : q ≠ P.p ∧ P.S q ≠ Γ.u then (shown_of_sent (g := g) (a := a) (x₀ := x₀) (w := w) t hk h (sent q c.1 c.2)).choose
        else ⟨.first 0 0 0, 0, 0, 0, 0, ⟨[], 0, 0⟩, 0⟩, fun q n u => ?_⟩
      simp only [dif_pos (And.intro n u)]; exact (shown_of_sent t hk h (sent q n u)).choose_spec
    simp only [if_pos last, eval_closing hp Y fun q n u => (hY q n u).1]
    refine law_last (seated_at t h) hp (fun q r => r.1) hK hs _ fun x hx q n => ?_
    split_ifs with u
    exacts [tab_known u _ _, (post _).2 x hx _ _ (hY q n u).2]
  · simp only [if_neg last]
    obtain ⟨q, n, u, c⟩ : ∃ q, q ≠ P.p ∧ P.S q ≠ Γ.u ∧ (e.digs (P.S q, d₁))[(β.stages (i, d₁)).length]?.map (·.d) ≠ some z.d := by simpa [IsLast] using last
    exact law_early (seated_at t h) hp (fun q r => r.1) hK n u fun r => c (by rw [r.2]; rfl)
omit same in
theorem post_after [D : DecidableEq Dug] (post : Post g (a, x₀, β, e, w) μ) (y : Scored Γ) (kits) (hy : y.T ∈ ((μ (.inr (l.pid, z.d))).map (tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p)).support) :
    Post g (a, x₀, { β with stages := update β.stages (i, d₁) (β.stages (i, d₁) ++ [y]) }, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]), kits := kits }, w)
      (update μ (.inr (l.pid, z.d)) (given (μ (.inr (l.pid, z.d))) (tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p · = y.T))) := by
  have len := (t.digests (by decide)).length (i, d₁)
  set s' : All Γ := (a, x₀, { β with stages := update β.stages (i, d₁) (β.stages (i, d₁) ++ [y]) }, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]), kits := kits }, w)
  have up {b f T} (s : Shown g (a, x₀, β, e, w) b f T) : Shown g s' b f T :=
    let ⟨k', i', d', l', P', n, z', y', h₁, h₂, h₃, h₄, h₅⟩ := s
    ⟨k', i', d', l', P', n, z', y', h₁, h₂, prefix_get (prefix_update _ _ _) h₃, prefix_get (prefix_update _ _ _) h₄, h₅⟩
  have new : Shown g s' (l.pid, z.d) (tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p) y.T :=
    ⟨k, i, d₁, l, P, (β.stages (i, d₁)).length, z, y, hk, h, by simp [s', ← len], by simp [s'], rfl, rfl, rfl⟩
  have down {b f T} (s : Shown g s' b f T) : Shown g (a, x₀, β, e, w) b f T ∨ b = (l.pid, z.d) ∧ f = tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p ∧ T = y.T := by
    obtain ⟨k', i', d', l', P', n, z', y', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := s
    by_cases c : (i', d') = (i, d₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      simp only [s', update_self] at h₃ h₄
      rcases get_snoc h₃ with m | ⟨n₁, rfl⟩ <;> rcases get_snoc h₄ with m' | ⟨n₂, rfl⟩
      · exact .inl ⟨k', i', d', l', P', n, z', y', h₁, h₂, m, m', h₅, h₆, h₇⟩
      · have := (List.getElem?_eq_some_iff.1 m).1; omega
      · have := (List.getElem?_eq_some_iff.1 m').1; omega
      · obtain rfl : k' = k := Option.some.inj (h₁.symm.trans hk)
        obtain ⟨rfl, rfl⟩ : l' = l ∧ P' = P := Prod.mk.inj (Option.some.inj (h₂.symm.trans h))
        exact .inr ⟨h₅, h₆, h₇⟩
    · simp only [s', update_of_ne c] at h₃ h₄
      exact .inl ⟨k', i', d', l', P', n, z', y', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  intro b
  by_cases c : b = (l.pid, z.d)
  · subst c; rw [update_self]
    refine ⟨((post _).1.given _ y.T).mono fun x hx => ⟨fun f T s => hx f T (up s), hx _ _ new⟩, fun x hx f T s => ?_⟩
    rcases down s with s | ⟨-, rfl, rfl⟩
    · exact (post _).2 x (support_given_subset hx) f T s
    · obtain ⟨x', m, e'⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact given_passes (test := fun x => tab (seen .late a.2 g w) a.2 k.1 x₀ P l.pid z P.p x = y.T) (event_ne_zero_iff.2 ⟨x', e', m⟩) hx
  · rw [update_of_ne fun k => c (Sum.inr.inj k)]
    exact ⟨(post b).1.mono fun x hx f T s => hx f T (up s), fun x hx f T s => (post b).2 x hx f T ((down s).resolve_right fun k => c k.1)⟩
end Ogive.Three.Proof.RowsStep
