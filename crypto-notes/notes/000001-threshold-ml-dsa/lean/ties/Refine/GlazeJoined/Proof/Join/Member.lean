import Refine.GlazeJoined.Proof.Join.Trace
import Refine.GlazeJoined.Proof.Pool.Text
/-! # List, Toss and Link at a member, and the rounds that the model adds for them -/
noncomputable section
namespace Refine.GlazeJoined.Pooled.Join
open Classical Common _root_.Moulin Finset
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Form Request Abort
open _root_.Glaze.Game.Joined.OnEngine (Request)
open Refine.Glaze (Four four)

variable {ω : Type}
/-- The shares of E and mu in one list, as the model keeps them. -/
def woven (x : Left ω) : List Fp := (List.range (2 * x.e.length)).map fun i => if i % 2 = 0 then x.e.getD (i / 2) 0 else x.mu[i / 8]! (Fin.ofNat 4 (i / 2))
theorem goes_extended {S : Steps (Left ω)} {tr x} (h : Goes S tr x) (lam sums : List Fp) (hs : x.e.length ≤ sums.length) :
    Goes (extended S) (tr ++ [([], []), ([], lam), (linked lam x.e x.mu, sums)]) (woven x, x.weighed lam sums) := by
  induction h with
  | done b => exact .round le_rfl (.round (Nat.zero_le _) (.round (by simpa [linked] using hs) (.done _)))
  | round len _ ih => exact .round len (ih hs)
theorem walk_lengths {r : Request} {read : Seen → ω} {h c} : ∀ (ls t seen) {tr x}, Goes (walk r read h c ls t seen) tr x → x.e.length = r.A ∧ x.mu.length = r.G
  | [], _, _, _, _, go => by rw [walk] at go; cases go; simp
  | _ :: ls, _, _, _, _, go => by rw [walk] at go; cases go with | round _ go => exact walk_lengths ls _ _ go
theorem run_lengths {r : Request} {read : Seen → ω} {mine o tr x} (go : Goes (run r read mine o) tr x) : x.e.length = r.A ∧ x.mu.length = r.G := by
  unfold run at go
  split_ifs at go
  · exact walk_lengths _ _ _ go
  · cases go
theorem unwoven {r : Request} {x : Left ω} (h : x.e.length = r.A ∧ x.mu.length = r.G) : coinsOf r (woven x) = x.e ∧ masksOf r (woven x) = x.mu := by
  have A : r.A = 4 * r.G := rfl
  refine ⟨List.ext_getElem (by simp [coinsOf, h.1]) fun k _ hk => ?_, List.ext_getElem (by simp [masksOf, h.2]) fun g _ hg => funext fun j => ?_⟩
  · simp only [coinsOf, List.getElem_map, List.getElem_range]
    rw [woven, getD_range _ _ (by omega), if_pos (by omega), Nat.mul_div_cancel_left _ two_pos, List.getD_eq_getElem _ _ hk]
  · have := j.2
    have e (h) : (masksOf r (woven x))[g]'h = fun j : Fin 4 => (woven x).getD (2 * (4 * g + j) + 1) 0 := by
      simp only [masksOf, List.getElem_map, List.getElem_range]
    rw [e]
    show (woven x).getD _ 0 = _
    rw [woven, getD_range _ _ (by omega), if_neg (by omega), show (2 * (4 * g + j.val) + 1) / 8 = g by omega, getElem!_pos x.mu g hg]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat]; omega))

variable {H : Glaze.Hash} {a : Ask}
theorem some_bind {α β : Type} {o : Option α} {f : α → Option β} {b} (h : o >>= f = some b) : ∃ y, o = some y ∧ f y = some b := Option.bind_eq_some_iff.1 h
theorem listing_facts {μ μ₁ : Member} {sid e mu} (h : μ.listing H a sid e mu = some μ₁) :
    μ₁.pool.sid = sid ∧ μ.padded H a sid e mu = some (μ₁.pool.e, μ₁.pool.mu) := by
  unfold Member.listing at h
  obtain ⟨⟨e', mu'⟩, hp, h⟩ := some_bind h
  obtain ⟨⟨nu, i⟩, -, h⟩ := some_bind h
  obtain ⟨y, -, h⟩ := some_bind h
  obtain ⟨d, -, h⟩ := some_bind h
  cases h
  exact ⟨rfl, hp⟩
theorem toss_facts {μ₁ μ₂ : Member} {l dg} (h : μ₁.toss a l dg = .ok μ₂) : μ₂.pool = μ₁.pool ∧ μ₂.secret = μ₁.secret := by
  obtain ⟨_, -, h⟩ := bound h; obtain ⟨_, -, h⟩ := bound h; cases h; exact ⟨rfl, rfl⟩
theorem link_facts {μ₂ μ₃ : Member} {y lam entry} (h : (μ₂.link H a y).run = some (.ok (μ₃, lam, entry))) :
    μ₃.pool.sid = μ₂.pool.sid ∧ μ₃.pool.e = μ₂.pool.e ∧ μ₃.pool.mu = μ₂.pool.mu ∧ ∃ z ∈ lambda H μ₃.pool.toss, lam = z.flatMap List.ofFn ∧
      μ₃.pool.own = μ₂.pool.mu.mapIdx fun g v j => v j + ∑ p ∈ range 4, z[p]! j * μ₂.pool.e.getD (4 * g + p) 0 := by
  unfold Member.link at h
  obtain ⟨_, -, h⟩ := goes h
  obtain ⟨_, -, h⟩ := goes h
  obtain ⟨z, hz, h⟩ := goes h
  obtain ⟨U, -, h⟩ := goes h
  obtain ⟨_ | _, -, h⟩ := goes h <;> cases h
  exact ⟨rfl, rfl, rfl, z, ends hz, rfl, rfl⟩
theorem settle_facts {μ₃ μ₄ : Member} {links y} (h : (μ₃.settle H a links y).run = some (.ok μ₄)) :
    μ₄.pool.sid = μ₃.pool.sid ∧ μ₄.pool.e = μ₃.pool.e ∧ μ₄.pool.mu = μ₃.pool.mu ∧ μ₄.pool.toss = μ₃.pool.toss ∧ μ₄.pool.own = μ₃.pool.own ∧
      μ₄.pool.links = (List.range a.quartets).map fun g => four (links.drop (4 * g)) := by
  unfold Member.settle at h
  obtain ⟨_, -, h⟩ := goes h
  obtain ⟨x, -, h⟩ := goes h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem flat_four (l : List Four) : (l.flatMap List.ofFn).length = 4 * l.length ∧ ∀ k, (l.flatMap List.ofFn).getD k 0 = l[k / 4]! (Fin.ofNat 4 k) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons x l ih =>
    refine ⟨by rw [List.flatMap_cons, List.length_append, ih.1, List.length_ofFn, List.length_cons]; omega, fun k => ?_⟩
    rw [List.flatMap_cons]
    by_cases c : k < 4
    · rw [List.getD_append _ _ _ _ (by simpa using c), Nat.div_eq_of_lt c, List.getD_eq_getElem _ _ (by simpa using c), List.getElem_ofFn]
      exact congrArg x (Fin.ext (Nat.mod_eq_of_lt c).symm)
    · rw [List.getD_append_right _ _ _ _ (by simpa using c), List.length_ofFn, ih.2, show k / 4 = (k - 4) / 4 + 1 by omega, List.getElem!_cons_succ]
      exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat]; omega))
theorem own_linked (z : List Four) (e : List Fp) (mu : List Four) (h : e.length = 4 * mu.length) :
    (mu.mapIdx fun g v j => v j + ∑ p ∈ range 4, z[p]! j * e.getD (4 * g + p) 0).flatMap List.ofFn = linked (z.flatMap List.ofFn) e mu := by
  refine List.ext_getElem (by rw [(flat_four _).1]; simp [linked, h]) fun k h1 h2 => ?_
  have hk : k / 4 < mu.length := by simp only [linked, List.length_map, List.length_range] at h2; omega
  rw [← List.getD_eq_getElem _ 0 h1, (flat_four _).2, getElem!_pos _ _ (by simpa using hk), List.getElem_mapIdx]
  simp only [linked, List.getElem_map, List.getElem_range, getElem!_pos mu (k / 4) hk]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  rw [(flat_four z).2, show (4 * p + k % 4) / 4 = p by omega, mul_comm (k / 4) 4]
  exact congrArg (z[p]! · * _) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
theorem padded_linked {μ : Member} {sid} {e e' : List Fp} {mu mu' : List Four} (h : μ.padded H a sid e mu = some (e', mu')) (len : e.length = 4 * mu.length) :
    e'.length = 4 * mu'.length ∧ ∃ z ∈ μ.padded H a sid (e.map 0) (mu.map 0), ∀ lam, linked lam e' mu' = List.zipWith (· + ·) (linked lam e mu) (linked lam z.1 z.2) := by
  unfold Member.padded at h ⊢
  obtain ⟨x, hx, h⟩ := some_bind h
  cases h
  refine ⟨by simpa using len, _, by dsimp only; rw [Option.mem_def, hx]; rfl, fun lam => List.ext_getElem (by simp [linked]) fun k h1 _ => ?_⟩
  have hk : k < e.length := by simpa [linked] using h1
  have hg : k / 4 < mu.length := by omega
  simp only [linked, List.getElem_zipWith, List.getElem_map, List.getElem_range]
  rw [getElem!_pos (List.mapIdx _ mu) (k / 4) (by simpa using hg), getElem!_pos mu (k / 4) hg, getElem!_pos (List.mapIdx _ (mu.map 0)) (k / 4) (by simpa using hg),
    List.getElem_mapIdx, List.getElem_mapIdx,
    List.getElem_map, add_add_add_comm, ← sum_add_distrib]
  refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun p hp => ?_)
  have lt : k / 4 * 4 + p < e.length := by have := mem_range.1 hp; omega
  rw [← mul_add, List.getD_eq_getElem (List.mapIdx _ e) _ (by simpa using lt), List.getD_eq_getElem e _ lt,
    List.getD_eq_getElem (List.mapIdx _ (e.map 0)) _ (by simpa using lt),
    List.getElem_mapIdx, List.getElem_mapIdx, List.getElem_map]
  simp
theorem passes {S : Type} {O : Calls} {μ μ₁ μ₂ μ₃ μ₄ : Member} {sid dg} {e : List Fp} {mu lam entry} {list tossed link : Party S × Landed} (len : e.length = 4 * mu.length)
    (h₁ : μ.listing H a sid e mu = some μ₁) (h₂ : μ₁.toss a (list.2.common.getD 0 []) (list.1.ch.absorb O list.2).dg = .ok μ₂)
    (h₃ : (μ₂.link H a (tossed.2.common.getD 0 [])).run = some (.ok (μ₃, lam, entry)))
    (h₄ : (μ₃.settle H a (link.2.values P 0) (link.2.common.getD 1 [])).run = some (.ok μ₄))
    (w₁ : list.1.waiting = withFirst [listed a.entry] [μ₁.entry]) (w₂ : tossed.1.waiting = withFirst [listed a.secret] [μ₂.secret])
    (w₃ : link.1.waiting = withFirst [.values (4 * a.quartets), listed a.tied] [packMod (μ₃.pool.own.flatMap List.ofFn), entry]) :
    Passes H O a μ sid dg e mu list tossed link lam (linked lam e mu) { μ₄.pool with last := dg } := by
  obtain ⟨a1, a2⟩ := listing_facts h₁
  obtain ⟨b1, b2⟩ := toss_facts h₂
  obtain ⟨c1, c2, c3, z, hz, rfl, c4⟩ := link_facts h₃
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := settle_facts h₄
  obtain ⟨len', y, hy, sum⟩ := padded_linked a2 len
  refine ⟨μ₁, μ₂, μ₃, μ₄, entry, h₁, h₂, h₃, h₄, rfl, w₁, b2 ▸ w₂, d5 ▸ w₃, by rw [← a1, ← b1, ← c1, ← d1], ?_, ⟨z, d4 ▸ hz, rfl⟩, d6, y, hy, ?_⟩
  · rw [a2, ← b1, ← c2, ← c3, ← d2, ← d3]
  · show μ₄.pool.own.flatMap List.ofFn = _
    rw [d5, c4, b1, own_linked _ _ _ len', sum]

end Refine.GlazeJoined.Pooled.Join
