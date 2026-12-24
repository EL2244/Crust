import MoulinUnaided.Proof.Shared.NetBook
import MoulinUnaided.Proof.Whole.Committees.ToldBaseSide
open Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Side
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares chain_on lost_on splits_on wide_line wide_div eq_wide apart_old apart_new apart_ok alike_apart)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ} {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop}
  {view : ∀ x, Λ.σ x → View G It} {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

variable {s s' : St G It Λ} {T T' : Tab Λ.V} {x x' : Fin (n + 1)} {u : P}
def lined {γ : Type} (f : Fin (n + 1) → ℕ → γ) (c : ℕ) : γ := f (.ofNat (n + 1) c) (c / (n + 1))
theorem lined_wide {γ : Type} (f : Fin (n + 1) → ℕ → γ) (x k) : lined f (wide x k) = f x k := by rw [lined, wide_line, wide_div]
def home (s : St G It Λ) (ρ : Sid) : Fin (n + 1) := if h : ∃ x, (s x).1.1.Owns ρ then h.choose else 0
def Sole (s : St G It Λ) (x : Fin (n + 1)) (ρ : Sid) : Prop := ∀ x', (s x').1.1.Owns ρ → x' = x
theorem at_home {γ : Type} {ρ} (h : Sole s x ρ) (f : Fin (n + 1) → Option γ) (hf : ∀ x', f x' ≠ none → (s x').1.1.Owns ρ) :
    f (home s ρ) = f x := by
  unfold home
  split_ifs with h'
  · rw [h _ h'.choose_spec]
  · rw [by_contra fun e => h' ⟨_, hf 0 e⟩, by_contra fun e => h' ⟨_, hf x e⟩]
def spread (x : Fin (n + 1)) (a : Aim G (chained G It Pad Share Long)) : Aim G (chained G It Pad Share Long) :=
  ⟨wide x a.run, a.seat, apart x a.task, a.step⟩
variable (A Y nb S Good view Has) in
abbrev mark (q : P) (x : Fin (n + 1)) :=
  Seeded.ghost (I := Unit) (Λ := Λ.at x) (A q) Y nb (on B (S x)) (Good x) (view x) (Has x)
variable (A nb route S Good Has) in
structure Fit (q : P) (s : St G It Λ) : Prop where
  fine : ∀ x, Fine (Λ := Λ.at x) (A q) nb (on B (S x)) (Good x) (Has x) (s x).1.1 (s x).2
  rooted : ∀ x, (s x).1.1.Rooted
  routed : ∀ x, ∀ y ∈ (s x).1.1.runs, ∀ ρ, y.task.kind = .make ρ → route ρ = x
  apart : ¬ Cross B A q (s · |>.1.1)
variable (A Y nb route S Good view Has) in
def marks : Ghost (Sight.tabled (τ := Tab Λ.V) (sight B A Y Λ S)) where
  Good z := z.1 = z.2.1.1 ∧ Fit A nb route S Good Has z.2.1.1 z.2.1.2
  lost z := Cross B A z.1.1 (z.1.2 · |>.1.1) ∨ ∃ x, (z.1.2 x).1.1.Lost (A z.1.1) B
  Aims z y a := a = (aim (A z.2.1.1) B Y (z.2.1.2 y.1).1 (view y.1 (z.2.1.2 y.1).2) y.2).map (spread y.1)
  born z := lined fun x k => (z.2.1.2 x).1.1.runs[k]?.map fun y => (y.seat, apart x y.task)
  rid z := lined fun x => (z.2.1.2 x).1.1.rid
  root z d := (fun x => ((z.2.1.2 x).1.1.root d).map (Prod.map (apart x) id)) (home z.2.1.2 d.1)
  met z := lined fun x k => k ∈ (z.2.1.2 x).1.1.met
  passed z ρ := ∃ x, ∃ g ∈ (z.2.1.2 x).1.1.gates, g.rid = ρ
  stored z k d := (fun x => (z.2.1.2 x).1.1.stored (Λ := Λ.at x) (A z.2.1.1) (on B (S x)) (z.2.1.2 x).2 k d) (home z.2.1.2 d.1)

theorem Fit.sole (h : Fit A nb route S Good Has q s) {ρ} (hx : (s x).1.1.Owns ρ) : Sole s x ρ := by
  rintro x' ⟨c', hc'⟩
  obtain ⟨c, hc⟩ := hx
  obtain ⟨y, hy, _, e, -⟩ := (h.fine x).sound.rid c ρ hc
  obtain ⟨y', hy', _, e', -⟩ := (h.fine x').sound.rid c' ρ hc'
  replace hy := List.mem_of_getElem? hy
  replace hy' := List.mem_of_getElem? hy'
  obtain ⟨-, -, m, e1, h1⟩ := (h.fine x).sound.runs y hy
  obtain ⟨-, -, m', e2, h2⟩ := (h.fine x').sound.runs y' hy'
  have r1 := h.routed x y hy
  have r2 := h.routed x' y' hy'
  replace e := e1.symm.trans ((Prod.mk.inj (e.symm.trans e')).1.trans e2)
  have no (k k') (a : k ∈ number y.task) (a' : k' ∈ number y'.task) (e : m.1 = m'.1) : x' = x := by_contra fun hne => by
    obtain ⟨z, hz, -, a⟩ := h1 k a
    obtain ⟨z', hz', -, a'⟩ := h2 k' a'
    rw [chain_on] at a a'
    exact h.apart ⟨x', x, m.1, hne, ⟨z', hz', a'.trans e.symm⟩, z, hz, a⟩
  generalize y.task = t, y'.task = t' at *
  obtain ⟨ρ | ⟨P, k, m, K⟩ | ⟨P, k, m, ρ⟩⟩ := t <;> obtain ⟨ρ' | ⟨P', k', m', K'⟩ | ⟨P', k', m', ρ'⟩⟩ := t' <;>
    simp only [named, Named.mk.injEq, Nat.pair_eq_pair] at e <;> first | (exfalso; omega) | skip
  · rw [← r1 ρ rfl, ← r2 ρ' rfl, e.2.2.1.1]
  · exact no _ _ rfl rfl (Option.some.inj e.2.2.2.2.1)
  · exact no _ _ rfl rfl (Option.some.inj e.2.2.2.2.1)
theorem Sole.anti (le : ∀ x, (s x).1.1.Le (s' x).1.1) {ρ} (h : Sole s' x ρ) : Sole s x ρ := fun x' h' => h x' (h'.mono (le x'))
theorem Fit.pick (h : Fit A nb route S Good Has q s) (ρ) : ∃ x, Sole s x ρ := by
  by_cases e : ∃ x, (s x).1.1.Owns ρ
  exacts [⟨_, h.sole e.choose_spec⟩, ⟨0, fun x hx => (e ⟨x, hx⟩).elim⟩]
theorem root_at {d} (h : Sole s x d.1) : (marks A Y nb route S Good view Has).root (u, (q, s), T) d =
    ((mark A Y nb S Good view Has q x).root ((), s x, T) d).map (Prod.map (apart x) id) :=
  at_home h (fun x => ((s x).1.1.root d).map (Prod.map (apart x) id)) fun x' e => by
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 fun e' : (s x').1.1.root d = none => e (by rw [e']; rfl)
    exact (owns_of_root hw).1
theorem stored_at {k d} (hs : ∀ x, (s x).1.1.Sound (A q) nb (on B (S x))) (h : Sole s x d.1) :
    (marks A Y nb route S Good view Has).stored (u, (q, s), T) k d = (mark A Y nb S Good view Has q x).stored ((), s x, T) k d :=
  at_home h (fun x => (s x).1.1.stored (Λ := Λ.at x) (A q) (on B (S x)) (s x).2 k d) fun x' e => owns_of_stored (Λ := Λ.at x') (hs x') e
theorem born_wide (x k) : (marks A Y nb route S Good view Has).born (u, (q, s), T) (wide x k) =
    ((mark A Y nb S Good view Has q x).born ((), s x, T) k).map (Prod.map id (apart x)) :=
  by simp only [marks, mark, Seeded.ghost, lined_wide, Option.map_map]; rfl
theorem rid_wide (x k) : (marks A Y nb route S Good view Has).rid (u, (q, s), T) (wide x k) =
    (mark A Y nb S Good view Has q x).rid ((), s x, T) k := by simp only [marks, mark, Seeded.ghost, lined_wide]
theorem met_wide (x k) : (marks A Y nb route S Good view Has).met (u, (q, s), T) (wide x k) =
    (mark A Y nb S Good view Has q x).met ((), s x, T) k := by simp only [marks, mark, Seeded.ghost, lined_wide]
theorem sealed_zero {d : Chain G It} (hr : (s x).1.1.Rooted) (h : ¬ (s x).1.1.Owns d.1) (i j) :
    (Seeded.sight (I := Unit) (A q) Y (on B (S x))).sealed (s x) d i j = 0 := by
  simp only [Seeded.sight]
  rw [List.find?_eq_none.2 fun y hy e => h ?_]; · rfl
  exact (of_decide_eq_true e).2.2 ▸ hr y (List.mem_reverse.1 hy)
theorem still_same (hz : Fit A nb route S Good Has q s) :
    (marks A Y nb route S Good view Has).Still (q, (q, s), T) (q, (q, s), T') :=
  ⟨⟨⟨rfl, hz⟩, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem grows_all (hz : Fit A nb route S Good Has q s) (hz' : Fit A nb route S Good Has q s') (le : ∀ x, (s x).1.1.Le (s' x).1.1)
    (h : ∀ x, (mark A Y nb S Good view Has q x).Grows ((), s x, T) ((), s' x, T')) :
    (marks A Y nb route S Good view Has).Grows (q, (q, s), T) (q, (q, s'), T') := by
  refine ⟨⟨rfl, hz'⟩, fun d w e => ?_, fun i k d y ⟨x, hx⟩ => ⟨x, (h x).logged i k d y hx⟩, fun i d y j ⟨x, hx⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := hz'.pick d.1
    rw [root_at (hx.anti le)] at e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [root_at hx, (h x).root d w hw]; rfl
  · show ∑ x, (Seeded.sight (I := Unit) (A q) Y (on B (S x))).sealed (s' x) d i j = ∑ x, (Seeded.sight (I := Unit) (A q) Y (on B (S x))).sealed (s x) d i j
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases e : x' = x
    · subst e; exact (h x').sealed i d y j hx
    have own : (s' x).1.1.Owns d.1 := let ⟨t, ht, _, _, e, _⟩ := hx; (e ▸ hz.rooted x t ht : (s x).1.1.Owns d.1).mono (le x)
    have no : ¬ (s' x').1.1.Owns d.1 := fun h => e (hz'.sole own x' h)
    exact (sealed_zero (hz'.rooted x') no i j).trans (sealed_zero (hz.rooted x') (fun h => no (h.mono (le x'))) i j).symm
theorem aimed_lines (hz : Fit A nb route S Good Has q s) {a} (h : (mark A Y nb S Good view Has q x).Aimed ((), s x, T) a) :
    (marks A Y nb route S Good view Has).Aimed (q, (q, s), T) (spread x a) := by
  refine ⟨fun e => (born_wide x a.run).trans (by rw [h.born e]; rfl), fun k d y e r hr => ?_⟩
  obtain ⟨h1, h2⟩ := h.test k d y e r ((rid_wide x a.run).symm.trans hr)
  exact ⟨by rw [root_at (hz.sole (owns_of_root h1).1), h1]; rfl, fun e => (met_wide x a.run).mpr (h2 e)⟩
end MoulinUnaided.Whole.DigestLayer.Handed.Side
