import MoulinUnaided.Proof.Whole.Channels.LateRingBook
import MoulinUnaided.Proof.Whole.Committees.LinesNetDraws
import MoulinUnaided.Proof.Whole.Committees.MarkRingInv
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ring
open Classical Finset MoulinUnaided.Whole.Pairwise
open Function (update update_self update_of_ne update_eq_self)
open MoulinUnaided.Whole.Pairwise.OnHosts.Ring (Look Went)
open _root_.Common (Tab)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → Fin (n + 1)} {Λ : Many n R α} {S : ∀ x, Reach B (Λ.σ x)} {view : ∀ x, Λ.σ x → View G It}
  {Tie : ∀ x, List (Moulin.Engine.Task G) → Λ.σ x → Prop} {q u : P} {s s' : St G It Λ} {x x' : Fin (n + 1)}

theorem wide_inj {k k'} (h : wide x k = wide x' k') : x = x' ∧ k = k' :=
  ⟨by rw [← wide_line x k, h, wide_line], by rw [← wide_div x k, h, wide_div]⟩
section
variable {γ μ : Type} (F : Fin (n + 1) → μ → ℕ → γ) {m : Fin (n + 1) → μ} {m' : μ}
theorem lined_same (h : F x m' = F x (m x)) : lined (fun x' => F x' (update m x m' x')) = lined fun x' => F x' (m x') := by
  refine congrArg lined (funext fun x' => ?_)
  by_cases e : x' = x
  · subst e; rw [update_self, h]
  · rw [update_of_ne e]
theorem lined_at {k v} (h : F x m' = update (F x (m x)) k v) :
    lined (fun x' => F x' (update m x m' x')) = update (lined fun x' => F x' (m x')) (wide x k) v := by
  funext c
  obtain ⟨x', k', rfl⟩ := eq_wide (n := n) c
  rw [lined_wide]
  by_cases e : x' = x
  · subst e
    rw [update_self, h]
    by_cases e : k' = k
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne fun h => e (wide_inj h).2, lined_wide]
  · rw [update_of_ne e, update_of_ne fun h => e (wide_inj h).1, lined_wide]
end
abbrev One (G : Setup) (It Pad Share Long : Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long]
  [Nonempty Long] := Ring.Look G (chained G It Pad Share Long)
def join (m : Fin (n + 1) → One G It Pad Share Long) : Look G (chained G It Pad Share Long) :=
  ⟨lined fun x k => ((m x).born k).map (Prod.map id (apart x)), lined fun x => (m x).rid,
    lined fun x k => (m x).gates[k]?.map (apart x)⟩
section
variable (m : Fin (n + 1) → One G It Pad Share Long) (x k)
theorem born_join : (join m).born (wide x k) = ((m x).born k).map (Prod.map id (apart x)) := by simp only [join, lined_wide]
theorem rid_join : (join m).rid (wide x k) = (m x).rid k := by simp only [join, lined_wide]
theorem gates_join : (join m).gates (wide x k) = (m x).gates[k]?.map (apart x) := by simp only [join, lined_wide]
end
theorem is_join {m : Fin (n + 1) → One G It Pad Share Long} {k j t r} :
    (join m).Is (wide x k) j t r ↔ ∃ t', t = apart x t' ∧ (m x).Is k j t' r := by
  simp only [Look.Is, Ring.Look.Is, join, lined_wide, Option.map_eq_some_iff]
  exact ⟨fun ⟨⟨⟨_, t'⟩, h1, e⟩, h2⟩ => by cases e; exact ⟨t', rfl, h1, h2⟩, fun ⟨t', e, h1, h2⟩ => ⟨⟨_, h1, e ▸ rfl⟩, h2⟩⟩
theorem went_join {m : Fin (n + 1) → One G It Pad Share Long} {a d m'} (h : Ring.Went (m x) a d m')
    (sole : ∀ k r, m'.rid k = some r → ∀ x' k', (m x').rid k' = some r → x' = x) :
    Went (join m) (a.map (spread x)) (widen x d) (join (update m x m')) := by
  have born {o} := lined_same (x := x) (m := m) (m' := o) fun x (o : One G It Pad Share Long) k => (o.born k).map (Prod.map id (apart x))
  have rid {o} := lined_same (x := x) (m := m) (m' := o) fun _ (o : One G It Pad Share Long) => o.rid
  have gates {o} := lined_same (x := x) (m := m) (m' := o) fun x (o : One G It Pad Share Long) k => o.gates[k]?.map (apart x)
  have ext {l l' : Look G (chained G It Pad Share Long)} {a d} (h : Went (join m) a d l) (h1 : l'.born = l.born) (h2 : l'.rid = l.rid)
      (h3 : l'.gates = l.gates) : Went (join m) a d l' := by
    obtain ⟨_, _, _⟩ := l; obtain ⟨_, _, _⟩ := l'; cases h1; cases h2; cases h3; exact h
  cases h with
  | still h1 h2 h3 =>
    rw [update_eq_self]
    exact .still (fun e => h1 (widen_eq e)) (fun no e => (of_widen e).elim (h2 _) fun ⟨_, e, _⟩ => h2 _ e) fun b hb r l e k d y e' => by
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      exact h3 b hb' r l e k d y (widen_eq e')
  | @started b h1 h2 =>
    refine ext (.started (b := spread x b) h1 ((rid_join x m b.run).trans h2)) (lined_at (fun x (o : One G It Pad Share Long) k =>
      (o.born k).map (Prod.map id (apart x))) (k := b.run) (funext fun k => ?_)) (rid rfl) (gates rfl)
    by_cases e : k = b.run
    · subst e; simp only [update_self]; rfl
    · simp only [update_of_ne e]
  | @first b r l k d y h1 h2 h3 =>
    refine ext (.first (b := spread x b) h1 ((rid_join x m b.run).trans h2) fun c t hc => ?_) (born rfl)
      (lined_at (fun _ (o : One G It Pad Share Long) => o.rid) (k := b.run) rfl) (gates rfl)
    obtain ⟨x', k', rfl⟩ := eq_wide (n := n) c
    obtain ⟨t', -, hc⟩ := is_join.1 hc
    cases sole b.run r (update_self ..) x' k' hc.2
    exact h3 k' t' hc
  | @gated b d y h1 =>
    refine ext (.gated (b := spread x b) h1 ((gates_join x m (m x).gates.length).trans (by simp))) (born rfl) (rid rfl)
      (lined_at (fun x (o : One G It Pad Share Long) k => o.gates[k]?.map (apart x)) (funext fun k => ?_))
    rcases lt_trichotomy k (m x).gates.length with h | rfl | h
    · simp only [update_of_ne h.ne, List.getElem?_append_left h]
    · simp [spread]
    · rw [update_of_ne h.ne', List.getElem?_eq_none h.le, List.getElem?_eq_none (by simp; omega)]

variable (A nb S view Tie) in
abbrev one (q : P) (x : Fin (n + 1)) := Ring.eye (Λ := Λ.at x) Unit (A q) nb (on B (S x)) (view x) (Tie x)
variable (A nb route S view Tie) in
structure Sure (q : P) (s : St G It Λ) : Prop where
  good : ∀ x, (one A nb S view Tie q x).Good (s x)
  routed : ∀ x, ∀ y ∈ (s x).1.runs, ∀ ρ, y.task.kind = .make ρ → route ρ = x
  apart : ¬ Cross B A q (s · |>.1)
variable (Pad Share Long) in
def see (s : St G It Λ) : Look G (chained G It Pad Share Long) := join fun x => DigestLayer.Ring.see Pad Share Long (s x).1
theorem Sure.sole (h : Sure A nb route S view Tie q s) {ρ} (hx : (s x).1.Owns ρ) : Sole s x ρ := by
  rintro x' ⟨c', hc'⟩
  obtain ⟨c, hc⟩ := hx
  obtain ⟨y, hy, _, e, -⟩ := (h.good x).2.1.rid c ρ hc
  obtain ⟨y', hy', _, e', -⟩ := (h.good x').2.1.rid c' ρ hc'
  replace hy := List.mem_of_getElem? hy
  replace hy' := List.mem_of_getElem? hy'
  obtain ⟨-, -, m, e1, h1⟩ := (h.good x).2.1.runs y hy
  obtain ⟨-, -, m', e2, h2⟩ := (h.good x').2.1.runs y' hy'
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
theorem see_update (t : Book G It × Λ.σ x) : see Pad Share Long (update s x t) =
    join (update (fun x => DigestLayer.Ring.see Pad Share Long (s x).1) x (DigestLayer.Ring.see Pad Share Long t.1)) := by
  refine congrArg join (funext fun x' => ?_)
  by_cases e : x' = x
  · subst e; rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]
theorem Sure.put (h : Sure A nb route S view Tie q s) {t : Book G It × Λ.σ x} (hg : (one A nb S view Tie q x).Good t)
    (hr : ∀ y ∈ t.1.runs, ∀ ρ, y.task.kind = .make ρ → route ρ = x) (hc : ¬ Cross B A q (update s x t · |>.1)) :
    Sure A nb route S view Tie q (update s x t) := by
  refine ⟨fun x' => ?_, fun x' => ?_, hc⟩ <;> by_cases e : x' = x
  any_goals rw [update_of_ne e]
  any_goals subst e; rw [update_self]
  exacts [hg, h.good x', hr, h.routed x']
theorem Sure.below (h : Sure A nb route S view Tie q s) {t : Book G It × Λ.σ x} (e : t.1 = (s x).1)
    (ht : Tie x (Ring.tasks (s x).1) t.2) : Sure A nb route S view Tie q (update s x t) :=
  h.put (by obtain ⟨b, z⟩ := t; cases e; exact ⟨(h.good x).1, (h.good x).2.1, (h.good x).2.2.1, ht⟩) (e ▸ h.routed x)
    (by rw [show (update s x t · |>.1) = (s · |>.1) from funext (books_update e)]; exact h.apart)
variable (hG : G.Ok)
include hG
theorem heard_lines (h : Sure A nb route S view Tie q s) {y e} (hy : y ∈ (s x').1.sent) (hn : y.name = .inl e) {c j t}
    (hc : (see Pad Share Long s).Is c j t y.hold.rid) : ∃ c', (see Pad Share Long s).Is c' y.seat t y.hold.rid := by
  obtain ⟨x, k, rfl⟩ := eq_wide (n := n) c
  obtain ⟨t, rfl, h0⟩ := (is_join (x := x) (k := k)).1 hc
  obtain ⟨c', h1, -⟩ := (h.good x').2.2.1 y hy e hn
  cases h.sole ⟨_, h0.2⟩ x' ⟨c', h1⟩
  obtain ⟨c', hc'⟩ := Ring.heard (Λ := Λ.at x') hG (h.good x').2.1 (h.good x').1 (h.good x').2.2.1 hy hn h0
  exact ⟨_, (is_join (x := x')).2 ⟨t, rfl, hc'⟩⟩
end MoulinUnaided.Whole.DigestLayer.Lines.Ring
