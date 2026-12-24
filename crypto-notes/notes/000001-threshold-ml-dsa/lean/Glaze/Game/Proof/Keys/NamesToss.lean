import Glaze.Game.Proof.Keys.NamesDefs
import MoulinUnaided.Proof.EngineWire.MidToss
import MoulinUnaided.Proof.EngineWire.TossBase
/-! # Names: what the calls of the tosses keep -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Tight Valid Ends Responds Before Shaped)
open Tosses
variable {P : Plan} {z z' z'' : State P}

/-- A commitment with no opening is a late one. -/
def Pending (z : State P) : Prop := ∀ n i c, z.vowed (n, i) = some (c, none) → i ∈ P.late n
/-- What is fixed at the step `n` for its late holder `i` stays. -/
def Stable (z z' : State P) (n : P.S) (i : P.Id) : Prop := z'.vowed (n, i) = z.vowed (n, i) ∧ z'.done n = z.done n ∧
  ∀ j o v, z.com (n, j, o) = some v → z'.com (n, j, o) = some v
/-- The calls in between open at most the commitments in `ex`, and make at most those in `cm`. -/
structure Calm (ex cm : P.S × P.Id → Prop) (z z' : State P) : Prop where
  pending : Pending z'
  stable : ∀ n i, P.late n = {i} → z.vowed (n, i) ≠ none → (ex (n, i) → ∃ c o, z.vowed (n, i) = some (c, some o)) → Stable z z' n i
  grows : ∀ x, z.vowed x ≠ none → z'.vowed x ≠ none
  new : ∀ x, z'.vowed x ≠ none → z.vowed x ≠ none ∨ cm x
theorem Calm.refl {ex cm} (h : Pending z) : Calm ex cm z z := ⟨h, fun _ _ _ _ _ => ⟨rfl, rfl, fun _ _ _ => id⟩, fun _ => id, fun _ => .inl⟩
theorem Calm.trans {ex cm} (h : Calm ex cm z z') (h' : Calm ex cm z' z'') : Calm ex cm z z'' :=
  ⟨h'.pending, fun n i l v e => by
    have a := h.stable n i l v e
    have b := h'.stable n i l (a.1 ▸ v) (a.1 ▸ e)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun j o v c => b.2.2 j o v (a.2.2 j o v c)⟩, fun x c => h'.grows x (h.grows x c),
    fun x c => (h'.new x c).elim (h.new x) .inr⟩
theorem Calm.mono {ex cm ex' cm' : P.S × P.Id → Prop} (h : Calm ex cm z z') (a : ∀ x, ex x → ex' x) (b : ∀ x, cm x → cm' x) : Calm ex' cm' z z' :=
  ⟨h.pending, fun n i l v e => h.stable n i l v fun c => e (a _ c), h.grows, fun x c => (h.new x c).imp_right (b x)⟩
theorem calm_of {ex cm} (h : Pending z) (k : Tosses.Keeps z z') (c : ∀ x v, z.com x = some v → z'.com x = some v) : Calm ex cm z z' :=
  ⟨fun n i c e => h n i c (k.1 ▸ e), fun _ _ _ _ _ => ⟨by rw [k.1], by rw [k.2.2], fun _ _ _ => c _ _⟩, fun _ => k.1 ▸ id, fun _ e => .inl (k.1 ▸ e)⟩
theorem com_hash {x : Hash P} {r} (h : r ∈ (hash x z).support) (y v) (e : z.com y = some v) : r.2.com y = some v := by
  cases x <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exacts [value_keeps ha e, e, e]
theorem calm_hash {ex cm x r} (p : Pending z) (h : r ∈ (host false (.G x) z).support) : Calm ex cm z r.2 := calm_of p (keeps_hash h) (com_hash h)
theorem total_holds {n k o} : ∀ {l m} {z : State P} {r}, r ∈ (total n k o l m z).support → r.1.isSome →
    ∀ j ∈ l, ∃ pad, r.2.com (n, j, o j) = some ((P.list n k j).1, pad)
  | [], _, _, _, _, _ => nofun
  | i :: l, m, z, r, h, ok => by
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    dsimp only at h
    split_ifs at h with c
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ⟨a.1.2, (mem_total h).2.2 _ _ ((value_mem ha).1.trans (by rw [← c]))⟩
      · exact total_holds h ok j hj
    · cases (PMF.mem_support_pure_iff ..).1 h; cases ok
theorem calm_read {ex cm n k o r} (p : Pending z) (h : r ∈ (host false (.read n k o) z).support) : Calm ex cm z r.2 ∧
    (r.1.isSome → ∀ j ∈ P.who n, ∃ pad, r.2.com (n, j, o j) = some ((P.list n k j).1, pad)) := by
  have keeps := (mem_reading h).1
  obtain ⟨⟨m, y⟩, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  have com : r.2.com = y.com ∧ (r.1.isSome → m.isSome) := by
    dsimp only at h
    rcases m with _ | m
    · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, id⟩
    refine ⟨?_, fun _ => rfl⟩
    rcases e : y.done n with _ | ⟨k', v⟩ <;> simp only [e] at h
    · rw [(mem_expand h).1]
    split_ifs at h
    · cases (PMF.mem_support_pure_iff ..).1 h; rfl
    · rw [(mem_expand h).1]
  exact ⟨calm_of p keeps (com.1 ▸ (mem_total hy).2.2), fun ok j hj => com.1 ▸ total_holds hy (com.2 ok) j ((mem_sort _).2 hj)⟩
theorem calm_commit {ex n j r} (p : Pending z) (h : r ∈ (host false (.commit n j) z).support) : Calm ex (· = (n, j)) z r.2 ∧
    (z.vowed (n, j) = none → j ∈ P.late n → r.2.vowed (n, j) = some (r.1, none)) := by
  obtain ⟨-, h2, h3, ⟨o, h4⟩, h5⟩ := mem_commit h
  have rest : (∀ y v, z.com y = some v → r.2.com y = some v) ∧ ∀ x ≠ (n, j), r.2.vowed x = z.vowed x := by
    rcases e : z.vowed (n, j) with _ | v <;> simp only [host, e] at h
    swap
    · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨fun _ _ => id, fun _ _ => rfl⟩
    by_cases c : j ∈ P.late n <;> simp only [c, not_true, not_false_eq_true, or_true, or_false, if_true, if_false] at h
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨fun _ _ => id, fun x c => update_of_ne c ..⟩
    · simp only [vow, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
      obtain ⟨_, -, _, -, y, hy, rfl⟩ := h
      exact ⟨com_hash hy, fun x c => update_of_ne c ..⟩
  refine ⟨⟨fun n' i c e => (h5 _ _ _ e).elim (p n' i c) fun q => q.1 rfl, fun n' i _ v _ => ⟨?_, by rw [h2], fun _ _ _ => rest.1 _ _⟩,
    fun x c => ?_, fun x c => ?_⟩, fun e l => ?_⟩
  · obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 v
    rw [h3 _ _ e, e]
  · obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 c
    rw [h3 _ _ e]; nofun
  · by_cases e : x = (n, j)
    exacts [.inr e, .inl (rest.2 x e ▸ c)]
  · rcases h5 _ _ _ h4 with c | c
    · rw [e] at c; cases c
    · rw [h4, c.2 l]
theorem calm_reveal {cm n j k r} (p : Pending z) (h : r ∈ (host false (.reveal n j k) z).support) : Calm (· = (n, j)) cm z r.2 ∧
    ∀ c, z.vowed (n, j) = some (c, none) → P.late n = {j} → c = P.list n k j →
      r.2.vowed (n, j) = some (c, some r.1) ∧ ∃ v, r.2.done n = some (k, v) := by
  by_cases e : ∃ c, z.vowed (n, j) = some (c, none)
  swap
  · rw [mem_reveal (not_exists.1 e) h]
    exact ⟨.refl p, fun c e' => absurd ⟨c, e'⟩ e⟩
  obtain ⟨c, e⟩ := e
  simp only [host, e, PMF.mem_support_bind_iff] at h
  obtain ⟨v, -, u, -, h⟩ := h
  obtain ⟨⟨a1, a2⟩, -, a3, a4⟩ := mem_opening' h
  have com (y) (c : (y.1, y.2.1) ≠ (n, j)) : r.2.com y = z.com y := by
    simp only [Tosses.opening, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨o, -, pad, -, rfl⟩ := h
    dsimp only
    split_ifs <;> exact update_of_ne (fun e => c (by rw [e])) ..
  refine ⟨⟨fun n' i c' e' => ?_, fun n' i l v q => ?_, fun x c => ?_, fun x c => ?_⟩, fun c' e' l lst => ?_⟩
  · by_cases q : (n', i) = (n, j)
    · rw [q, a1] at e'; cases e'
    · exact p n' i c' (a2 _ q ▸ e')
  · have ne : n' ≠ n := by
      rintro rfl
      have : j = i := mem_singleton.1 (l ▸ p _ _ _ e)
      subst this
      obtain ⟨_, _, q⟩ := q rfl
      rw [e] at q; cases q
    exact ⟨a2 _ fun c => ne (Prod.mk.inj c).1, a4 _ fun _ => ne, fun j' o v c => (com _ fun c => ne (Prod.mk.inj c).1).trans c⟩
  · by_cases q : x = (n, j)
    · rw [q, a1]; nofun
    · rwa [a2 x q]
  · by_cases q : x = (n, j)
    · exact .inl (by rw [q, e]; nofun)
    · exact .inl (a2 x q ▸ c)
  · cases e.symm.trans e'
    exact ⟨a1, _, a3 fun i hi => by rw [l, mem_singleton] at hi; rw [hi, if_pos rfl]; exact lst⟩
theorem Calm.valid {Y : Type} {ex cm step view opens fits} {y : Y} (h : Calm ex cm z z') (v : Valid P step view opens fits z y) :
    Valid P step view opens fits z' y := by
  obtain ⟨i, c, u, l, a, b, f, o⟩ := v
  have := h.stable _ i l (by rw [a]; nofun) fun _ => ⟨_, _, a⟩
  exact ⟨i, c, u, l, this.1.trans a, this.2.1.trans b, f, fun j hj ne => let ⟨pad, e⟩ := o j hj ne; ⟨pad, this.2.2 _ _ _ e⟩⟩

end MoulinUnaided.EngineWire.PoolNames
