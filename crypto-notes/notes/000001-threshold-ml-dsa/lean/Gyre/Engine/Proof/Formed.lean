import Gyre.Engine.Proof.Locked
import Gyre.Engine.Proof.Extend
import Gyre.Engine.Proof.CarryDefs
import Gyre.Engine.Proof.Shape
import Gyre.Engine.Proof.Maps
/-! # The record of a run is well formed -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s s' : State p}

theorem nodup_eraseDups {β : Type} [BEq β] [LawfulBEq β] (l : List β) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun ha => ?_, ih _ (by subst h; exact Nat.lt_succ_of_le (List.length_filter_le _ _)) _ rfl⟩
      simpa using (List.mem_filter.1 (List.mem_eraseDups.1 ha)).2

theorem Extends.born_prefix (h : Extends s s') : s.born <+: s'.born := by
  obtain ⟨l, hl⟩ := h.first
  unfold State.born
  rw [← hl, List.reverse_append, List.filterMap_append, List.eraseDups_append]
  exact List.prefix_append _ _
theorem Extends.born_get (h : Extends s s') {g : ℕ} {M} (hg : s.born[g]? = some M) : s'.born[g]? = some M := by
  obtain ⟨l, hl⟩ := h.born_prefix
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1, hg]

theorem calls_fold {β : Type} [DecidableEq β] (X : List (β × View p × ℕ)) (l : List (β × ℕ))
    (h : l.Nodup ∧ ∀ c ∈ l, c.2 < (l.filter (·.1 = c.1)).length) :
    let r := X.foldl (fun l x => l ++ (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)) l
    r.Nodup ∧ r.length = l.length + (X.map (·.2.2)).sum ∧ ∀ c ∈ r, c ∈ l ∨ ∃ x ∈ X, x.1 = c.1 := by
  induction X generalizing l with
  | nil => exact ⟨h.1, by simp, fun c hc => .inl hc⟩
  | cons x X ih =>
    have := ih (l ++ (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)) ⟨?_, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := this
      refine ⟨h₁, by rw [List.foldl_cons, h₂]; simp; omega, fun c hc => ?_⟩
      rcases h₃ c hc with h | ⟨y, hy, e⟩
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨x, by simp, rfl⟩
      · exact .inr ⟨y, by simp [hy], e⟩
    · refine List.nodup_append.2 ⟨h.1, List.nodup_range.map fun i j e => by simpa using e, fun a ha b hb e => ?_⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      subst e
      have := h.2 _ ha
      simp only at this
      omega
    · intro c hc
      rw [List.filter_append, List.length_append]
      rcases List.mem_append.1 hc with hc | hc
      · have := h.2 c hc; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        have e : ((List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)).filter (·.1 = x.1) =
            (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i) :=
          List.filter_eq_self.2 fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; simp
        have := List.mem_range.1 hi
        simp only [e, List.length_map, List.length_range]
        omega

theorem Basic.used_view (hN : Natural) (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid V k}
    (h : (sid, V, k) ∈ s.first) : ∃ j x, s.member sid j = some x ∧ lockView Γ H E s sid <+: x.view ∧
      LockedAt Γ H E sid (lockView Γ H E s sid) := by
  obtain ⟨hl, -, j, v, hs⟩ := B.first.2 sid V k h
  obtain ⟨x, hx, hV, -⟩ := B.said j sid _ hs
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  rw [B.lockView_eq hN G hp hL hx (hLV.trans hV) a]
  exact ⟨j, x, hx, hLV.trans hV, a⟩

theorem mem_batches {g : ℕ} (hg : (s.born[g]?).isSome) {b} (hb : b ∈ (record Γ H E g s).batches) :
    ∃ sid V k, (sid, V, k) ∈ s.first ∧ b = used Γ H E s sid := by
  rcases List.mem_cons.1 hb with rfl | hb
  · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hg
    obtain ⟨V, k, h⟩ := mem_born.1 (List.mem_of_getElem? hM)
    exact ⟨_, V, k, h, by simp [record, hM]⟩
  · obtain ⟨sid, hs, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    exact ⟨x.1, x.2.1, x.2.2, List.mem_reverse.1 (List.mem_filter.1 hx).1, rfl⟩

theorem hopefulFormed_of (hN : Natural) (hR : Reaches) : HopefulFormed := by
  rintro p Γ G H E g N π ω s₀ hp ⟨h₀, s, h₁, hL, rfl, hg, hN'⟩
  have B := (hR p Γ G H E ω hp).2 s (h₀.trans h₁)
  have uses : ∀ b ∈ (record Γ H E g s).uses, ∃ name w B, b.sid.1 = .sign name w B := by
    intro b hb
    obtain ⟨sid, hs, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    obtain ⟨name, w, B, h, -⟩ : Signs g s x.1 := by simpa using (List.mem_filter.1 hx).2
    exact ⟨name, w, B, h⟩
  have core : ∀ b ∈ (record Γ H E g s).batches, b = used Γ H E s b.sid ∧ LockedAt Γ H E b.sid b.view ∧ ∃ D h V j,
      b.view = .dealt D h :: V ∧ p.T ≤ #D ∧ ∀ i, if i ∈ D then (b.sid.2 i).isSome ∧ ∃ k ∈ h i,
        if i ∈ p.C then ∃ v ∈ k.points, j ∈ passing b.sid.2 k v
        else (∃ y ∈ s.member b.sid i, y.own = some k) ∧ k = header (rowsOf b.sid) (ω.of ((b.sid.2 i).getD 0)) k.gamma
        else h i = none := by
    intro b hb
    obtain ⟨sid, V, k, hf, rfl⟩ := mem_batches hg hb
    obtain ⟨j, x, hx, hV, a⟩ := B.used_view hN G hp hL hf
    obtain ⟨D, h, U, o, e₁, -⟩ := a.shape
    obtain ⟨D', h', U', e₂, -, hT, ht⟩ := B.tested sid j x hx (by rintro e; rw [e, e₁] at hV; simp at hV)
    rw [e₁, e₂] at hV
    obtain ⟨e, -⟩ := List.cons_prefix_cons.1 hV
    cases e
    exact ⟨rfl, a, D, h, _, j, e₁, hT, ht⟩
  have dealer : ∀ b ∈ (record Γ H E g s).batches, ∀ i m, b.Deals i m →
      ∃ y, s.procs[m]? = some y ∧ y.party = i ∧ y.task = b.sid.1 ∧ y.members = some b.sid.2 := by
    rintro b hb i m ⟨D, h, V, e, hi, hC, hm⟩
    obtain ⟨-, -, D', h', V', j, e', -, ht⟩ := core b hb
    rw [e] at e'
    cases e'
    have := ht i
    rw [if_pos hi] at this
    obtain ⟨-, k, -, hk⟩ := this
    rw [if_neg hC] at hk
    obtain ⟨⟨y, hy, -⟩, -⟩ := hk
    obtain ⟨n, hn, hy⟩ := member_spec hy
    rw [hm] at hn
    cases hn
    exact ⟨y, hy⟩
  refine ⟨rfl, uses, ?_, fun b hb => ?_, fun b hb b' hb' i i' m d d' => ?_, ?_⟩
  · rw [Record.batches, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
      obtain ⟨_, _, _, e'⟩ := uses b hb
      rw [e] at e'; cases e'
    · simp only [record, List.map_map]
      rw [show ((·.sid) ∘ used Γ H E s) = id from rfl, List.map_id]
      exact nodup_eraseDups _
  · obtain ⟨-, a, D, h, V, j, e, hT, ht⟩ := core b hb
    refine ⟨D, h, V, e, hT, a.1, a.2, fun i hi hC => ?_, fun i hi hC => ?_⟩ <;> have := ht i <;> rw [if_pos hi] at this <;>
      obtain ⟨-, k, hk, hc⟩ := this
    · rw [if_neg hC] at hc
      obtain ⟨⟨y, hy, -⟩, e⟩ := hc
      obtain ⟨n, hn, hy, -⟩ := member_spec hy
      exact ⟨⟨k, hk, by rw [e]; rfl, by rw [e]; rfl⟩, n, hn, (B.honest n y hy).2.1⟩
    · rw [if_pos hC] at hc
      obtain ⟨v, hv, -⟩ := hc
      exact ⟨k, hk, by rw [show k.points = some v from hv]; rfl⟩
  · obtain ⟨y, hy, a₁, a₂, a₃⟩ := dealer b hb i m d
    obtain ⟨y', hy', b₁, b₂, b₃⟩ := dealer b' hb' i' m d'
    rw [hy] at hy'
    cases hy'
    have e : b.sid = b'.sid := Prod.ext (a₂.symm.trans b₂) (Option.some.inj (a₃.symm.trans b₃))
    exact ⟨by rw [(core b hb).1, (core b' hb').1, e], a₁.symm.trans b₁⟩
  · obtain ⟨c₁, c₂, c₃⟩ := calls_fold (s.first.reverse.filter fun x => Signs g s x.1) [] (by simp)
    refine ⟨c₁, c₂.trans_le ?_, fun c hc => ?_⟩
    · refine le_trans ?_ hN'
      rw [List.length_nil, zero_add, ← List.sum_reverse (s.first.map _), ← List.map_reverse]
      exact (List.filter_sublist.map _).sum_le_sum (by simp)
    · obtain ⟨x, hx, e⟩ := (c₃ c hc).resolve_left (by simp)
      exact ⟨used Γ H E s x.1, List.mem_map.2 ⟨x.1, List.mem_eraseDups.2 (List.mem_map.2 ⟨x, hx, rfl⟩), rfl⟩, e⟩
end Gyre.Engine
