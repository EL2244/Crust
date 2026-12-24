import Gyre.Keyed.Quantum.Proof.FollowRel
import Gyre.Keyed.Quantum.Proof.Facts
/-! # A win of game 3 is a win of the late game -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives}

theorem find_proj {α α' β : Type} {l : List α} {l' : List α'} (f : α → β) (f' : α' → β) (q : β → Bool) (h : l'.map f' = l.map f) :
    (l'.find? fun a => q (f' a)).map f' = (l.find? fun a => q (f a)).map f := by
  have e₁ := @List.find?_map _ _ q f' l'; have e₂ := @List.find?_map _ _ q f l
  simp only [Function.comp_def] at e₁ e₂
  rw [← e₁, ← e₂, h]
theorem born_eq (c : Digest) (l : List (Typed.Job × Digest × Digest × ℕ)) :
    (((l.map fun a => (job' (p := p) (π := π) c a.1, a.2)).reverse.filterMap fun x => match x.1 with | .keygen _ => some x.2.1 | _ => none).eraseDups) =
      ((l.reverse.filterMap fun x => match x.1 with | .keygen => some x.2.1 | _ => none).eraseDups) := by
  rw [← List.map_reverse, List.filterMap_map]
  congr 2; funext x; rcases x with ⟨_ | _, _⟩ <;> rfl
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes}
/-- Two shares with one name hold one key. -/
theorem name_key {u : Mem p π × Log p π} {v} (R : Rel T z ω u v) (hc : ¬ Clash u.2) {k k'} (hk : k ∈ u.1.state.disk) (hk' : k' ∈ u.1.state.disk)
    (e : k.name = k'.name) : k.rho = k'.rho ∧ k.t = k'.t := by
  obtain ⟨sid, V, a₁, a₂⟩ := R.names k hk; obtain ⟨sid', V', b₁, b₂⟩ := R.names k' hk'
  have := (Node.name.inj (same hc a₁ (e ▸ b₁))).2.2
  exact Node.key.inj (same hc a₂ (this ▸ b₂))
theorem ends : Step.Ends := by
  intro p π T z ω enc mat Γ _ H E hp _ _ he hν NG N y u v hc S R W
  obtain ⟨-, W⟩ := W
  rcases W with W | ⟨k, hk, hv, hap, hb, hn⟩
  · rw [S.forged] at W; cases W
  have e := find_proj (fun k : Share p => (k.party, k.name, k.rho, k.t, k.s1)) (fun k : Late.Share (kinds p π) => (k.party, k.name, k.rho, k.t, k.s1))
    (fun a => decide (a.2.1 = y.1)) R.disk
  simp only at e
  rw [Option.mem_def.1 hk, Option.map_some] at e
  obtain ⟨k', hk', ek⟩ := Option.map_eq_some_iff.1 e
  simp only [Prod.mk.injEq] at ek
  obtain ⟨-, -, er, et, -⟩ := ek
  refine ⟨k', hk', by rw [er, et]; exact hv, ?_, ?_, ?_⟩
  · rintro ⟨c, w, B, sid, V, h⟩
    refine (not_le.2 hap) (h.trans (Nat.add_le_add_left ?_ _))
    have hkd : k ∈ u.1.state.disk := List.mem_of_find?_eq_some (Option.mem_def.1 hk)
    have hkn : k.name = y.1 := by simpa using List.find?_some (Option.mem_def.1 hk)
    let P : Party p → Prop := fun j => ∃ x ∈ v.2.procs, x.party = j ∧ x.job = .sign c y.1 w B ∧ x.batch.map (·.1) = some sid ∧
      ∃ rest, (Late.Claim.vouch V, rest ++ [.message y.2.1]) ∈ x.said
    by_cases all : ∀ j, P j → (j, (k.rho, k.t), y.2.1) ∈ u.1.state.approved
    · refine card_le_card fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact all j hj
    push_neg at all
    obtain ⟨j, ⟨x', hx', rfl, hjob, -, rest, hs⟩, hno⟩ := all
    obtain ⟨n, hn'⟩ := List.getElem?_of_mem hx'
    obtain ⟨x, hx⟩ : ∃ x, u.1.state.procs[n]? = some x := by
      have := (List.getElem?_eq_some_iff.1 hn').1; rw [R.length] at this; exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨x'', hx'', tw⟩ := R.procs n x hx
    cases hn'.symm.trans hx''
    have hrest := tw.views _ hs
    obtain ⟨V₀, hV₀, hm⟩ : ∃ V₀ ∈ x.seen, .message y.2.1 ∈ V₀.rest := by
      cases hse : x'.seen with
      | none => rw [hse] at hrest; simp at hrest
      | some W₀ =>
        have := tw.seen; rw [hse] at this
        obtain ⟨V₀, hV₀, e⟩ := Option.map_eq_some_iff.1 this.symm
        refine ⟨V₀, hV₀, ?_⟩
        simp only [Prod.mk.injEq] at e
        rw [e.2.1]; rw [hse] at hrest
        exact hrest.subset (List.mem_append_right _ (List.mem_singleton_self _))
    have hxj : x.job ≠ .keygen := by
      intro h0; rw [tw.job, h0] at hjob; cases hjob
    obtain ⟨a, w', B', hxa⟩ : ∃ a w' B', x.job = .sign a w' B' := by cases h : x.job; exacts [(hxj h).elim, ⟨_, _, _, rfl⟩]
    have ha : a = y.1 := by rw [tw.job, hxa] at hjob; cases hjob; rfl
    obtain ⟨m₀, -, F⟩ := S.fine (List.mem_of_getElem? hx)
    obtain ⟨c₀, -, ht⟩ := F.task
    rw [hxa] at ht
    obtain ⟨-, -, k₂, hk₂, e₁, e₂, -⟩ := ht
    simp only [State.stored, Option.mem_def] at hk₂
    have hk₂d : k₂ ∈ u.1.state.disk := List.mem_of_find?_eq_some hk₂
    have hk₂n : k₂.name = a := by have := List.find?_some hk₂; simp only [decide_eq_true_eq] at this; exact this.2
    obtain ⟨r₁, r₂⟩ := name_key R hc hkd hk₂d (hkn.trans (ha.symm.trans hk₂n.symm))
    rcases R.backed x (List.mem_of_getElem? hx) V₀ hV₀ _ hm hxj with h₁ | h₁
    · exact (hno (by rw [r₁, r₂, e₁, e₂, ← tw.party] at *; exact h₁)).elim
    · exact ((not_le.2 hap) (by rw [r₁, r₂, e₁, e₂]; exact h₁)).elim
  · simp only [Late.State.born, R.first]
    convert hb using 3
    · congr 1
      · exact congrArg (@instBEqOfDecidableEq _) (Subsingleton.elim _ _)
      · rw [← List.map_reverse, List.filterMap_map]
        congr 1; funext x; rcases x with ⟨_ | _, _⟩ <;> rfl
  · rw [R.first, List.map_map]; exact hn
end Gyre.Keyed.Typed.Lifted
