import Gyre.Reshare.Witness.Moves
import Gyre.Reshare.Proof.OnPoly
/-! # An honest coordinator moves a set of honest members along a true transcript -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {M : Members p}

variable (Γ H E ω) in
/-- Statements, stored shares and first releases stay, nothing more is disclosed, and new shares are true. -/
structure Mono (s s' : State p) : Prop where
  right : ∀ x ∈ s'.disk, x ∈ s.disk ∨ x.2.2 = fun i => (keyPoly Γ H E ω x.2.1 i).eval (x.2.1.com.point x.1)
  said : s.said ⊆ s'.said
  disk : s.disk <+: s'.disk
  first : s.first ⊆ s'.first
  disclosed : s'.disclosed = s.disclosed
theorem Mono.refl (s : State p) : Mono Γ H E ω s s := ⟨fun _ h => .inl h, fun _ h => h, List.prefix_refl _, fun _ h => h, rfl⟩
theorem Mono.trans {a b c : State p} (h : Mono Γ H E ω a b) (h' : Mono Γ H E ω b c) : Mono Γ H E ω a c :=
  ⟨fun x hx => (h'.right x hx).elim (h.right x) .inr, List.Subset.trans h.said h'.said, h.disk.trans h'.disk, List.Subset.trans h.first h'.first, h'.disclosed.trans h.disclosed⟩
theorem Mono.stored {s s' : State p} (h : Mono Γ H E ω s s') {j name v} (e : s.stored j name = some v) : s'.stored j name = some v := by
  obtain ⟨l, hl⟩ := h.disk
  simp only [State.stored, Option.map_eq_some_iff] at e ⊢
  obtain ⟨a, ha, e⟩ := e
  exact ⟨a, by rw [← hl, List.find?_append, ha]; rfl, e⟩
theorem Mono.valid {s s' : State p} (h : Mono Γ H E ω s s') {sid y j} (e : s.valid sid y j) : s'.valid sid y j :=
  ⟨e.1, e.2.imp_right fun x => h.said x⟩
/-- The process that `M` lists for each `j` of `J` is `a j`. -/
def At (M : Members p) (s : State p) (J : Finset (Party p)) (a : Party p → Proc p) : Prop :=
  ∀ j ∈ J, ∃ n, M j = some n ∧ s.procs[n]? = some (a j) ∧ (a j).party = j
/-- The other processes are as they were. -/
def Frame (M : Members p) (J : Finset (Party p)) (s s' : State p) : Prop :=
  s'.procs.length = s.procs.length ∧ ∀ n, (∀ j ∈ J, M j ≠ some n) → s'.procs[n]? = s.procs[n]?
theorem At.frame {s s' : State p} {J J' a b} (h : At M s J a) (h' : At M s J' b) (d : Disjoint J J') (f : Frame M J' s s') :
    At M s' J a := fun j hj => by
  obtain ⟨n, e, hn, hp⟩ := h j hj
  refine ⟨n, e, (f.2 n fun i hi ei => ?_).trans hn, hp⟩
  obtain ⟨m, e', hm, hp'⟩ := h' i hi
  obtain rfl : m = n := by simpa [e'] using ei
  have : i = j := by rw [← hp, ← hp', Option.some.inj (hm.symm.trans hn)]
  exact disjoint_left.1 d hj (this ▸ hi)
theorem each_member {Nx : State p → State p → Prop} {s₀ : State p} {J : Finset (Party p)} {a b : Party p → Proc p} {Q : Party p → State p → Prop}
    (hb : ∀ j, (b j).party = j) (hQ : ∀ j s s', Mono Γ H E ω s s' → Q j s → Q j s')
    (step : ∀ s, ∀ j ∈ J, ∀ n, Mono Γ H E ω s₀ s → (∀ i ∈ J, ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y = a i ∨ y = b i) → M j = some n → s.procs[n]? = some (a j) →
      ∃ s', Relation.ReflTransGen Nx s s' ∧ Mono Γ H E ω s s' ∧ Q j s' ∧ s'.procs = s.procs.set n (b j)) (h : At M s₀ J a) :
    ∃ s', Relation.ReflTransGen Nx s₀ s' ∧ Mono Γ H E ω s₀ s' ∧ Frame M J s₀ s' ∧ At M s' J b ∧ ∀ j ∈ J, Q j s' := by
  suffices H' : ∀ I ⊆ J, ∃ s', Relation.ReflTransGen Nx s₀ s' ∧ Mono Γ H E ω s₀ s' ∧ Frame M I s₀ s' ∧ At M s' I b ∧ ∀ j ∈ I, Q j s' from H' J subset_rfl
  intro I
  induction I using Finset.induction with
  | empty => exact fun _ => ⟨s₀, .refl, .refl _, ⟨rfl, fun _ _ => rfl⟩, by simp [At], by simp⟩
  | insert i I hi ih =>
    intro hI
    have hiJ := hI (mem_insert_self i I)
    have hIJ : I ⊆ J := (subset_insert i I).trans hI
    obtain ⟨s, l, m, f, t, q⟩ := ih hIJ
    have h1 : At M s {i} a := At.frame (s := s₀) (J' := I) (b := a) (fun j hj => h j (by rwa [mem_singleton.1 hj]))
      (fun j hj => h j (hIJ hj)) (by simpa using hi) f
    obtain ⟨n, e, hn, -⟩ := h1 i (mem_singleton_self i)
    obtain ⟨s', l', m', q', e'⟩ := step s i hiJ n m (fun j hj => by
      by_cases hjI : j ∈ I
      · obtain ⟨k, e, hk, -⟩ := t j hjI; exact ⟨k, e, _, hk, .inr rfl⟩
      · obtain ⟨k, e, hk, -⟩ := At.frame (s := s₀) (J := {j}) (J' := I) (b := a) (fun x hx => h x (by rwa [mem_singleton.1 hx]))
          (fun j hj => h j (hIJ hj)) (by simpa using hjI) f j (mem_singleton_self j)
        exact ⟨k, e, _, hk, .inl rfl⟩) e hn
    have f' : Frame M {i} s s' := ⟨by simp [e'], fun k hk => by
      rw [e', List.getElem?_set_ne]; intro x; exact hk i (mem_singleton_self i) (x ▸ e)⟩
    refine ⟨s', l.trans l', m.trans m', ⟨f'.1.trans f.1, fun k hk => (f'.2 k fun j hj => hk j (by simp_all)).trans
      (f.2 k fun j hj => hk j (mem_insert_of_mem hj))⟩, fun j hj => ?_, fun j hj => ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · refine ⟨n, e, ?_, hb _⟩
        rw [e', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hn).1]
      · exact t.frame h1 (by simpa using hi) f' j hj
    · rcases mem_insert.1 hj with rfl | hj
      · exact q'
      · exact hQ j s s' m' (q j hj)
theorem set_same {β : Type} {l : List β} {n : ℕ} {x : β} (h : l[n]? = some x) : l = l.set n x := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact (List.set_getElem_self hn).symm
end Gyre.Reshare.Witness
