import MoulinMajority.Proof.Invariants.Set
import MoulinMajority.Proof.KeyConsistency.AboveInv
import MoulinMajority.Proof.Packed.UpKey
noncomputable section
namespace MoulinMajority.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : Upst G}

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {n : ℕ} {a : α}
    (ha : l₁[n]? = some a) : ∃ b, l₂[n]? = some b ∧ R a b := by
  induction h generalizing n with
  | nil => simp at ha
  | cons hr _ ih =>
    cases n with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ n => exact ih (by simpa using ha)
theorem rid_upto' {d : Transcript G} {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ d.past.length) : (d.upto n).sid = d.sid := by
  simp only [Transcript.sid, Transcript.upto, List.getLast?_drop]
  rw [if_neg (by omega)]; rfl
theorem under_rid {C : Crowd G} {d : Transcript G} (hb : 1 ≤ C.base.past.length) (h : C.Under d) : d.sid = C.base.sid := by
  have h1 := h.1
  rw [← h.2, rid_upto' (by simp only [Crowd.len]; omega) (by simp only [Crowd.len] at h1 ⊢; omega)]
theorem crowd_at {w : World G} {s : State G} {ds : List (Due G)} (hw : Well w g s ds) {no : ℕ} {C : Crowd G}
    (hC : (w.crowds ds)[no]? = some C) :
    C.no = no ∧ C.of = w.of no ∧ 1 ≤ C.base.past.length ∧ ∃ I v, w.committed[no]? = some (I, v) ∧
      ((∃ ρ, C.t = .keygen ρ) ∨ (∃ S k ρ, C.t = .reshare S k ρ) ∨ (∃ ρ, I.1 = .keygen ρ) → C.base.sid = some I) := by
  obtain ⟨-, -, hbl, -, -⟩ := hw.tidy.crowds.2 no C hC
  simp only [World.crowds, List.getElem?_mapIdx] at hC
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hC
  obtain ⟨y, hy, hr, -⟩ := forall₂_getElem? hw.owes hD
  refine ⟨rfl, rfl, hbl, y.1, y.2, hy, fun h => (congrArg Transcript.sid ?_).trans hr⟩
  rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩
  exacts [Transcript.after_of_make h, Transcript.after_of_hand h, Transcript.after_of_rid hr h]
theorem late_own_lt (h : z.Clauses g) : ∀ b ∈ z.2.1.runs, b.own.1 < z.1.committed.length := by
  obtain ⟨ds, hw⟩ := h.well
  intro b hb
  obtain ⟨C, hC, -⟩ := hw.tidy.runs b hb
  have hl := hw.owes.length_eq
  have : b.own.1 < (z.1.crowds ds).length := (List.getElem?_eq_some_iff.1 hC).1
  simpa [World.crowds, hl] using this
theorem tag_passed (h : z.Clauses g) :
    ∀ I : SessionId G, (∃ ρ, I.1 = .keygen ρ) → z.1.committed.lookup I = none → z.2.1.firstTag I = none := by
  obtain ⟨ds, hw⟩ := h.well
  intro I ⟨ρ, hρ⟩ hI
  by_contra hne
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
  simp only [State.firstTag, Option.map_eq_some_iff] at hd
  obtain ⟨τ, hτ, rfl⟩ := hd
  have hmem := List.mem_reverse.1 (List.mem_of_find?_eq_some hτ)
  have hrid : τ.2.1.sid = some I := by simpa using List.find?_some hτ
  obtain ⟨a, -, C, hC, -, -, hR, -⟩ := hw.tidy.tags τ hmem
  obtain ⟨-, -, hbl, I', v, hp, hb⟩ := crowd_at hw hC
  have hCI : C.base.sid = some I := by rw [← under_rid hbl hR.under, hrid]
  have ht : C.t = .keygen ρ := by
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hCI
    exact hρ
  have e : I' = I := by rw [← Option.some.injEq, ← hb (.inl ⟨ρ, ht⟩), hCI]
  subst e
  have : I' ∈ z.1.committed.map (·.1) := List.mem_map.2 ⟨(I', v), List.mem_of_getElem? hp, rfl⟩
  have := lookup_isSome_iff.2 this
  simp [hI] at this
end MoulinMajority.Key
