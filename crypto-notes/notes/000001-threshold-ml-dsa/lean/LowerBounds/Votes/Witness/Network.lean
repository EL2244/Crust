import LowerBounds.Votes.Proof.Bits
/-! # One hop on a network: a list of votes meets the premises

There are 25 validators and a quorum has 17. The node is validator 0 and the leader is validator 1. A vote is a uniform
word of `n + 1` bits, which stands for a signature. A validator that holds a proposal sends its vote to all, and the
node accepts once it holds the proposal and 15 votes of peers. In the calm run every batch takes one step, but for
those of peers outside a set `fast` to the node, which take two, and `D = 2`. -/
noncomputable section
namespace LowerBounds.Votes.Network.Witness
open Classical Finset Common MeasureTheory
open scoped ENNReal

section General
variable {N : ℕ} {Ω Msg Sig : Type} {C : Chain N Ω Msg Sig} {S : Schedule N} {ω : Ω} {t s : ℕ} {x z : Fin N}

theorem inbox_ne_none : C.inbox S ω t x s z ≠ none ↔ z ≠ x ∧ S.arr s z x ≤ t := by
  simp only [Chain.inbox]
  split_ifs with h <;> simp [h]

theorem inbox_some {b : ℕ} {m : Msg} (h : C.inbox S ω t x s z = some (b, m)) :
    s < t ∧ m = C.code ω z s (C.inbox S ω s z) x := by
  have h1 := (inbox_ne_none (C := C) (ω := ω)).1 (h ▸ Option.some_ne_none _)
  simp only [Chain.inbox, if_pos h1, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨(S.later _ _ _).trans_le h1.2, by rw [← h.2, sends_eq]⟩

theorem inbox_of (h : z ≠ x) (ha : S.arr s z x ≤ t) :
    C.inbox S ω t x s z = some (S.arr s z x, C.code ω z s (C.inbox S ω s z) x) := by
  simp only [Chain.inbox, if_pos (And.intro h ha), sends_eq]

/-- The party holds a batch of the leader. -/
def Heard (l : Fin N) (v : Inbox N Msg) : Prop := ∃ s, v s l ≠ none

theorem Heard.mono {l : Fin N} (h : Heard l (C.inbox S ω s x)) (hs : s ≤ t) : Heard l (C.inbox S ω t x) :=
  h.imp fun _ h => inbox_ne_none.2 ⟨(inbox_ne_none.1 h).1, (inbox_ne_none.1 h).2.trans hs⟩

theorem Heard.informed (h0 : ∀ y, C.start y = 0) (h : Heard C.l (C.inbox S ω t x)) : C.Informed S t x := by
  obtain ⟨s, hs⟩ := h
  exact .proposal (inbox_ne_none.1 hs).1.symm (by simp [h0]) (inbox_ne_none.1 hs).2

theorem informed_pos (h : C.Informed S t x) : 1 ≤ t := by
  cases h with
  | proposal _ _ h => exact Nat.one_le_of_lt ((S.later _ _ _).trans_le h)
  | relay _ _ h => exact Nat.one_le_of_lt ((S.later _ _ _).trans_le h)

/-- With equal delays, a node that accepts before three delays have passed accepts in one hop. -/
theorem equal_delays {Δ : ℕ} (h : ∀ t x y, C.calm.arr t x y = t + Δ) (hD : C.D < 3 * Δ) : C.OneHop := by
  intro s t x y z hI _ _ _ ht
  have : Δ ≤ s := by cases hI with
    | proposal _ _ e => rw [h] at e; omega
    | relay _ _ e => rw [h] at e; omega
  rw [h] at ht ⊢
  omega
end General

abbrev Word (n : ℕ) := Fin (n + 1) → Bool
variable (n : ℕ) (fast : Finset (Fin 25))

/-- The batches hold a vote. -/
def HasVote (w : ℕ → Option (ℕ × Option (Word n))) : Prop := ∃ σ s b, w s = some (b, some σ)
/-- The vote among the batches of one peer, as a string of bits. -/
def bits (w : ℕ → Option (ℕ × Option (Word n))) : List Bool := if h : HasVote n w then List.ofFn h.choose else []
/-- The word that a string spells, if it has the right length. -/
def found (b : List Bool) : Finset (Word n) := {σ | List.ofFn σ = b}

/-- The chain of plain votes. -/
def votes : Chain 25 (Unit × (Fin 25 → Word n)) (Option (Word n)) (Word n) where
  P := 0
  l := 1
  ne := by decide
  μ := (PMF.pure ()).bind fun e => (each 25 fun _ => unif (Word n)).map (Prod.mk e)
  start _ := 0
  D := 2
  calm := ⟨fun t x y => if y = 0 ∧ x ≠ 1 ∧ x ∉ fast then t + 2 else t + 1, fun _ _ _ => by split_ifs <;> omega⟩
  code ω x _ v _ := if Heard 1 v then some (ω.2 x) else none
  voted _ x v := x = 1 ∨ Heard 1 v
  accepts _ v := Heard 1 v ∧ 15 ≤ #{i ∈ univ \ {0, 1} | HasVote n fun s => v s i}
  recovers _ _ w := found n (bits n w)

theorem found_bits (w : ℕ → Option (ℕ × Option (Word n))) : found n (bits n w) ≠ ∅ ↔ HasVote n w := by
  simp only [bits]
  split_ifs with h
  · exact iff_of_true (nonempty_iff_ne_empty.1 ⟨h.choose, by simp [found]⟩) h
  · simp [found, h]

theorem mem_found {w : ℕ → Option (ℕ × Option (Word n))} {σ : Word n} (h : σ ∈ found n (bits n w)) :
    ∃ s b, w s = some (b, some σ) := by
  have hv := (found_bits n _).1 (ne_empty_of_mem h)
  have e : List.ofFn σ = List.ofFn hv.choose := (mem_filter.1 h).2.trans (dif_pos hv)
  rw [List.ofFn_injective e]
  exact hv.choose_spec

variable {n fast}
theorem vote_of {S : Schedule 25} {ω} {t s b : ℕ} {x i : Fin 25} {σ : Word n}
    (h : (votes n fast).inbox S ω t x s i = some (b, some σ)) :
    s < t ∧ σ = ω.2 i ∧ Heard 1 ((votes n fast).inbox S ω s i) := by
  obtain ⟨h1, h2⟩ := inbox_some h
  simp only [votes] at h2
  split_ifs at h2 with h3
  exact ⟨h1, Option.some.inj h2, h3⟩

theorem late_fast {ω} {i : Fin 25} (hp : i ∈ (votes n fast).peers) :
    HasVote n ((votes n fast).late i ((votes n fast).seen ω)) ↔ i ∈ fast := by
  obtain ⟨h0, h1⟩ := (mem_peers _).1 hp
  constructor
  · rintro ⟨σ, s, b, h⟩
    simp only [Chain.late] at h
    split_ifs at h with hI
    have h2 := (inbox_ne_none.1 (h ▸ Option.some_ne_none _)).2
    have h3 := informed_pos hI
    by_contra hn
    simp only [votes, true_and, if_pos (And.intro (show i ≠ 1 from h1) hn)] at h2
    omega
  · intro hi
    have hh : Heard 1 ((votes n fast).inbox (votes n fast).calm ω 1 i) :=
      ⟨0, inbox_ne_none.2 ⟨fun e => h1 e.symm, by simp [votes]⟩⟩
    refine ⟨ω.2 i, 1, (votes n fast).calm.arr 1 i 0, ?_⟩
    simp only [Chain.late, if_pos (Heard.informed (C := votes n fast) (fun _ => rfl) hh)]
    exact (inbox_of h0 (by simp [votes, hi])).trans (by simp only [votes] at hh ⊢; rw [if_pos hh])

variable (n fast)
/-- The calls of this chain: each party has one, which returns its word. -/
def signing : Signing (votes n fast) 1 where
  rest := PMF.pure ()
  ρ _ _ := unif (Word n)
  call _ _ _ _ a := some a
  bits _ _ := bits n
  found _ _ := found n
  law := by simp only [votes]
  fresh e ν ν' x t h := by
    have : ¬ Heard 1 ((votes n fast).inbox (votes n fast).calm (e, ν) t x) :=
      fun hh => h (Heard.informed (C := votes n fast) (fun _ => rfl) hh)
    funext y
    simp only [votes] at this ⊢
    rw [if_neg this, if_neg this]
  reads _ _ _ _ := rfl
  new e ν i _ σ hσ := by
    obtain ⟨s, b, h⟩ := mem_found n hσ
    simp only [Chain.late] at h
    split_ifs at h
    exact ⟨0, by rw [(vote_of h).2.1]⟩

/-- **The premises hold**, with `ε = 0` and `p = 2^(-(n + 1))`. -/
theorem premises : (votes n fast).OneHop ∧ (votes n fast).VotesInformed ∧ (votes n fast).Safe 17 0 ∧
    (votes n fast).ReadsSignatures ∧ (signing n fast).Spread (1 / 2 ^ (n + 1)) := by
  refine ⟨fun s t x y z hI _ _ _ ht => ?_, fun S ω x hx h => ?_, fun S hS => ?_, fun ω v i hi _ h0 ha => ?_, fun e i k v σ => ?_⟩
  · exact (Nat.succ_le_of_lt ((informed_pos hI).trans_lt (((votes n fast).calm.later s x y).trans_le ht))).trans_lt
      ((votes n fast).calm.later t y z)
  · exact Heard.informed (C := votes n fast) (fun _ => rfl) (h.resolve_left hx)
  · refine le_of_eq (measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty)
    obtain ⟨h1, h2⟩ := hω
    refine absurd (hS ω) (not_lt.2 (le_trans ?_ (card_le_card (s := insert (0 : Fin 25) (insert 1
      {i ∈ (univ \ {0, 1} : Finset (Fin 25)) | HasVote n fun s => (votes n fast).inbox S ω 2 0 s i})) fun x hx => ?_)))
    · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp)]
      exact Nat.add_le_add_right (Nat.add_le_add_right h2 1) 1
    · simp only [mem_insert, mem_filter] at hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hx with rfl | rfl | ⟨-, σ, s, b, h⟩
      · exact Or.inr h1
      · exact Or.inl rfl
      · exact Or.inr ((vote_of h).2.2.mono (vote_of h).1.le)
  · have hn : ¬ HasVote n ((votes n fast).late i v) := fun h => (found_bits n _).2 h h0
    have hl : (1 : Fin 25) ≠ i := ((mem_peers _).1 hi).2.symm
    refine ⟨ha.1.imp fun s hs => by simpa [Chain.without, hl] using hs, ha.2.trans (card_le_card fun j hj => ?_)⟩
    obtain ⟨hj, σ, s, b, h⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨hj, σ, s, b, ?_⟩
    simp only [Chain.without, mem_singleton]
    refine (if_neg ?_).trans h
    rintro ⟨rfl, hI⟩
    exact hn ⟨σ, s, b, (if_pos hI).trans h⟩
  · simp only [signing, Option.some.injEq]
    rw [show {a : Word n | a = σ} = {σ} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    simp

variable {fast}
theorem signers_eq (hf : fast ⊆ (votes n fast).peers) (ω) : (votes n fast).signers ω = fast := by
  ext i
  simp only [Chain.signers, mem_filter]
  exact ⟨fun h => (late_fast h.1).1 ((found_bits n _).1 h.2),
    fun h => ⟨hf h, (found_bits n _).2 ((late_fast (hf h)).2 h)⟩⟩

theorem accepts_without (hf : fast ⊆ (votes n fast).peers) (ω) (F : Finset (Fin 25))
    (hF : F ⊆ (votes n fast).peers) (h : 15 ≤ (fast \ F).card) :
    (votes n fast).accepts ω ((votes n fast).without F ((votes n fast).seen ω)) := by
  have hl : (1 : Fin 25) ∉ F := fun e => ((mem_peers _).1 (hF e)).2 rfl
  refine ⟨⟨0, ?_⟩, h.trans (card_le_card fun i hi => ?_)⟩
  · simp only [Chain.without, hl, false_and, if_false]
    exact inbox_ne_none.2 ⟨(votes n fast).ne.symm, by simp [votes]⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    obtain ⟨σ, s, b, hv⟩ := (late_fast (ω := ω) (hf h1)).2 h1
    refine mem_filter.2 ⟨hf h1, σ, s, b, ?_⟩
    simp only [Chain.late] at hv
    split_ifs at hv
    simp only [Chain.without, h2, false_and, if_false, hv]

theorem received_eq (hf : fast ⊆ (votes n fast).peers) (ω) : (signing n fast).received ω = fast.card * (n + 1) := by
  rw [Signing.received, ← sum_subset hf, sum_congr rfl (g := fun _ => n + 1), sum_const, smul_eq_mul]
  · intro i hi
    simp only [signing, bits, dif_pos ((late_fast (ω := ω) (hf hi)).2 hi), List.length_ofFn]
  · intro i hi hn
    simp only [signing, bits, dif_neg (mt (late_fast (ω := ω) hi).1 hn), List.length_nil]

/-- **The count is met.** With 15 fast peers the node always accepts in one hop, on new words from exactly `T - 2 = 15`
peers and on 15 words' worth of bits. -/
theorem tight (hf : fast ⊆ (votes n fast).peers) (hc : fast.card = 15) (ω) :
    (votes n fast).accepts ω ((votes n fast).seen ω) ∧ ((votes n fast).signers ω).card = 17 - 2 ∧
      (signing n fast).received ω = 15 * (n + 1) := by
  refine ⟨?_, by rw [signers_eq n hf, hc], by rw [received_eq n hf, hc]⟩
  convert accepts_without n hf ω ∅ (empty_subset _) (by simp [hc]) using 1
  funext s z
  simp [Chain.without]

/-- **Silence is borne.** With all 23 peers fast, so with equal delays, the node accepts beside any 8 silent ones, and reads every peer. -/
theorem live : (votes n (univ \ {0, 1})).Live 8 0 ∧
    ∀ ω, (votes n (univ \ {0, 1})).signers ω = (votes n (univ \ {0, 1})).peers := by
  refine ⟨fun F hF hc => le_of_eq (measure_mono_null (t := ∅) (fun ω hω => hω ?_) measure_empty),
    signers_eq n (subset_refl _)⟩
  refine accepts_without n (subset_refl _) ω F hF ?_
  rw [card_sdiff_of_subset (s := F) (t := univ \ {0, 1}) hF, hc]
  decide

end LowerBounds.Votes.Network.Witness
